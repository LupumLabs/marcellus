//! Canonical binary transcript encoding, SHA-256 digest binding, and replay.

use std::{
    panic::{AssertUnwindSafe, catch_unwind},
    sync::Mutex,
    thread,
};

use crate::sha256::Sha256;

use super::{
    Action, CoilDrive, Difficulty, EpisodeVerdict, MAX_COIL_DRIVES, MAX_DESIGN_CELLS,
    MAX_SUITE_EPISODES, MAX_TRANSCRIPT_ACTIONS, RlvrEnv, RlvrError, SolverProposal, TaskKind,
    TaskPhysics, TaskSpec, TranscriptDigest,
    json::{JsonWriter, write_episode_verdict},
};

const MAGIC: [u8; 8] = *b"MHDRLVR\x02";

/// Exact maximum byte length of a canonical v2 (`MHDRLVR\x02`) encoded [`Transcript`].
///
/// Equals the 54-byte header plus [`MAX_TRANSCRIPT_ACTIONS`] worst-case encoded actions
/// (`Action::MaterialProfile` with [`MAX_DESIGN_CELLS`] `f64` coefficients = 525 bytes each).
pub const MAX_TRANSCRIPT_BYTES: usize = 54 + MAX_TRANSCRIPT_ACTIONS * (13 + MAX_DESIGN_CELLS * 8);

/// Self-contained, digest-bound RLVR episode transcript for cross-process verification.
///
/// Uses wire format version 2 (`MHDRLVR\x02`), binding backend-specific [`TaskPhysics`]
/// solver limits and all five [`TaskKind`] families; version 1 transcripts are rejected.
/// Replaying a [`Transcript`] through [`replay_and_verify`]
/// reconstructs the exact [`TaskSpec`] from `(task_kind, difficulty, seed)`,
/// verifies the canonical SHA-256 digest over the model fingerprint, initial
/// physical state, and action sequence, and recomputes the [`EpisodeVerdict`]. The Hall
/// families give the same verdict on every platform. The margins and error bounds of
/// [`TaskKind::StokesShearControl`] can differ on another operating system or CPU. See the
/// [replay scope](crate::rlvr#replay-scope).
/// Asynchronous cancellation is not encoded in transcripts; replay runs without
/// external cancellation.
#[derive(Clone, Debug, PartialEq)]
pub struct Transcript {
    /// Task family identifier.
    pub task_kind: TaskKind,
    /// Curriculum difficulty tier.
    pub difficulty: Difficulty,
    /// Deterministic instance generation seed.
    pub seed: u64,
    /// Ordered sequence of actions submitted to `RlvrEnv::step`.
    pub actions: Vec<Action>,
    /// Canonical SHA-256 digest binding `(task, model_fingerprint, initial_state, actions)`.
    pub digest: TranscriptDigest,
}

impl Transcript {
    /// Compute the canonical SHA-256 digest binding a task, model fingerprint, initial state, and actions.
    pub(crate) fn compute_digest(
        task: &TaskSpec,
        model_fingerprint: [u8; 32],
        initial_state_digest: [u8; 32],
        actions: &[Action],
    ) -> TranscriptDigest {
        let mut h = Sha256::new();
        h.update(&MAGIC);
        h.update_u8(task.kind.tag());
        h.update_u8(task.difficulty.tag());
        h.update_u64(task.seed);
        h.update(&model_fingerprint);
        h.update(&initial_state_digest);
        hash_physics_limits(&mut h, &task.physics);
        h.update_u64(task.budget_credits);
        h.update_u32(task.max_steps);
        hash_goal(&mut h, &task.goal);
        h.update_usize(actions.len());
        for action in actions {
            hash_action(&mut h, action);
        }
        TranscriptDigest(h.finalize())
    }

    /// Validate action count, nested resource caps, and finiteness of every action float.
    ///
    /// Preserves finite domain-invalid actions (such as negative timesteps or zero slabs) so
    /// refused steps remain replayable, while rejecting nonfinite floats that cannot be encoded
    /// into canonical v2 bytes.
    pub(crate) fn validate_canonical(&self) -> Result<(), RlvrError> {
        if self.actions.len() > MAX_TRANSCRIPT_ACTIONS {
            return Err(RlvrError::InvalidTranscript("action count exceeds cap"));
        }
        for action in &self.actions {
            action.check_resource_caps()?;
            check_action_finite(action)?;
        }
        Ok(())
    }

    /// Encode this transcript into canonical versioned little-endian bytes.
    ///
    /// Rejects transcripts exceeding action or nested payload caps or containing
    /// nonfinite floating-point values.
    pub fn encode_bytes(&self) -> Result<Vec<u8>, RlvrError> {
        self.validate_canonical()?;
        let mut exact_len = 54usize;
        for action in &self.actions {
            exact_len = exact_len
                .checked_add(encoded_action_len(action))
                .ok_or(RlvrError::Allocation)?;
        }
        let mut out = Vec::new();
        out.try_reserve_exact(exact_len)
            .map_err(|_| RlvrError::Allocation)?;
        out.extend_from_slice(&MAGIC);
        out.push(self.task_kind.tag());
        out.push(self.difficulty.tag());
        out.extend_from_slice(&self.seed.to_le_bytes());
        out.extend_from_slice(&self.digest.0);
        out.extend_from_slice(&(self.actions.len() as u32).to_le_bytes());
        for action in &self.actions {
            encode_action(&mut out, action)?;
        }
        Ok(out)
    }

    /// Decode a canonical transcript from untrusted bytes.
    ///
    /// Enforces header magic/version, action and nested payload length caps, finite
    /// IEEE-754 floats, valid enum tags, and absence of trailing bytes. Finite actions
    /// that fail task-level domain checks (such as negative timesteps or zero slab counts)
    /// are preserved so refused attempts replay as refusals. Call [`replay_and_verify`]
    /// to verify the SHA-256 digest against the generated task and recompute the verdict.
    pub fn decode_bytes(bytes: &[u8]) -> Result<Self, RlvrError> {
        let mut cursor = Cursor::new(bytes);
        let magic = cursor.read_exact::<8>()?;
        if magic != MAGIC {
            return Err(RlvrError::InvalidTranscript("invalid magic or version"));
        }
        let kind_tag = cursor.read_u8()?;
        let diff_tag = cursor.read_u8()?;
        let task_kind = TaskKind::from_tag(kind_tag)
            .ok_or(RlvrError::InvalidTranscript("unknown task kind"))?;
        let difficulty = Difficulty::from_tag(diff_tag)
            .ok_or(RlvrError::InvalidTranscript("unknown difficulty"))?;
        let seed = cursor.read_u64()?;
        let digest = TranscriptDigest(cursor.read_exact::<32>()?);
        let action_count = cursor.read_u32()? as usize;
        if action_count > MAX_TRANSCRIPT_ACTIONS {
            return Err(RlvrError::InvalidTranscript("action count exceeds cap"));
        }
        // Smallest canonical action (`BranchWitness`) takes 6 bytes; reject truncated headers
        // before reserving the action vector.
        if action_count.saturating_mul(6) > cursor.bytes.len() {
            return Err(RlvrError::InvalidTranscript("unexpected end of transcript"));
        }
        let mut actions = Vec::new();
        actions
            .try_reserve_exact(action_count)
            .map_err(|_| RlvrError::Allocation)?;
        for _ in 0..action_count {
            actions.push(decode_action(&mut cursor)?);
        }
        if !cursor.is_empty() {
            return Err(RlvrError::InvalidTranscript("unexpected trailing bytes"));
        }
        Ok(Self {
            task_kind,
            difficulty,
            seed,
            actions,
            digest,
        })
    }
}

/// Independently reconstruct the task, verify the transcript digest, and replay every action.
pub fn replay_and_verify(transcript: &Transcript) -> Result<EpisodeVerdict, RlvrError> {
    if transcript.actions.len() > MAX_TRANSCRIPT_ACTIONS {
        return Err(RlvrError::InvalidTranscript("action count exceeds cap"));
    }
    for action in &transcript.actions {
        action.check_resource_caps()?;
    }
    let mut env = RlvrEnv::from_seed(transcript.task_kind, transcript.difficulty, transcript.seed)?;
    let expected = Transcript::compute_digest(
        env.task(),
        env.model_fingerprint(),
        env.initial_state_digest(),
        &transcript.actions,
    );
    if expected != transcript.digest {
        return Err(RlvrError::DigestMismatch {
            expected,
            actual: transcript.digest,
        });
    }
    for action in &transcript.actions {
        let _ = env.step(action.clone())?;
    }
    Ok(env.verdict())
}

/// Per-transcript verification result inside a [`BatchVerificationReport`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BatchVerificationItem {
    /// Zero-based position of this transcript in the verified batch.
    pub index: usize,
    /// Verified canonical transcript digest.
    pub digest: TranscriptDigest,
    /// Replayed episode verdict produced by [`replay_and_verify`].
    pub verdict: EpisodeVerdict,
}

/// Aggregate digest-bound verification report emitted by [`replay_and_verify_parallel`].
#[derive(Clone, Debug, PartialEq)]
pub struct BatchVerificationReport {
    /// Total transcripts verified in this batch.
    pub total: usize,
    /// Number of transcripts whose replayed verdict had `verified == true`.
    pub verified_count: usize,
    /// Ordered per-transcript verification records matching input indices.
    pub items: Vec<BatchVerificationItem>,
    /// Canonical SHA-256 digest binding every transcript index, digest, and replayed verdict.
    pub batch_digest: TranscriptDigest,
}

impl BatchVerificationReport {
    /// Serialize this batch verification report into strict RFC 8259 JSON.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let cap = 256usize.saturating_add(self.items.len().saturating_mul(256));
        let mut w = JsonWriter::new(cap)?;
        write_batch_verification_report(&mut w, self)?;
        Ok(w.finish())
    }
}

pub(super) fn write_batch_verification_report(
    w: &mut JsonWriter,
    report: &BatchVerificationReport,
) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "total")?;
    w.write_u64(report.total as u64)?;
    w.write_key(&mut first, "verified_count")?;
    w.write_u64(report.verified_count as u64)?;
    w.write_key(&mut first, "batch_digest")?;
    w.write_str(&report.batch_digest.to_hex())?;
    w.write_key(&mut first, "items")?;
    w.push_char('[')?;
    for (i, item) in report.items.iter().enumerate() {
        if i > 0 {
            w.push_char(',')?;
        }
        w.push_char('{')?;
        let mut f = true;
        w.write_key(&mut f, "index")?;
        w.write_u64(item.index as u64)?;
        w.write_key(&mut f, "digest")?;
        w.write_str(&item.digest.to_hex())?;
        w.write_key(&mut f, "verdict")?;
        write_episode_verdict(w, &item.verdict)?;
        w.push_char('}')?;
    }
    w.push_char(']')?;
    w.push_char('}')
}

/// Replay and verify a batch of transcripts across up to `max_threads` workers.
///
/// Produces a bit-identical [`BatchVerificationReport`] and [`BatchVerificationReport::batch_digest`]
/// regardless of `max_threads`. The digest covers objective values, margins and reported error
/// bounds. See the [replay scope](crate::rlvr#replay-scope).
///
/// Rejects empty batches or batches exceeding [`MAX_SUITE_EPISODES`]
/// with [`RlvrError::BatchSize`], preflights action and nested payload caps before spawning
/// workers, and falls back inline on the calling thread if thread creation fails.
pub fn replay_and_verify_parallel(
    transcripts: &[Transcript],
    max_threads: usize,
) -> Result<BatchVerificationReport, RlvrError> {
    let total = transcripts.len();
    if total == 0 || total > MAX_SUITE_EPISODES {
        return Err(RlvrError::BatchSize {
            count: total,
            max: MAX_SUITE_EPISODES,
        });
    }
    let mut refs = Vec::new();
    refs.try_reserve_exact(total)
        .map_err(|_| RlvrError::Allocation)?;
    for t in transcripts {
        refs.push(t);
    }
    let replay = replay_batch(&refs, max_threads)?;
    match replay.failure {
        Some(error) => Err(error),
        None => Ok(aggregate_batch_verification(replay.items)),
    }
}

/// Replays of a batch in order, up to the first record that failed.
pub(super) struct BatchReplay {
    pub(super) items: Vec<BatchVerificationItem>,
    /// Failure of the record at index `items.len()`.
    pub(super) failure: Option<RlvrError>,
}

/// Replay each transcript on up to `max_threads` workers. The result does not depend on
/// `max_threads`. A replay that panics fails its record with [`RlvrError::WorkerPanicked`].
pub(super) fn replay_batch(
    transcripts: &[&Transcript],
    max_threads: usize,
) -> Result<BatchReplay, RlvrError> {
    replay_batch_with(transcripts, max_threads, replay_and_verify)
}

pub(super) type Replay = fn(&Transcript) -> Result<EpisodeVerdict, RlvrError>;

pub(super) fn replay_batch_with(
    transcripts: &[&Transcript],
    max_threads: usize,
    replay: Replay,
) -> Result<BatchReplay, RlvrError> {
    let total = transcripts.len();
    if total == 0 || total > MAX_SUITE_EPISODES {
        return Err(RlvrError::BatchSize {
            count: total,
            max: MAX_SUITE_EPISODES,
        });
    }
    for t in transcripts {
        if t.actions.len() > MAX_TRANSCRIPT_ACTIONS {
            return Err(RlvrError::InvalidTranscript("action count exceeds cap"));
        }
        for action in &t.actions {
            action.check_resource_caps()?;
        }
    }

    let workers = super::effective_worker_count(max_threads, total);
    let chunk_size = total.div_ceil(workers);
    let num_chunks = total.div_ceil(chunk_size);

    type ChunkOut = Vec<Result<BatchVerificationItem, RlvrError>>;
    type ChunkWork<'a> = (usize, &'a [&'a Transcript], ChunkOut);

    let mut work_slots: Vec<Mutex<Option<ChunkWork<'_>>>> = Vec::new();
    work_slots
        .try_reserve_exact(num_chunks)
        .map_err(|_| RlvrError::Allocation)?;
    for (chunk_idx, slice) in transcripts.chunks(chunk_size).enumerate() {
        let mut local_out = Vec::new();
        local_out
            .try_reserve_exact(slice.len())
            .map_err(|_| RlvrError::Allocation)?;
        work_slots.push(Mutex::new(Some((chunk_idx * chunk_size, slice, local_out))));
    }

    let mut chunk_results: Vec<ChunkOut> = Vec::new();
    chunk_results
        .try_reserve_exact(num_chunks)
        .map_err(|_| RlvrError::Allocation)?;

    enum Slot<'scope> {
        Spawned(thread::ScopedJoinHandle<'scope, ChunkOut>),
        Inline(Result<ChunkOut, ()>),
    }

    let scope_res: Result<(), RlvrError> = thread::scope(|scope| {
        let mut slots: Vec<Slot<'_>> = Vec::new();
        slots
            .try_reserve_exact(num_chunks.saturating_sub(1))
            .map_err(|_| RlvrError::Allocation)?;

        let mut spawn_exhausted = false;
        for work in work_slots.iter().skip(1) {
            if spawn_exhausted {
                let (base, slice, local_out) = work
                    .lock()
                    .expect("uncontended slot")
                    .take()
                    .expect("work item present");
                let res = catch_unwind(AssertUnwindSafe(|| {
                    verify_transcript_chunk(base, slice, local_out, replay)
                }))
                .map_err(|_| ());
                slots.push(Slot::Inline(res));
                continue;
            }
            match thread::Builder::new().spawn_scoped(scope, move || {
                let (base, slice, local_out) = work
                    .lock()
                    .expect("uncontended slot")
                    .take()
                    .expect("work item present");
                verify_transcript_chunk(base, slice, local_out, replay)
            }) {
                Ok(handle) => slots.push(Slot::Spawned(handle)),
                Err(_) => {
                    spawn_exhausted = true;
                    let (base, slice, local_out) = work
                        .lock()
                        .expect("uncontended slot")
                        .take()
                        .expect("work item present");
                    let res = catch_unwind(AssertUnwindSafe(|| {
                        verify_transcript_chunk(base, slice, local_out, replay)
                    }))
                    .map_err(|_| ());
                    slots.push(Slot::Inline(res));
                }
            }
        }

        let mut any_panic = false;
        let (base0, slice0, out0) = work_slots[0]
            .lock()
            .expect("uncontended slot")
            .take()
            .expect("chunk 0 present");
        match catch_unwind(AssertUnwindSafe(|| {
            verify_transcript_chunk(base0, slice0, out0, replay)
        })) {
            Ok(res) => chunk_results.push(res),
            Err(_) => any_panic = true,
        }

        for slot in slots {
            match slot {
                Slot::Spawned(handle) => match handle.join() {
                    Ok(res) => chunk_results.push(res),
                    Err(_) => any_panic = true,
                },
                Slot::Inline(Ok(res)) => chunk_results.push(res),
                Slot::Inline(Err(())) => any_panic = true,
            }
        }
        if any_panic {
            return Err(RlvrError::WorkerPanicked);
        }
        Ok(())
    });
    scope_res?;

    let mut items = Vec::new();
    items
        .try_reserve_exact(total)
        .map_err(|_| RlvrError::Allocation)?;
    // A chunk ends at its first failure, so nothing after the first failure is kept.
    for res in chunk_results.into_iter().flatten() {
        match res {
            Ok(item) => items.push(item),
            Err(error) => {
                return Ok(BatchReplay {
                    items,
                    failure: Some(error),
                });
            }
        }
    }
    Ok(BatchReplay {
        items,
        failure: None,
    })
}

fn verify_transcript_chunk(
    base_index: usize,
    slice: &[&Transcript],
    mut out: Vec<Result<BatchVerificationItem, RlvrError>>,
    replay: Replay,
) -> Vec<Result<BatchVerificationItem, RlvrError>> {
    for (offset, &transcript) in slice.iter().enumerate() {
        let res = catch_unwind(|| replay(transcript))
            .unwrap_or(Err(RlvrError::WorkerPanicked))
            .map(|verdict| BatchVerificationItem {
                index: base_index + offset,
                digest: transcript.digest,
                verdict,
            });
        let is_err = res.is_err();
        out.push(res);
        if is_err {
            break;
        }
    }
    out
}

fn check_action_finite(action: &Action) -> Result<(), RlvrError> {
    let check_f = |v: f64| {
        if v.is_finite() {
            Ok(())
        } else {
            Err(RlvrError::InvalidTranscript(
                "nonfinite floating-point value in action",
            ))
        }
    };
    let check_solver = |s: SolverProposal| match s {
        SolverProposal::Picard
        | SolverProposal::Anderson { .. }
        | SolverProposal::Newton { .. } => Ok(()),
        SolverProposal::NewtonBackground { background_k, .. } => check_f(background_k),
    };
    match action {
        Action::AdaptiveStep {
            timestep,
            solver,
            relaxation,
        } => {
            check_f(*timestep)?;
            check_solver(*solver)?;
            check_f(*relaxation)
        }
        Action::DrivenStep {
            timestep,
            solver,
            relaxation,
            drives,
        } => {
            check_f(*timestep)?;
            check_solver(*solver)?;
            check_f(*relaxation)?;
            for d in drives {
                check_f(d.amplitude)?;
                check_f(d.phase_rad)?;
            }
            Ok(())
        }
        Action::BranchWitness { .. } => Ok(()),
        Action::MaterialProfile {
            hall_coefficients,
            timestep,
        } => {
            check_f(*timestep)?;
            for &k in hall_coefficients {
                check_f(k)?;
            }
            Ok(())
        }
        Action::StokesStep {
            timestep,
            induction,
            ..
        } => {
            check_f(*timestep)?;
            for &b in induction {
                check_f(b)?;
            }
            Ok(())
        }
    }
}

pub(super) fn aggregate_batch_verification(
    items: Vec<BatchVerificationItem>,
) -> BatchVerificationReport {
    let total = items.len();
    let mut verified_count = 0usize;
    let mut h = Sha256::new();
    h.update(b"mhd::rlvr::batch_verify::v1");
    h.update_usize(total);
    for item in &items {
        let v = item.verdict;
        if v.verified {
            verified_count += 1;
        }
        h.update_u64(item.index as u64);
        h.update(item.digest.as_bytes());
        h.update_u8(u8::from(v.verified));
        h.update_u8(v.verdict.tag());
        h.update_u64(v.steps_attempted);
        h.update_u64(v.steps_accepted);
        h.update_u64(v.steps_refused);
        h.update_u64(v.total_work_credits);
        h.update_f64(v.terminal_objective.progress);
        h.update_f64(v.terminal_objective.target_error);
        h.update_f64(v.terminal_objective.certificate_margin);
        h.update_u64(v.terminal_objective.work_credits);
        h.update_f64(v.worst_certified_error);
        h.update(v.transcript_digest.as_bytes());
    }
    BatchVerificationReport {
        total,
        verified_count,
        items,
        batch_digest: TranscriptDigest(h.finalize()),
    }
}

fn canon_f64_bits(value: f64) -> u64 {
    if value == 0.0 {
        0.0_f64.to_bits()
    } else {
        value.to_bits()
    }
}

fn hash_physics_limits(h: &mut Sha256, physics: &TaskPhysics) {
    match physics {
        TaskPhysics::HallCt { limits, .. } => {
            h.update_u8(0);
            h.update_u32(limits.max_iterations.get());
            h.update_f64(limits.faraday_residual);
            h.update_f64(limits.divergence);
            h.update_f64(limits.energy_balance);
            h.update_f64(limits.relaxation);
        }
        TaskPhysics::PeriodicStokes { limits, .. } => {
            h.update_u8(1);
            h.update_usize(limits.fluid.workspace_values);
            h.update_f64(limits.fluid.momentum);
            h.update_f64(limits.fluid.divergence);
            h.update_f64(limits.fluid.velocity_imaginary);
            h.update_f64(limits.fluid.pressure_imaginary);
            h.update_f64(limits.fluid.work_balance);
            h.update_f64(limits.electric.tolerance_amperes);
            h.update_usize(limits.electric.max_iterations);
            h.update_u32(limits.coupling_iterations.get());
            h.update_f64(limits.energy_joules);
        }
    }
}

fn hash_goal(h: &mut Sha256, goal: &super::TaskGoal) {
    use crate::hall_ct::certify::wave::WaveGraph;
    match goal {
        super::TaskGoal::AdaptiveWhistler {
            horizon_time,
            max_step_temporal_error,
            max_timestep,
            background_k,
        } => {
            h.update_u8(0);
            h.update_f64(*horizon_time);
            h.update_f64(*max_step_temporal_error);
            h.update_f64(*max_timestep);
            h.update_f64(*background_k);
        }
        super::TaskGoal::ResistiveControl {
            horizon_time,
            target_energy_lo,
            target_energy_hi,
            max_emf_amplitude,
            max_timestep,
            max_current_density_limit,
            min_coercivity_margin,
        } => {
            h.update_u8(1);
            h.update_f64(*horizon_time);
            h.update_f64(*target_energy_lo);
            h.update_f64(*target_energy_hi);
            h.update_f64(*max_emf_amplitude);
            h.update_f64(*max_timestep);
            h.update_f64(*max_current_density_limit);
            h.update_f64(*min_coercivity_margin);
        }
        super::TaskGoal::BranchWitnessSynthesis {
            step_duration,
            target_error_wb,
        } => {
            h.update_u8(2);
            h.update_f64(*step_duration);
            h.update_f64(*target_error_wb);
        }
        super::TaskGoal::MaterialWaveDesign {
            target_reciprocal,
            reference_samples,
            reference,
            horizon_steps,
            max_wave_error,
            max_accumulated_defect,
            hall_coeff_bounds,
            timestep_bounds,
            ..
        } => {
            h.update_u8(3);
            h.update_usize(target_reciprocal.len());
            for &rho in target_reciprocal {
                h.update_u32(rho);
            }
            h.update_usize(reference_samples.len());
            for &[by, bz] in reference_samples {
                h.update_f64(by);
                h.update_f64(bz);
            }
            h.update_f64(reference.guide);
            h.update_f64(reference.resistance_unit);
            h.update_f64(reference.coefficient_floor);
            h.update_f64(reference.energy_norm);
            h.update_u8(match reference.graph {
                WaveGraph::Raw => 0,
                WaveGraph::Corrected => 1,
            });
            h.update_u32(*horizon_steps);
            h.update_f64(*max_wave_error);
            h.update_f64(*max_accumulated_defect);
            h.update_f64(hall_coeff_bounds[0]);
            h.update_f64(hall_coeff_bounds[1]);
            h.update_f64(timestep_bounds[0]);
            h.update_f64(timestep_bounds[1]);
        }
        super::TaskGoal::StokesShearControl {
            horizon_time,
            target_kinetic_lo,
            target_kinetic_hi,
            min_ohmic_heat,
            max_cell_ohmic_heat,
            max_induction_tesla,
            max_timestep,
            midpoint_current_exponent,
        } => {
            h.update_u8(4);
            h.update_f64(*horizon_time);
            h.update_f64(*target_kinetic_lo);
            h.update_f64(*target_kinetic_hi);
            h.update_f64(*min_ohmic_heat);
            h.update_f64(*max_cell_ohmic_heat);
            h.update_f64(*max_induction_tesla);
            h.update_f64(*max_timestep);
            match midpoint_current_exponent {
                None => h.update_u8(0),
                Some(exp) => {
                    h.update_u8(1);
                    h.update(&exp.to_le_bytes());
                }
            }
        }
    }
}

fn hash_solver(h: &mut Sha256, solver: SolverProposal) {
    match solver {
        SolverProposal::Picard => h.update_u8(0),
        SolverProposal::Anderson { depth } => {
            h.update_u8(1);
            h.update_u8(depth);
        }
        SolverProposal::Newton { krylov_dim } => {
            h.update_u8(2);
            h.update_u8(krylov_dim);
        }
        SolverProposal::NewtonBackground {
            krylov_dim,
            background_k,
        } => {
            h.update_u8(3);
            h.update_u8(krylov_dim);
            h.update_f64(background_k);
        }
    }
}

fn hash_action(h: &mut Sha256, action: &Action) {
    match action {
        Action::AdaptiveStep {
            timestep,
            solver,
            relaxation,
        } => {
            h.update_u8(0);
            h.update_f64(*timestep);
            hash_solver(h, *solver);
            h.update_f64(*relaxation);
        }
        Action::DrivenStep {
            timestep,
            solver,
            relaxation,
            drives,
        } => {
            h.update_u8(1);
            h.update_f64(*timestep);
            hash_solver(h, *solver);
            h.update_f64(*relaxation);
            h.update_usize(drives.len());
            for d in drives {
                h.update_u8(d.axis);
                for &k in &d.wavevector {
                    h.update_i8(k);
                }
                h.update_f64(d.amplitude);
                h.update_f64(d.phase_rad);
            }
        }
        Action::BranchWitness {
            slabs,
            attach_point,
        } => {
            h.update_u8(2);
            h.update_u32(*slabs);
            h.update_u8(u8::from(*attach_point));
        }
        Action::MaterialProfile {
            hall_coefficients,
            timestep,
        } => {
            h.update_u8(3);
            h.update_f64(*timestep);
            h.update_usize(hall_coefficients.len());
            for &k in hall_coefficients {
                h.update_f64(k);
            }
        }
        Action::StokesStep {
            timestep,
            induction,
            anderson_depth,
        } => {
            h.update_u8(4);
            h.update_f64(*timestep);
            for &b in induction {
                h.update_f64(b);
            }
            h.update_u8(*anderson_depth);
        }
    }
}

fn push_f64(out: &mut Vec<u8>, value: f64) -> Result<(), RlvrError> {
    if !value.is_finite() {
        return Err(RlvrError::InvalidTranscript(
            "nonfinite floating-point value in action",
        ));
    }
    out.extend_from_slice(&canon_f64_bits(value).to_le_bytes());
    Ok(())
}

fn encode_solver(out: &mut Vec<u8>, solver: SolverProposal) -> Result<(), RlvrError> {
    match solver {
        SolverProposal::Picard => out.push(0),
        SolverProposal::Anderson { depth } => {
            out.push(1);
            out.push(depth);
        }
        SolverProposal::Newton { krylov_dim } => {
            out.push(2);
            out.push(krylov_dim);
        }
        SolverProposal::NewtonBackground {
            krylov_dim,
            background_k,
        } => {
            out.push(3);
            out.push(krylov_dim);
            push_f64(out, background_k)?;
        }
    }
    Ok(())
}

fn encoded_solver_len(solver: SolverProposal) -> usize {
    match solver {
        SolverProposal::Picard => 1,
        SolverProposal::Anderson { .. } | SolverProposal::Newton { .. } => 2,
        SolverProposal::NewtonBackground { .. } => 10,
    }
}

fn encoded_action_len(action: &Action) -> usize {
    match action {
        Action::AdaptiveStep { solver, .. } => 17 + encoded_solver_len(*solver),
        Action::DrivenStep { solver, drives, .. } => {
            18 + encoded_solver_len(*solver) + drives.len() * 20
        }
        Action::BranchWitness { .. } => 6,
        Action::MaterialProfile {
            hall_coefficients, ..
        } => 13 + hall_coefficients.len() * 8,
        Action::StokesStep { .. } => 34,
    }
}

fn encode_action(out: &mut Vec<u8>, action: &Action) -> Result<(), RlvrError> {
    match action {
        Action::AdaptiveStep {
            timestep,
            solver,
            relaxation,
        } => {
            out.push(0);
            push_f64(out, *timestep)?;
            encode_solver(out, *solver)?;
            push_f64(out, *relaxation)?;
        }
        Action::DrivenStep {
            timestep,
            solver,
            relaxation,
            drives,
        } => {
            if drives.len() > MAX_COIL_DRIVES {
                return Err(RlvrError::InvalidTranscript("coil drive count exceeds cap"));
            }
            out.push(1);
            push_f64(out, *timestep)?;
            encode_solver(out, *solver)?;
            push_f64(out, *relaxation)?;
            out.push(drives.len() as u8);
            for d in drives {
                out.push(d.axis);
                for &k in &d.wavevector {
                    out.push(k.to_le_bytes()[0]);
                }
                push_f64(out, d.amplitude)?;
                push_f64(out, d.phase_rad)?;
            }
        }
        Action::BranchWitness {
            slabs,
            attach_point,
        } => {
            out.push(2);
            out.extend_from_slice(&slabs.to_le_bytes());
            out.push(u8::from(*attach_point));
        }
        Action::MaterialProfile {
            hall_coefficients,
            timestep,
        } => {
            if hall_coefficients.len() > MAX_DESIGN_CELLS {
                return Err(RlvrError::InvalidTranscript(
                    "material profile length exceeds cap",
                ));
            }
            out.push(3);
            push_f64(out, *timestep)?;
            out.extend_from_slice(&(hall_coefficients.len() as u32).to_le_bytes());
            for &k in hall_coefficients {
                push_f64(out, k)?;
            }
        }
        Action::StokesStep {
            timestep,
            induction,
            anderson_depth,
        } => {
            out.push(4);
            push_f64(out, *timestep)?;
            for &b in induction {
                push_f64(out, b)?;
            }
            out.push(*anderson_depth);
        }
    }
    Ok(())
}

struct Cursor<'a> {
    bytes: &'a [u8],
}

impl<'a> Cursor<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    const fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    fn read_exact<const N: usize>(&mut self) -> Result<[u8; N], RlvrError> {
        let Some((head, tail)) = self.bytes.split_at_checked(N) else {
            return Err(RlvrError::InvalidTranscript("unexpected end of transcript"));
        };
        self.bytes = tail;
        Ok(head.try_into().expect("exact length"))
    }

    fn read_u8(&mut self) -> Result<u8, RlvrError> {
        Ok(self.read_exact::<1>()?[0])
    }

    fn read_i8(&mut self) -> Result<i8, RlvrError> {
        Ok(i8::from_le_bytes(self.read_exact::<1>()?))
    }

    fn read_u32(&mut self) -> Result<u32, RlvrError> {
        Ok(u32::from_le_bytes(self.read_exact::<4>()?))
    }

    fn read_u64(&mut self) -> Result<u64, RlvrError> {
        Ok(u64::from_le_bytes(self.read_exact::<8>()?))
    }

    fn read_f64(&mut self) -> Result<f64, RlvrError> {
        let value = f64::from_bits(self.read_u64()?);
        if !value.is_finite() {
            return Err(RlvrError::InvalidTranscript(
                "nonfinite float in transcript",
            ));
        }
        Ok(value)
    }
}

fn decode_solver(cursor: &mut Cursor<'_>) -> Result<SolverProposal, RlvrError> {
    match cursor.read_u8()? {
        0 => Ok(SolverProposal::Picard),
        1 => Ok(SolverProposal::Anderson {
            depth: cursor.read_u8()?,
        }),
        2 => Ok(SolverProposal::Newton {
            krylov_dim: cursor.read_u8()?,
        }),
        3 => Ok(SolverProposal::NewtonBackground {
            krylov_dim: cursor.read_u8()?,
            background_k: cursor.read_f64()?,
        }),
        _ => Err(RlvrError::InvalidTranscript("unknown solver tag")),
    }
}

fn decode_action(cursor: &mut Cursor<'_>) -> Result<Action, RlvrError> {
    let action = match cursor.read_u8()? {
        0 => Action::AdaptiveStep {
            timestep: cursor.read_f64()?,
            solver: decode_solver(cursor)?,
            relaxation: cursor.read_f64()?,
        },
        1 => {
            let timestep = cursor.read_f64()?;
            let solver = decode_solver(cursor)?;
            let relaxation = cursor.read_f64()?;
            let count = usize::from(cursor.read_u8()?);
            if count > MAX_COIL_DRIVES {
                return Err(RlvrError::InvalidTranscript("coil drive count exceeds cap"));
            }
            if count.saturating_mul(20) > cursor.bytes.len() {
                return Err(RlvrError::InvalidTranscript("unexpected end of transcript"));
            }
            let mut drives = Vec::new();
            drives
                .try_reserve_exact(count)
                .map_err(|_| RlvrError::Allocation)?;
            for _ in 0..count {
                let axis = cursor.read_u8()?;
                let wavevector = [cursor.read_i8()?, cursor.read_i8()?, cursor.read_i8()?];
                let amplitude = cursor.read_f64()?;
                let phase_rad = cursor.read_f64()?;
                drives.push(CoilDrive {
                    axis,
                    wavevector,
                    amplitude,
                    phase_rad,
                });
            }
            Action::DrivenStep {
                timestep,
                solver,
                relaxation,
                drives,
            }
        }
        2 => {
            let slabs = cursor.read_u32()?;
            let attach_flag = cursor.read_u8()?;
            let attach_point = match attach_flag {
                0 => false,
                1 => true,
                _ => return Err(RlvrError::InvalidTranscript("invalid boolean flag")),
            };
            Action::BranchWitness {
                slabs,
                attach_point,
            }
        }
        3 => {
            let timestep = cursor.read_f64()?;
            let len = cursor.read_u32()? as usize;
            if len > MAX_DESIGN_CELLS {
                return Err(RlvrError::InvalidTranscript(
                    "material profile length exceeds cap",
                ));
            }
            if len.saturating_mul(8) > cursor.bytes.len() {
                return Err(RlvrError::InvalidTranscript("unexpected end of transcript"));
            }
            let mut hall_coefficients = Vec::new();
            hall_coefficients
                .try_reserve_exact(len)
                .map_err(|_| RlvrError::Allocation)?;
            for _ in 0..len {
                hall_coefficients.push(cursor.read_f64()?);
            }
            Action::MaterialProfile {
                hall_coefficients,
                timestep,
            }
        }
        4 => {
            let timestep = cursor.read_f64()?;
            let induction = [cursor.read_f64()?, cursor.read_f64()?, cursor.read_f64()?];
            let anderson_depth = cursor.read_u8()?;
            Action::StokesStep {
                timestep,
                induction,
                anderson_depth,
            }
        }
        _ => return Err(RlvrError::InvalidTranscript("unknown action tag")),
    };
    Ok(action)
}
