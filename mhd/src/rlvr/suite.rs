//! Split-safe deterministic RLVR benchmark suite and aggregate verification reporting.

use std::{
    panic::{AssertUnwindSafe, catch_unwind},
    sync::Mutex,
    thread,
};

use crate::sha256::Sha256;

use super::{
    Action, Difficulty, EpisodeVerdict, Observation, RlvrEnv, RlvrError, TaskKind, TaskSpec,
    TranscriptDigest, VerdictKind,
    json::{JsonWriter, difficulty_str, task_kind_str},
};

/// Maximum total episodes admitted in a single [`BenchmarkSuite`].
pub const MAX_SUITE_EPISODES: usize = 1024;

/// Disjoint evaluation split preventing train/validation/test seed leakage.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EvalSplit {
    /// Training split for policy optimization.
    Train,
    /// Validation split for model selection and tuning.
    Validation,
    /// Held-out test split for final verifiable reporting.
    Test,
}

impl EvalSplit {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Train => 0,
            Self::Validation => 1,
            Self::Test => 2,
        }
    }

    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Train => "train",
            Self::Validation => "validation",
            Self::Test => "test",
        }
    }
}

/// Deterministically derive a split-disjoint episode seed from `(split, kind, difficulty, index)`.
///
/// The top two bits encode `split` directly (`0` = `Train`, `1` = `Validation`, `2` = `Test`),
/// guaranteeing exact mathematical disjointness across splits, while the lower 62 bits come from
/// domain-separated SHA-256 over `(split, kind, difficulty, index)`.
pub fn derive_split_seed(
    split: EvalSplit,
    kind: TaskKind,
    difficulty: Difficulty,
    index: u64,
) -> u64 {
    let mut h = Sha256::new();
    h.update(b"mhd::rlvr::split_seed::v1");
    h.update_u8(split.tag());
    h.update_u8(kind.tag());
    h.update_u8(difficulty.tag());
    h.update_u64(index);
    let digest = h.finalize();
    let raw = u64::from_le_bytes([
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ]);
    (u64::from(split.tag()) << 62) | (raw & ((1u64 << 62) - 1))
}

/// One `(task_kind, difficulty, episode_count)` slice inside a [`BenchmarkSuite`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SuiteTaskSpec {
    /// Task family to evaluate.
    pub kind: TaskKind,
    /// Curriculum difficulty tier.
    pub difficulty: Difficulty,
    /// Number of split-derived episodes to evaluate (must be positive).
    pub count: usize,
}

/// Per-episode verification summary recorded inside a [`SuiteReport`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EpisodeSummary {
    /// Task family evaluated.
    pub kind: TaskKind,
    /// Curriculum difficulty tier.
    pub difficulty: Difficulty,
    /// Zero-based index within `(split, kind, difficulty)`.
    pub index: u64,
    /// Split-derived deterministic task seed.
    pub seed: u64,
    /// Episode-level verifiable grading record.
    pub verdict: EpisodeVerdict,
}

/// Aggregated metrics for one `(kind, difficulty)` family slice inside a [`SuiteReport`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FamilyReport {
    /// Task family evaluated.
    pub kind: TaskKind,
    /// Curriculum difficulty tier.
    pub difficulty: Difficulty,
    /// Number of episodes evaluated in this slice.
    pub episodes: usize,
    /// Number of episodes that passed all verification gates and achieved their goal.
    pub verified_count: usize,
    /// Fraction of episodes verified (`verified_count / episodes`).
    pub pass_rate: f64,
    /// Total logical operation credits billed across this slice (saturating at `u64::MAX`).
    pub total_work_credits: u64,
    /// Mean logical operation credits billed per episode in this slice.
    pub mean_work_credits: f64,
    /// Largest bound across accepted steps in this slice, in the units given by
    /// [`EpisodeVerdict::worst_certified_error`](super::EpisodeVerdict::worst_certified_error).
    pub worst_certified_error: f64,
}

/// Complete aggregate report emitted by [`BenchmarkSuite::evaluate`].
#[derive(Clone, Debug, PartialEq)]
pub struct SuiteReport {
    /// Disjoint evaluation split used to derive all episode seeds.
    pub split: EvalSplit,
    /// Total episodes evaluated across all families.
    pub total_episodes: usize,
    /// Total episodes that achieved their goal with every accepted step certified.
    pub verified_episodes: usize,
    /// Overall fraction of episodes verified (`verified_episodes / total_episodes`).
    pub pass_rate: f64,
    /// Total logical operation credits billed across all episodes (saturating at `u64::MAX`).
    pub total_work_credits: u64,
    /// Mean logical operation credits billed per episode.
    pub mean_work_credits: f64,
    /// Largest value over all evaluated episodes. Units differ between task families, so
    /// compare [`FamilyReport::worst_certified_error`] instead.
    pub worst_certified_error: f64,
    /// Per-family aggregate breakdown in suite specification order.
    pub families: Vec<FamilyReport>,
    /// Per-episode verification records in deterministic evaluation order.
    pub episodes: Vec<EpisodeSummary>,
    /// Canonical SHA-256 digest binding the split, every episode identity, verdict, and transcript digest.
    pub suite_digest: TranscriptDigest,
}

/// Split-safe, bounded deterministic RLVR benchmark suite across `mhd::rlvr` task families.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BenchmarkSuite {
    split: EvalSplit,
    specs: Vec<SuiteTaskSpec>,
    total_episodes: usize,
}

impl BenchmarkSuite {
    /// Construct a validated benchmark suite for `split` with explicit family slices.
    ///
    /// Rejects empty slice lists, zero-episode slices, duplicate `(kind, difficulty)` pairs,
    /// or total episode counts exceeding [`MAX_SUITE_EPISODES`].
    pub fn new(split: EvalSplit, specs: Vec<SuiteTaskSpec>) -> Result<Self, RlvrError> {
        if specs.is_empty() {
            return Err(RlvrError::InvalidTask);
        }
        let mut total_episodes = 0usize;
        for (i, spec) in specs.iter().enumerate() {
            if spec.count == 0 {
                return Err(RlvrError::InvalidTask);
            }
            for prev in &specs[..i] {
                if prev.kind == spec.kind && prev.difficulty == spec.difficulty {
                    return Err(RlvrError::InvalidTask);
                }
            }
            total_episodes = total_episodes
                .checked_add(spec.count)
                .ok_or(RlvrError::InvalidTask)?;
            if total_episodes > MAX_SUITE_EPISODES {
                return Err(RlvrError::InvalidTask);
            }
        }
        Ok(Self {
            split,
            specs,
            total_episodes,
        })
    }

    /// Construct a balanced suite covering all five [`TaskKind`] families at `difficulty`.
    pub fn all_families(
        split: EvalSplit,
        difficulty: Difficulty,
        episodes_per_family: usize,
    ) -> Result<Self, RlvrError> {
        let kinds = [
            TaskKind::AdaptiveWhistler,
            TaskKind::ResistiveControl,
            TaskKind::BranchWitnessSynthesis,
            TaskKind::MaterialWaveDesign,
            TaskKind::StokesShearControl,
        ];
        let mut specs = Vec::new();
        specs
            .try_reserve_exact(kinds.len())
            .map_err(|_| RlvrError::Allocation)?;
        for kind in kinds {
            specs.push(SuiteTaskSpec {
                kind,
                difficulty,
                count: episodes_per_family,
            });
        }
        Self::new(split, specs)
    }

    /// Disjoint split used to derive all episode seeds.
    pub const fn split(&self) -> EvalSplit {
        self.split
    }

    /// Configured `(kind, difficulty, count)` slices.
    pub fn specs(&self) -> &[SuiteTaskSpec] {
        &self.specs
    }

    /// Total number of episodes in this suite.
    pub const fn total_episodes(&self) -> usize {
        self.total_episodes
    }

    /// Deterministically evaluate `policy` on every episode in the suite and produce a
    /// digest-bound [`SuiteReport`].
    ///
    /// Each episode runs until `StepOutcome::done` (guaranteed bounded by `TaskSpec::max_steps`).
    /// Returns [`RlvrError::CancelledTranscript`] if any episode observes asynchronous
    /// cancellation, because cancelled episodes cannot be deterministically replayed.
    pub fn evaluate<F>(&self, mut policy: F) -> Result<SuiteReport, RlvrError>
    where
        F: FnMut(&RlvrEnv, &Observation) -> Action,
    {
        let mut episodes = Vec::new();
        episodes
            .try_reserve_exact(self.total_episodes)
            .map_err(|_| RlvrError::Allocation)?;
        for spec in &self.specs {
            for index in 0..(spec.count as u64) {
                episodes.push(run_single_episode(
                    self.split,
                    spec.kind,
                    spec.difficulty,
                    index,
                    &mut policy,
                )?);
            }
        }
        aggregate_suite_report(self.split, &self.specs, episodes)
    }

    /// Deterministically evaluate a thread-safe `policy` across up to `max_threads` worker threads.
    ///
    /// For deterministic, invocation-order-independent policies, produces a bit-identical
    /// [`SuiteReport`] and [`SuiteReport::suite_digest`] compared to [`Self::evaluate`] regardless
    /// of `max_threads`; concurrent invocation order across worker threads is unspecified.
    /// If the operating system refuses to spawn additional threads, remaining chunks execute
    /// inline on the calling thread without panicking. Policy panics on any worker or caller
    /// chunk are caught consistently after joining all spawned workers and returned as
    /// [`RlvrError::WorkerPanicked`]. Returns [`RlvrError::CancelledTranscript`] if any episode
    /// observes cancellation.
    pub fn evaluate_parallel<F>(
        &self,
        max_threads: usize,
        policy: F,
    ) -> Result<SuiteReport, RlvrError>
    where
        F: Fn(&RlvrEnv, &Observation) -> Action + Sync,
    {
        let workers = super::effective_worker_count(max_threads, self.total_episodes);
        if workers <= 1 {
            return match catch_unwind(AssertUnwindSafe(|| {
                self.evaluate(|env, obs| policy(env, obs))
            })) {
                Ok(res) => res,
                Err(_) => Err(RlvrError::WorkerPanicked),
            };
        }

        let mut work_items = Vec::new();
        work_items
            .try_reserve_exact(self.total_episodes)
            .map_err(|_| RlvrError::Allocation)?;
        for spec in &self.specs {
            for index in 0..(spec.count as u64) {
                work_items.push((spec.kind, spec.difficulty, index));
            }
        }

        let chunk_size = self.total_episodes.div_ceil(workers);
        let num_chunks = work_items.len().div_ceil(chunk_size);
        let split = self.split;
        let policy_ref = &policy;

        type ChunkOut = Vec<Result<EpisodeSummary, RlvrError>>;
        type ChunkWork<'a> = (&'a [(TaskKind, Difficulty, u64)], ChunkOut);

        let mut work_slots: Vec<Mutex<Option<ChunkWork<'_>>>> = Vec::new();
        work_slots
            .try_reserve_exact(num_chunks)
            .map_err(|_| RlvrError::Allocation)?;
        for chunk in work_items.chunks(chunk_size) {
            let mut local_out = Vec::new();
            local_out
                .try_reserve_exact(chunk.len())
                .map_err(|_| RlvrError::Allocation)?;
            work_slots.push(Mutex::new(Some((chunk, local_out))));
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
                    let (chunk, local_out) = work
                        .lock()
                        .expect("uncontended slot")
                        .take()
                        .expect("work item present");
                    let res = catch_unwind(AssertUnwindSafe(|| {
                        eval_chunk(split, chunk, policy_ref, local_out)
                    }))
                    .map_err(|_| ());
                    slots.push(Slot::Inline(res));
                    continue;
                }
                match thread::Builder::new().spawn_scoped(scope, move || {
                    let (chunk, local_out) = work
                        .lock()
                        .expect("uncontended slot")
                        .take()
                        .expect("work item present");
                    eval_chunk(split, chunk, policy_ref, local_out)
                }) {
                    Ok(handle) => slots.push(Slot::Spawned(handle)),
                    Err(_) => {
                        spawn_exhausted = true;
                        let (chunk, local_out) = work
                            .lock()
                            .expect("uncontended slot")
                            .take()
                            .expect("work item present");
                        let res = catch_unwind(AssertUnwindSafe(|| {
                            eval_chunk(split, chunk, policy_ref, local_out)
                        }))
                        .map_err(|_| ());
                        slots.push(Slot::Inline(res));
                    }
                }
            }

            let mut any_panic = false;
            let (chunk0, out0) = work_slots[0]
                .lock()
                .expect("uncontended slot")
                .take()
                .expect("chunk 0 present");
            match catch_unwind(AssertUnwindSafe(|| {
                eval_chunk(split, chunk0, policy_ref, out0)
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

        let mut episodes = Vec::new();
        episodes
            .try_reserve_exact(self.total_episodes)
            .map_err(|_| RlvrError::Allocation)?;
        for chunk in chunk_results {
            for res in chunk {
                episodes.push(res?);
            }
        }
        aggregate_suite_report(self.split, &self.specs, episodes)
    }
}

fn eval_chunk<F>(
    split: EvalSplit,
    chunk: &[(TaskKind, Difficulty, u64)],
    policy: &F,
    mut out: Vec<Result<EpisodeSummary, RlvrError>>,
) -> Vec<Result<EpisodeSummary, RlvrError>>
where
    F: Fn(&RlvrEnv, &Observation) -> Action,
{
    for &(kind, difficulty, index) in chunk {
        let res = run_single_episode(split, kind, difficulty, index, |env, obs| policy(env, obs));
        let is_err = res.is_err();
        out.push(res);
        if is_err {
            // Stop remaining episodes in this chunk once an episode fails or cancels.
            break;
        }
    }
    out
}

fn run_single_episode<F>(
    split: EvalSplit,
    kind: TaskKind,
    difficulty: Difficulty,
    index: u64,
    mut policy: F,
) -> Result<EpisodeSummary, RlvrError>
where
    F: FnMut(&RlvrEnv, &Observation) -> Action,
{
    let seed = derive_split_seed(split, kind, difficulty, index);
    let mut env = RlvrEnv::from_seed(kind, difficulty, seed)?;
    let mut obs = env.observation()?;
    loop {
        let action = policy(&env, &obs);
        let outcome = env.step(action)?;
        obs = outcome.observation;
        if outcome.done {
            break;
        }
    }
    if env.was_cancelled() {
        return Err(RlvrError::CancelledTranscript);
    }
    let verdict = env.verdict();
    Ok(EpisodeSummary {
        kind,
        difficulty,
        index,
        seed,
        verdict,
    })
}

struct SuiteAggregates {
    families: Vec<FamilyReport>,
    verified_episodes: usize,
    total_work_credits: u64,
    pass_rate: f64,
    mean_work_credits: f64,
    worst_certified_error: f64,
    suite_digest: TranscriptDigest,
}

fn compute_suite_aggregates(
    split: EvalSplit,
    specs: &[SuiteTaskSpec],
    episodes: &[EpisodeSummary],
) -> Result<SuiteAggregates, RlvrError> {
    let total_episodes = episodes.len();
    let mut families = Vec::new();
    families
        .try_reserve_exact(specs.len())
        .map_err(|_| RlvrError::Allocation)?;

    let mut suite_hash = Sha256::new();
    suite_hash.update(b"mhd::rlvr::suite_report::v1");
    suite_hash.update_u8(split.tag());
    suite_hash.update_usize(total_episodes);

    let mut total_verified = 0usize;
    let mut total_credits_u128 = 0u128;
    let mut suite_worst_err = 0.0_f64;

    let mut cursor = 0usize;
    for spec in specs {
        let mut fam_verified = 0usize;
        let mut fam_credits_u128 = 0u128;
        let mut fam_worst_err = 0.0_f64;

        let slice = episodes
            .get(cursor..cursor + spec.count)
            .ok_or(RlvrError::InvalidTask)?;
        cursor += spec.count;

        for ep in slice {
            let verdict = ep.verdict;
            if verdict.verified {
                fam_verified += 1;
                total_verified += 1;
            }
            fam_credits_u128 += u128::from(verdict.total_work_credits);
            total_credits_u128 += u128::from(verdict.total_work_credits);
            fam_worst_err = fam_worst_err.max(verdict.worst_certified_error);
            suite_worst_err = suite_worst_err.max(verdict.worst_certified_error);

            suite_hash.update_u8(ep.kind.tag());
            suite_hash.update_u8(ep.difficulty.tag());
            suite_hash.update_u64(ep.index);
            suite_hash.update_u64(ep.seed);
            suite_hash.update_u8(u8::from(verdict.verified));
            suite_hash.update_u8(verdict.verdict.tag());
            suite_hash.update_u64(verdict.steps_attempted);
            suite_hash.update_u64(verdict.steps_accepted);
            suite_hash.update_u64(verdict.steps_refused);
            suite_hash.update_u64(verdict.total_work_credits);
            suite_hash.update_f64(verdict.terminal_objective.progress);
            suite_hash.update_f64(verdict.terminal_objective.target_error);
            suite_hash.update_f64(verdict.terminal_objective.certificate_margin);
            suite_hash.update_u64(verdict.terminal_objective.work_credits);
            suite_hash.update_f64(verdict.worst_certified_error);
            suite_hash.update(verdict.transcript_digest.as_bytes());
        }

        let fam_total_credits = u64::try_from(fam_credits_u128).unwrap_or(u64::MAX);
        families.push(FamilyReport {
            kind: spec.kind,
            difficulty: spec.difficulty,
            episodes: spec.count,
            verified_count: fam_verified,
            pass_rate: (fam_verified as f64) / (spec.count as f64),
            total_work_credits: fam_total_credits,
            mean_work_credits: (fam_credits_u128 as f64) / (spec.count as f64),
            worst_certified_error: fam_worst_err,
        });
    }

    let total_work_credits = u64::try_from(total_credits_u128).unwrap_or(u64::MAX);
    Ok(SuiteAggregates {
        families,
        verified_episodes: total_verified,
        total_work_credits,
        pass_rate: (total_verified as f64) / (total_episodes as f64),
        mean_work_credits: (total_credits_u128 as f64) / (total_episodes as f64),
        worst_certified_error: suite_worst_err,
        suite_digest: TranscriptDigest(suite_hash.finalize()),
    })
}

fn aggregate_suite_report(
    split: EvalSplit,
    specs: &[SuiteTaskSpec],
    episodes: Vec<EpisodeSummary>,
) -> Result<SuiteReport, RlvrError> {
    let total_episodes = episodes.len();
    let agg = compute_suite_aggregates(split, specs, &episodes)?;
    Ok(SuiteReport {
        split,
        total_episodes,
        verified_episodes: agg.verified_episodes,
        pass_rate: agg.pass_rate,
        total_work_credits: agg.total_work_credits,
        mean_work_credits: agg.mean_work_credits,
        worst_certified_error: agg.worst_certified_error,
        families: agg.families,
        episodes,
        suite_digest: agg.suite_digest,
    })
}

/// Per-family paired comparison metrics emitted inside a [`PolicyComparisonReport`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FamilyComparison {
    /// Task family compared.
    pub kind: TaskKind,
    /// Curriculum difficulty tier compared.
    pub difficulty: Difficulty,
    /// Number of paired episodes in this family slice.
    pub episodes: usize,
    /// Episodes verified by the baseline policy.
    pub baseline_verified: usize,
    /// Episodes verified by the candidate policy.
    pub candidate_verified: usize,
    /// Episodes that failed in baseline and became verified in candidate.
    pub gained_verified: usize,
    /// Episodes that verified in baseline and regressed to unverified in candidate.
    pub lost_verified: usize,
    /// Episodes verified by both baseline and candidate.
    pub both_verified: usize,
    /// Episodes unverified by both baseline and candidate.
    pub neither_verified: usize,
    /// Signed pass-rate change `(candidate_verified - baseline_verified) / episodes`.
    pub pass_rate_delta: f64,
    /// Ratio `candidate_credits / baseline_credits` across `both_verified` episodes, or `None`
    /// when `both_verified == 0` or baseline spent zero credits on those episodes.
    pub both_verified_credit_ratio: Option<f64>,
}

/// Cryptographically digest-bound A/B policy comparison emitted by [`compare_suite_reports`].
#[derive(Clone, Debug, PartialEq)]
pub struct PolicyComparisonReport {
    /// Shared evaluation split verified across both reports.
    pub split: EvalSplit,
    /// Total paired episodes compared.
    pub total_episodes: usize,
    /// Total episodes verified by baseline.
    pub baseline_verified: usize,
    /// Total episodes verified by candidate.
    pub candidate_verified: usize,
    /// Episodes newly verified by candidate (`!baseline && candidate`).
    pub gained_verified: usize,
    /// Verified regressions introduced by candidate (`baseline && !candidate`).
    pub lost_verified: usize,
    /// Episodes verified by both policies.
    pub both_verified: usize,
    /// Episodes unverified by both policies.
    pub neither_verified: usize,
    /// Overall signed pass-rate delta `(candidate_verified - baseline_verified) / total_episodes`.
    pub pass_rate_delta: f64,
    /// Baseline work credits summed across `both_verified` episodes (saturating at `u64::MAX`).
    pub both_verified_baseline_credits: u64,
    /// Candidate work credits summed across `both_verified` episodes (saturating at `u64::MAX`).
    pub both_verified_candidate_credits: u64,
    /// Ratio `candidate_credits / baseline_credits` across jointly verified episodes (`< 1.0`
    /// indicates lower compute cost on shared verified episodes), or `None` when undefined.
    pub both_verified_credit_ratio: Option<f64>,
    /// Verified canonical digest of the baseline [`SuiteReport`].
    pub baseline_suite_digest: TranscriptDigest,
    /// Verified canonical digest of the candidate [`SuiteReport`].
    pub candidate_suite_digest: TranscriptDigest,
    /// Canonical SHA-256 digest binding both suite digests and all comparison counts.
    pub comparison_digest: TranscriptDigest,
    /// Per-family paired comparison breakdown in suite specification order.
    pub families: Vec<FamilyComparison>,
}

impl PolicyComparisonReport {
    /// Return `true` iff any baseline-verified episode regressed to unverified in candidate.
    pub const fn has_regressions(&self) -> bool {
        self.lost_verified > 0
    }

    /// Return `true` iff candidate introduces zero regressions and either gains at least one
    /// verified episode or strictly reduces work credits on jointly verified episodes.
    pub const fn is_strict_improvement(&self) -> bool {
        self.lost_verified == 0
            && (self.gained_verified > 0
                || (self.both_verified > 0
                    && self.both_verified_candidate_credits < self.both_verified_baseline_credits))
    }

    /// Serialize this comparison report into strict RFC 8259 JSON.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let cap = 512usize.saturating_add(self.families.len().saturating_mul(192));
        let mut w = JsonWriter::new(cap)?;
        w.push_char('{')?;
        let mut first = true;
        w.write_key(&mut first, "split")?;
        w.write_str(self.split.as_str())?;
        w.write_key(&mut first, "total_episodes")?;
        w.write_u64(self.total_episodes as u64)?;
        w.write_key(&mut first, "baseline_verified")?;
        w.write_u64(self.baseline_verified as u64)?;
        w.write_key(&mut first, "candidate_verified")?;
        w.write_u64(self.candidate_verified as u64)?;
        w.write_key(&mut first, "gained_verified")?;
        w.write_u64(self.gained_verified as u64)?;
        w.write_key(&mut first, "lost_verified")?;
        w.write_u64(self.lost_verified as u64)?;
        w.write_key(&mut first, "both_verified")?;
        w.write_u64(self.both_verified as u64)?;
        w.write_key(&mut first, "neither_verified")?;
        w.write_u64(self.neither_verified as u64)?;
        w.write_key(&mut first, "pass_rate_delta")?;
        w.write_f64(self.pass_rate_delta)?;
        w.write_key(&mut first, "both_verified_baseline_credits")?;
        w.write_u64(self.both_verified_baseline_credits)?;
        w.write_key(&mut first, "both_verified_candidate_credits")?;
        w.write_u64(self.both_verified_candidate_credits)?;
        w.write_key(&mut first, "both_verified_credit_ratio")?;
        match self.both_verified_credit_ratio {
            Some(r) => w.write_f64(r)?,
            None => w.write_null()?,
        }
        w.write_key(&mut first, "has_regressions")?;
        w.write_bool(self.has_regressions())?;
        w.write_key(&mut first, "is_strict_improvement")?;
        w.write_bool(self.is_strict_improvement())?;
        w.write_key(&mut first, "baseline_suite_digest")?;
        w.write_str(&self.baseline_suite_digest.to_hex())?;
        w.write_key(&mut first, "candidate_suite_digest")?;
        w.write_str(&self.candidate_suite_digest.to_hex())?;
        w.write_key(&mut first, "comparison_digest")?;
        w.write_str(&self.comparison_digest.to_hex())?;
        w.write_key(&mut first, "families")?;
        w.push_char('[')?;
        for (i, fam) in self.families.iter().enumerate() {
            if i > 0 {
                w.push_char(',')?;
            }
            w.push_char('{')?;
            let mut f = true;
            w.write_key(&mut f, "kind")?;
            w.write_str(task_kind_str(fam.kind))?;
            w.write_key(&mut f, "difficulty")?;
            w.write_str(difficulty_str(fam.difficulty))?;
            w.write_key(&mut f, "episodes")?;
            w.write_u64(fam.episodes as u64)?;
            w.write_key(&mut f, "baseline_verified")?;
            w.write_u64(fam.baseline_verified as u64)?;
            w.write_key(&mut f, "candidate_verified")?;
            w.write_u64(fam.candidate_verified as u64)?;
            w.write_key(&mut f, "gained_verified")?;
            w.write_u64(fam.gained_verified as u64)?;
            w.write_key(&mut f, "lost_verified")?;
            w.write_u64(fam.lost_verified as u64)?;
            w.write_key(&mut f, "both_verified")?;
            w.write_u64(fam.both_verified as u64)?;
            w.write_key(&mut f, "neither_verified")?;
            w.write_u64(fam.neither_verified as u64)?;
            w.write_key(&mut f, "pass_rate_delta")?;
            w.write_f64(fam.pass_rate_delta)?;
            w.write_key(&mut f, "both_verified_credit_ratio")?;
            match fam.both_verified_credit_ratio {
                Some(r) => w.write_f64(r)?,
                None => w.write_null()?,
            }
            w.push_char('}')?;
        }
        w.push_char(']')?;
        w.push_char('}')?;
        Ok(w.finish())
    }
}

/// Compare two digest-bound [`SuiteReport`]s evaluated on the exact same split and task slices.
///
/// Independently validates every episode identity, split seed, task step/credit bounds,
/// objective ranges, aggregate summary fields, and each report's embedded canonical SHA-256
/// `suite_digest` before computing paired verification gains, regressions, and jointly verified
/// work-credit efficiency ratios. Recomputing `suite_digest` verifies internal report
/// consistency only; authenticating claimed outcomes against physics requires trusted report
/// provenance or independent transcript replay via [`crate::rlvr::replay_and_verify_parallel`].
pub fn compare_suite_reports(
    baseline: &SuiteReport,
    candidate: &SuiteReport,
) -> Result<PolicyComparisonReport, RlvrError> {
    validate_suite_report(baseline)?;
    validate_suite_report(candidate)?;

    if baseline.split != candidate.split
        || baseline.total_episodes != candidate.total_episodes
        || baseline.families.len() != candidate.families.len()
    {
        return Err(RlvrError::InvalidTask);
    }
    for (bf, cf) in baseline.families.iter().zip(&candidate.families) {
        if bf.kind != cf.kind || bf.difficulty != cf.difficulty || bf.episodes != cf.episodes {
            return Err(RlvrError::InvalidTask);
        }
    }

    let mut families = Vec::new();
    families
        .try_reserve_exact(baseline.families.len())
        .map_err(|_| RlvrError::Allocation)?;

    let mut total_gained = 0usize;
    let mut total_lost = 0usize;
    let mut total_both = 0usize;
    let mut total_neither = 0usize;
    let mut total_both_base_credits: u128 = 0;
    let mut total_both_cand_credits: u128 = 0;

    let mut cmp_hash = Sha256::new();
    cmp_hash.update(b"mhd::rlvr::suite_compare::v1");
    cmp_hash.update_u8(baseline.split.tag());
    cmp_hash.update(baseline.suite_digest.as_bytes());
    cmp_hash.update(candidate.suite_digest.as_bytes());
    cmp_hash.update_usize(baseline.total_episodes);

    let mut cursor = 0usize;
    for bf in &baseline.families {
        let count = bf.episodes;
        let base_slice = &baseline.episodes[cursor..cursor + count];
        let cand_slice = &candidate.episodes[cursor..cursor + count];
        cursor += count;

        let mut fam_base_ok = 0usize;
        let mut fam_cand_ok = 0usize;
        let mut fam_gained = 0usize;
        let mut fam_lost = 0usize;
        let mut fam_both = 0usize;
        let mut fam_neither = 0usize;
        let mut fam_both_base_credits: u128 = 0;
        let mut fam_both_cand_credits: u128 = 0;

        for (be, ce) in base_slice.iter().zip(cand_slice) {
            if be.kind != ce.kind
                || be.difficulty != ce.difficulty
                || be.index != ce.index
                || be.seed != ce.seed
            {
                return Err(RlvrError::InvalidTask);
            }
            match (be.verdict.verified, ce.verdict.verified) {
                (true, true) => {
                    fam_base_ok += 1;
                    fam_cand_ok += 1;
                    fam_both += 1;
                    fam_both_base_credits += u128::from(be.verdict.total_work_credits);
                    fam_both_cand_credits += u128::from(ce.verdict.total_work_credits);
                }
                (false, true) => {
                    fam_cand_ok += 1;
                    fam_gained += 1;
                }
                (true, false) => {
                    fam_base_ok += 1;
                    fam_lost += 1;
                }
                (false, false) => {
                    fam_neither += 1;
                }
            }
        }

        total_gained += fam_gained;
        total_lost += fam_lost;
        total_both += fam_both;
        total_neither += fam_neither;
        total_both_base_credits += fam_both_base_credits;
        total_both_cand_credits += fam_both_cand_credits;

        let fam_ratio = if fam_both > 0 && fam_both_base_credits > 0 {
            Some((fam_both_cand_credits as f64) / (fam_both_base_credits as f64))
        } else {
            None
        };
        let fam_delta = ((fam_cand_ok as f64) - (fam_base_ok as f64)) / (count as f64);

        cmp_hash.update_u8(bf.kind.tag());
        cmp_hash.update_u8(bf.difficulty.tag());
        cmp_hash.update_usize(count);
        cmp_hash.update_usize(fam_gained);
        cmp_hash.update_usize(fam_lost);
        cmp_hash.update_usize(fam_both);
        cmp_hash.update_usize(fam_neither);

        families.push(FamilyComparison {
            kind: bf.kind,
            difficulty: bf.difficulty,
            episodes: count,
            baseline_verified: fam_base_ok,
            candidate_verified: fam_cand_ok,
            gained_verified: fam_gained,
            lost_verified: fam_lost,
            both_verified: fam_both,
            neither_verified: fam_neither,
            pass_rate_delta: fam_delta,
            both_verified_credit_ratio: fam_ratio,
        });
    }

    let both_ratio = if total_both > 0 && total_both_base_credits > 0 {
        Some((total_both_cand_credits as f64) / (total_both_base_credits as f64))
    } else {
        None
    };
    let pass_rate_delta = ((candidate.verified_episodes as f64)
        - (baseline.verified_episodes as f64))
        / (baseline.total_episodes as f64);

    let both_base_u64 = u64::try_from(total_both_base_credits).unwrap_or(u64::MAX);
    let both_cand_u64 = u64::try_from(total_both_cand_credits).unwrap_or(u64::MAX);
    cmp_hash.update_u64(both_base_u64);
    cmp_hash.update_u64(both_cand_u64);

    Ok(PolicyComparisonReport {
        split: baseline.split,
        total_episodes: baseline.total_episodes,
        baseline_verified: baseline.verified_episodes,
        candidate_verified: candidate.verified_episodes,
        gained_verified: total_gained,
        lost_verified: total_lost,
        both_verified: total_both,
        neither_verified: total_neither,
        pass_rate_delta,
        both_verified_baseline_credits: both_base_u64,
        both_verified_candidate_credits: both_cand_u64,
        both_verified_credit_ratio: both_ratio,
        baseline_suite_digest: baseline.suite_digest,
        candidate_suite_digest: candidate.suite_digest,
        comparison_digest: TranscriptDigest(cmp_hash.finalize()),
        families,
    })
}

fn validate_suite_report(report: &SuiteReport) -> Result<(), RlvrError> {
    // At most 5 task kinds * 3 difficulty tiers = 15 distinct family slices, and each slice has >= 1 episode.
    if report.total_episodes == 0
        || report.total_episodes > MAX_SUITE_EPISODES
        || report.episodes.len() != report.total_episodes
        || report.families.is_empty()
        || report.families.len() > report.total_episodes
        || report.families.len() > 15
    {
        return Err(RlvrError::InvalidTask);
    }

    let mut specs = Vec::new();
    specs
        .try_reserve_exact(report.families.len())
        .map_err(|_| RlvrError::Allocation)?;
    let mut sum_episodes = 0usize;
    for (i, fam) in report.families.iter().enumerate() {
        if fam.episodes == 0 {
            return Err(RlvrError::InvalidTask);
        }
        for prev in &report.families[..i] {
            if prev.kind == fam.kind && prev.difficulty == fam.difficulty {
                return Err(RlvrError::InvalidTask);
            }
        }
        sum_episodes = sum_episodes
            .checked_add(fam.episodes)
            .ok_or(RlvrError::InvalidTask)?;
        specs.push(SuiteTaskSpec {
            kind: fam.kind,
            difficulty: fam.difficulty,
            count: fam.episodes,
        });
    }
    if sum_episodes != report.total_episodes {
        return Err(RlvrError::InvalidTask);
    }

    let mut cursor = 0usize;
    for spec in &specs {
        for offset in 0..spec.count {
            let ep = &report.episodes[cursor + offset];
            if ep.kind != spec.kind
                || ep.difficulty != spec.difficulty
                || ep.index != offset as u64
                || ep.seed != derive_split_seed(report.split, ep.kind, ep.difficulty, ep.index)
            {
                return Err(RlvrError::InvalidTask);
            }
            let task = TaskSpec::generate(ep.kind, ep.difficulty, ep.seed)?;
            let v = ep.verdict;
            if matches!(v.verdict, VerdictKind::Cancelled) {
                return Err(RlvrError::CancelledTranscript);
            }
            if v.steps_attempted == 0 || v.steps_attempted > u64::from(task.max_steps) {
                return Err(RlvrError::InvalidTask);
            }
            if v.steps_accepted.checked_add(v.steps_refused) != Some(v.steps_attempted) {
                return Err(RlvrError::InvalidTask);
            }
            if v.verified && (!matches!(v.verdict, VerdictKind::Certified) || v.steps_accepted == 0)
            {
                return Err(RlvrError::InvalidTask);
            }
            if v.total_work_credits > task.budget_credits
                || v.terminal_objective.work_credits > v.total_work_credits
            {
                return Err(RlvrError::InvalidTask);
            }
            if !v.terminal_objective.progress.is_finite()
                || !(0.0..=1.0).contains(&v.terminal_objective.progress)
                || !v.terminal_objective.target_error.is_finite()
                || v.terminal_objective.target_error < 0.0
                || !v.terminal_objective.certificate_margin.is_finite()
                || v.terminal_objective.certificate_margin < 0.0
                || !v.worst_certified_error.is_finite()
                || v.worst_certified_error < 0.0
            {
                return Err(RlvrError::InvalidTask);
            }
        }
        cursor += spec.count;
    }

    let agg = compute_suite_aggregates(report.split, &specs, &report.episodes)?;
    if agg.suite_digest != report.suite_digest {
        return Err(RlvrError::DigestMismatch {
            expected: agg.suite_digest,
            actual: report.suite_digest,
        });
    }
    if agg.verified_episodes != report.verified_episodes
        || agg.total_work_credits != report.total_work_credits
        || canon_f64_bits(agg.pass_rate) != canon_f64_bits(report.pass_rate)
        || canon_f64_bits(agg.mean_work_credits) != canon_f64_bits(report.mean_work_credits)
        || canon_f64_bits(agg.worst_certified_error) != canon_f64_bits(report.worst_certified_error)
        || agg.families.len() != report.families.len()
    {
        return Err(RlvrError::InvalidTask);
    }
    for (rf, f) in agg.families.iter().zip(&report.families) {
        if rf.verified_count != f.verified_count
            || rf.total_work_credits != f.total_work_credits
            || canon_f64_bits(rf.pass_rate) != canon_f64_bits(f.pass_rate)
            || canon_f64_bits(rf.mean_work_credits) != canon_f64_bits(f.mean_work_credits)
            || canon_f64_bits(rf.worst_certified_error) != canon_f64_bits(f.worst_certified_error)
        {
            return Err(RlvrError::InvalidTask);
        }
    }
    Ok(())
}

fn canon_f64_bits(v: f64) -> u64 {
    if v == 0.0 {
        0.0_f64.to_bits()
    } else {
        v.to_bits()
    }
}
