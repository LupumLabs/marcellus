//! Verifiable JSONL rollout dataset format and zero-trust parallel dataset auditing.
//!
//! [`RolloutRecord`] pairs a canonical [`Transcript`] with its claimed [`EpisodeVerdict`]
//! and optional [`SplitOrigin`] (`(EvalSplit, index)`). [`audit_rollout_dataset_parallel`]
//! independently replays every transcript across worker threads and rejects any record whose
//! digest, split-derived seed, or claimed verdict disagrees with replayed physics. Verdicts
//! are compared without a tolerance. See the [replay scope](crate::rlvr#replay-scope).

use std::fmt::Write as _;

use super::{
    BatchVerificationReport, Difficulty, EpisodeVerdict, EvalSplit, MAX_SUITE_EPISODES,
    MAX_TRANSCRIPT_BYTES, ObjectiveScore, RewardScheme, RlvrEnv, RlvrError, TaskKind, TaskSpec,
    Transcript, TranscriptDigest, VerdictKind, derive_split_seed,
    json::{
        JsonParser, JsonValue, JsonWriter, difficulty_str, expect_bool, expect_f64, expect_object,
        expect_str, expect_u64, find_field, require_exact_field_count, task_kind_str,
        write_episode_verdict,
    },
    reward::{compare_verified_candidates, score_episode},
    transcript::{aggregate_batch_verification, replay_batch, write_batch_verification_report},
};

/// Schema version embedded in every serialized [`RolloutRecord`] JSONL line.
pub const DATASET_SCHEMA_VERSION: u32 = 1;

/// Maximum UTF-8 byte length admitted for a single [`RolloutRecord`] JSONL line.
///
/// Accommodates a full [`MAX_TRANSCRIPT_BYTES`] hex-encoded transcript plus JSON metadata.
pub const MAX_DATASET_LINE_BYTES: usize = MAX_TRANSCRIPT_BYTES * 2 + 8192;

/// Maximum number of records admitted in a single parallel dataset audit batch.
pub const MAX_DATASET_RECORDS: usize = MAX_SUITE_EPISODES;

/// Split provenance pairing an [`EvalSplit`] with its zero-based episode index.
///
/// Pairing both fields in one struct prevents partial split provenance without an index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SplitOrigin {
    /// Disjoint evaluation split (`Train`, `Validation`, or `Test`).
    pub split: EvalSplit,
    /// Zero-based episode index within `(split, kind, difficulty)`.
    pub index: u64,
}

/// Self-contained, verifiable RLVR rollout record for JSONL dataset export and offline audit.
#[derive(Clone, Debug, PartialEq)]
pub struct RolloutRecord {
    /// Optional verified split provenance whose derived seed must match `transcript.seed`.
    pub split_origin: Option<SplitOrigin>,
    /// Canonical replayable v2 transcript.
    pub transcript: Transcript,
    /// Claimed episode-level verdict checked against the replay during audit.
    pub verdict: EpisodeVerdict,
}

impl RolloutRecord {
    /// Capture a verifiable [`RolloutRecord`] directly from a live [`RlvrEnv`].
    ///
    /// Rejects cancelled episodes with [`RlvrError::CancelledTranscript`], rejects episodes
    /// containing nonfinite action floats that cannot be encoded into canonical v2 transcripts,
    /// and rejects a `split_origin` whose [`derive_split_seed`] does not match `env.task().seed`.
    pub fn from_env(env: &RlvrEnv, split_origin: Option<SplitOrigin>) -> Result<Self, RlvrError> {
        let transcript = env.transcript()?;
        let verdict = env.verdict();
        let record = Self {
            split_origin,
            transcript,
            verdict,
        };
        validate_record_header(&record)?;
        Ok(record)
    }

    /// Serialize this rollout record into one compact strict RFC 8259 JSONL line.
    pub fn to_jsonl_line(&self) -> Result<String, RlvrError> {
        let mut w = JsonWriter::new(512)?;
        write_rollout_record(&mut w, self)?;
        Ok(w.finish())
    }

    /// Parse and structurally validate one [`RolloutRecord`] from an untrusted JSONL line.
    ///
    /// Enforces [`MAX_DATASET_LINE_BYTES`], exact schema fields, canonical 64-bit seed and
    /// index agreement, split-seed provenance consistency, hex/binary transcript decoding,
    /// and verdict header consistency. Call [`audit_rollout_dataset_parallel`] to replay
    /// physics and verify the transcript digest and claimed verdict.
    pub fn from_jsonl_line(line: &str) -> Result<Self, RlvrError> {
        if line.len() > MAX_DATASET_LINE_BYTES {
            return Err(RlvrError::InvalidJson(
                "dataset record line exceeds maximum byte limit",
            ));
        }
        let mut parser = JsonParser::with_limits(line, 32, MAX_TRANSCRIPT_BYTES * 2, 128);
        let root = parser.parse_value(0)?;
        parser.skip_ws();
        if !parser.is_eof() {
            return Err(RlvrError::InvalidJson("unexpected trailing characters"));
        }
        let fields = expect_object(&root)?;
        require_exact_field_count(fields, 9)?;

        let version = expect_u64(find_field(fields, "schema_version")?)?;
        if version != u64::from(DATASET_SCHEMA_VERSION) {
            return Err(RlvrError::InvalidJson("unsupported dataset schema_version"));
        }
        let kind = parse_task_kind(expect_str(find_field(fields, "task_kind")?)?)?;
        let difficulty = parse_difficulty(expect_str(find_field(fields, "difficulty")?)?)?;
        let seed = expect_u64(find_field(fields, "seed")?)?;
        let seed_str = parse_canonical_u64_str(expect_str(find_field(fields, "seed_str")?)?)?;
        if seed != seed_str {
            return Err(RlvrError::InvalidJson(
                "seed and seed_str disagree in dataset record",
            ));
        }

        let split_origin = match find_field(fields, "split_origin")? {
            JsonValue::Null => None,
            val => {
                let obj = expect_object(val)?;
                require_exact_field_count(obj, 3)?;
                let split = parse_eval_split(expect_str(find_field(obj, "split")?)?)?;
                let index = expect_u64(find_field(obj, "index")?)?;
                let index_str =
                    parse_canonical_u64_str(expect_str(find_field(obj, "index_str")?)?)?;
                if index != index_str {
                    return Err(RlvrError::InvalidJson(
                        "split_origin index and index_str disagree",
                    ));
                }
                let expected_seed = derive_split_seed(split, kind, difficulty, index);
                if expected_seed != seed {
                    return Err(RlvrError::InvalidJson(
                        "split_origin does not derive record seed",
                    ));
                }
                Some(SplitOrigin { split, index })
            }
        };

        let digest = parse_digest_hex(expect_str(find_field(fields, "digest")?)?)?;
        let verdict = parse_episode_verdict(find_field(fields, "verdict")?)?;
        let transcript_hex = expect_str(find_field(fields, "transcript_hex")?)?;
        let raw_bytes = decode_hex_bytes(transcript_hex, MAX_TRANSCRIPT_BYTES * 2)?;
        let transcript = Transcript::decode_bytes(&raw_bytes)?;

        if transcript.task_kind != kind
            || transcript.difficulty != difficulty
            || transcript.seed != seed
            || transcript.digest != digest
        {
            return Err(RlvrError::InvalidJson(
                "dataset record metadata disagrees with decoded transcript header",
            ));
        }
        if verdict.transcript_digest != transcript.digest {
            return Err(RlvrError::DigestMismatch {
                expected: transcript.digest,
                actual: verdict.transcript_digest,
            });
        }

        Ok(Self {
            split_origin,
            transcript,
            verdict,
        })
    }
}

/// Aggregate audit report emitted by [`audit_rollout_dataset_parallel`].
#[derive(Clone, Debug, PartialEq)]
pub struct DatasetAuditReport {
    /// Total dataset records replayed and verified against claimed verdicts.
    pub total: usize,
    /// Number of audited records whose verified verdict was `true`.
    pub verified_count: usize,
    /// Underlying digest-bound parallel transcript verification report.
    pub batch_report: BatchVerificationReport,
}

/// Failure of [`DatasetAuditReport::audit`].
#[derive(Debug, thiserror::Error)]
#[error("{error}")]
#[non_exhaustive]
pub struct DatasetAuditError {
    /// Index of the rejected record, or `None` if the batch was refused as a whole.
    pub record: Option<usize>,
    /// Reason for the refusal.
    pub error: RlvrError,
    /// Fields of the claimed verdict that the replay contradicts, as named in the JSONL record.
    /// Empty if the record was rejected for another reason.
    pub differing_fields: Vec<&'static str>,
}

impl DatasetAuditError {
    fn at(record: usize, error: RlvrError) -> Self {
        Self {
            record: Some(record),
            ..Self::from(error)
        }
    }
}

impl From<RlvrError> for DatasetAuditError {
    fn from(error: RlvrError) -> Self {
        Self {
            record: None,
            error,
            differing_fields: Vec::new(),
        }
    }
}

impl DatasetAuditReport {
    /// Audit like [`audit_rollout_dataset_parallel`], and name the record that a failure rejects.
    ///
    /// The headers of all records are checked before any replay. After that, the failure is
    /// always the one of the first bad record, for every `max_threads`.
    pub fn audit(records: &[RolloutRecord], max_threads: usize) -> Result<Self, DatasetAuditError> {
        let total = records.len();
        if total == 0 || total > MAX_DATASET_RECORDS {
            return Err(RlvrError::BatchSize {
                count: total,
                max: MAX_DATASET_RECORDS,
            }
            .into());
        }

        let mut transcripts = Vec::new();
        transcripts
            .try_reserve_exact(total)
            .map_err(|_| RlvrError::Allocation)?;
        for (i, rec) in records.iter().enumerate() {
            validate_record_header(rec).map_err(|error| DatasetAuditError::at(i, error))?;
            transcripts.push(&rec.transcript);
        }

        let replay = replay_batch(&transcripts, max_threads)?;
        for (i, (rec, item)) in records.iter().zip(&replay.items).enumerate() {
            let differing_fields: Vec<_> =
                verdict_differences(&rec.verdict, &item.verdict).collect();
            if !differing_fields.is_empty() {
                let error =
                    RlvrError::InvalidTranscript("claimed verdict does not match replayed verdict");
                return Err(DatasetAuditError {
                    differing_fields,
                    ..DatasetAuditError::at(i, error)
                });
            }
        }
        if let Some(error) = replay.failure {
            return Err(DatasetAuditError::at(replay.items.len(), error));
        }

        let batch_report = aggregate_batch_verification(replay.items);
        Ok(Self {
            total: batch_report.total,
            verified_count: batch_report.verified_count,
            batch_report,
        })
    }

    /// Serialize this dataset audit report into strict RFC 8259 JSON.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let cap = 320usize.saturating_add(self.batch_report.items.len().saturating_mul(256));
        let mut w = JsonWriter::new(cap)?;
        w.push_char('{')?;
        let mut first = true;
        w.write_key(&mut first, "schema_version")?;
        w.write_u64(u64::from(DATASET_SCHEMA_VERSION))?;
        w.write_key(&mut first, "total")?;
        w.write_u64(self.total as u64)?;
        w.write_key(&mut first, "verified_count")?;
        w.write_u64(self.verified_count as u64)?;
        w.write_key(&mut first, "batch_report")?;
        write_batch_verification_report(&mut w, &self.batch_report)?;
        w.push_char('}')?;
        Ok(w.finish())
    }
}

/// Audit a batch of [`RolloutRecord`]s across up to `max_threads` worker threads.
///
/// Independently replays every transcript via [`crate::rlvr::replay_and_verify_parallel`], verifies every
/// `split_origin` against [`derive_split_seed`], and rejects any record whose claimed
/// [`EpisodeVerdict`] disagrees with the independently replayed physics verdict.
///
/// The comparison has no tolerance: floating-point fields must have the same bits, except that
/// `-0.0` equals `0.0`. One mismatch fails the whole batch. A
/// [`TaskKind::StokesShearControl`] record written on another operating system or CPU can be
/// rejected without being forged. See the
/// [replay scope](crate::rlvr#replay-scope).
pub fn audit_rollout_dataset_parallel(
    records: &[RolloutRecord],
    max_threads: usize,
) -> Result<DatasetAuditReport, RlvrError> {
    DatasetAuditReport::audit(records, max_threads).map_err(|failure| failure.error)
}

/// Audit a rollout dataset and rank verified record indices best-first under `scheme`.
///
/// Each verified episode is scored against its canonical task `budget_credits` reconstructed
/// from `(task_kind, difficulty, seed)` so caller-supplied budgets cannot distort rankings.
pub fn audit_and_rank_verified(
    records: &[RolloutRecord],
    max_threads: usize,
    scheme: RewardScheme,
) -> Result<(DatasetAuditReport, Vec<usize>), RlvrError> {
    scheme.validate()?;
    let audit = audit_rollout_dataset_parallel(records, max_threads)?;
    let mut verified: Vec<(usize, f64, EpisodeVerdict)> = Vec::new();
    verified
        .try_reserve_exact(audit.verified_count)
        .map_err(|_| RlvrError::Allocation)?;

    for (rec, item) in records.iter().zip(&audit.batch_report.items) {
        if item.verdict.verified {
            let task = TaskSpec::generate(
                rec.transcript.task_kind,
                rec.transcript.difficulty,
                rec.transcript.seed,
            )?;
            let reward = score_episode(&item.verdict, task.budget_credits, scheme)?;
            verified.push((item.index, reward, item.verdict));
        }
    }
    verified.sort_by(|&(ia, ra, ref va), &(ib, rb, ref vb)| {
        compare_verified_candidates(ia, ra, va, ib, rb, vb)
    });

    let mut ranked = Vec::new();
    ranked
        .try_reserve_exact(verified.len())
        .map_err(|_| RlvrError::Allocation)?;
    for (idx, _, _) in verified {
        ranked.push(idx);
    }
    Ok((audit, ranked))
}

pub(super) fn write_rollout_record(
    w: &mut JsonWriter,
    record: &RolloutRecord,
) -> Result<(), RlvrError> {
    validate_record_header(record)?;
    let bytes = record.transcript.encode_bytes()?;
    let hex = encode_hex_bytes(&bytes)?;

    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "schema_version")?;
    w.write_u64(u64::from(DATASET_SCHEMA_VERSION))?;
    w.write_key(&mut first, "task_kind")?;
    w.write_str(task_kind_str(record.transcript.task_kind))?;
    w.write_key(&mut first, "difficulty")?;
    w.write_str(difficulty_str(record.transcript.difficulty))?;
    w.write_key(&mut first, "seed")?;
    w.write_u64(record.transcript.seed)?;
    w.write_key(&mut first, "seed_str")?;
    w.write_str(&record.transcript.seed.to_string())?;
    w.write_key(&mut first, "split_origin")?;
    match record.split_origin {
        Some(origin) => {
            w.push_char('{')?;
            let mut sf = true;
            w.write_key(&mut sf, "split")?;
            w.write_str(origin.split.as_str())?;
            w.write_key(&mut sf, "index")?;
            w.write_u64(origin.index)?;
            w.write_key(&mut sf, "index_str")?;
            w.write_str(&origin.index.to_string())?;
            w.push_char('}')?;
        }
        None => w.write_null()?,
    }
    w.write_key(&mut first, "digest")?;
    w.write_str(&record.transcript.digest.to_hex())?;
    w.write_key(&mut first, "verdict")?;
    write_episode_verdict(w, &record.verdict)?;
    w.write_key(&mut first, "transcript_hex")?;
    w.write_str(&hex)?;
    w.push_char('}')
}

fn validate_record_header(record: &RolloutRecord) -> Result<(), RlvrError> {
    if matches!(record.verdict.verdict, VerdictKind::Cancelled) {
        return Err(RlvrError::CancelledTranscript);
    }
    record.transcript.validate_canonical()?;
    if record.verdict.transcript_digest != record.transcript.digest {
        return Err(RlvrError::DigestMismatch {
            expected: record.transcript.digest,
            actual: record.verdict.transcript_digest,
        });
    }
    if let Some(origin) = record.split_origin {
        let expected = derive_split_seed(
            origin.split,
            record.transcript.task_kind,
            record.transcript.difficulty,
            origin.index,
        );
        if expected != record.transcript.seed {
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

/// Compare without a tolerance. Only `-0.0` equals `0.0`.
fn verdict_differences(
    a: &EpisodeVerdict,
    b: &EpisodeVerdict,
) -> impl Iterator<Item = &'static str> {
    let same = |x: f64, y: f64| canon_f64_bits(x) == canon_f64_bits(y);
    let (oa, ob) = (&a.terminal_objective, &b.terminal_objective);
    [
        ("verified", a.verified == b.verified),
        ("verdict", a.verdict == b.verdict),
        ("steps_attempted", a.steps_attempted == b.steps_attempted),
        ("steps_accepted", a.steps_accepted == b.steps_accepted),
        ("steps_refused", a.steps_refused == b.steps_refused),
        (
            "total_work_credits",
            a.total_work_credits == b.total_work_credits,
        ),
        (
            "terminal_objective.progress",
            same(oa.progress, ob.progress),
        ),
        (
            "terminal_objective.target_error",
            same(oa.target_error, ob.target_error),
        ),
        (
            "terminal_objective.certificate_margin",
            same(oa.certificate_margin, ob.certificate_margin),
        ),
        (
            "terminal_objective.work_credits",
            oa.work_credits == ob.work_credits,
        ),
        (
            "worst_certified_error",
            same(a.worst_certified_error, b.worst_certified_error),
        ),
        (
            "transcript_digest",
            a.transcript_digest == b.transcript_digest,
        ),
    ]
    .into_iter()
    .filter_map(|(name, equal)| (!equal).then_some(name))
}

fn parse_episode_verdict(val: &JsonValue<'_>) -> Result<EpisodeVerdict, RlvrError> {
    let fields = expect_object(val)?;
    require_exact_field_count(fields, 9)?;
    let verified = expect_bool(find_field(fields, "verified")?)?;
    let verdict = parse_verdict_kind(expect_str(find_field(fields, "verdict")?)?)?;
    if matches!(verdict, VerdictKind::Cancelled) {
        return Err(RlvrError::CancelledTranscript);
    }
    let steps_attempted = expect_u64(find_field(fields, "steps_attempted")?)?;
    let steps_accepted = expect_u64(find_field(fields, "steps_accepted")?)?;
    let steps_refused = expect_u64(find_field(fields, "steps_refused")?)?;
    if steps_accepted.checked_add(steps_refused) != Some(steps_attempted) {
        return Err(RlvrError::InvalidJson(
            "verdict step counters do not sum to steps_attempted",
        ));
    }
    if verified && (!matches!(verdict, VerdictKind::Certified) || steps_accepted == 0) {
        return Err(RlvrError::InvalidJson(
            "verified verdict requires Certified kind and at least one accepted step",
        ));
    }
    let total_work_credits = expect_u64(find_field(fields, "total_work_credits")?)?;
    let obj_fields = expect_object(find_field(fields, "terminal_objective")?)?;
    require_exact_field_count(obj_fields, 4)?;
    let terminal_objective = ObjectiveScore {
        progress: expect_f64(find_field(obj_fields, "progress")?)?,
        target_error: expect_f64(find_field(obj_fields, "target_error")?)?,
        certificate_margin: expect_f64(find_field(obj_fields, "certificate_margin")?)?,
        work_credits: expect_u64(find_field(obj_fields, "work_credits")?)?,
    };
    let worst_certified_error = expect_f64(find_field(fields, "worst_certified_error")?)?;
    if worst_certified_error < 0.0 {
        return Err(RlvrError::InvalidJson(
            "worst_certified_error must be non-negative",
        ));
    }
    let transcript_digest =
        parse_digest_hex(expect_str(find_field(fields, "transcript_digest")?)?)?;
    Ok(EpisodeVerdict {
        verified,
        verdict,
        steps_attempted,
        steps_accepted,
        steps_refused,
        total_work_credits,
        terminal_objective,
        worst_certified_error,
        transcript_digest,
    })
}

fn parse_task_kind(s: &str) -> Result<TaskKind, RlvrError> {
    match s {
        "adaptive_whistler" => Ok(TaskKind::AdaptiveWhistler),
        "resistive_control" => Ok(TaskKind::ResistiveControl),
        "branch_witness_synthesis" => Ok(TaskKind::BranchWitnessSynthesis),
        "material_wave_design" => Ok(TaskKind::MaterialWaveDesign),
        "stokes_shear_control" => Ok(TaskKind::StokesShearControl),
        _ => Err(RlvrError::InvalidJson("unknown task_kind")),
    }
}

fn parse_difficulty(s: &str) -> Result<Difficulty, RlvrError> {
    match s {
        "easy" => Ok(Difficulty::Easy),
        "medium" => Ok(Difficulty::Medium),
        "hard" => Ok(Difficulty::Hard),
        _ => Err(RlvrError::InvalidJson("unknown difficulty")),
    }
}

fn parse_eval_split(s: &str) -> Result<EvalSplit, RlvrError> {
    match s {
        "train" => Ok(EvalSplit::Train),
        "validation" => Ok(EvalSplit::Validation),
        "test" => Ok(EvalSplit::Test),
        _ => Err(RlvrError::InvalidJson("unknown split")),
    }
}

fn parse_verdict_kind(s: &str) -> Result<VerdictKind, RlvrError> {
    match s {
        "certified" => Ok(VerdictKind::Certified),
        "refuted" => Ok(VerdictKind::Refuted),
        "inconclusive" => Ok(VerdictKind::Inconclusive),
        "budget_exhausted" => Ok(VerdictKind::BudgetExhausted),
        "invalid_action" => Ok(VerdictKind::InvalidAction),
        "cancelled" => Ok(VerdictKind::Cancelled),
        _ => Err(RlvrError::InvalidJson("unknown verdict kind")),
    }
}

fn parse_canonical_u64_str(s: &str) -> Result<u64, RlvrError> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0'))
    {
        return Err(RlvrError::InvalidJson(
            "decimal u64 string must be a canonical base-10 integer",
        ));
    }
    s.parse::<u64>()
        .map_err(|_| RlvrError::InvalidJson("u64 string out of range"))
}

fn parse_digest_hex(s: &str) -> Result<TranscriptDigest, RlvrError> {
    if s.len() != 64 {
        return Err(RlvrError::InvalidJson(
            "transcript digest must be 64 hex characters",
        ));
    }
    let bytes = decode_hex_bytes(s, 64)?;
    let mut out = [0u8; 32];
    out.copy_from_slice(&bytes);
    Ok(TranscriptDigest(out))
}

fn encode_hex_bytes(bytes: &[u8]) -> Result<String, RlvrError> {
    let hex_len = bytes.len().checked_mul(2).ok_or(RlvrError::Allocation)?;
    let mut out = String::new();
    out.try_reserve_exact(hex_len)
        .map_err(|_| RlvrError::Allocation)?;
    for &b in bytes {
        let _ = write!(&mut out, "{b:02x}");
    }
    Ok(out)
}

fn decode_hex_bytes(hex: &str, max_hex_len: usize) -> Result<Vec<u8>, RlvrError> {
    if hex.len() > max_hex_len {
        return Err(RlvrError::InvalidTranscript(
            "hex transcript exceeds maximum byte limit",
        ));
    }
    let bytes = hex.as_bytes();
    if !bytes.len().is_multiple_of(2) {
        return Err(RlvrError::InvalidTranscript(
            "hex transcript must have even length",
        ));
    }
    let mut out = Vec::new();
    out.try_reserve_exact(bytes.len() / 2)
        .map_err(|_| RlvrError::Allocation)?;
    let mut i = 0;
    while i < bytes.len() {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, RlvrError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(RlvrError::InvalidTranscript("non-hex character")),
    }
}
