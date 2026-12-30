//! Deterministic, zero-I/O line-delimited JSON session protocol for external RLVR clients.
//!
//! [`RlvrSession`] manages up to [`MAX_SESSION_ENVS`] live [`RlvrEnv`] instances behind a
//! pure request/response line handler ([`RlvrSession::handle_line`]), isolating all physics,
//! batching, and verification logic from stdio or transport I/O.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    panic::{AssertUnwindSafe, catch_unwind},
    sync::Mutex,
    thread,
};

use crate::hall_ct::certify::wave::WaveGraph;

use super::{
    Action, AdvantageMode, BaselinePolicy, BenchmarkSuite, CurriculumConfig, CurriculumScheduler,
    CurriculumTransition, Difficulty, EvalSplit, HALL_CT_FEATURE_DIM, MAX_TRANSCRIPT_ACTIONS,
    RewardScheme, RlvrEnv, RlvrError, RolloutRecord, STOKES_FEATURE_DIM, SplitOrigin, StepOutcome,
    SuiteTaskSpec, TaskGoal, TaskKind, Transcript, action_space_spec,
    curriculum::{write_curriculum_status, write_curriculum_status_with_override},
    dataset::write_rollout_record,
    decode_normalized_action, derive_split_seed, feature_schema,
    json::{
        JsonParser, JsonValue, JsonWriter, decode_action, difficulty_str, expect_array,
        expect_bool, expect_f64, expect_object, expect_str, expect_u64, expect_usize, find_field,
        find_optional_field, require_exact_field_count, task_kind_str, write_action,
        write_episode_verdict, write_observation, write_step_outcome, write_suite_report,
    },
    replay_and_verify, replay_and_verify_parallel,
    reward::{score_group_with_budgets, write_group_score_summary},
    transcript::write_batch_verification_report,
};

/// Wire protocol version reported by `describe_schema`.
pub const PROTOCOL_VERSION: u32 = 2;

/// Maximum live environments held concurrently inside one [`RlvrSession`].
pub const MAX_SESSION_ENVS: usize = 256;

/// Maximum live [`CurriculumScheduler`] instances held concurrently inside one [`RlvrSession`].
pub const MAX_SESSION_CURRICULA: usize = 16;

/// Maximum total episodes admitted in a single `evaluate_baseline` session request.
pub const MAX_SESSION_BENCHMARK_EPISODES: usize = 64;

/// Maximum UTF-8 byte length admitted for a single JSONL request line.
pub const MAX_PROTOCOL_LINE_BYTES: usize = 131_072;

const MAX_CORRELATION_ID_BYTES: usize = 128;
const MAX_TRANSCRIPT_HEX_BYTES: usize = 120_000;
const MAX_PASS_AT_K_QUERIES: usize = 16;
const MAX_SUITE_SPEC_SLICES: usize = 15;
const FALLBACK_ALLOC_ERROR: &str =
    r#"{"ok":false,"error":{"kind":"allocation","message":"RLVR allocation failed"}}"#;

#[derive(Clone, Debug)]
enum CorrelationId {
    Str(String),
    U64(u64),
}

struct ProtocolError {
    kind: &'static str,
    message: String,
}

impl ProtocolError {
    fn new(kind: &'static str, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }

    fn from_rlvr(err: RlvrError) -> Self {
        let kind = match err {
            RlvrError::Allocation => "allocation",
            RlvrError::InvalidTask => "invalid_task",
            RlvrError::HallCt(_) => "hall_ct",
            RlvrError::PeriodicMhd(_) => "periodic_mhd",
            RlvrError::TranscriptFull => "transcript_full",
            RlvrError::ActionTooLarge => "action_too_large",
            RlvrError::CancelledTranscript => "cancelled_transcript",
            RlvrError::InvalidTranscript(_) => "invalid_transcript",
            RlvrError::InvalidJson(_) => "invalid_json",
            RlvrError::InvalidActionVector(_) => "invalid_action_vector",
            RlvrError::DigestMismatch { .. } => "digest_mismatch",
            RlvrError::BatchSize { .. } => "batch_size",
            RlvrError::BatchMismatch { .. } => "batch_mismatch",
            RlvrError::WorkerPanicked => "worker_panicked",
        };
        Self {
            kind,
            message: err.to_string(),
        }
    }
}

impl From<RlvrError> for ProtocolError {
    fn from(err: RlvrError) -> Self {
        Self::from_rlvr(err)
    }
}

#[derive(Debug)]
struct SessionEnv {
    env: RlvrEnv,
    split_origin: Option<SplitOrigin>,
    curriculum_origin: Option<(u64, Difficulty, u64)>,
    recorded_in_curriculum: bool,
}

impl SessionEnv {
    fn standalone(env: RlvrEnv, split_origin: Option<SplitOrigin>) -> Self {
        Self {
            env,
            split_origin,
            curriculum_origin: None,
            recorded_in_curriculum: false,
        }
    }

    fn from_curriculum(
        env: RlvrEnv,
        split_origin: SplitOrigin,
        curriculum_id: u64,
        difficulty: Difficulty,
        generation: u64,
    ) -> Self {
        Self {
            env,
            split_origin: Some(split_origin),
            curriculum_origin: Some((curriculum_id, difficulty, generation)),
            recorded_in_curriculum: false,
        }
    }
}

/// Deterministic, bounded multi-environment RLVR session state machine.
///
/// Supports creating environments from explicit, split-derived, or curriculum-scheduled seeds,
/// in-place resets, GRPO-style sibling `fork`ing, structured or normalized `step` and parallel
/// `step_batch`, group-relative `score_group` advantage computation, baseline suite evaluation,
/// baseline action queries, and canonical binary transcript export and verification.
#[derive(Debug)]
pub struct RlvrSession {
    envs: BTreeMap<u64, SessionEnv>,
    next_env_id: u64,
    curricula: BTreeMap<u64, CurriculumScheduler>,
    next_curriculum_id: u64,
}

impl Default for RlvrSession {
    fn default() -> Self {
        Self::new()
    }
}

impl RlvrSession {
    /// Create an empty session with zero live environments or curricula.
    pub const fn new() -> Self {
        Self {
            envs: BTreeMap::new(),
            next_env_id: 1,
            curricula: BTreeMap::new(),
            next_curriculum_id: 1,
        }
    }

    /// Number of currently live environments managed by this session.
    pub fn len(&self) -> usize {
        self.envs.len()
    }

    /// Number of currently live curriculum schedulers managed by this session.
    pub fn curriculum_len(&self) -> usize {
        self.curricula.len()
    }

    /// Return `true` iff no environments are currently open.
    pub fn is_empty(&self) -> bool {
        self.envs.is_empty()
    }

    /// Handle one UTF-8 JSON request line and return a single-line strict JSON response.
    ///
    /// Never panics on malformed or hostile input; protocol, schema, capacity, and runtime
    /// errors are reported as structured `{"ok":false,"error":{...}}` JSON objects.
    pub fn handle_line(&mut self, line: &str) -> String {
        if line.len() > MAX_PROTOCOL_LINE_BYTES {
            return format_error_response(
                None,
                &ProtocolError::new("line_too_long", "request line exceeds maximum byte limit"),
            );
        }
        let mut parser =
            JsonParser::with_limits(line, MAX_SESSION_ENVS, MAX_TRANSCRIPT_HEX_BYTES, 24_576);
        let root = match parser.parse_value(0) {
            Ok(v) => v,
            Err(err) => return format_error_response(None, &ProtocolError::from_rlvr(err)),
        };
        parser.skip_ws();
        if !parser.is_eof() {
            return format_error_response(
                None,
                &ProtocolError::new("invalid_json", "unexpected trailing characters"),
            );
        }
        let fields = match expect_object(&root) {
            Ok(f) => f,
            Err(err) => return format_error_response(None, &ProtocolError::from_rlvr(err)),
        };

        let mut consumed = 0usize;
        let corr_id = match find_optional_field(fields, "id") {
            Some(val) => {
                consumed += 1;
                match parse_correlation_id(val) {
                    Ok(id) => Some(id),
                    Err(err) => return format_error_response(None, &err),
                }
            }
            None => None,
        };

        match self.dispatch(fields, consumed, corr_id.as_ref()) {
            Ok(resp) => resp,
            Err(err) => format_error_response(corr_id.as_ref(), &err),
        }
    }

    fn dispatch(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let cmd = expect_str(find_field(fields, "cmd")?)?;
        consumed += 1;
        match cmd {
            "create" => self.cmd_create(fields, consumed, corr_id),
            "reset" => self.cmd_reset(fields, consumed, corr_id),
            "fork" => self.cmd_fork(fields, consumed, corr_id),
            "step" => self.cmd_step(fields, consumed, corr_id),
            "step_batch" => self.cmd_step_batch(fields, consumed, corr_id),
            "verdict" => self.cmd_verdict(fields, consumed, corr_id),
            "export_transcript" => self.cmd_export_transcript(fields, consumed, corr_id),
            "export_record" => self.cmd_export_record(fields, consumed, corr_id),
            "verify_transcript" => self.cmd_verify_transcript(fields, consumed, corr_id),
            "verify_transcript_batch" => {
                self.cmd_verify_transcript_batch(fields, consumed, corr_id)
            }
            "baseline_action" => self.cmd_baseline_action(fields, consumed, corr_id),
            "curriculum_create" => self.cmd_curriculum_create(fields, consumed, corr_id),
            "curriculum_next" => self.cmd_curriculum_next(fields, consumed, corr_id),
            "curriculum_record" => self.cmd_curriculum_record(fields, consumed, corr_id),
            "curriculum_status" => self.cmd_curriculum_status(fields, consumed, corr_id),
            "curriculum_close" => self.cmd_curriculum_close(fields, consumed, corr_id),
            "score_group" => self.cmd_score_group(fields, consumed, corr_id),
            "evaluate_baseline" => self.cmd_evaluate_baseline(fields, consumed, corr_id),
            "close" => self.cmd_close(fields, consumed, corr_id),
            "list_envs" => self.cmd_list_envs(fields, consumed, corr_id),
            "describe_schema" => self.cmd_describe_schema(fields, consumed, corr_id),
            _ => Err(ProtocolError::new("unknown_command", "unknown command")),
        }
    }

    fn cmd_create(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let kind = parse_task_kind(expect_str(find_field(fields, "kind")?)?)?;
        consumed += 1;
        let difficulty = parse_difficulty(expect_str(find_field(fields, "difficulty")?)?)?;
        consumed += 1;

        let include_features = match find_optional_field(fields, "include_features") {
            Some(v) => {
                consumed += 1;
                expect_bool(v)?
            }
            None => false,
        };

        let seed_val = find_optional_field(fields, "seed");
        let split_val = find_optional_field(fields, "split");
        let index_val = find_optional_field(fields, "index");

        let (seed, split_origin) = match (seed_val, split_val, index_val) {
            (Some(s), None, None) => {
                consumed += 1;
                (parse_u64_or_decimal_str(s)?, None)
            }
            (None, Some(sp), Some(idx)) => {
                consumed += 2;
                let split = parse_eval_split(expect_str(sp)?)?;
                let index = parse_u64_or_decimal_str(idx)?;
                (
                    derive_split_seed(split, kind, difficulty, index),
                    Some(SplitOrigin { split, index }),
                )
            }
            _ => {
                return Err(ProtocolError::new(
                    "invalid_json",
                    "create requires either 'seed' or both 'split' and 'index'",
                ));
            }
        };
        require_exact_field_count(fields, consumed)?;

        if self.envs.len() >= MAX_SESSION_ENVS {
            return Err(ProtocolError::new(
                "session_full",
                "maximum concurrent environments reached",
            ));
        }
        let next_id = self
            .next_env_id
            .checked_add(1)
            .ok_or_else(|| ProtocolError::new("id_exhausted", "environment id overflow"))?;

        let env = RlvrEnv::from_seed(kind, difficulty, seed)?;
        let obs = env.observation()?;
        let features = if include_features {
            Some(obs.to_feature_vector(env.task())?)
        } else {
            None
        };
        let env_id = self.next_env_id;

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "seed")?;
        w.write_u64(seed)?;
        w.write_key(&mut first, "seed_str")?;
        w.write_str(&seed.to_string())?;
        w.write_key(&mut first, "task")?;
        write_task_info(&mut w, env.task())?;
        w.write_key(&mut first, "observation")?;
        write_observation(&mut w, &obs)?;
        if let Some(feat) = &features {
            w.write_key(&mut first, "features")?;
            w.write_f64_slice(feat)?;
        }
        w.push_char('}')?;

        self.next_env_id = next_id;
        self.envs
            .insert(env_id, SessionEnv::standalone(env, split_origin));
        Ok(w.finish())
    }

    fn cmd_reset(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        let include_features = match find_optional_field(fields, "include_features") {
            Some(v) => {
                consumed += 1;
                expect_bool(v)?
            }
            None => false,
        };
        require_exact_field_count(fields, consumed)?;

        let entry = self
            .envs
            .get_mut(&env_id)
            .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?;
        let obs = entry.env.reset()?;
        // Resetting replays a previously observed seed, so detach any curriculum provenance.
        entry.curriculum_origin = None;
        entry.recorded_in_curriculum = false;
        let features = if include_features {
            Some(obs.to_feature_vector(entry.env.task())?)
        } else {
            None
        };

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "observation")?;
        write_observation(&mut w, &obs)?;
        if let Some(feat) = &features {
            w.write_key(&mut first, "features")?;
            w.write_f64_slice(feat)?;
        }
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_fork(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        let count = expect_usize(find_field(fields, "count")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        if count == 0 || count > MAX_SESSION_ENVS {
            return Err(ProtocolError::new(
                "invalid_count",
                "fork count must be in 1..=MAX_SESSION_ENVS",
            ));
        }
        if self.envs.len().saturating_add(count) > MAX_SESSION_ENVS {
            return Err(ProtocolError::new(
                "session_full",
                "forking would exceed maximum concurrent environments",
            ));
        }
        let next_id_after = self
            .next_env_id
            .checked_add(count as u64)
            .ok_or_else(|| ProtocolError::new("id_exhausted", "environment id overflow"))?;

        let source_entry = self
            .envs
            .get(&env_id)
            .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?;
        let source = &source_entry.env;
        let split_origin = source_entry.split_origin;
        if source.is_done() {
            return Err(ProtocolError::new(
                "episode_done",
                "cannot fork a terminated environment",
            ));
        }

        let mut forked = Vec::new();
        forked
            .try_reserve_exact(count)
            .map_err(|_| RlvrError::Allocation)?;
        for _ in 0..count {
            forked.push(source.fork()?);
        }

        let start_id = self.next_env_id;
        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_ids")?;
        w.push_char('[')?;
        for i in 0..count {
            if i > 0 {
                w.push_char(',')?;
            }
            w.write_u64(start_id + i as u64)?;
        }
        w.push_char(']')?;
        w.push_char('}')?;

        self.next_env_id = next_id_after;
        for (i, child) in forked.into_iter().enumerate() {
            // Forked siblings do not inherit curriculum provenance so one episode cannot be
            // duplicated into multiple curriculum credits.
            self.envs.insert(
                start_id + i as u64,
                SessionEnv::standalone(child, split_origin),
            );
        }
        Ok(w.finish())
    }

    fn cmd_step(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        let include_features = match find_optional_field(fields, "include_features") {
            Some(v) => {
                consumed += 1;
                expect_bool(v)?
            }
            None => false,
        };
        let raw_action = find_optional_field(fields, "action");
        let raw_norm = find_optional_field(fields, "normalized_action");
        if raw_action.is_some() == raw_norm.is_some() {
            return Err(ProtocolError::new(
                "invalid_json",
                "step requires exactly one of 'action' or 'normalized_action'",
            ));
        }
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let env = &mut self
            .envs
            .get_mut(&env_id)
            .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?
            .env;
        if env.is_done() {
            return Err(ProtocolError::new(
                "episode_done",
                "episode already terminated; call reset or create a new environment",
            ));
        }
        let action = if let Some(val) = raw_action {
            decode_action(val)?
        } else {
            let norm = parse_f64_vec(raw_norm.expect("checked Some"))?;
            decode_normalized_action(env.task(), &norm)?
        };
        let outcome = env.step(action)?;
        let features = if include_features {
            Some(outcome.observation.to_feature_vector(env.task())?)
        } else {
            None
        };

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "outcome")?;
        write_step_outcome(&mut w, &outcome)?;
        if let Some(feat) = &features {
            w.write_key(&mut first, "features")?;
            w.write_f64_slice(feat)?;
        }
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_step_batch(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let raw_ids = expect_array(find_field(fields, "env_ids")?)?;
        consumed += 1;
        let max_threads = match find_optional_field(fields, "max_threads") {
            Some(v) => {
                consumed += 1;
                expect_usize(v)?
            }
            None => 1,
        };
        let include_features = match find_optional_field(fields, "include_features") {
            Some(v) => {
                consumed += 1;
                expect_bool(v)?
            }
            None => false,
        };
        let raw_actions = find_optional_field(fields, "actions");
        let raw_norm_actions = find_optional_field(fields, "normalized_actions");
        if raw_actions.is_some() == raw_norm_actions.is_some() {
            return Err(ProtocolError::new(
                "invalid_json",
                "step_batch requires exactly one of 'actions' or 'normalized_actions'",
            ));
        }
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let count = raw_ids.len();
        if count == 0 || count > MAX_SESSION_ENVS {
            return Err(RlvrError::BatchSize {
                count,
                max: MAX_SESSION_ENVS,
            }
            .into());
        }

        let mut env_ids = Vec::new();
        env_ids
            .try_reserve_exact(count)
            .map_err(|_| RlvrError::Allocation)?;
        let mut seen = BTreeSet::new();
        for item in raw_ids {
            let id = expect_u64(item)?;
            if !seen.insert(id) {
                return Err(ProtocolError::new(
                    "duplicate_env_id",
                    "step_batch env_ids must be distinct",
                ));
            }
            if !self.envs.contains_key(&id) {
                return Err(ProtocolError::new(
                    "unknown_env",
                    "unknown environment id in step_batch",
                ));
            }
            env_ids.push(id);
        }

        // Decode and preflight all actions and transcript capacities atomically before mutating.
        let mut actions = Vec::new();
        actions
            .try_reserve_exact(count)
            .map_err(|_| RlvrError::Allocation)?;
        if let Some(arr_val) = raw_actions {
            let arr = expect_array(arr_val)?;
            if arr.len() != count {
                return Err(RlvrError::BatchMismatch {
                    expected: count,
                    actual: arr.len(),
                }
                .into());
            }
            for (&id, item) in env_ids.iter().zip(arr) {
                let env = &self.envs.get(&id).expect("checked present").env;
                if env.is_done() {
                    return Err(ProtocolError::new(
                        "episode_done",
                        "episode already terminated in step_batch; call reset or close",
                    ));
                }
                if env.recorded_action_count() >= MAX_TRANSCRIPT_ACTIONS {
                    return Err(RlvrError::TranscriptFull.into());
                }
                let action = decode_action(item)?.into_bounded()?;
                actions.push(action);
            }
        } else {
            let arr = expect_array(raw_norm_actions.expect("checked Some"))?;
            if arr.len() != count {
                return Err(RlvrError::BatchMismatch {
                    expected: count,
                    actual: arr.len(),
                }
                .into());
            }
            for (&id, item) in env_ids.iter().zip(arr) {
                let env = &self.envs.get(&id).expect("checked present").env;
                if env.is_done() {
                    return Err(ProtocolError::new(
                        "episode_done",
                        "episode already terminated in step_batch; call reset or close",
                    ));
                }
                if env.recorded_action_count() >= MAX_TRANSCRIPT_ACTIONS {
                    return Err(RlvrError::TranscriptFull.into());
                }
                let norm = parse_f64_vec(item)?;
                let action = decode_normalized_action(env.task(), &norm)?.into_bounded()?;
                actions.push(action);
            }
        }

        // Temporarily extract the selected envs into an ordered slice for scoped parallel stepping,
        // and reinsert ALL of them unconditionally afterward.
        let mut extracted: Vec<(u64, SessionEnv)> = Vec::new();
        extracted
            .try_reserve_exact(count)
            .map_err(|_| RlvrError::Allocation)?;
        for &id in &env_ids {
            let entry = self.envs.remove(&id).expect("checked present");
            extracted.push((id, entry));
        }

        let batch_res = run_parallel_batch(&mut extracted, actions, max_threads, include_features);

        for (id, entry) in extracted {
            self.envs.insert(id, entry);
        }

        let lane_results = batch_res?;
        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "results")?;
        w.push_char('[')?;
        for (i, (id, lane)) in env_ids.iter().zip(lane_results).enumerate() {
            if i > 0 {
                w.push_char(',')?;
            }
            w.push_char('{')?;
            let mut lfirst = true;
            w.write_key(&mut lfirst, "env_id")?;
            w.write_u64(*id)?;
            match lane {
                Ok((outcome, features)) => {
                    w.write_key(&mut lfirst, "ok")?;
                    w.write_bool(true)?;
                    w.write_key(&mut lfirst, "outcome")?;
                    write_step_outcome(&mut w, &outcome)?;
                    if let Some(feat) = &features {
                        w.write_key(&mut lfirst, "features")?;
                        w.write_f64_slice(feat)?;
                    }
                }
                Err(err) => {
                    let perr = ProtocolError::from_rlvr(err);
                    w.write_key(&mut lfirst, "ok")?;
                    w.write_bool(false)?;
                    w.write_key(&mut lfirst, "error")?;
                    write_protocol_error(&mut w, &perr)?;
                }
            }
            w.push_char('}')?;
        }
        w.push_char(']')?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_verdict(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let env = &self
            .envs
            .get(&env_id)
            .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?
            .env;
        let verdict = env.verdict();

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "verdict")?;
        write_episode_verdict(&mut w, &verdict)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_export_transcript(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let env = &self
            .envs
            .get(&env_id)
            .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?
            .env;
        let transcript = env.transcript()?;
        let bytes = transcript.encode_bytes()?;
        if bytes.len().saturating_mul(2) > MAX_TRANSCRIPT_HEX_BYTES {
            return Err(ProtocolError::new(
                "transcript_too_large",
                "encoded transcript exceeds maximum JSONL verification line budget",
            ));
        }
        let hex = encode_hex(&bytes)?;

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "digest")?;
        w.write_str(&transcript.digest.to_hex())?;
        w.write_key(&mut first, "transcript_hex")?;
        w.write_str(&hex)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_export_record(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let entry = self
            .envs
            .get(&env_id)
            .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?;
        let record = RolloutRecord::from_env(&entry.env, entry.split_origin)?;
        let bytes = record.transcript.encode_bytes()?;
        if bytes.len().saturating_mul(2) > MAX_TRANSCRIPT_HEX_BYTES {
            return Err(ProtocolError::new(
                "transcript_too_large",
                "encoded transcript exceeds maximum JSONL verification line budget",
            ));
        }

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "record")?;
        write_rollout_record(&mut w, &record)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_verify_transcript(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let hex = expect_str(find_field(fields, "transcript_hex")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let bytes = decode_hex(hex)?;
        let transcript = Transcript::decode_bytes(&bytes)?;
        let verdict = replay_and_verify(&transcript)?;

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "verdict")?;
        write_episode_verdict(&mut w, &verdict)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_verify_transcript_batch(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let raw_list = expect_array(find_field(fields, "transcripts_hex")?)?;
        consumed += 1;
        let max_threads = match find_optional_field(fields, "max_threads") {
            Some(v) => {
                consumed += 1;
                expect_usize(v)?
            }
            None => 1,
        };
        require_exact_field_count(fields, consumed)?;

        let count = raw_list.len();
        if count == 0 || count > MAX_SESSION_BENCHMARK_EPISODES {
            return Err(RlvrError::BatchSize {
                count,
                max: MAX_SESSION_BENCHMARK_EPISODES,
            }
            .into());
        }
        let mut transcripts = Vec::new();
        transcripts
            .try_reserve_exact(count)
            .map_err(|_| RlvrError::Allocation)?;
        for item in raw_list {
            let hex = expect_str(item)?;
            let bytes = decode_hex(hex)?;
            transcripts.push(Transcript::decode_bytes(&bytes)?);
        }

        let report = replay_and_verify_parallel(&transcripts, max_threads)?;
        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "report")?;
        write_batch_verification_report(&mut w, &report)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_baseline_action(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        let policy_name = expect_str(find_field(fields, "policy")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let policy = parse_baseline_policy(policy_name)?;
        let env = &self
            .envs
            .get(&env_id)
            .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?
            .env;
        let obs = env.observation()?;
        let action = policy.act(env, &obs);

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "action")?;
        write_action(&mut w, &action)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_curriculum_create(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let split = parse_eval_split(expect_str(find_field(fields, "split")?)?)?;
        consumed += 1;
        let window_size = expect_usize(find_field(fields, "window_size")?)?;
        consumed += 1;
        let promote_min_verified = expect_usize(find_field(fields, "promote_min_verified")?)?;
        consumed += 1;
        let demote_max_verified = match find_optional_field(fields, "demote_max_verified") {
            Some(JsonValue::Null) => {
                consumed += 1;
                None
            }
            Some(v) => {
                consumed += 1;
                Some(expect_usize(v)?)
            }
            None => None,
        };
        require_exact_field_count(fields, consumed)?;

        if self.curricula.len() >= MAX_SESSION_CURRICULA {
            return Err(ProtocolError::new(
                "curriculum_full",
                "maximum concurrent curriculum schedulers reached",
            ));
        }
        let next_id = self
            .next_curriculum_id
            .checked_add(1)
            .ok_or_else(|| ProtocolError::new("id_exhausted", "curriculum id overflow"))?;
        let cfg = CurriculumConfig {
            window_size,
            promote_min_verified,
            demote_max_verified,
        };
        let sched = CurriculumScheduler::new(split, cfg)?;
        let cid = self.next_curriculum_id;

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "curriculum_id")?;
        w.write_u64(cid)?;
        w.write_key(&mut first, "status")?;
        write_curriculum_status(&mut w, &sched)?;
        w.push_char('}')?;

        self.next_curriculum_id = next_id;
        self.curricula.insert(cid, sched);
        Ok(w.finish())
    }

    fn cmd_curriculum_next(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let cid = expect_u64(find_field(fields, "curriculum_id")?)?;
        consumed += 1;
        let kind = parse_task_kind(expect_str(find_field(fields, "kind")?)?)?;
        consumed += 1;
        let include_features = match find_optional_field(fields, "include_features") {
            Some(v) => {
                consumed += 1;
                expect_bool(v)?
            }
            None => false,
        };
        require_exact_field_count(fields, consumed)?;

        if self.envs.len() >= MAX_SESSION_ENVS {
            return Err(ProtocolError::new(
                "session_full",
                "maximum concurrent environments reached",
            ));
        }
        let next_env_id = self
            .next_env_id
            .checked_add(1)
            .ok_or_else(|| ProtocolError::new("id_exhausted", "environment id overflow"))?;
        let (split, diff, index, seed, generation) = {
            let cur = self
                .curricula
                .get(&cid)
                .ok_or_else(|| ProtocolError::new("unknown_curriculum", "unknown curriculum id"))?;
            let (diff, index, seed, generation) = cur.peek_next_episode(kind)?;
            (cur.split(), diff, index, seed, generation)
        };

        let env = RlvrEnv::from_seed(kind, diff, seed)?;
        let obs = env.observation()?;
        let features = if include_features {
            Some(obs.to_feature_vector(env.task())?)
        } else {
            None
        };
        let env_id = self.next_env_id;

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "curriculum_id")?;
        w.write_u64(cid)?;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "difficulty")?;
        w.write_str(difficulty_str(diff))?;
        w.write_key(&mut first, "index")?;
        w.write_u64(index)?;
        w.write_key(&mut first, "seed")?;
        w.write_u64(seed)?;
        w.write_key(&mut first, "seed_str")?;
        w.write_str(&seed.to_string())?;
        w.write_key(&mut first, "task")?;
        write_task_info(&mut w, env.task())?;
        w.write_key(&mut first, "observation")?;
        write_observation(&mut w, &obs)?;
        if let Some(feat) = &features {
            w.write_key(&mut first, "features")?;
            w.write_f64_slice(feat)?;
        }
        w.push_char('}')?;

        // Commit scheduler index and environment insertion only after all fallible work succeeds.
        self.curricula
            .get_mut(&cid)
            .expect("checked present")
            .commit_next_episode(kind, diff, index);
        self.next_env_id = next_env_id;
        self.envs.insert(
            env_id,
            SessionEnv::from_curriculum(env, SplitOrigin { split, index }, cid, diff, generation),
        );
        Ok(w.finish())
    }

    fn cmd_curriculum_record(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let cid = expect_u64(find_field(fields, "curriculum_id")?)?;
        consumed += 1;
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let cur = self
            .curricula
            .get(&cid)
            .ok_or_else(|| ProtocolError::new("unknown_curriculum", "unknown curriculum id"))?;
        let (kind, episode_difficulty, issued_generation, verdict) = {
            let entry = self
                .envs
                .get(&env_id)
                .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?;
            let Some((origin_cid, origin_diff, origin_gen)) = entry.curriculum_origin else {
                return Err(ProtocolError::new(
                    "curriculum_mismatch",
                    "environment was not issued by this curriculum (or was reset/forked)",
                ));
            };
            if origin_cid != cid {
                return Err(ProtocolError::new(
                    "curriculum_mismatch",
                    "environment belongs to a different curriculum id",
                ));
            }
            if entry.recorded_in_curriculum {
                return Err(ProtocolError::new(
                    "already_recorded",
                    "environment outcome was already recorded in its curriculum",
                ));
            }
            if !entry.env.is_done() {
                return Err(ProtocolError::new(
                    "episode_not_done",
                    "episode has not terminated yet",
                ));
            }
            (
                entry.env.task().kind,
                origin_diff,
                origin_gen,
                entry.env.verdict(),
            )
        };

        // Preview transition and serialize the entire response before mutating session state so
        // an allocation error leaves curriculum and recorded flags untouched.
        let (transition, next_status) = cur.preview_outcome_with_generation(
            kind,
            episode_difficulty,
            issued_generation,
            &verdict,
        )?;

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "curriculum_id")?;
        w.write_u64(cid)?;
        w.write_key(&mut first, "env_id")?;
        w.write_u64(env_id)?;
        w.write_key(&mut first, "transition")?;
        write_curriculum_transition(&mut w, transition)?;
        w.write_key(&mut first, "status")?;
        write_curriculum_status_with_override(&mut w, cur, Some(next_status))?;
        w.push_char('}')?;
        let response = w.finish();

        let committed = self
            .curricula
            .get_mut(&cid)
            .expect("checked present")
            .record_outcome_with_generation(
                kind,
                episode_difficulty,
                issued_generation,
                &verdict,
            )?;
        debug_assert_eq!(committed, transition);
        self.envs
            .get_mut(&env_id)
            .expect("checked present")
            .recorded_in_curriculum = true;
        Ok(response)
    }

    fn cmd_curriculum_status(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let cid = expect_u64(find_field(fields, "curriculum_id")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        let cur = self
            .curricula
            .get(&cid)
            .ok_or_else(|| ProtocolError::new("unknown_curriculum", "unknown curriculum id"))?;
        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "curriculum_id")?;
        w.write_u64(cid)?;
        w.write_key(&mut first, "status")?;
        write_curriculum_status(&mut w, cur)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_curriculum_close(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let cid = expect_u64(find_field(fields, "curriculum_id")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        if !self.curricula.contains_key(&cid) {
            return Err(ProtocolError::new(
                "unknown_curriculum",
                "unknown curriculum id",
            ));
        }
        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "closed")?;
        w.write_u64(cid)?;
        w.push_char('}')?;
        let response = w.finish();
        self.curricula.remove(&cid);
        Ok(response)
    }

    fn cmd_score_group(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let raw_ids = expect_array(find_field(fields, "env_ids")?)?;
        consumed += 1;
        let scheme_name = expect_str(find_field(fields, "scheme")?)?;
        consumed += 1;
        let scheme = match scheme_name {
            "binary_verified" => RewardScheme::binary(),
            "gated_efficiency" => {
                let eff = expect_f64(find_field(fields, "efficiency_weight")?)?;
                let mar = expect_f64(find_field(fields, "margin_weight")?)?;
                consumed += 2;
                RewardScheme::gated_efficiency(eff, mar)?
            }
            "shaped_with_strict_gap" => {
                let prog = expect_f64(find_field(fields, "progress_weight")?)?;
                let eff = expect_f64(find_field(fields, "efficiency_weight")?)?;
                let mar = expect_f64(find_field(fields, "margin_weight")?)?;
                consumed += 3;
                RewardScheme::shaped_with_strict_gap(prog, eff, mar)?
            }
            _ => {
                return Err(ProtocolError::new(
                    "invalid_json",
                    "unknown reward scheme (expected 'binary_verified', 'gated_efficiency', or 'shaped_with_strict_gap')",
                ));
            }
        };
        let mode = match expect_str(find_field(fields, "advantage_mode")?)? {
            "grpo" => AdvantageMode::Grpo,
            "rloo" => AdvantageMode::Rloo,
            _ => {
                return Err(ProtocolError::new(
                    "invalid_json",
                    "unknown advantage_mode (expected 'grpo' or 'rloo')",
                ));
            }
        };
        consumed += 1;
        let pass_ks = match find_optional_field(fields, "pass_at_k") {
            Some(v) => {
                consumed += 1;
                let arr = expect_array(v)?;
                if arr.len() > MAX_PASS_AT_K_QUERIES {
                    return Err(ProtocolError::new(
                        "invalid_json",
                        "pass_at_k query list exceeds maximum length",
                    ));
                }
                let mut ks = Vec::new();
                ks.try_reserve_exact(arr.len())
                    .map_err(|_| RlvrError::Allocation)?;
                for item in arr {
                    ks.push(expect_usize(item)?);
                }
                Some(ks)
            }
            None => None,
        };
        require_exact_field_count(fields, consumed)?;

        let count = raw_ids.len();
        if count == 0 || count > MAX_SESSION_ENVS {
            return Err(RlvrError::BatchSize {
                count,
                max: MAX_SESSION_ENVS,
            }
            .into());
        }
        let mut env_ids = Vec::new();
        env_ids
            .try_reserve_exact(count)
            .map_err(|_| RlvrError::Allocation)?;
        let mut entries = Vec::new();
        entries
            .try_reserve_exact(count)
            .map_err(|_| RlvrError::Allocation)?;
        let mut seen = BTreeSet::new();
        for item in raw_ids {
            let id = expect_u64(item)?;
            if !seen.insert(id) {
                return Err(ProtocolError::new(
                    "duplicate_env_id",
                    "score_group env_ids must be distinct",
                ));
            }
            let entry = self
                .envs
                .get(&id)
                .ok_or_else(|| ProtocolError::new("unknown_env", "unknown environment id"))?;
            if !entry.env.is_done() {
                return Err(ProtocolError::new(
                    "episode_not_done",
                    "all environments in score_group must be terminated",
                ));
            }
            env_ids.push(id);
            entries.push((entry.env.verdict(), entry.env.task().budget_credits));
        }

        let summary = score_group_with_budgets(&entries, scheme, mode)?;
        let pass_values = match &pass_ks {
            Some(ks) => {
                let mut vals = Vec::new();
                vals.try_reserve_exact(ks.len())
                    .map_err(|_| RlvrError::Allocation)?;
                for &k in ks {
                    let p = summary.pass_at_k(k).ok_or_else(|| {
                        ProtocolError::new("invalid_json", "pass_at_k value out of 1..=group_size")
                    })?;
                    vals.push((k, p));
                }
                Some(vals)
            }
            None => None,
        };
        let best_env_id = summary.best_verified_index.map(|i| env_ids[i]);

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_ids")?;
        w.push_char('[')?;
        for (i, &id) in env_ids.iter().enumerate() {
            if i > 0 {
                w.push_char(',')?;
            }
            w.write_u64(id)?;
        }
        w.push_char(']')?;
        w.write_key(&mut first, "best_verified_env_id")?;
        match best_env_id {
            Some(id) => w.write_u64(id)?,
            None => w.write_null()?,
        }
        w.write_key(&mut first, "summary")?;
        write_group_score_summary(&mut w, &summary)?;
        if let Some(vals) = &pass_values {
            w.write_key(&mut first, "pass_at_k")?;
            w.push_char('[')?;
            for (i, &(k, p)) in vals.iter().enumerate() {
                if i > 0 {
                    w.push_char(',')?;
                }
                w.push_char('{')?;
                let mut pf = true;
                w.write_key(&mut pf, "k")?;
                w.write_u64(k as u64)?;
                w.write_key(&mut pf, "value")?;
                w.write_f64(p)?;
                w.push_char('}')?;
            }
            w.push_char(']')?;
        }
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_evaluate_baseline(
        &self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let split = parse_eval_split(expect_str(find_field(fields, "split")?)?)?;
        consumed += 1;
        let policy = parse_baseline_policy(expect_str(find_field(fields, "policy")?)?)?;
        consumed += 1;
        let max_threads = match find_optional_field(fields, "max_threads") {
            Some(v) => {
                consumed += 1;
                expect_usize(v)?
            }
            None => 1,
        };
        let specs_val = find_optional_field(fields, "specs");
        let diff_val = find_optional_field(fields, "difficulty");
        let ep_val = find_optional_field(fields, "episodes_per_family");

        let suite = match (specs_val, diff_val, ep_val) {
            (Some(raw_specs), None, None) => {
                consumed += 1;
                let arr = expect_array(raw_specs)?;
                if arr.is_empty() || arr.len() > MAX_SUITE_SPEC_SLICES {
                    return Err(ProtocolError::new(
                        "invalid_json",
                        "specs must contain 1..=15 family slices",
                    ));
                }
                let mut specs = Vec::new();
                specs
                    .try_reserve_exact(arr.len())
                    .map_err(|_| RlvrError::Allocation)?;
                let mut total = 0usize;
                for item in arr {
                    let obj = expect_object(item)?;
                    let kind = parse_task_kind(expect_str(find_field(obj, "kind")?)?)?;
                    let difficulty = parse_difficulty(expect_str(find_field(obj, "difficulty")?)?)?;
                    let count = expect_usize(find_field(obj, "count")?)?;
                    require_exact_field_count(obj, 3)?;
                    total = total.saturating_add(count);
                    specs.push(SuiteTaskSpec {
                        kind,
                        difficulty,
                        count,
                    });
                }
                if total > MAX_SESSION_BENCHMARK_EPISODES {
                    return Err(RlvrError::BatchSize {
                        count: total,
                        max: MAX_SESSION_BENCHMARK_EPISODES,
                    }
                    .into());
                }
                BenchmarkSuite::new(split, specs)?
            }
            (None, Some(d), Some(ep)) => {
                consumed += 2;
                let difficulty = parse_difficulty(expect_str(d)?)?;
                let episodes_per_family = expect_usize(ep)?;
                let total = episodes_per_family.saturating_mul(5);
                if total == 0 || total > MAX_SESSION_BENCHMARK_EPISODES {
                    return Err(RlvrError::BatchSize {
                        count: total,
                        max: MAX_SESSION_BENCHMARK_EPISODES,
                    }
                    .into());
                }
                BenchmarkSuite::all_families(split, difficulty, episodes_per_family)?
            }
            _ => {
                return Err(ProtocolError::new(
                    "invalid_json",
                    "evaluate_baseline requires either 'specs' or both 'difficulty' and 'episodes_per_family'",
                ));
            }
        };
        require_exact_field_count(fields, consumed)?;

        let report = suite.evaluate_parallel(max_threads, |env, obs| policy.act(env, obs))?;
        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "report")?;
        write_suite_report(&mut w, &report)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_close(
        &mut self,
        fields: &[(String, JsonValue<'_>)],
        mut consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        let env_id = expect_u64(find_field(fields, "env_id")?)?;
        consumed += 1;
        require_exact_field_count(fields, consumed)?;

        if self.envs.remove(&env_id).is_none() {
            return Err(ProtocolError::new("unknown_env", "unknown environment id"));
        }
        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "closed")?;
        w.write_u64(env_id)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_list_envs(
        &self,
        fields: &[(String, JsonValue<'_>)],
        consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        require_exact_field_count(fields, consumed)?;

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "env_ids")?;
        w.push_char('[')?;
        for (i, &id) in self.envs.keys().enumerate() {
            if i > 0 {
                w.push_char(',')?;
            }
            w.write_u64(id)?;
        }
        w.push_char(']')?;
        w.write_key(&mut first, "count")?;
        w.write_u64(self.envs.len() as u64)?;
        w.write_key(&mut first, "max_envs")?;
        w.write_u64(MAX_SESSION_ENVS as u64)?;
        w.push_char('}')?;
        Ok(w.finish())
    }

    fn cmd_describe_schema(
        &self,
        fields: &[(String, JsonValue<'_>)],
        consumed: usize,
        corr_id: Option<&CorrelationId>,
    ) -> Result<String, ProtocolError> {
        require_exact_field_count(fields, consumed)?;

        let mut w = begin_ok_response(corr_id)?;
        let mut first = false;
        w.write_key(&mut first, "protocol_version")?;
        w.write_u64(u64::from(PROTOCOL_VERSION))?;
        w.write_key(&mut first, "max_envs")?;
        w.write_u64(MAX_SESSION_ENVS as u64)?;
        w.write_key(&mut first, "max_curricula")?;
        w.write_u64(MAX_SESSION_CURRICULA as u64)?;
        w.write_key(&mut first, "max_benchmark_episodes")?;
        w.write_u64(MAX_SESSION_BENCHMARK_EPISODES as u64)?;
        w.write_key(&mut first, "max_line_bytes")?;
        w.write_u64(MAX_PROTOCOL_LINE_BYTES as u64)?;
        w.write_key(&mut first, "feature_dims")?;
        w.push_char('{')?;
        let mut fd_first = true;
        w.write_key(&mut fd_first, "hall_ct")?;
        w.write_u64(HALL_CT_FEATURE_DIM as u64)?;
        w.write_key(&mut fd_first, "stokes")?;
        w.write_u64(STOKES_FEATURE_DIM as u64)?;
        w.push_char('}')?;

        w.write_key(&mut first, "tasks")?;
        w.push_char('[')?;
        for (i, kind) in [
            TaskKind::AdaptiveWhistler,
            TaskKind::ResistiveControl,
            TaskKind::BranchWitnessSynthesis,
            TaskKind::MaterialWaveDesign,
            TaskKind::StokesShearControl,
        ]
        .into_iter()
        .enumerate()
        {
            if i > 0 {
                w.push_char(',')?;
            }
            w.write_str(task_kind_str(kind))?;
        }
        w.push_char(']')?;

        w.write_key(&mut first, "commands")?;
        w.push_char('[')?;
        for (i, name) in [
            "create",
            "reset",
            "fork",
            "step",
            "step_batch",
            "verdict",
            "export_transcript",
            "export_record",
            "verify_transcript",
            "verify_transcript_batch",
            "baseline_action",
            "curriculum_create",
            "curriculum_next",
            "curriculum_record",
            "curriculum_status",
            "curriculum_close",
            "score_group",
            "evaluate_baseline",
            "close",
            "list_envs",
            "describe_schema",
        ]
        .into_iter()
        .enumerate()
        {
            if i > 0 {
                w.push_char(',')?;
            }
            w.write_str(name)?;
        }
        w.push_char(']')?;
        w.push_char('}')?;
        Ok(w.finish())
    }
}

type BatchLaneOut = Result<(StepOutcome, Option<Vec<f64>>), RlvrError>;

fn step_batch_chunk(
    env_chunk: &mut [(u64, SessionEnv)],
    act_chunk: Vec<Action>,
    include_features: bool,
    mut out: Vec<BatchLaneOut>,
) -> Vec<BatchLaneOut> {
    for ((_, entry), action) in env_chunk.iter_mut().zip(act_chunk) {
        let res = entry.env.step(action).and_then(|outcome| {
            let features = if include_features {
                Some(outcome.observation.to_feature_vector(entry.env.task())?)
            } else {
                None
            };
            Ok((outcome, features))
        });
        out.push(res);
    }
    out
}

fn run_parallel_batch(
    extracted: &mut [(u64, SessionEnv)],
    actions: Vec<Action>,
    max_threads: usize,
    include_features: bool,
) -> Result<Vec<BatchLaneOut>, RlvrError> {
    let count = extracted.len();
    let workers = super::effective_worker_count(max_threads, count);
    let mut out = Vec::new();
    out.try_reserve_exact(count)
        .map_err(|_| RlvrError::Allocation)?;

    if workers <= 1 {
        return match catch_unwind(AssertUnwindSafe(|| {
            step_batch_chunk(extracted, actions, include_features, out)
        })) {
            Ok(res) => Ok(res),
            Err(_) => Err(RlvrError::WorkerPanicked),
        };
    }

    let chunk_size = count.div_ceil(workers);
    let mut action_iter = actions.into_iter();
    let mut action_chunks: Vec<Vec<Action>> = Vec::new();
    action_chunks
        .try_reserve_exact(workers)
        .map_err(|_| RlvrError::Allocation)?;
    for _ in 0..workers {
        let remaining = action_iter.len().min(chunk_size);
        if remaining == 0 {
            break;
        }
        let mut chunk = Vec::new();
        chunk
            .try_reserve_exact(remaining)
            .map_err(|_| RlvrError::Allocation)?;
        chunk.extend(action_iter.by_ref().take(remaining));
        action_chunks.push(chunk);
    }

    let num_chunks = action_chunks.len();
    let mut chunk_results: Vec<Vec<BatchLaneOut>> = Vec::new();
    chunk_results
        .try_reserve_exact(num_chunks)
        .map_err(|_| RlvrError::Allocation)?;

    let mut env_chunks: Vec<&mut [(u64, SessionEnv)]> = Vec::new();
    env_chunks
        .try_reserve_exact(num_chunks)
        .map_err(|_| RlvrError::Allocation)?;
    env_chunks.extend(extracted.chunks_mut(chunk_size));

    type ChunkWork<'a> = (&'a mut [(u64, SessionEnv)], Vec<Action>, Vec<BatchLaneOut>);
    let mut work_slots: Vec<Mutex<Option<ChunkWork<'_>>>> = Vec::new();
    work_slots
        .try_reserve_exact(num_chunks)
        .map_err(|_| RlvrError::Allocation)?;
    for (ec, ac) in env_chunks.into_iter().zip(action_chunks) {
        let mut local_out = Vec::new();
        local_out
            .try_reserve_exact(ac.len())
            .map_err(|_| RlvrError::Allocation)?;
        work_slots.push(Mutex::new(Some((ec, ac, local_out))));
    }

    enum Slot<'scope> {
        Spawned(thread::ScopedJoinHandle<'scope, Vec<BatchLaneOut>>),
        Inline(Result<Vec<BatchLaneOut>, ()>),
    }

    let scope_res: Result<(), RlvrError> = thread::scope(|scope| {
        let mut slots: Vec<Slot<'_>> = Vec::new();
        slots
            .try_reserve_exact(num_chunks.saturating_sub(1))
            .map_err(|_| RlvrError::Allocation)?;

        let mut spawn_exhausted = false;
        for work in work_slots.iter().skip(1) {
            if spawn_exhausted {
                let (ec, ac, local_out) = work
                    .lock()
                    .expect("uncontended slot")
                    .take()
                    .expect("work item present");
                let res = catch_unwind(AssertUnwindSafe(|| {
                    step_batch_chunk(ec, ac, include_features, local_out)
                }))
                .map_err(|_| ());
                slots.push(Slot::Inline(res));
                continue;
            }
            match thread::Builder::new().spawn_scoped(scope, move || {
                let (ec, ac, local_out) = work
                    .lock()
                    .expect("uncontended slot")
                    .take()
                    .expect("work item present");
                step_batch_chunk(ec, ac, include_features, local_out)
            }) {
                Ok(handle) => slots.push(Slot::Spawned(handle)),
                Err(_) => {
                    spawn_exhausted = true;
                    let (ec, ac, local_out) = work
                        .lock()
                        .expect("uncontended slot")
                        .take()
                        .expect("work item present");
                    let res = catch_unwind(AssertUnwindSafe(|| {
                        step_batch_chunk(ec, ac, include_features, local_out)
                    }))
                    .map_err(|_| ());
                    slots.push(Slot::Inline(res));
                }
            }
        }

        let mut any_panic = false;
        let (ec0, ac0, out0) = work_slots[0]
            .lock()
            .expect("uncontended slot")
            .take()
            .expect("chunk 0 present");
        match catch_unwind(AssertUnwindSafe(|| {
            step_batch_chunk(ec0, ac0, include_features, out0)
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

    for res in chunk_results {
        out.extend(res);
    }
    Ok(out)
}

fn begin_ok_response(corr_id: Option<&CorrelationId>) -> Result<JsonWriter, RlvrError> {
    let mut w = JsonWriter::new(512)?;
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "ok")?;
    w.write_bool(true)?;
    if let Some(id) = corr_id {
        w.write_key(&mut first, "id")?;
        write_correlation_id(&mut w, id)?;
    }
    Ok(w)
}

fn write_correlation_id(w: &mut JsonWriter, id: &CorrelationId) -> Result<(), RlvrError> {
    match id {
        CorrelationId::Str(s) => w.write_str(s),
        CorrelationId::U64(n) => w.write_u64(*n),
    }
}

fn write_protocol_error(w: &mut JsonWriter, err: &ProtocolError) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "kind")?;
    w.write_str(err.kind)?;
    w.write_key(&mut first, "message")?;
    w.write_str(&err.message)?;
    w.push_char('}')
}

fn format_error_response(corr_id: Option<&CorrelationId>, err: &ProtocolError) -> String {
    let res = (|| -> Result<String, RlvrError> {
        let mut w = JsonWriter::new(192)?;
        w.push_char('{')?;
        let mut first = true;
        w.write_key(&mut first, "ok")?;
        w.write_bool(false)?;
        if let Some(id) = corr_id {
            w.write_key(&mut first, "id")?;
            write_correlation_id(&mut w, id)?;
        }
        w.write_key(&mut first, "error")?;
        write_protocol_error(&mut w, err)?;
        w.push_char('}')?;
        Ok(w.finish())
    })();
    res.unwrap_or_else(|_| FALLBACK_ALLOC_ERROR.to_owned())
}

fn write_task_info(w: &mut JsonWriter, task: &super::TaskSpec) -> Result<(), RlvrError> {
    let fschema = feature_schema(task.kind);
    let aspec = action_space_spec(task)?;
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "kind")?;
    w.write_str(task_kind_str(task.kind))?;
    w.write_key(&mut first, "difficulty")?;
    w.write_str(difficulty_str(task.difficulty))?;
    w.write_key(&mut first, "budget_credits")?;
    w.write_u64(task.budget_credits)?;
    w.write_key(&mut first, "max_steps")?;
    w.write_u64(u64::from(task.max_steps))?;
    w.write_key(&mut first, "feature_dim")?;
    w.write_u64(fschema.dim as u64)?;
    w.write_key(&mut first, "action_dim")?;
    w.write_u64(aspec.dim as u64)?;
    w.write_key(&mut first, "goal")?;
    write_task_goal(w, &task.goal)?;
    w.push_char('}')
}

fn write_task_goal(w: &mut JsonWriter, goal: &TaskGoal) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    match goal {
        TaskGoal::AdaptiveWhistler {
            horizon_time,
            max_step_temporal_error,
            max_timestep,
            background_k,
        } => {
            w.write_key(&mut first, "horizon_time")?;
            w.write_f64(*horizon_time)?;
            w.write_key(&mut first, "max_step_temporal_error")?;
            w.write_f64(*max_step_temporal_error)?;
            w.write_key(&mut first, "max_timestep")?;
            w.write_f64(*max_timestep)?;
            w.write_key(&mut first, "background_k")?;
            w.write_f64(*background_k)?;
        }
        TaskGoal::ResistiveControl {
            horizon_time,
            target_energy_lo,
            target_energy_hi,
            max_emf_amplitude,
            max_timestep,
            max_current_density_limit,
            min_coercivity_margin,
        } => {
            w.write_key(&mut first, "horizon_time")?;
            w.write_f64(*horizon_time)?;
            w.write_key(&mut first, "target_energy_lo")?;
            w.write_f64(*target_energy_lo)?;
            w.write_key(&mut first, "target_energy_hi")?;
            w.write_f64(*target_energy_hi)?;
            w.write_key(&mut first, "max_emf_amplitude")?;
            w.write_f64(*max_emf_amplitude)?;
            w.write_key(&mut first, "max_timestep")?;
            w.write_f64(*max_timestep)?;
            w.write_key(&mut first, "max_current_density_limit")?;
            w.write_f64(*max_current_density_limit)?;
            w.write_key(&mut first, "min_coercivity_margin")?;
            w.write_f64(*min_coercivity_margin)?;
        }
        TaskGoal::BranchWitnessSynthesis {
            step_duration,
            target_error_wb,
        } => {
            w.write_key(&mut first, "step_duration")?;
            w.write_f64(*step_duration)?;
            w.write_key(&mut first, "target_error_wb")?;
            w.write_f64(*target_error_wb)?;
        }
        TaskGoal::MaterialWaveDesign {
            target_reciprocal,
            reference,
            horizon_steps,
            max_wave_error,
            max_accumulated_defect,
            hall_coeff_bounds,
            timestep_bounds,
            ..
        } => {
            w.write_key(&mut first, "target_reciprocal")?;
            w.push_char('[')?;
            for (i, &r) in target_reciprocal.iter().enumerate() {
                if i > 0 {
                    w.push_char(',')?;
                }
                w.write_u64(u64::from(r))?;
            }
            w.push_char(']')?;
            w.write_key(&mut first, "wave_graph")?;
            w.write_str(match reference.graph {
                WaveGraph::Raw => "raw",
                WaveGraph::Corrected => "corrected",
            })?;
            w.write_key(&mut first, "horizon_steps")?;
            w.write_u64(u64::from(*horizon_steps))?;
            w.write_key(&mut first, "max_wave_error")?;
            w.write_f64(*max_wave_error)?;
            w.write_key(&mut first, "max_accumulated_defect")?;
            w.write_f64(*max_accumulated_defect)?;
            w.write_key(&mut first, "hall_coeff_bounds")?;
            w.write_f64_slice(hall_coeff_bounds)?;
            w.write_key(&mut first, "timestep_bounds")?;
            w.write_f64_slice(timestep_bounds)?;
        }
        TaskGoal::StokesShearControl {
            horizon_time,
            target_kinetic_lo,
            target_kinetic_hi,
            min_ohmic_heat,
            max_cell_ohmic_heat,
            max_induction_tesla,
            max_timestep,
            midpoint_current_exponent,
        } => {
            w.write_key(&mut first, "horizon_time")?;
            w.write_f64(*horizon_time)?;
            w.write_key(&mut first, "target_kinetic_lo")?;
            w.write_f64(*target_kinetic_lo)?;
            w.write_key(&mut first, "target_kinetic_hi")?;
            w.write_f64(*target_kinetic_hi)?;
            w.write_key(&mut first, "min_ohmic_heat")?;
            w.write_f64(*min_ohmic_heat)?;
            w.write_key(&mut first, "max_cell_ohmic_heat")?;
            w.write_f64(*max_cell_ohmic_heat)?;
            w.write_key(&mut first, "max_induction_tesla")?;
            w.write_f64(*max_induction_tesla)?;
            w.write_key(&mut first, "max_timestep")?;
            w.write_f64(*max_timestep)?;
            w.write_key(&mut first, "midpoint_current_exponent")?;
            match midpoint_current_exponent {
                Some(exp) => w.write_i64(i64::from(*exp))?,
                None => w.write_null()?,
            }
        }
    }
    w.push_char('}')
}

fn parse_correlation_id(val: &JsonValue<'_>) -> Result<CorrelationId, ProtocolError> {
    match val {
        JsonValue::String(s) => {
            if s.len() > MAX_CORRELATION_ID_BYTES {
                return Err(ProtocolError::new(
                    "invalid_json",
                    "correlation id string exceeds limit",
                ));
            }
            Ok(CorrelationId::Str(s.clone()))
        }
        JsonValue::Number(_) => Ok(CorrelationId::U64(expect_u64(val)?)),
        _ => Err(ProtocolError::new(
            "invalid_json",
            "correlation id must be a string or non-negative integer",
        )),
    }
}

fn parse_u64_or_decimal_str(val: &JsonValue<'_>) -> Result<u64, ProtocolError> {
    match val {
        JsonValue::Number(_) => Ok(expect_u64(val)?),
        JsonValue::String(s) => {
            if s.is_empty()
                || !s.bytes().all(|b| b.is_ascii_digit())
                || (s.len() > 1 && s.starts_with('0'))
            {
                return Err(ProtocolError::new(
                    "invalid_json",
                    "decimal string seed must be a canonical base-10 integer",
                ));
            }
            s.parse::<u64>()
                .map_err(|_| ProtocolError::new("invalid_json", "u64 seed string out of range"))
        }
        _ => Err(ProtocolError::new(
            "invalid_json",
            "expected u64 integer or decimal digit string",
        )),
    }
}

fn parse_task_kind(s: &str) -> Result<TaskKind, ProtocolError> {
    match s {
        "adaptive_whistler" => Ok(TaskKind::AdaptiveWhistler),
        "resistive_control" => Ok(TaskKind::ResistiveControl),
        "branch_witness_synthesis" => Ok(TaskKind::BranchWitnessSynthesis),
        "material_wave_design" => Ok(TaskKind::MaterialWaveDesign),
        "stokes_shear_control" => Ok(TaskKind::StokesShearControl),
        _ => Err(ProtocolError::new("invalid_json", "unknown task kind")),
    }
}

fn parse_difficulty(s: &str) -> Result<Difficulty, ProtocolError> {
    match s {
        "easy" => Ok(Difficulty::Easy),
        "medium" => Ok(Difficulty::Medium),
        "hard" => Ok(Difficulty::Hard),
        _ => Err(ProtocolError::new("invalid_json", "unknown difficulty")),
    }
}

fn parse_eval_split(s: &str) -> Result<EvalSplit, ProtocolError> {
    match s {
        "train" => Ok(EvalSplit::Train),
        "validation" => Ok(EvalSplit::Validation),
        "test" => Ok(EvalSplit::Test),
        _ => Err(ProtocolError::new("invalid_json", "unknown eval split")),
    }
}

fn parse_baseline_policy(s: &str) -> Result<BaselinePolicy, ProtocolError> {
    match s {
        "zero_control" => Ok(BaselinePolicy::ZeroControl),
        "heuristic_closed_loop" => Ok(BaselinePolicy::HeuristicClosedLoop),
        _ => Err(ProtocolError::new(
            "invalid_json",
            "unknown baseline policy (expected 'zero_control' or 'heuristic_closed_loop')",
        )),
    }
}

fn write_curriculum_transition(
    w: &mut JsonWriter,
    trans: CurriculumTransition,
) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    match trans {
        CurriculumTransition::Unchanged(diff) => {
            w.write_key(&mut first, "kind")?;
            w.write_str("unchanged")?;
            w.write_key(&mut first, "difficulty")?;
            w.write_str(difficulty_str(diff))?;
        }
        CurriculumTransition::Promoted { from, to } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("promoted")?;
            w.write_key(&mut first, "from")?;
            w.write_str(difficulty_str(from))?;
            w.write_key(&mut first, "to")?;
            w.write_str(difficulty_str(to))?;
        }
        CurriculumTransition::Demoted { from, to } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("demoted")?;
            w.write_key(&mut first, "from")?;
            w.write_str(difficulty_str(from))?;
            w.write_key(&mut first, "to")?;
            w.write_str(difficulty_str(to))?;
        }
        CurriculumTransition::StaleIgnored {
            episode_difficulty,
            active_difficulty,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("stale_ignored")?;
            w.write_key(&mut first, "episode_difficulty")?;
            w.write_str(difficulty_str(episode_difficulty))?;
            w.write_key(&mut first, "active_difficulty")?;
            w.write_str(difficulty_str(active_difficulty))?;
        }
    }
    w.push_char('}')
}

fn parse_f64_vec(val: &JsonValue<'_>) -> Result<Vec<f64>, ProtocolError> {
    let arr = expect_array(val)?;
    let mut out = Vec::new();
    out.try_reserve_exact(arr.len())
        .map_err(|_| RlvrError::Allocation)?;
    for item in arr {
        out.push(expect_f64(item)?);
    }
    Ok(out)
}

fn encode_hex(bytes: &[u8]) -> Result<String, RlvrError> {
    let hex_len = bytes.len().checked_mul(2).ok_or(RlvrError::Allocation)?;
    let mut out = String::new();
    out.try_reserve_exact(hex_len)
        .map_err(|_| RlvrError::Allocation)?;
    for &b in bytes {
        let _ = write!(&mut out, "{b:02x}");
    }
    Ok(out)
}

fn decode_hex(hex: &str) -> Result<Vec<u8>, ProtocolError> {
    if hex.len() > MAX_TRANSCRIPT_HEX_BYTES {
        return Err(ProtocolError::new(
            "invalid_transcript",
            "transcript_hex exceeds maximum byte limit",
        ));
    }
    let bytes = hex.as_bytes();
    if !bytes.len().is_multiple_of(2) {
        return Err(ProtocolError::new(
            "invalid_transcript",
            "transcript_hex must have even length",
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

fn hex_nibble(b: u8) -> Result<u8, ProtocolError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(ProtocolError::new(
            "invalid_transcript",
            "non-hex character in transcript_hex",
        )),
    }
}
