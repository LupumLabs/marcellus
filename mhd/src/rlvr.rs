//! Seeded Reinforcement Learning with Verifiable Rewards (RLVR) environment.
//!
//! This module turns `mhd`'s Hall-CT and periodic Stokes-MHD solvers, numerical certificates,
//! and exact work-credit metering directly into a self-contained RLVR environment with five
//! verifiable task families:
//!
//! 1. [`TaskKind::AdaptiveWhistler`]: adaptive pure-Hall time-stepping and solver
//!    selection gated pre-commit by [`crate::hall_ct::PreparedHallStep::certify_temporal`]
//!    and [`crate::hall_ct::PreparedHallStep::certify_frozen`].
//! 2. [`TaskKind::ResistiveControl`]: closed-loop active resistive Hall control via
//!    bounded sinusoidal [`CoilDrive`] modes gated pre-commit by
//!    [`crate::hall_ct::PreparedHallStep::certify_resistive_coercivity`] and a
//!    limit on the outward-rounded peak current density. Time accuracy is not certified.
//! 3. [`TaskKind::BranchWitnessSynthesis`]: continuation slab-partition witness synthesis
//!    verified by the Tier-1 [`crate::hall_ct::certify::certify_midpoint_branch`] bridge.
//! 4. [`TaskKind::MaterialWaveDesign`]: periodic layered Hall-coefficient inverse design
//!    verified by multi-step [`crate::hall_ct::certify::wave::WaveRun`] certificates.
//! 5. [`TaskKind::StokesShearControl`]: closed-loop 3D periodic Stokes-MHD shear braking
//!    and Ohmic heating control via per-step 3-axis imposed induction, verified by a
//!    `BigInt` energy balance within the joule limit, a limit on each cell's heat in
//!    a single step, and optional Tier-1 [`crate::signed_current_replay::midpoint::MidpointModel`] binding.
//!    The kinetic energy target allows for the time error and solver residual of every step.
//!
//! The environment is not extracted or proved in Lean. Its gates trust the native
//! stencils and outward rounding.
//!
//! Soundness and certificate gates ([`GateReport`]) are strictly separated from
//! continuous task metrics ([`ObjectiveScore`]). An episode on a seeded task that was
//! not cancelled and has finite action values can be exported as a canonical SHA-256
//! [`Transcript`] and re-verified via [`replay_and_verify`]. Episodes on a custom
//! [`TaskSpec`] cannot be replayed this way.
//!
//! # Replay scope
//!
//! The Hall families replay bit for bit on every platform, including observations, feature
//! vectors, margins, reported error bounds and digests. They use only operations that
//! IEEE 754 defines exactly. 32-bit x86 without SSE2 rounds twice, so the crate does not
//! build there.
//!
//! [`TaskKind::StokesShearControl`] also depends on the platform sine and on RustFFT
//! through Navier. Its low bits are not guaranteed to match on another build, operating
//! system or CPU. [`audit_rollout_dataset_parallel`] compares claimed verdicts without a
//! tolerance, so audit Stokes records on the platform that wrote them.
//!
//! # Example
//!
//! ```
//! use mhd::rlvr::{
//!     Action, Difficulty, RlvrEnv, SolverProposal, TaskKind, VerdictKind, replay_and_verify,
//! };
//!
//! let mut env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 7)?;
//! loop {
//!     let outcome = env.step(Action::AdaptiveStep {
//!         timestep: 0.01,
//!         solver: SolverProposal::Newton { krylov_dim: 4 },
//!         relaxation: 1.0,
//!     })?;
//!     assert_eq!(outcome.verdict, VerdictKind::Certified);
//!     if outcome.done {
//!         break;
//!     }
//! }
//! let verdict = env.verdict();
//! assert!(verdict.verified);
//!
//! let bytes = env.transcript()?.encode_bytes()?;
//! let decoded = mhd::rlvr::Transcript::decode_bytes(&bytes)?;
//! assert_eq!(replay_and_verify(&decoded)?, verdict);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

mod action;
mod baselines;
mod curriculum;
mod dataset;
mod env;
mod features;
mod json;
mod protocol;
mod reward;
mod stokes;
mod suite;
mod task;
mod time_error;
mod transcript;
mod vec_env;
mod verdict;

#[cfg(test)]
mod tests;

pub use action::{
    Action, CoilDrive, MAX_BRANCH_SLABS, MAX_COIL_DRIVES, MAX_DESIGN_CELLS, MAX_TRANSCRIPT_ACTIONS,
    SolverProposal,
};
pub use baselines::BaselinePolicy;
pub use curriculum::{
    CurriculumConfig, CurriculumScheduler, CurriculumTransition, FamilyCurriculumStatus,
    MAX_CURRICULUM_WINDOW,
};
pub use dataset::{
    DATASET_SCHEMA_VERSION, DatasetAuditError, DatasetAuditReport, MAX_DATASET_LINE_BYTES,
    MAX_DATASET_RECORDS, RolloutRecord, SplitOrigin, audit_and_rank_verified,
    audit_rollout_dataset_parallel,
};
pub use env::{MAX_OBS_MODES, RlvrCancelToken, RlvrEnv};
pub use features::{
    ActionSpaceSpec, FEATURE_DOMINANT_MODES, FEATURE_SHELL_COUNT, FeatureSchema,
    HALL_CT_FEATURE_DIM, STOKES_FEATURE_DIM, action_space_spec, decode_normalized_action,
    feature_schema,
};
pub use json::{MAX_JSON_BYTES, MAX_JSON_DEPTH};
pub use protocol::{
    MAX_PROTOCOL_LINE_BYTES, MAX_SESSION_BENCHMARK_EPISODES, MAX_SESSION_CURRICULA,
    MAX_SESSION_ENVS, PROTOCOL_VERSION, RlvrSession,
};
pub use reward::{
    AdvantageMode, GroupScoreSummary, MAX_REWARD_GROUP_SIZE, MAX_UNVERIFIED_SHAPING_REWARD,
    RewardScheme, pass_at_k, rank_verified_indices, score_episode, score_group,
    score_group_with_budgets, score_step,
};
pub use suite::{
    BenchmarkSuite, EpisodeSummary, EvalSplit, FamilyComparison, FamilyReport, MAX_SUITE_EPISODES,
    PolicyComparisonReport, SuiteReport, SuiteTaskSpec, compare_suite_reports, derive_split_seed,
};
pub use task::{Difficulty, TaskGoal, TaskKind, TaskPhysics, TaskSpec};
pub use transcript::{
    BatchVerificationItem, BatchVerificationReport, MAX_TRANSCRIPT_BYTES, Transcript,
    replay_and_verify, replay_and_verify_parallel,
};
pub use vec_env::{MAX_VEC_ENVS, VecEnv};
pub use verdict::{
    CertificateRecord, EpisodeVerdict, GateReport, ObjectiveScore, Observation, ObservationPayload,
    RefusalReason, StepOutcome, StokesObservation, TranscriptDigest, VerdictKind,
};

use crate::hall_ct::HallCtError;

/// Failure constructing an RLVR task, environment, batch, or canonical transcript.
#[derive(Debug, thiserror::Error)]
pub enum RlvrError {
    /// Fallible buffer allocation failed.
    #[error("RLVR allocation failed")]
    Allocation,
    /// Task specification violated internal consistency invariants.
    #[error("invalid RLVR task specification")]
    InvalidTask,
    /// Underlying Hall-CT model or state validation failed.
    #[error("Hall-CT runtime error: {0}")]
    HallCt(#[from] HallCtError),
    /// Underlying periodic Stokes-MHD model or state validation failed.
    #[error("periodic Stokes-MHD runtime error: {0}")]
    PeriodicMhd(#[from] crate::Error),
    /// Transcript reached [`MAX_TRANSCRIPT_ACTIONS`] recorded actions.
    #[error("RLVR episode transcript reached maximum action capacity")]
    TranscriptFull,
    /// Action nested vector exceeded hard resource caps before retention or hashing.
    #[error("RLVR action nested payload exceeds hard resource cap")]
    ActionTooLarge,
    /// Episode was terminated by asynchronous cancellation and cannot be exported as a replayable transcript.
    #[error("cancelled RLVR episode cannot be exported as a deterministic transcript")]
    CancelledTranscript,
    /// Encoded transcript bytes were malformed, truncated, or violated trust-boundary caps.
    #[error("invalid RLVR transcript: {0}")]
    InvalidTranscript(&'static str),
    /// JSON serialization or strict schema parsing failed.
    #[error("invalid RLVR JSON: {0}")]
    InvalidJson(&'static str),
    /// Normalized continuous action vector violated length, finiteness, or `[-1.0, 1.0]` bounds.
    #[error("invalid normalized RLVR action vector: {0}")]
    InvalidActionVector(&'static str),
    /// Transcript SHA-256 digest did not match the reconstructed task and action sequence.
    #[error("RLVR transcript digest mismatch: expected {expected}, received {actual}")]
    DigestMismatch {
        /// Digest computed from `(task, initial_state, actions)`.
        expected: TranscriptDigest,
        /// Digest embedded in the supplied transcript.
        actual: TranscriptDigest,
    },
    /// Requested `VecEnv`, reward group, or transcript batch size was zero or exceeded its cap.
    #[error("invalid RLVR batch size {count} (expected 1..={max})")]
    BatchSize {
        /// Requested batch element count.
        count: usize,
        /// Maximum admitted count for the operation.
        max: usize,
    },
    /// Action batch length did not match the number of environments in `VecEnv`.
    #[error("VecEnv action batch length mismatch: expected {expected}, received {actual}")]
    BatchMismatch {
        /// Number of environments in the batch.
        expected: usize,
        /// Supplied action count.
        actual: usize,
    },
    /// A parallel worker panicked while executing a `VecEnv` batch, `BenchmarkSuite` chunk, or transcript batch.
    #[error("parallel RLVR worker panicked during execution")]
    WorkerPanicked,
}

/// Maximum worker threads spawned for any parallel RLVR batch operation.
const MAX_PARALLEL_WORKERS: usize = 64;

/// Clamp caller-requested thread count to available host parallelism and batch size.
fn effective_worker_count(max_threads: usize, work_items: usize) -> usize {
    let host_cap = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(MAX_PARALLEL_WORKERS);
    max_threads.clamp(1, work_items.min(host_cap).max(1))
}
