//! Verifiable RLVR environments, procedural task generators, exact work-metered
//! graders, and parallel batch verifiers for Navier.
//!
//! All verification state transitions route through [`hce::Owner`] and
//! [`hce::WorkMeter`], bind every accepted receipt to a task's
//! [`hce::CanonicalId`] (an `action` bracket to that of its model),
//! and keep reward shaping cleanly separated in [`grader`].
#![forbid(unsafe_code)]

#[cfg(feature = "certificates")]
pub mod action;
#[cfg(feature = "certificates")]
pub mod barrier;
mod episode;
pub mod film;
pub mod grader;
#[cfg(feature = "certificates")]
pub mod observation;
pub mod protocol;
#[cfg(feature = "certificates")]
pub mod residue_sign;
#[cfg(feature = "certificates")]
pub mod unit_sign;

#[cfg(feature = "certificates")]
pub use action::{
    ACTION_TASK_ID_TAG, ActionBatchItem, ActionBatchResult, ActionBenchmarkKind, ActionEnv,
    ActionGapGrader, ActionGradedOutcome, ActionGraderError, ActionObservation,
    ActionReferenceError, ActionStep, ActionStepCertified, ActionStepRefusal, ActionTask,
    ActionTaskError, ActionVerdict, DEFAULT_ACTION_BUDGET, GeneratedActionTask,
    MAX_ACTION_TASK_ID_BYTES, evaluate_action_batch, generate_action_task,
    reference_action_certificates,
};
#[cfg(feature = "certificates")]
pub use barrier::{
    BARRIER_MAX_BOXES_PER_EVAL, BARRIER_MAX_OPS_PER_EVAL, BARRIER_TASK_ID_TAG, BarrierAction,
    BarrierBatchItem, BarrierBatchResult, BarrierEnv, BarrierEnvConfig, BarrierGradedOutcome,
    BarrierGraderError, BarrierObservation, BarrierProbe, BarrierRefusal, BarrierStepCertified,
    BarrierTask, BarrierTaskError, BarrierTaskFamily, BarrierVerdict, BarrierWidthGrader,
    CertifiedBarrierInterval, DEFAULT_BARRIER_BUDGET, GeneratedBarrierTask,
    MAX_BARRIER_TASK_ID_BYTES, evaluate_barrier_batch, evaluate_barrier_batch_with_config,
    generate_barrier_task,
};
pub use film::{
    DEFAULT_FILM_BUDGET, FILM_TASK_ID_TAG, FilmAction, FilmBatchItem, FilmBatchResult,
    FilmDropObservation, FilmEnv, FilmEnvConfig, FilmGoal, FilmGoalReceipt, FilmHorizonMissed,
    FilmObservation, FilmProgress, FilmStepRefusal, FilmTask, FilmTaskError, FilmTickSummary,
    FilmVerdict, GeneratedFilmTask, MAX_FILM_TASK_ID_BYTES, evaluate_film_batch,
    generate_film_task,
};
pub use grader::{
    BinaryVerdictGrader, GradedOutcome, GraderError, TaskBoundReceipt, normalized_work_ratio,
};
#[cfg(feature = "certificates")]
pub use observation::{
    DEFAULT_OBSERVATION_BUDGET, GeneratedObservationTask, MAX_OBSERVATION_TASK_ID_BYTES,
    OBSERVATION_MAX_EDGES, OBSERVATION_MAX_ENTRY, OBSERVATION_MAX_GENERATORS,
    OBSERVATION_MAX_PERIOD, OBSERVATION_MAX_REPLAY_TERMS, OBSERVATION_MAX_STATES,
    OBSERVATION_TASK_ID_TAG, ObservationAction, ObservationBatchItem, ObservationEnv,
    ObservationEnvView, ObservationReceipt, ObservationRefusal, ObservationTask,
    ObservationTaskError, ObservationVerdict, generate_observation_task,
    reference_observation_action, verify_observation_batch,
};
pub use protocol::{
    DatasetSplit, Difficulty, Environment, EnvironmentDomain, EpisodeStatus, ReplaySummary,
    SplitMix64, SplitSeedError, StepOutcome, WORKER_STACK_BYTES, eval_batch_parallel,
    replay_episode, run_on_worker_stack, split_seed, try_split_seed,
};
#[cfg(feature = "certificates")]
pub use residue_sign::{
    DEFAULT_RESIDUE_SIGN_BUDGET, GeneratedResidueSignTask, MAX_RESIDUE_SIGN_TASK_ID_BYTES,
    RESIDUE_SIGN_TASK_ID_TAG, ResidueSignAction, ResidueSignBatchItem, ResidueSignEnv,
    ResidueSignObservation, ResidueSignReceipt, ResidueSignRefusal, ResidueSignTask,
    ResidueSignTaskError, ResidueSignVerdict, generate_residue_sign_task,
    verify_residue_sign_batch,
};
#[cfg(feature = "certificates")]
pub use unit_sign::{
    DEFAULT_UNIT_SIGN_BUDGET, GeneratedUnitSignTask, MAX_UNIT_SIGN_TASK_ID_BYTES,
    UNIT_SIGN_TASK_ID_TAG, UnitSignAction, UnitSignBatchItem, UnitSignEnv, UnitSignEnvConfig,
    UnitSignObservation, UnitSignProofMethod, UnitSignProofReceipt, UnitSignRefusalReason,
    UnitSignRefutationReceipt, UnitSignRefutationWitness, UnitSignTask, UnitSignTaskError,
    UnitSignTaskFamily, UnitSignVerdict, UnitSquareTermInput, generate_unit_sign_task,
    generate_unit_sign_task_in_family, reference_unit_sign_action, verify_unit_sign_batch,
};

/// Compiles and runs the README's example.
#[cfg(all(doctest, feature = "certificates"))]
#[doc = include_str!("../README.md")]
struct Readme;
