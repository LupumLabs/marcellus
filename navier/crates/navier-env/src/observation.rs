//! Verifiable RLVR environment for `navier::observation_certificates` exact
//! stationary Markov-chain variance-rate certification.
//!
//! Each episode fixes a validated finite [`StationaryLaw`] together with a
//! nonzero, zero-mean rational readout residual `r` bound to a canonical
//! [`navier_core::CanonicalId`]. The policy submits a positive `witness_scale`
//! along with forward/adjoint Poisson potentials `(primal, dual)` and a conic
//! block orbit (`BlockWitness`). The residual fed to the kernel is always
//! derived from the immutable task so a policy cannot forge or perturb `r`.

use std::convert::Infallible;
use std::io;
use std::sync::Arc;

use navier::observation_certificates::{
    BlockWitness, Edge, PoissonWitness, Refusal as KernelRefusal, StationaryLaw,
};
use navier_core::{
    BudgetExceeded, CanonicalId, FrameError, FrameWriter, Owner, OwnerCounters, PrepareError,
    Verdict, WorkBudget, WorkUsage,
};
use thiserror::Error;

use crate::protocol::{
    Difficulty, Environment, EpisodeStatus, SplitMix64, StepOutcome, eval_batch_parallel,
};

/// Domain separator for canonical `ObservationTask` identities.
pub const OBSERVATION_TASK_ID_TAG: &str = "navier-env.observation.task.v1";

/// Maximum framed byte length for canonical `ObservationTask` identities.
pub const MAX_OBSERVATION_TASK_ID_BYTES: usize = 512 * 1024;

/// Default work budget for one interactive [`ObservationEnv`] episode.
pub const DEFAULT_OBSERVATION_BUDGET: WorkBudget = WorkBudget::new(1_000_000, 10_000, 32);

/// Maximum number of states admitted by `navier::observation_certificates`.
pub const OBSERVATION_MAX_STATES: usize = 128;
/// Maximum number of sparse transition edges admitted by `navier::observation_certificates`.
pub const OBSERVATION_MAX_EDGES: usize = 8192;
/// Maximum prefix entry horizon admitted by `navier::observation_certificates`.
pub const OBSERVATION_MAX_ENTRY: usize = 128;
/// Maximum block period admitted by `navier::observation_certificates`.
pub const OBSERVATION_MAX_PERIOD: usize = 128;
/// Maximum number of cone generators admitted by `navier::observation_certificates`.
pub const OBSERVATION_MAX_GENERATORS: usize = 32;
/// Aggregate replay term cap mirrored from `navier::observation_certificates`.
pub const OBSERVATION_MAX_REPLAY_TERMS: usize = 262_144;

/// Errors constructing an [`ObservationTask`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ObservationTaskError {
    /// Stationary law validation failed in `StationaryLaw::new`.
    #[error("invalid stationary law: {0}")]
    InvalidLaw(KernelRefusal),
    /// Residual length must equal the number of states.
    #[error("residual length must match the number of states")]
    ResidualLength,
    /// Residual denominator must be strictly positive.
    #[error("residual denominator must be positive")]
    NonPositiveResidualDenominator,
    /// Residual must be nonzero so the variance certification problem is nontrivial.
    #[error("residual must contain at least one nonzero entry")]
    ZeroResidual,
    /// Residual is not zero-mean under the stationary masses (`sum_s mass[s] * r[s] != 0`).
    #[error("residual must have zero stationary mean")]
    NonZeroMean,
    /// Checked `i128` arithmetic overflowed while validating the stationary mean.
    #[error("arithmetic overflow validating residual mean")]
    ArithmeticOverflow,
    /// Canonical task framing failed.
    #[error("failed to frame canonical observation task identity: {0}")]
    Frame(#[from] FrameError),
}

/// Immutable, validated, canonically identified stationary Markov-chain variance task.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservationTask {
    transition_denominator: i128,
    masses: Vec<i128>,
    mass_sum: i128,
    edges: Vec<Edge>,
    residual: Vec<i128>,
    residual_denominator: i128,
    task_id: CanonicalId,
}

impl ObservationTask {
    /// Validates the stationary Markov law and zero-mean residual, computing a
    /// canonical task identity.
    pub fn new(
        transition_denominator: i128,
        masses: Vec<i128>,
        edges: Vec<Edge>,
        residual: Vec<i128>,
        residual_denominator: i128,
    ) -> Result<Self, ObservationTaskError> {
        let law = StationaryLaw::new(transition_denominator, &masses, &edges)
            .map_err(ObservationTaskError::InvalidLaw)?;
        let (_, mass_sum) = law.stationary_masses();

        if residual.len() != masses.len() {
            return Err(ObservationTaskError::ResidualLength);
        }
        if residual_denominator <= 0 {
            return Err(ObservationTaskError::NonPositiveResidualDenominator);
        }
        if residual.iter().all(|&r| r == 0) {
            return Err(ObservationTaskError::ZeroResidual);
        }
        let weighted_mean = masses
            .iter()
            .zip(&residual)
            .try_fold(0i128, |acc, (&m, &r)| {
                m.checked_mul(r).and_then(|p| acc.checked_add(p))
            })
            .ok_or(ObservationTaskError::ArithmeticOverflow)?;
        if weighted_mean != 0 {
            return Err(ObservationTaskError::NonZeroMean);
        }

        let task_id = frame_task_id(
            transition_denominator,
            &masses,
            &edges,
            &residual,
            residual_denominator,
        )?;
        Ok(Self {
            transition_denominator,
            masses,
            mass_sum,
            edges,
            residual,
            residual_denominator,
            task_id,
        })
    }

    /// Common positive denominator of the transition numerators.
    pub const fn transition_denominator(&self) -> i128 {
        self.transition_denominator
    }

    /// Positive integer stationary masses (normalized by [`Self::mass_sum`]).
    pub fn masses(&self) -> &[i128] {
        &self.masses
    }

    /// Checked sum of [`Self::masses`].
    pub const fn mass_sum(&self) -> i128 {
        self.mass_sum
    }

    /// Canonical sparse transition edges in strictly increasing `(source, target)` order.
    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }

    /// Zero-mean readout residual numerators in state order.
    pub fn residual(&self) -> &[i128] {
        &self.residual
    }

    /// Positive denominator shared by [`Self::residual`].
    pub const fn residual_denominator(&self) -> i128 {
        self.residual_denominator
    }

    /// Number of states in the Markov chain.
    pub fn state_count(&self) -> usize {
        self.masses.len()
    }

    /// Canonical byte identity binding the law and residual.
    pub const fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }
}

fn write_i128(writer: &mut FrameWriter, value: i128) -> Result<(), FrameError> {
    writer.write_u64(value as u64)?;
    writer.write_u64((value >> 64) as u64)?;
    Ok(())
}

fn frame_task_id(
    transition_denominator: i128,
    masses: &[i128],
    edges: &[Edge],
    residual: &[i128],
    residual_denominator: i128,
) -> Result<CanonicalId, FrameError> {
    let mut writer = FrameWriter::new(OBSERVATION_TASK_ID_TAG, MAX_OBSERVATION_TASK_ID_BYTES)?;
    write_i128(&mut writer, transition_denominator)?;
    writer.write_u64(masses.len() as u64)?;
    for &m in masses {
        write_i128(&mut writer, m)?;
    }
    writer.write_u64(edges.len() as u64)?;
    for edge in edges {
        writer.write_u64(edge.source as u64)?;
        writer.write_u64(edge.target as u64)?;
        write_i128(&mut writer, edge.weight)?;
    }
    writer.write_u64(residual.len() as u64)?;
    for &r in residual {
        write_i128(&mut writer, r)?;
    }
    write_i128(&mut writer, residual_denominator)?;
    Ok(writer.finish())
}

/// Policy action submitting a Poisson + conic block witness for [`ObservationEnv`].
///
/// The residual checked by the kernel is derived as
/// `task.residual[i] * witness_scale` over `task.residual_denominator * witness_scale`,
/// so policies cannot alter the assigned residual.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservationAction {
    /// Positive integer multiplier scaling the task's residual denominator to
    /// match the denominator of `primal`, `dual`, `prefix`, and `trajectories`.
    pub witness_scale: i128,
    /// Forward Poisson potential numerators in state order.
    pub primal: Vec<i128>,
    /// Weighted adjoint Poisson potential numerators in state order.
    pub dual: Vec<i128>,
    /// Horizon at which the reached vector enters the invariant cone.
    pub entry_time: usize,
    /// Positive period of the checked conic block.
    pub period: usize,
    /// Prefix state vectors in horizon order (`(entry_time + 1) * states`).
    pub prefix: Vec<i128>,
    /// Generator orbit vectors in generator, step, then state order
    /// (`generators * (period + 1) * states`).
    pub trajectories: Vec<i128>,
    /// Homogeneous coordinate of each cone generator (`generators`).
    pub heights: Vec<i128>,
    /// Positive denominator of `entry_weights` and `block_weights`.
    pub coefficient_denominator: i128,
    /// Nonnegative conic combination weights for cone entry (`generators`).
    pub entry_weights: Vec<i128>,
    /// Nonnegative conic combination weights for block images (`generators * generators`).
    pub block_weights: Vec<i128>,
}

/// Unforgeable receipt proving `Var(S_n) / n <= rate` for every `n > 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservationReceipt {
    task_id: CanonicalId,
    variance_rate_numerator: i128,
    mass_sum: i128,
    coordinate_denominator: i128,
    entry_time: usize,
    period: usize,
    generators: usize,
}

impl ObservationReceipt {
    /// Canonical identity of the settled task.
    pub const fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }

    /// Exact variance rate parts `(rate_numerator, mass_sum, coordinate_denominator)`.
    ///
    /// The certified limiting variance rate is
    /// `rate_numerator / (mass_sum * coordinate_denominator^2)`.
    pub const fn variance_rate_parts(&self) -> (i128, i128, i128) {
        (
            self.variance_rate_numerator,
            self.mass_sum,
            self.coordinate_denominator,
        )
    }

    /// Certified cone entry horizon.
    pub const fn entry_time(&self) -> usize {
        self.entry_time
    }

    /// Certified block period.
    pub const fn period(&self) -> usize {
        self.period
    }

    /// Number of generators in the certified invariant cone.
    pub const fn generators(&self) -> usize {
        self.generators
    }
}

/// Structured refusal reasons for one [`ObservationEnv`] step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum ObservationRefusal {
    /// Episode already settled or exhausted its action budget.
    #[error("episode is already closed")]
    EpisodeClosed,
    /// Work budget exceeded prior to invoking the kernel.
    #[error("work budget exceeded: {0}")]
    Budget(#[from] BudgetExceeded),
    /// `witness_scale <= 0` or scaling the task residual overflowed `i128`.
    #[error("invalid witness_scale: must be positive without overflowing residual scaling")]
    InvalidScale,
    /// Pinpoint refusal returned by `StationaryLaw::check_equality`.
    #[error("observation certificate refused: {0}")]
    Kernel(KernelRefusal),
}

/// Verification verdict emitted by [`ObservationEnv::step`].
pub type ObservationVerdict =
    Verdict<ObservationReceipt, Infallible, Infallible, ObservationRefusal>;

/// Structured observation visible to a policy without spending work.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservationEnvView {
    /// Canonical task identity.
    pub task_id: CanonicalId,
    /// Number of states in the Markov chain.
    pub state_count: usize,
    /// Number of sparse transition edges.
    pub edge_count: usize,
    /// Current lifecycle status.
    pub status: EpisodeStatus,
    /// Total preparation attempts so far.
    pub attempts: u64,
    /// Certified variance rate parts `(numerator, mass_sum, coord_den)`, once settled.
    pub settled_rate_parts: Option<(i128, i128, i128)>,
    /// Most recent refusal, if any.
    pub last_refusal: Option<ObservationRefusal>,
}

#[derive(Clone, Debug, Default)]
struct ObservationState {
    settled: Option<ObservationReceipt>,
}

/// Interactive, forkable, work-metered RLVR environment for
/// `navier::observation_certificates`.
#[derive(Clone, Debug)]
pub struct ObservationEnv {
    task: Arc<ObservationTask>,
    owner: Owner<ObservationState>,
    last_refusal: Option<ObservationRefusal>,
}

impl ObservationEnv {
    /// Creates a fresh episode for `task` with `budget`.
    pub fn new(task: ObservationTask, budget: WorkBudget) -> Self {
        Self::from_shared(Arc::new(task), budget)
    }

    /// Creates a fresh episode sharing an `Arc<ObservationTask>`.
    pub fn from_shared(task: Arc<ObservationTask>, budget: WorkBudget) -> Self {
        Self {
            task,
            owner: Owner::new(ObservationState::default(), budget),
            last_refusal: None,
        }
    }

    /// Returns the certified receipt once the episode is settled.
    pub fn settled_receipt(&self) -> Option<&ObservationReceipt> {
        self.owner.state().settled.as_ref()
    }

    /// Executes one metered step from a borrowed [`ObservationAction`] without
    /// cloning untrusted witness buffers prior to validation and budget checks.
    pub fn step_ref(
        &mut self,
        action: &ObservationAction,
    ) -> StepOutcome<ObservationEnvView, ObservationVerdict> {
        let (verdict, step_usage) = self.step_verdict_ref(action);
        StepOutcome {
            observation: self.observation(),
            verdict,
            status: self.status(),
            step_usage,
            total_usage: self.usage(),
            remaining: self.remaining(),
            counters: self.counters(),
        }
    }

    fn step_verdict_ref(&mut self, action: &ObservationAction) -> (ObservationVerdict, WorkUsage) {
        if self.status().is_done() {
            let reason = ObservationRefusal::EpisodeClosed;
            self.last_refusal = Some(reason);
            return (Verdict::Refused(reason), WorkUsage::ZERO);
        }

        let usage_before = self.owner.meter().used();
        let task = Arc::clone(&self.task);

        let prepared = self.owner.prepare(|state, charge| {
            let states = task.state_count();
            let edges = task.edges().len();
            let generators = action.heights.len();

            // Charge minimal header/input read words up front even on malformed shapes.
            let input_words = (action.primal.len() as u64)
                .saturating_add(action.dual.len() as u64)
                .saturating_add(action.prefix.len() as u64)
                .saturating_add(action.trajectories.len() as u64)
                .saturating_add(action.heights.len() as u64)
                .saturating_add(action.entry_weights.len() as u64)
                .saturating_add(action.block_weights.len() as u64)
                .saturating_mul(2)
                .max(2);

            if action.witness_scale <= 0 {
                charge
                    .charge_read_words(input_words.min(OBSERVATION_MAX_REPLAY_TERMS as u64))
                    .map_err(PrepareError::Budget)?;
                return Err(PrepareError::Rejected(ObservationRefusal::InvalidScale));
            }
            if generators > OBSERVATION_MAX_GENERATORS
                || action.period > OBSERVATION_MAX_PERIOD
                || action.entry_time > OBSERVATION_MAX_ENTRY
            {
                charge
                    .charge_read_words(input_words.min(OBSERVATION_MAX_REPLAY_TERMS as u64))
                    .map_err(PrepareError::Budget)?;
                return Err(PrepareError::Rejected(ObservationRefusal::Kernel(
                    KernelRefusal::Capacity,
                )));
            }
            if action.period == 0 || generators == 0 {
                charge
                    .charge_read_words(input_words.min(OBSERVATION_MAX_REPLAY_TERMS as u64))
                    .map_err(PrepareError::Budget)?;
                return Err(PrepareError::Rejected(ObservationRefusal::Kernel(
                    KernelRefusal::Shape,
                )));
            }
            if action.coefficient_denominator <= 0 {
                charge
                    .charge_read_words(input_words.min(OBSERVATION_MAX_REPLAY_TERMS as u64))
                    .map_err(PrepareError::Budget)?;
                return Err(PrepareError::Rejected(ObservationRefusal::Kernel(
                    KernelRefusal::Denominator,
                )));
            }

            let stride = (action.period + 1) * states;
            let early = action.entry_time.saturating_sub(1);
            let residues = action.period * generators;
            if action.primal.len() != states
                || action.dual.len() != states
                || action.prefix.len() != (action.entry_time + 1) * states
                || action.trajectories.len() != stride * generators
                || action.entry_weights.len() != generators
                || action.block_weights.len() != generators * generators
            {
                charge
                    .charge_read_words(input_words.min(OBSERVATION_MAX_REPLAY_TERMS as u64))
                    .map_err(PrepareError::Budget)?;
                return Err(PrepareError::Rejected(ObservationRefusal::Kernel(
                    KernelRefusal::Shape,
                )));
            }

            // Mirror `BlockWitness::layout`'s exact replay work formula before
            // invoking `StationaryLaw::check_equality`.
            let replay_work = (2 + action.entry_time + residues) * edges
                + (3 + early + residues) * states
                + (generators + 1) * generators * (states + 1);
            if replay_work > OBSERVATION_MAX_REPLAY_TERMS {
                charge
                    .charge_read_words(input_words.min(OBSERVATION_MAX_REPLAY_TERMS as u64))
                    .map_err(PrepareError::Budget)?;
                return Err(PrepareError::Rejected(ObservationRefusal::Kernel(
                    KernelRefusal::Capacity,
                )));
            }

            let total_read_words = input_words.saturating_add(replay_work as u64);
            let rounds = 1u64
                .saturating_add(action.entry_time as u64)
                .saturating_add(residues as u64);
            charge
                .charge(WorkUsage {
                    read_words: total_read_words,
                    rounds,
                    actions: 0,
                })
                .map_err(PrepareError::Budget)?;

            let poisson_den = task
                .residual_denominator()
                .checked_mul(action.witness_scale)
                .ok_or(PrepareError::Rejected(ObservationRefusal::InvalidScale))?;
            let mut scaled_residual = Vec::with_capacity(states);
            for &r in task.residual() {
                let scaled = r
                    .checked_mul(action.witness_scale)
                    .ok_or(PrepareError::Rejected(ObservationRefusal::InvalidScale))?;
                scaled_residual.push(scaled);
            }

            let law =
                StationaryLaw::new(task.transition_denominator(), task.masses(), task.edges())
                    .map_err(|e| PrepareError::Rejected(ObservationRefusal::Kernel(e)))?;

            let poisson = PoissonWitness {
                denominator: poisson_den,
                residual: &scaled_residual,
                primal: &action.primal,
                dual: &action.dual,
            };
            let orbit = BlockWitness {
                entry_time: action.entry_time,
                period: action.period,
                prefix: &action.prefix,
                trajectories: &action.trajectories,
                heights: &action.heights,
                coefficient_denominator: action.coefficient_denominator,
                entry_weights: &action.entry_weights,
                block_weights: &action.block_weights,
            };

            let cert = law
                .check_equality(poisson, orbit)
                .map_err(|e| PrepareError::Rejected(ObservationRefusal::Kernel(e)))?;
            let (variance_rate_numerator, mass_sum, coordinate_denominator) =
                cert.variance_rate_parts();
            let receipt = ObservationReceipt {
                task_id: task.task_id().clone(),
                variance_rate_numerator,
                mass_sum,
                coordinate_denominator,
                entry_time: action.entry_time,
                period: action.period,
                generators,
            };
            let mut next = state.clone();
            next.settled = Some(receipt.clone());
            Ok((next, Verdict::Certified(receipt)))
        });

        match prepared {
            Ok(prep) => {
                let receipt = prep.commit();
                self.last_refusal = None;
                (receipt.metadata, receipt.charged)
            }
            Err(PrepareError::Budget(exceeded)) => {
                let reason = ObservationRefusal::Budget(exceeded);
                self.last_refusal = Some(reason);
                let step_usage = self
                    .owner
                    .meter()
                    .used()
                    .checked_sub(usage_before)
                    .expect("WorkMeter usage is strictly monotonic");
                (Verdict::Refused(reason), step_usage)
            }
            Err(PrepareError::Rejected(reason)) => {
                self.last_refusal = Some(reason);
                let step_usage = self
                    .owner
                    .meter()
                    .used()
                    .checked_sub(usage_before)
                    .expect("WorkMeter usage is strictly monotonic");
                (Verdict::Refused(reason), step_usage)
            }
        }
    }
}

impl Environment for ObservationEnv {
    type Task = ObservationTask;
    type Action = ObservationAction;
    type Observation = ObservationEnvView;
    type Verdict = ObservationVerdict;

    fn task(&self) -> &Self::Task {
        &self.task
    }

    fn task_id(&self) -> &CanonicalId {
        self.task.task_id()
    }

    fn status(&self) -> EpisodeStatus {
        if self.owner.state().settled.is_some() {
            EpisodeStatus::Settled
        } else if self.owner.meter().remaining().actions == 0 {
            EpisodeStatus::Truncated
        } else {
            EpisodeStatus::Running
        }
    }

    fn budget(&self) -> WorkBudget {
        self.owner.meter().budget()
    }

    fn usage(&self) -> WorkUsage {
        self.owner.meter().used()
    }

    fn remaining(&self) -> WorkUsage {
        self.owner.meter().remaining()
    }

    fn counters(&self) -> OwnerCounters {
        self.owner.counters()
    }

    fn observation(&self) -> Self::Observation {
        ObservationEnvView {
            task_id: self.task.task_id().clone(),
            state_count: self.task.state_count(),
            edge_count: self.task.edges().len(),
            status: self.status(),
            attempts: self.owner.counters().attempted,
            settled_rate_parts: self
                .settled_receipt()
                .map(ObservationReceipt::variance_rate_parts),
            last_refusal: self.last_refusal,
        }
    }

    fn step(&mut self, action: Self::Action) -> StepOutcome<Self::Observation, Self::Verdict> {
        self.step_ref(&action)
    }
}

/// One item in a parallel `observation` batch verification call.
#[derive(Clone, Debug)]
pub struct ObservationBatchItem {
    /// Stationary variance-certification task.
    pub task: ObservationTask,
    /// Untrusted Poisson + conic block witness.
    pub action: ObservationAction,
    /// Work budget for this single-step verification.
    pub budget: WorkBudget,
}

/// Verifies a batch of `(task, action, budget)` triples in parallel across up
/// to `max_workers` worker threads, preserving input order.
pub fn verify_observation_batch(
    items: &[ObservationBatchItem],
    max_workers: usize,
) -> io::Result<Vec<StepOutcome<ObservationEnvView, ObservationVerdict>>> {
    eval_batch_parallel(items, max_workers, |item| {
        let mut env = ObservationEnv::new(item.task.clone(), item.budget);
        env.step_ref(&item.action)
    })
}

/// Output of [`generate_observation_task`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedObservationTask {
    /// Validated, guaranteed-solvable `ObservationTask`.
    pub task: ObservationTask,
    /// Seed used to generate the task.
    pub seed: u64,
    /// Curriculum difficulty level.
    pub difficulty: Difficulty,
    /// Whether the generated Markov chain is reversible (`primal == dual` up to
    /// constant shifts) or strictly non-reversible (`primal != dual`).
    pub reversible: bool,
}

/// Deterministically generates a validated, guaranteed-solvable [`ObservationTask`]
/// for `(seed, difficulty)`:
///
/// - `Easy`: 2-state skew-ergodic reversible chain with positive stationary masses
///   and rational contraction rate `p / q`.
/// - `Medium`: 3..=5-state multi-eigenvalue two-block reversible chain whose
///   Poisson solution spans two distinct eigenspaces (non-collinear with `r`)
///   and admits a 3-generator invariant cone.
/// - `Hard`: 4..=8-state strictly non-reversible coupled Jordan-block chain where
///   `primal != dual` and the forward orbit mixes a nilpotent coupling with lazy
///   self-transition weight.
pub fn generate_observation_task(seed: u64, difficulty: Difficulty) -> GeneratedObservationTask {
    let (task, reversible, _witness) = generate_observation_with_reference(seed, difficulty);
    GeneratedObservationTask {
        task,
        seed,
        difficulty,
        reversible,
    }
}

fn generate_observation_with_reference(
    seed: u64,
    difficulty: Difficulty,
) -> (ObservationTask, bool, ObservationAction) {
    let mut rng = SplitMix64::new(seed ^ 0x4f42_5345_5256_4531);
    match difficulty {
        Difficulty::Easy => build_easy_task(&mut rng),
        Difficulty::Medium => build_medium_task(&mut rng),
        Difficulty::Hard => build_hard_task(&mut rng),
    }
}

fn build_easy_task(rng: &mut SplitMix64) -> (ObservationTask, bool, ObservationAction) {
    let m0 = rng.gen_range_i128(1, 5);
    let m1 = rng.gen_range_i128(1, 5);
    let m_sum = m0 + m1;
    let q = rng.gen_range_i128(4, 6);
    let p = rng.gen_range_i128(1, q - 2);
    let d_k = q * m_sum;
    let edges = vec![
        Edge {
            source: 0,
            target: 0,
            weight: p * m_sum + (q - p) * m0,
        },
        Edge {
            source: 0,
            target: 1,
            weight: (q - p) * m1,
        },
        Edge {
            source: 1,
            target: 0,
            weight: (q - p) * m0,
        },
        Edge {
            source: 1,
            target: 1,
            weight: p * m_sum + (q - p) * m1,
        },
    ];
    let sign = if rng.next_u64() & 1 == 0 {
        1i128
    } else {
        -1i128
    };
    let mag = rng.gen_range_i128(1, 3);
    let c = sign * mag;
    let residual = vec![c * m1, -c * m0];
    let task = ObservationTask::new(d_k, vec![m0, m1], edges, residual.clone(), 1)
        .expect("generated easy observation task is valid");

    let witness_scale = q * (q - p);
    let primal: Vec<i128> = residual.iter().map(|&r| q * q * r).collect();
    let dual = primal.clone();
    let seed_vec: Vec<i128> = residual.iter().map(|&r| p * q * r).collect();
    let k_seed: Vec<i128> = residual.iter().map(|&r| p * p * r).collect();

    let mut trajectories = Vec::with_capacity(8);
    trajectories.extend_from_slice(&seed_vec);
    trajectories.extend_from_slice(&k_seed);
    trajectories.extend_from_slice(&[0, 0, 0, 0]);

    let witness = ObservationAction {
        witness_scale,
        primal,
        dual,
        entry_time: 0,
        period: 1,
        prefix: seed_vec,
        trajectories,
        heights: vec![witness_scale, witness_scale],
        coefficient_denominator: q,
        entry_weights: vec![q, 0],
        block_weights: vec![p, q - p, 0, q],
    };
    (task, true, witness)
}

fn build_medium_task(rng: &mut SplitMix64) -> (ObservationTask, bool, ObservationAction) {
    let n = rng.gen_range_usize(3, 5);
    let k_a = rng.gen_range_usize(2, n - 1);
    let masses: Vec<i128> = (0..n).map(|_| rng.gen_range_i128(1, 3)).collect();
    let m_a: i128 = masses[..k_a].iter().sum();
    let m_b: i128 = masses[k_a..].iter().sum();
    let m_tot = m_a + m_b;

    let q = rng.gen_range_i128(4, 6);
    let p2 = rng.gen_range_i128(1, q - 2);
    let p1 = rng.gen_range_i128(p2 + 1, q - 1);
    let d_k = q * m_tot * m_a * m_b;

    let mut edges = Vec::with_capacity(n * n);
    for (i, _) in masses.iter().enumerate() {
        let in_a_i = i < k_a;
        for (j, &mj) in masses.iter().enumerate() {
            let in_a_j = j < k_a;
            let mut w = (q - p1) * mj * m_a * m_b;
            if in_a_i && in_a_j {
                w += (p1 - p2) * mj * m_tot * m_b;
            } else if !in_a_i && !in_a_j {
                w += (p1 - p2) * mj * m_tot * m_a;
            }
            if i == j {
                w += p2 * m_tot * m_a * m_b;
            }
            edges.push(Edge {
                source: i,
                target: j,
                weight: w,
            });
        }
    }

    let c1 = if rng.next_u64() & 1 == 0 {
        1i128
    } else {
        -1i128
    } * rng.gen_range_i128(1, 2);
    let c2 = if rng.next_u64() & 1 == 0 {
        1i128
    } else {
        -1i128
    } * rng.gen_range_i128(1, 2);

    let r1: Vec<i128> = (0..n)
        .map(|i| if i < k_a { c1 * m_b } else { -c1 * m_a })
        .collect();
    let mut r2 = vec![0i128; n];
    r2[0] = c2 * masses[1];
    r2[1] = -c2 * masses[0];
    let residual: Vec<i128> = r1.iter().zip(&r2).map(|(&a, &b)| a + b).collect();

    let task = ObservationTask::new(d_k, masses, edges, residual, 1)
        .expect("generated medium observation task is valid");

    let witness_scale = q * (q - p1) * (q - p2);
    let primal: Vec<i128> = r1
        .iter()
        .zip(&r2)
        .map(|(&a, &b)| q * q * (q - p2) * a + q * q * (q - p1) * b)
        .collect();
    let dual = primal.clone();
    let s1: Vec<i128> = r1.iter().map(|&a| p1 * q * (q - p2) * a).collect();
    let s2: Vec<i128> = r2.iter().map(|&b| p2 * q * (q - p1) * b).collect();
    let ks1: Vec<i128> = r1.iter().map(|&a| p1 * p1 * (q - p2) * a).collect();
    let ks2: Vec<i128> = r2.iter().map(|&b| p2 * p2 * (q - p1) * b).collect();

    let g0: Vec<i128> = s1.iter().zip(&s2).map(|(&a, &b)| a + b).collect();
    let kg0: Vec<i128> = ks1.iter().zip(&ks2).map(|(&a, &b)| a + b).collect();
    let zeros = vec![0i128; n];

    let mut trajectories = Vec::with_capacity(6 * n);
    trajectories.extend_from_slice(&g0);
    trajectories.extend_from_slice(&kg0);
    trajectories.extend_from_slice(&s1);
    trajectories.extend_from_slice(&ks1);
    trajectories.extend_from_slice(&zeros);
    trajectories.extend_from_slice(&zeros);

    let witness = ObservationAction {
        witness_scale,
        primal,
        dual,
        entry_time: 0,
        period: 1,
        prefix: g0,
        trajectories,
        heights: vec![witness_scale, witness_scale, witness_scale],
        coefficient_denominator: q,
        entry_weights: vec![q, 0, 0],
        block_weights: vec![p2, p1 - p2, q - p1, 0, p1, q - p1, 0, 0, q],
    };
    (task, true, witness)
}

fn build_hard_task(rng: &mut SplitMix64) -> (ObservationTask, bool, ObservationAction) {
    let m = rng.gen_range_usize(2, 4);
    let n = 2 * m;
    let s_vals: &[i128] = match m {
        2 => &[1, -1],
        3 => &[1, -1, 0],
        _ => &[1, -1, 1, -1],
    };
    let k = rng.gen_range_i128(2, 4); // coupling epsilon = 1 / (2k)
    let lazy_choices: [(i128, i128); 4] = [(0, 1), (1, 4), (1, 3), (1, 2)];
    let (a_p, a_q) = lazy_choices[rng.gen_range_usize(0, lazy_choices.len() - 1)];

    let m_i128 = m as i128;
    let d_k = a_q * 2 * k * m_i128;
    let mut edges = Vec::with_capacity(n * n);
    for src in 0..n {
        let a = src / 2;
        for dst in 0..n {
            let b_dst = dst % 2;
            let sign_b = if b_dst == 0 { 1i128 } else { -1i128 };
            // M((a, b), (a', b')) = (k + s(a) * (-1)^b') / (2 * k * m)
            let mut w = (a_q - a_p) * (k + s_vals[a] * sign_b);
            if src == dst {
                w += a_p * 2 * k * m_i128;
            }
            edges.push(Edge {
                source: src,
                target: dst,
                weight: w,
            });
        }
    }

    let c0 = if rng.next_u64() & 1 == 0 {
        1i128
    } else {
        -1i128
    } * rng.gen_range_i128(1, 2);
    let r: Vec<i128> = (0..n)
        .map(|st| {
            let sign_b = if st % 2 == 0 { 1i128 } else { -1i128 };
            c0 * k * sign_b
        })
        .collect();
    let w_vec: Vec<i128> = (0..n).map(|st| c0 * s_vals[st / 2]).collect();

    let task = ObservationTask::new(d_k, vec![1i128; n], edges, r.clone(), 1)
        .expect("generated hard observation task is valid");

    let witness = if a_p == 0 {
        let primal: Vec<i128> = r.iter().zip(&w_vec).map(|(&ri, &wi)| ri + wi).collect();
        let dual = r;
        let zeros = vec![0i128; n];
        let mut prefix = Vec::with_capacity(2 * n);
        prefix.extend_from_slice(&w_vec);
        prefix.extend_from_slice(&zeros);
        let mut trajectories = Vec::with_capacity(2 * n);
        trajectories.extend_from_slice(&zeros);
        trajectories.extend_from_slice(&zeros);
        ObservationAction {
            witness_scale: 1,
            primal,
            dual,
            entry_time: 1,
            period: 1,
            prefix,
            trajectories,
            heights: vec![1],
            coefficient_denominator: 1,
            entry_weights: vec![1],
            block_weights: vec![1],
        }
    } else {
        let witness_scale = a_q * (a_q - a_p);
        let primal: Vec<i128> = r
            .iter()
            .zip(&w_vec)
            .map(|(&ri, &wi)| a_q * a_q * (ri + wi))
            .collect();
        let dual: Vec<i128> = r.iter().map(|&ri| a_q * a_q * ri).collect();
        let g0: Vec<i128> = r
            .iter()
            .zip(&w_vec)
            .map(|(&ri, &wi)| a_p * a_q * ri + a_q * a_q * wi)
            .collect();
        let kg0: Vec<i128> = r
            .iter()
            .zip(&w_vec)
            .map(|(&ri, &wi)| a_p * a_p * ri + (2 * a_p * a_q - a_p * a_p) * wi)
            .collect();
        let g1: Vec<i128> = w_vec.iter().map(|&wi| a_q * a_q * wi).collect();
        let kg1: Vec<i128> = w_vec.iter().map(|&wi| a_p * a_q * wi).collect();
        let zeros = vec![0i128; n];

        let mut trajectories = Vec::with_capacity(6 * n);
        trajectories.extend_from_slice(&g0);
        trajectories.extend_from_slice(&kg0);
        trajectories.extend_from_slice(&g1);
        trajectories.extend_from_slice(&kg1);
        trajectories.extend_from_slice(&zeros);
        trajectories.extend_from_slice(&zeros);

        let d = a_q - a_p;
        ObservationAction {
            witness_scale,
            primal,
            dual,
            entry_time: 0,
            period: 1,
            prefix: g0,
            trajectories,
            heights: vec![witness_scale, witness_scale, witness_scale],
            coefficient_denominator: a_q * a_q,
            entry_weights: vec![a_q * a_q, 0, 0],
            block_weights: vec![
                a_p * a_q,
                a_p * d,
                d * d,
                0,
                a_p * a_q,
                d * a_q,
                0,
                0,
                a_q * a_q,
            ],
        }
    };

    (task, false, witness)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grader::BinaryVerdictGrader;
    use crate::protocol::replay_episode;

    #[test]
    fn generated_tasks_across_all_difficulties_verify_and_grade() {
        let grader = BinaryVerdictGrader::new(1.0, 0.2).unwrap();
        for difficulty in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
            for seed in 0..16u64 {
                let (task, reversible, witness) =
                    generate_observation_with_reference(seed, difficulty);
                let pub_gen = generate_observation_task(seed, difficulty);
                assert_eq!(pub_gen.task.task_id(), task.task_id());
                assert_eq!(pub_gen.reversible, reversible);
                if difficulty == Difficulty::Hard {
                    assert!(!reversible);
                    assert_ne!(witness.primal, witness.dual);
                }

                // Perturb primal[0] to confirm pinpoint Primal(0) refusal before settling.
                let mut bad = witness.clone();
                bad.primal[0] += 1;
                let mut env = ObservationEnv::new(task.clone(), DEFAULT_OBSERVATION_BUDGET);
                let refused = env.step(bad);
                assert!(matches!(
                    refused.verdict,
                    Verdict::Refused(ObservationRefusal::Kernel(KernelRefusal::Primal(_)))
                ));
                assert_eq!(refused.status, EpisodeStatus::Running);
                assert!(refused.step_usage.read_words > 0);
                assert_eq!(env.counters().refused, 1);

                // Fork and settle with the valid witness.
                let mut branch = env.fork();
                let ok = branch.step(witness);
                assert_eq!(ok.status, EpisodeStatus::Settled);
                match &ok.verdict {
                    Verdict::Certified(receipt) => {
                        assert_eq!(receipt.task_id(), task.task_id());
                        let (num, mass_sum, den) = receipt.variance_rate_parts();
                        assert!(num > 0 && mass_sum > 0 && den > 0);
                    }
                    other => {
                        panic!("expected Certified on ({difficulty:?}, {seed}), got {other:?}")
                    }
                }
                let graded = grader.grade(&ok.verdict, branch.usage(), branch.budget());
                assert!(graded.settled);
                assert!(graded.reward > 0.5);
                assert_eq!(env.status(), EpisodeStatus::Running);
            }
        }
    }

    #[test]
    fn task_validation_budget_and_batch_replay_invariants() {
        // Non-zero-mean residual is rejected at task construction.
        let edges = vec![
            Edge {
                source: 0,
                target: 0,
                weight: 1,
            },
            Edge {
                source: 0,
                target: 1,
                weight: 1,
            },
            Edge {
                source: 1,
                target: 0,
                weight: 1,
            },
            Edge {
                source: 1,
                target: 1,
                weight: 1,
            },
        ];
        assert_eq!(
            ObservationTask::new(2, vec![1, 1], edges.clone(), vec![1, 1], 1).unwrap_err(),
            ObservationTaskError::NonZeroMean
        );
        assert_eq!(
            ObservationTask::new(2, vec![1, 1], edges, vec![0, 0], 1).unwrap_err(),
            ObservationTaskError::ZeroResidual
        );

        let (task, _, witness) = generate_observation_with_reference(5, Difficulty::Medium);

        // Invalid scale refused cleanly.
        let mut bad_scale = witness.clone();
        bad_scale.witness_scale = 0;
        let mut env = ObservationEnv::new(task.clone(), DEFAULT_OBSERVATION_BUDGET);
        let r_scale = env.step(bad_scale);
        assert_eq!(
            r_scale.verdict,
            Verdict::Refused(ObservationRefusal::InvalidScale)
        );

        // Tight budget refuses before calling kernel.
        let mut tight = ObservationEnv::new(task.clone(), WorkBudget::new(4, 10, 4));
        let r_budget = tight.step_ref(&witness);
        assert!(matches!(
            r_budget.verdict,
            Verdict::Refused(ObservationRefusal::Budget(_))
        ));

        // Parallel batch matches replay identically.
        let batch = vec![ObservationBatchItem {
            task: task.clone(),
            action: witness.clone(),
            budget: DEFAULT_OBSERVATION_BUDGET,
        }];
        let batch_out = verify_observation_batch(&batch, 2).unwrap();
        assert_eq!(batch_out[0].status, EpisodeStatus::Settled);
        let replay = replay_episode(
            ObservationEnv::new(task.clone(), DEFAULT_OBSERVATION_BUDGET),
            vec![witness.clone()],
        );
        assert_eq!(replay.final_status, EpisodeStatus::Settled);
        assert_eq!(replay.total_usage, batch_out[0].total_usage);

        // Single-action budget settles cleanly on step 1, and trailing steps
        // after settlement or truncation return EpisodeClosed with zero charge.
        let mut one_shot = ObservationEnv::new(task.clone(), WorkBudget::new(100_000, 1_000, 1));
        let ok = one_shot.step_ref(&witness);
        assert_eq!(ok.status, EpisodeStatus::Settled);
        assert_eq!(ok.step_usage.actions, 1);
        let usage_after_settle = one_shot.usage();
        let counters_after_settle = one_shot.counters();
        let trailing = one_shot.step_ref(&witness);
        assert_eq!(
            trailing.verdict,
            Verdict::Refused(ObservationRefusal::EpisodeClosed)
        );
        assert_eq!(trailing.step_usage, WorkUsage::ZERO);
        assert_eq!(one_shot.usage(), usage_after_settle);
        assert_eq!(one_shot.counters(), counters_after_settle);

        let mut trunc = ObservationEnv::new(task, WorkBudget::new(100_000, 1_000, 1));
        let mut bad = witness.clone();
        bad.primal[0] += 1;
        let first_refused = trunc.step(bad);
        assert_eq!(first_refused.status, EpisodeStatus::Truncated);
        assert_eq!(first_refused.step_usage.actions, 1);
        let usage_after_trunc = trunc.usage();
        let counters_after_trunc = trunc.counters();
        let after_trunc = trunc.step(witness);
        assert_eq!(
            after_trunc.verdict,
            Verdict::Refused(ObservationRefusal::EpisodeClosed)
        );
        assert_eq!(after_trunc.step_usage, WorkUsage::ZERO);
        assert_eq!(trunc.usage(), usage_after_trunc);
        assert_eq!(trunc.counters(), counters_after_trunc);
    }
}
