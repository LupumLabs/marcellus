//! Stateful RLVR environment over `mhd::hall_ct`, `mhd::PeriodicMhd3` and their certificate checks.

use std::{num::NonZeroU32, sync::Arc};

use crate::{
    PeriodicMhd3, Stokes3Cancellation,
    binary64::{nearest, units},
    certs::hall::resistance::hat_moments,
    hall_ct::{
        CancelToken, HallCtBudget, HallCtCheckpoint, HallCtControl, HallCtError, HallCtGridLimits,
        HallCtModel, HallCtSpec, HallCtState, HallCtWorkspace, MAX_ANDERSON_DEPTH,
        certify::{
            BranchCertifyConfig, CertifyError, FrozenCriterion, FrozenError, LiveBranchStep,
            TemporalError, certify_midpoint_branch,
            wave::{WaveError, WaveRun},
        },
        fluctuation_band_distance, max_current_density_upper,
    },
};

use super::{
    Action, CertificateRecord, Difficulty, EpisodeVerdict, GateReport, MAX_TRANSCRIPT_ACTIONS,
    ObjectiveScore, Observation, ObservationPayload, RefusalReason, RlvrError, SolverProposal,
    StepOutcome, TaskGoal, TaskKind, TaskPhysics, TaskSpec, Transcript, TranscriptDigest,
    VerdictKind, action::synthesize_emf, stokes::StokesBackend,
    task::piecewise_linear_form_norm_up,
};

/// Number of dominant canonical Fourier modes included in every [`Observation`].
pub const MAX_OBS_MODES: usize = 8;

/// Lazy, bounded per-engine workspace cache avoiding heap allocation across steady-state steps.
#[derive(Clone, Debug, Default)]
struct WorkspaceCache {
    picard: Option<HallCtWorkspace>,
    anderson: Option<HallCtWorkspace>,
    newton_mean: Option<(usize, HallCtWorkspace)>,
    newton_bg: Option<(usize, u64, HallCtWorkspace)>,
}

impl WorkspaceCache {
    fn get_or_alloc(
        &mut self,
        model: &HallCtModel,
        solver: SolverProposal,
    ) -> Result<&mut HallCtWorkspace, HallCtError> {
        match solver {
            SolverProposal::Picard => {
                if self.picard.is_none() {
                    self.picard = Some(HallCtWorkspace::for_model(model)?);
                }
                Ok(self.picard.as_mut().expect("picard allocated"))
            }
            SolverProposal::Anderson { depth } => {
                if self.anderson.is_none() {
                    self.anderson = Some(HallCtWorkspace::for_model_with_anderson(
                        model,
                        MAX_ANDERSON_DEPTH,
                    )?);
                }
                let ws = self.anderson.as_mut().expect("anderson allocated");
                ws.set_anderson_depth(usize::from(depth))?;
                Ok(ws)
            }
            SolverProposal::Newton { krylov_dim } => {
                let dim = usize::from(krylov_dim);
                let needs_new = self.newton_mean.as_ref().is_none_or(|(d, _)| *d != dim);
                if needs_new {
                    let ws = HallCtWorkspace::for_model_with_newton(model, dim)?;
                    self.newton_mean = Some((dim, ws));
                }
                Ok(&mut self.newton_mean.as_mut().expect("newton allocated").1)
            }
            SolverProposal::NewtonBackground {
                krylov_dim,
                background_k,
            } => {
                let dim = usize::from(krylov_dim);
                let bits = if background_k == 0.0 {
                    0.0_f64.to_bits()
                } else {
                    background_k.to_bits()
                };
                let needs_new = self
                    .newton_bg
                    .as_ref()
                    .is_none_or(|(d, b, _)| *d != dim || *b != bits);
                if needs_new {
                    let ws = HallCtWorkspace::for_model_with_newton_background(
                        model,
                        dim,
                        background_k,
                    )?;
                    self.newton_bg = Some((dim, bits, ws));
                }
                Ok(&mut self.newton_bg.as_mut().expect("newton bg allocated").2)
            }
        }
    }
}

/// Shared cooperative cancellation handle for an [`RlvrEnv`] across both Hall-CT and Stokes-MHD backends.
#[derive(Clone, Debug)]
pub struct RlvrCancelToken {
    inner: CancelHandle,
}

#[derive(Clone, Debug)]
enum CancelHandle {
    HallCt(CancelToken),
    PeriodicStokes(Stokes3Cancellation),
}

impl RlvrCancelToken {
    /// Request cooperative cancellation of any active or upcoming step on the associated environment.
    pub fn cancel(&self) {
        match &self.inner {
            CancelHandle::HallCt(token) => token.cancel(),
            CancelHandle::PeriodicStokes(token) => token.cancel(),
        }
    }

    /// Return `true` iff cancellation has been signalled.
    pub fn is_cancelled(&self) -> bool {
        match &self.inner {
            CancelHandle::HallCt(token) => token.is_cancelled(),
            CancelHandle::PeriodicStokes(token) => token.is_cancelled(),
        }
    }
}

#[derive(Debug)]
pub(super) struct HallCtBackend {
    model: Arc<HallCtModel>,
    initial_checkpoint: HallCtCheckpoint,
    state: HallCtState,
    // Populated only for `BranchWitnessSynthesis`: solved midpoint of the pre-committed base step.
    branch_midpoint: Option<Vec<[f64; 3]>>,
    budget: HallCtBudget,
    cancellation: CancelToken,
    workspaces: WorkspaceCache,
    emf_scratch: Vec<[f64; 3]>,
    // Cached payload for the currently installed `state`, cleared whenever `state` mutates.
    cached_payload: Option<ObservationPayload>,
}

#[derive(Debug)]
pub(super) enum EnvBackend {
    HallCt(Box<HallCtBackend>),
    PeriodicStokes(Box<StokesBackend>),
}

enum BudgetSnapshot {
    HallCt(HallCtBudget),
    PeriodicStokes(u64),
}

/// Seeded RLVR environment over `mhd::hall_ct` and `mhd::PeriodicMhd3`, gated by their
/// numerical certificates.
///
/// This type is not extracted or proved in Lean. The native stencils and outward rounding
/// behind the gates are trusted.
///
/// Every transition separates hard soundness/certificate gates ([`GateReport`]) from
/// continuous task metrics ([`ObjectiveScore`]), rolls back the physical state atomically
/// on any refusal while retaining billed logical work credits, and records the action for a
/// canonical [`Transcript`]. [`crate::rlvr::replay_and_verify`] accepts transcripts of
/// seeded tasks only, not of a custom [`TaskSpec`]. See the
/// [replay scope](crate::rlvr#replay-scope).
#[derive(Debug)]
pub struct RlvrEnv {
    pub(super) task: TaskSpec,
    pub(super) backend: EnvBackend,
    initial_state_digest: [u8; 32],
    pub(super) actions: Vec<Action>,
    pub(super) steps_attempted: u64,
    pub(super) steps_accepted: u64,
    pub(super) steps_refused: u64,
    pub(super) done: bool,
    was_cancelled: bool,
    pub(super) episode_verified: bool,
    pub(super) last_verdict: VerdictKind,
    pub(super) last_objective: ObjectiveScore,
    pub(super) worst_certified_error: f64,
}

impl RlvrEnv {
    /// Construct a fresh environment deterministically from `(kind, difficulty, seed)`.
    pub fn from_seed(kind: TaskKind, difficulty: Difficulty, seed: u64) -> Result<Self, RlvrError> {
        let task = TaskSpec::generate(kind, difficulty, seed)?;
        Self::new(task)
    }

    /// Construct a fresh environment from an explicit [`TaskSpec`].
    ///
    /// Fails if the task is invalid or its initial state has no finite observation. An episode starts
    /// from an observation, so such a task is refused even if a step would lead to a finite state.
    pub fn new(task: TaskSpec) -> Result<Self, RlvrError> {
        let mut env = Self::unobserved(task)?;
        env.refresh_observation()?;
        Ok(env)
    }

    /// Construct an environment without checking that its initial state can be observed.
    pub(super) fn unobserved(task: TaskSpec) -> Result<Self, RlvrError> {
        validate_task_spec(&task)?;
        let initial_state_digest = task.initial_state_digest();
        let backend = match &task.physics {
            TaskPhysics::HallCt {
                model_spec,
                initial_flux,
                limits,
            } => {
                limits.validate()?;
                let sites = model_spec.hall_coefficient.len();
                let grid_limits = HallCtGridLimits {
                    max_sites: sites.max(1),
                };
                let model = model_spec.clone().build(grid_limits)?;
                let state = HallCtState::new(
                    Arc::clone(&model),
                    initial_flux.clone(),
                    0.0,
                    limits.divergence,
                )?;
                let initial_checkpoint = state.checkpoint()?;
                let mut emf_scratch = Vec::new();
                emf_scratch
                    .try_reserve_exact(model.site_count())
                    .map_err(|_| RlvrError::Allocation)?;
                emf_scratch.resize(model.site_count(), [0.0; 3]);

                let cancellation = CancelToken::new();
                let budget =
                    HallCtBudget::with_cancellation(task.budget_credits, cancellation.clone());

                EnvBackend::HallCt(Box::new(HallCtBackend {
                    model,
                    initial_checkpoint,
                    state,
                    branch_midpoint: None,
                    budget,
                    cancellation,
                    workspaces: WorkspaceCache::default(),
                    emf_scratch,
                    cached_payload: None,
                }))
            }
            TaskPhysics::PeriodicStokes {
                shape,
                lengths,
                density,
                viscosity,
                conductivity,
                default_induction,
                transfer,
                initial_velocity,
                limits,
            } => {
                let stokes = StokesBackend::new(
                    *shape,
                    *lengths,
                    *density,
                    *viscosity,
                    conductivity,
                    *default_induction,
                    *transfer,
                    initial_velocity,
                    *limits,
                    task.budget_credits,
                )?;
                EnvBackend::PeriodicStokes(Box::new(stokes))
            }
        };

        let mut env = Self {
            task,
            backend,
            initial_state_digest,
            actions: Vec::new(),
            steps_attempted: 0,
            steps_accepted: 0,
            steps_refused: 0,
            done: false,
            was_cancelled: false,
            episode_verified: false,
            last_verdict: VerdictKind::Inconclusive,
            last_objective: ObjectiveScore::default(),
            worst_certified_error: 0.0,
        };
        env.prepare_branch_base_if_needed()?;
        Ok(env)
    }

    /// Re-run the single pre-committed pure-Hall base step for `BranchWitnessSynthesis`.
    fn prepare_branch_base_if_needed(&mut self) -> Result<(), RlvrError> {
        let EnvBackend::HallCt(hall) = &mut self.backend else {
            return Ok(());
        };
        let TaskGoal::BranchWitnessSynthesis { step_duration, .. } = self.task.goal else {
            hall.branch_midpoint = None;
            return Ok(());
        };
        let TaskPhysics::HallCt { limits, .. } = self.task.physics else {
            return Err(RlvrError::InvalidTask);
        };
        let ws = hall
            .workspaces
            .get_or_alloc(&hall.model, SolverProposal::Picard)?;
        let mut base_budget = HallCtBudget::new(u64::MAX / 4);
        let _ = hall.state.advance(
            step_duration,
            HallCtControl::default(),
            limits,
            ws,
            &mut base_budget,
        )?;
        hall.cached_payload = None;
        let midpoint = ws.midpoint_flux()?.ok_or(RlvrError::InvalidTask)?;
        hall.branch_midpoint = Some(midpoint);
        Ok(())
    }

    /// Declarative task specification for this environment.
    pub const fn task(&self) -> &TaskSpec {
        &self.task
    }

    /// Shared compiled Hall-CT model when this environment runs a Hall-CT task family.
    pub fn hall_model(&self) -> Option<&Arc<HallCtModel>> {
        match &self.backend {
            EnvBackend::HallCt(hall) => Some(&hall.model),
            EnvBackend::PeriodicStokes(_) => None,
        }
    }

    /// Shared compiled periodic Stokes-MHD model when this environment runs [`TaskKind::StokesShearControl`].
    pub fn periodic_model(&self) -> Option<&Arc<PeriodicMhd3>> {
        match &self.backend {
            EnvBackend::PeriodicStokes(stokes) => Some(&stokes.model),
            EnvBackend::HallCt(_) => None,
        }
    }

    /// Shared cooperative cancellation token for this environment. [`Self::reset`] keeps it
    /// unless it was cancelled. Forked environments have their own.
    pub fn cancel_token(&self) -> RlvrCancelToken {
        match &self.backend {
            EnvBackend::HallCt(hall) => RlvrCancelToken {
                inner: CancelHandle::HallCt(hall.cancellation.clone()),
            },
            EnvBackend::PeriodicStokes(stokes) => RlvrCancelToken {
                inner: CancelHandle::PeriodicStokes(stokes.cancellation.clone()),
            },
        }
    }

    /// Return `true` iff this episode has terminated (goal met, step cap, budget exhaustion, or cancellation).
    pub const fn is_done(&self) -> bool {
        self.done
    }

    /// Number of recorded actions in this episode's transcript so far.
    pub(crate) fn recorded_action_count(&self) -> usize {
        self.actions.len()
    }

    /// Return `true` iff this episode observed cooperative cancellation.
    pub(crate) const fn was_cancelled(&self) -> bool {
        self.was_cancelled
    }

    /// Canonical SHA-256 fingerprint of the base compiled model.
    pub(crate) fn model_fingerprint(&self) -> [u8; 32] {
        match &self.backend {
            EnvBackend::HallCt(hall) => hall.model.fingerprint(),
            EnvBackend::PeriodicStokes(stokes) => stokes.model_fingerprint(),
        }
    }

    /// Canonical SHA-256 digest of the task's initial physical state field.
    pub(crate) const fn initial_state_digest(&self) -> [u8; 32] {
        self.initial_state_digest
    }

    pub(super) fn remaining_budget(&self) -> u64 {
        match &self.backend {
            EnvBackend::HallCt(hall) => hall.budget.remaining(),
            EnvBackend::PeriodicStokes(stokes) => stokes.remaining_budget(),
        }
    }

    fn is_cancelled(&self) -> bool {
        match &self.backend {
            EnvBackend::HallCt(hall) => hall.cancellation.is_cancelled(),
            EnvBackend::PeriodicStokes(stokes) => stokes.cancellation.is_cancelled(),
        }
    }

    fn snapshot_budget(&self) -> BudgetSnapshot {
        match &self.backend {
            EnvBackend::HallCt(hall) => BudgetSnapshot::HallCt(hall.budget.clone()),
            EnvBackend::PeriodicStokes(stokes) => {
                BudgetSnapshot::PeriodicStokes(stokes.remaining_budget())
            }
        }
    }

    fn restore_budget(&mut self, snapshot: BudgetSnapshot) {
        match (&mut self.backend, snapshot) {
            (EnvBackend::HallCt(hall), BudgetSnapshot::HallCt(b)) => {
                hall.budget = b;
            }
            (EnvBackend::PeriodicStokes(stokes), BudgetSnapshot::PeriodicStokes(rem)) => {
                stokes.restore_budget(rem);
            }
            _ => unreachable!("budget snapshot matches environment backend"),
        }
    }

    /// Reset the environment to its initial checkpoint in place without recompiling the model.
    ///
    /// Earlier [`Self::cancel_token`] handles keep working, unless one of them was cancelled. In
    /// that case the environment takes a new token, and callers must fetch it again.
    pub fn reset(&mut self) -> Result<Observation, RlvrError> {
        match &mut self.backend {
            EnvBackend::HallCt(hall) => {
                let TaskPhysics::HallCt { limits, .. } = self.task.physics else {
                    return Err(RlvrError::InvalidTask);
                };
                if hall.state.model().fingerprint() != hall.model.fingerprint() {
                    // Restore base model if `MaterialWaveDesign` installed a winning candidate model.
                    hall.state = HallCtState::new(
                        Arc::clone(&hall.model),
                        hall.initial_checkpoint.flux().to_vec(),
                        hall.initial_checkpoint.time(),
                        limits.divergence,
                    )?;
                } else {
                    hall.state.restore_checkpoint(&hall.initial_checkpoint)?;
                }
                if hall.cancellation.is_cancelled() {
                    hall.cancellation = CancelToken::new();
                }
                hall.budget = HallCtBudget::with_cancellation(
                    self.task.budget_credits,
                    hall.cancellation.clone(),
                );
                hall.cached_payload = None;
            }
            EnvBackend::PeriodicStokes(stokes) => {
                stokes.reset(self.task.budget_credits)?;
            }
        }
        self.actions.clear();
        self.steps_attempted = 0;
        self.steps_accepted = 0;
        self.steps_refused = 0;
        self.done = false;
        self.was_cancelled = false;
        self.episode_verified = false;
        self.last_verdict = VerdictKind::Inconclusive;
        self.last_objective = ObjectiveScore::default();
        self.worst_certified_error = 0.0;
        self.prepare_branch_base_if_needed()?;
        self.refresh_observation()
    }

    /// Fork an independent sibling environment from the current state, sharing the compiled `Arc` model.
    ///
    /// Intended for GRPO group rollouts, best-of-N sampling, and MCTS tree branching.
    pub fn fork(&self) -> Result<Self, RlvrError> {
        let mut actions = Vec::new();
        actions
            .try_reserve_exact(self.actions.len())
            .map_err(|_| RlvrError::Allocation)?;
        actions.extend_from_slice(&self.actions);

        let backend = match &self.backend {
            EnvBackend::HallCt(hall) => {
                let mut emf_scratch = Vec::new();
                emf_scratch
                    .try_reserve_exact(hall.model.site_count())
                    .map_err(|_| RlvrError::Allocation)?;
                emf_scratch.resize(hall.model.site_count(), [0.0; 3]);

                let cancellation = CancelToken::new();
                if hall.cancellation.is_cancelled() {
                    cancellation.cancel();
                }
                // Preserve exact remaining credits while giving each sibling an independent cancellation handle.
                let budget =
                    HallCtBudget::with_cancellation(hall.budget.remaining(), cancellation.clone());

                EnvBackend::HallCt(Box::new(HallCtBackend {
                    model: Arc::clone(&hall.model),
                    initial_checkpoint: hall.initial_checkpoint.clone(),
                    state: hall.state.clone(),
                    branch_midpoint: hall.branch_midpoint.clone(),
                    budget,
                    cancellation,
                    workspaces: WorkspaceCache::default(),
                    emf_scratch,
                    cached_payload: hall.cached_payload.clone(),
                }))
            }
            EnvBackend::PeriodicStokes(stokes) => {
                EnvBackend::PeriodicStokes(Box::new(stokes.fork()?))
            }
        };

        let mut forked = Self {
            task: self.task.clone(),
            backend,
            initial_state_digest: self.initial_state_digest,
            actions,
            steps_attempted: self.steps_attempted,
            steps_accepted: self.steps_accepted,
            steps_refused: self.steps_refused,
            done: self.done,
            was_cancelled: self.was_cancelled,
            episode_verified: self.episode_verified,
            last_verdict: self.last_verdict,
            last_objective: self.last_objective,
            worst_certified_error: self.worst_certified_error,
        };
        if matches!(forked.task.goal, TaskGoal::BranchWitnessSynthesis { .. }) {
            let had_cache = matches!(
                &self.backend,
                EnvBackend::HallCt(hall) if hall.cached_payload.is_some()
            );
            // Re-establish committed pre-step provenance because `HallCtState::clone` clears it.
            if let EnvBackend::HallCt(hall) = &mut forked.backend {
                hall.state.restore_checkpoint(&hall.initial_checkpoint)?;
            }
            forked.prepare_branch_base_if_needed()?;
            if had_cache {
                forked.refresh_observation()?;
            }
        }
        Ok(forked)
    }

    /// Compute a compact deterministic [`Observation`] of the currently installed state.
    pub fn observation(&self) -> Result<Observation, RlvrError> {
        match &self.backend {
            EnvBackend::HallCt(hall) => {
                if let Some(payload) = &hall.cached_payload {
                    return Ok(Observation {
                        time: hall.state.time(),
                        step: hall.state.step(),
                        horizon_time: self.horizon_time(),
                        remaining_budget: hall.budget.remaining(),
                        spent_budget: self.total_spent_credits(),
                        payload: payload.clone(),
                    });
                }
                self.observation_for_hall(&hall.state, hall.budget.remaining())
            }
            EnvBackend::PeriodicStokes(stokes) => {
                stokes.observation(self.horizon_time(), self.total_spent_credits())
            }
        }
    }

    /// Recompute and cache the observation payload for the currently installed state.
    pub(super) fn refresh_observation(&mut self) -> Result<Observation, RlvrError> {
        match &self.backend {
            EnvBackend::HallCt(hall) => {
                let obs = self.observation_for_hall(&hall.state, hall.budget.remaining())?;
                if let EnvBackend::HallCt(hall_mut) = &mut self.backend {
                    hall_mut.cached_payload = Some(obs.payload.clone());
                }
                Ok(obs)
            }
            EnvBackend::PeriodicStokes(stokes) => {
                stokes.observation(self.horizon_time(), self.total_spent_credits())
            }
        }
    }

    /// Return the cached observation when present, or compute and cache it without mutating physics.
    fn cached_or_refresh_observation(&mut self) -> Result<Observation, RlvrError> {
        if let EnvBackend::HallCt(hall) = &self.backend
            && hall.cached_payload.is_none()
        {
            return self.refresh_observation();
        }
        self.observation()
    }

    fn horizon_time(&self) -> f64 {
        match self.task.goal {
            TaskGoal::AdaptiveWhistler { horizon_time, .. }
            | TaskGoal::ResistiveControl { horizon_time, .. }
            | TaskGoal::StokesShearControl { horizon_time, .. } => horizon_time,
            TaskGoal::BranchWitnessSynthesis { step_duration, .. } => step_duration,
            TaskGoal::MaterialWaveDesign { .. } => 0.0,
        }
    }

    fn observation_for_hall(
        &self,
        state: &HallCtState,
        remaining_budget: u64,
    ) -> Result<Observation, RlvrError> {
        let diagnostics = state.diagnostics()?;
        let spectrum = state.spectral_summary(MAX_OBS_MODES)?;
        Ok(Observation {
            time: state.time(),
            step: state.step(),
            horizon_time: self.horizon_time(),
            remaining_budget,
            spent_budget: self.total_spent_credits(),
            payload: ObservationPayload::HallCt {
                diagnostics,
                spectrum,
            },
        })
    }

    /// Current episode-level verifiable grading record.
    ///
    /// If asynchronous cancellation was observed at any point during the episode (even on a
    /// post-completion step), cancellation takes precedence so non-replayable episodes never
    /// report `verified == true`.
    pub fn verdict(&self) -> EpisodeVerdict {
        let digest = self.compute_digest();
        EpisodeVerdict {
            verified: !self.was_cancelled && self.episode_verified,
            verdict: if self.was_cancelled {
                VerdictKind::Cancelled
            } else if self.episode_verified {
                VerdictKind::Certified
            } else {
                self.last_verdict
            },
            steps_attempted: self.steps_attempted,
            steps_accepted: self.steps_accepted,
            steps_refused: self.steps_refused,
            total_work_credits: self.total_spent_credits(),
            terminal_objective: self.last_objective,
            worst_certified_error: self.worst_certified_error,
            transcript_digest: digest,
        }
    }

    /// Export a canonical, digest-bound [`Transcript`] for independent replay and verification.
    ///
    /// Returns [`RlvrError::CancelledTranscript`] if this episode was terminated by
    /// asynchronous cancellation, because cancellation timing is not part of the
    /// deterministic action trace.
    pub fn transcript(&self) -> Result<Transcript, RlvrError> {
        if self.was_cancelled {
            return Err(RlvrError::CancelledTranscript);
        }
        let mut actions = Vec::new();
        actions
            .try_reserve_exact(self.actions.len())
            .map_err(|_| RlvrError::Allocation)?;
        actions.extend_from_slice(&self.actions);
        Ok(Transcript {
            task_kind: self.task.kind,
            difficulty: self.task.difficulty,
            seed: self.task.seed,
            actions,
            digest: self.compute_digest(),
        })
    }

    pub(super) fn total_spent_credits(&self) -> u64 {
        self.task
            .budget_credits
            .saturating_sub(self.remaining_budget())
    }

    fn compute_digest(&self) -> TranscriptDigest {
        Transcript::compute_digest(
            &self.task,
            self.model_fingerprint(),
            self.initial_state_digest,
            &self.actions,
        )
    }

    /// Submit one [`Action`], verify all required physical and certificate gates, and return a typed [`StepOutcome`].
    ///
    /// Invalid actions, solver refusals, certificate refusals, safety violations, and budget
    /// exhaustion are returned as structured [`StepOutcome`] data with the physics state rolled
    /// back transactionally. Only unrecoverable internal errors (such as allocation failure or
    /// exceeding [`MAX_TRANSCRIPT_ACTIONS`]) return `Err`.
    pub fn step(&mut self, action: Action) -> Result<StepOutcome, RlvrError> {
        // Enforce hard nested length and capacity bounds before any retention, hashing, or state check.
        let action = action.into_bounded()?;
        if self.actions.len() >= MAX_TRANSCRIPT_ACTIONS {
            return Err(RlvrError::TranscriptFull);
        }
        // Snapshot budget so any unrecorded internal `Err` leaves budget and action trace synchronized.
        let budget_backup = self.snapshot_budget();
        let res = self.step_inner(action);
        if res.is_err() {
            self.restore_budget(budget_backup);
        }
        res
    }

    fn step_inner(&mut self, action: Action) -> Result<StepOutcome, RlvrError> {
        if self.is_cancelled() {
            return self.finish_step_refusal(
                action,
                VerdictKind::Cancelled,
                RefusalReason::Cancelled,
                GateReport::failed(),
                0,
                true,
            );
        }
        if self.done {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("episode already terminated"),
                GateReport::failed(),
                0,
                true,
            );
        }
        if let Err(reason) = action.validate_structural() {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction(reason),
                GateReport::failed(),
                0,
                false,
            );
        }

        match self.task.kind {
            TaskKind::AdaptiveWhistler => self.step_adaptive_whistler(action),
            TaskKind::ResistiveControl => self.step_resistive_control(action),
            TaskKind::BranchWitnessSynthesis => self.step_branch_witness(action),
            TaskKind::MaterialWaveDesign => self.step_material_wave_design(action),
            TaskKind::StokesShearControl => self.step_stokes_shear_control(action),
        }
    }

    pub(super) fn finish_step_refusal(
        &mut self,
        action: Action,
        verdict: VerdictKind,
        refusal: RefusalReason,
        gates: GateReport,
        step_credits: u64,
        force_done: bool,
    ) -> Result<StepOutcome, RlvrError> {
        let observation = self.cached_or_refresh_observation()?;
        let cancelled = matches!(verdict, VerdictKind::Cancelled);
        if cancelled {
            self.was_cancelled = true;
        }
        self.actions.push(action);
        self.steps_attempted += 1;
        self.steps_refused += 1;
        let hit_step_cap = self.steps_attempted >= u64::from(self.task.max_steps);
        let budget_out =
            matches!(verdict, VerdictKind::BudgetExhausted) || self.remaining_budget() == 0;
        self.done = self.done || force_done || hit_step_cap || budget_out || cancelled;
        self.last_verdict = verdict;
        let objective = ObjectiveScore {
            work_credits: step_credits,
            ..self.last_objective
        };
        self.last_objective = objective;
        Ok(StepOutcome {
            verdict,
            gates,
            refusal: Some(refusal),
            objective,
            done: self.done,
            observation,
        })
    }

    fn step_adaptive_whistler(&mut self, action: Action) -> Result<StepOutcome, RlvrError> {
        let TaskGoal::AdaptiveWhistler {
            horizon_time,
            max_step_temporal_error,
            max_timestep,
            ..
        } = self.task.goal
        else {
            return Err(RlvrError::InvalidTask);
        };
        let TaskPhysics::HallCt {
            limits: base_limits,
            ..
        } = self.task.physics
        else {
            return Err(RlvrError::InvalidTask);
        };
        let Action::AdaptiveStep {
            timestep,
            solver,
            relaxation,
        } = action
        else {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("AdaptiveWhistler requires Action::AdaptiveStep"),
                GateReport::failed(),
                0,
                false,
            );
        };
        if timestep > max_timestep {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("timestep exceeds task max_timestep"),
                GateReport::failed(),
                0,
                false,
            );
        }

        let spent_before = self.total_spent_credits();
        let mut limits = base_limits;
        limits.relaxation = relaxation;
        let step_res = {
            let EnvBackend::HallCt(hall) = &mut self.backend else {
                return Err(RlvrError::InvalidTask);
            };
            let backup = hall.state.checkpoint()?;
            let ws = match hall.workspaces.get_or_alloc(&hall.model, solver) {
                Ok(ws) => ws,
                Err(err) => {
                    let (verdict, refusal, gates) = map_hall_error(err)?;
                    return self.finish_step_refusal(action, verdict, refusal, gates, 0, false);
                }
            };

            let prepared = match hall.state.prepare(
                timestep,
                HallCtControl::default(),
                limits,
                ws,
                &mut hall.budget,
            ) {
                Ok(p) => p,
                Err(err) => {
                    let credits = self.total_spent_credits().saturating_sub(spent_before);
                    let (verdict, refusal, gates) = map_hall_error(err)?;
                    return self
                        .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                }
            };

            let (prepared, temporal_cert) =
                match prepared.certify_temporal(max_step_temporal_error, &mut hall.budget) {
                    Ok(pair) => pair,
                    Err(err) => {
                        let credits = self.total_spent_credits().saturating_sub(spent_before);
                        let (verdict, refusal, gates) = map_temporal_error(err)?;
                        return self
                            .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                    }
                };

            let (prepared, frozen_cert) =
                match prepared.certify_frozen(FrozenCriterion::MidpointCurrent, &mut hall.budget) {
                    Ok(pair) => pair,
                    Err(err) => {
                        let credits = self.total_spent_credits().saturating_sub(spent_before);
                        let (verdict, refusal, gates) = map_frozen_error(err)?;
                        return self
                            .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                    }
                };

            if hall.cancellation.is_cancelled() {
                prepared.cancel();
                let credits = self.total_spent_credits().saturating_sub(spent_before);
                return self.finish_step_refusal(
                    action,
                    VerdictKind::Cancelled,
                    RefusalReason::Cancelled,
                    GateReport::failed(),
                    credits,
                    true,
                );
            }

            let prev_payload = hall.cached_payload.take();
            let _receipt = prepared.commit();
            (
                backup,
                prev_payload,
                temporal_cert,
                frozen_cert,
                hall.state.time(),
            )
        };
        let (backup, prev_payload, temporal_cert, frozen_cert, state_time) = step_res;
        let credits = self.total_spent_credits().saturating_sub(spent_before);
        let observation = match self.refresh_observation() {
            Ok(obs) => obs,
            Err(err) => {
                if let EnvBackend::HallCt(hall) = &mut self.backend {
                    hall.state.restore_checkpoint(&backup)?;
                    hall.cached_payload = prev_payload;
                }
                if matches!(err, RlvrError::HallCt(HallCtError::NonFinite(_))) {
                    return self.finish_step_refusal(
                        action,
                        VerdictKind::Refuted,
                        RefusalReason::NonFinite,
                        GateReport::failed(),
                        credits,
                        false,
                    );
                }
                return Err(err);
            }
        };

        self.actions.push(action);
        self.steps_attempted += 1;
        self.steps_accepted += 1;
        let worst_err = temporal_cert
            .endpoint_l2_error_tesla
            .max(frozen_cert.endpoint_l2_error_tesla);
        self.worst_certified_error = self.worst_certified_error.max(worst_err);

        let progress = (state_time / horizon_time).clamp(0.0, 1.0);
        let remaining_time = (horizon_time - state_time).max(0.0);
        let temporal_slack = if max_step_temporal_error > 0.0 {
            (1.0 - temporal_cert.endpoint_l2_error_tesla / max_step_temporal_error).max(0.0)
        } else {
            1.0
        };
        let contraction_slack = (1.0 - frozen_cert.contraction_upper).max(0.0);
        let objective = ObjectiveScore {
            progress,
            target_error: remaining_time,
            certificate_margin: temporal_slack.min(contraction_slack),
            work_credits: credits,
        };
        self.last_objective = objective;
        self.last_verdict = VerdictKind::Certified;

        let reached = reaches_horizon(state_time, horizon_time);
        if reached {
            self.episode_verified = true;
            self.done = true;
        } else if self.steps_attempted >= u64::from(self.task.max_steps)
            || self.remaining_budget() == 0
        {
            self.done = true;
        }

        let gates = GateReport {
            faraday_ok: true,
            divergence_ok: true,
            energy_ok: true,
            certificate_ok: true,
            safety_ok: true,
            budget_ok: true,
            certificate: Some(CertificateRecord::PureHallTemporalAndFrozen {
                temporal_error_tesla: temporal_cert.endpoint_l2_error_tesla,
                temporal_growth_upper: temporal_cert.growth_upper,
                contraction_upper: frozen_cert.contraction_upper,
                frozen_error_tesla: frozen_cert.endpoint_l2_error_tesla,
            }),
        };
        Ok(StepOutcome {
            verdict: VerdictKind::Certified,
            gates,
            refusal: None,
            objective,
            done: self.done,
            observation,
        })
    }

    fn step_resistive_control(&mut self, action: Action) -> Result<StepOutcome, RlvrError> {
        let TaskGoal::ResistiveControl {
            horizon_time,
            target_energy_lo,
            target_energy_hi,
            max_emf_amplitude,
            max_timestep,
            max_current_density_limit,
            min_coercivity_margin,
        } = self.task.goal
        else {
            return Err(RlvrError::InvalidTask);
        };
        let TaskPhysics::HallCt {
            limits: base_limits,
            ..
        } = self.task.physics
        else {
            return Err(RlvrError::InvalidTask);
        };
        let Action::DrivenStep {
            timestep,
            solver,
            relaxation,
            ref drives,
        } = action
        else {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("ResistiveControl requires Action::DrivenStep"),
                GateReport::failed(),
                0,
                false,
            );
        };
        if timestep > max_timestep {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("timestep exceeds task max_timestep"),
                GateReport::failed(),
                0,
                false,
            );
        }
        let current_time = match &self.backend {
            EnvBackend::HallCt(hall) => hall.state.time(),
            EnvBackend::PeriodicStokes(_) => return Err(RlvrError::InvalidTask),
        };
        let endpoint_time = current_time + timestep;
        if passes_horizon(endpoint_time, horizon_time) {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("timestep would exceed task horizon_time"),
                GateReport::failed(),
                0,
                false,
            );
        }

        let spent_before = self.total_spent_credits();
        let mut limits = base_limits;
        limits.relaxation = relaxation;
        let step_res = {
            let EnvBackend::HallCt(hall) = &mut self.backend else {
                return Err(RlvrError::InvalidTask);
            };
            if let Err(reason) = synthesize_emf(
                &hall.model,
                drives,
                max_emf_amplitude,
                &mut hall.emf_scratch,
            ) {
                return self.finish_step_refusal(
                    action,
                    VerdictKind::InvalidAction,
                    RefusalReason::InvalidAction(reason),
                    GateReport::failed(),
                    0,
                    false,
                );
            }

            // Capture lightweight checkpoint before preparing so any post-commit observation error rolls back atomically.
            let backup = hall.state.checkpoint()?;
            let ws = match hall.workspaces.get_or_alloc(&hall.model, solver) {
                Ok(ws) => ws,
                Err(err) => {
                    let (verdict, refusal, gates) = map_hall_error(err)?;
                    return self.finish_step_refusal(action, verdict, refusal, gates, 0, false);
                }
            };

            let control = HallCtControl {
                external_emf: (!drives.is_empty()).then_some(hall.emf_scratch.as_slice()),
            };
            let prepared = match hall
                .state
                .prepare(timestep, control, limits, ws, &mut hall.budget)
            {
                Ok(p) => p,
                Err(err) => {
                    let credits = self.total_spent_credits().saturating_sub(spent_before);
                    let (verdict, refusal, gates) = map_hall_error(err)?;
                    return self
                        .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                }
            };

            let (prepared, cert) = match prepared.certify_resistive_coercivity(&mut hall.budget) {
                Ok(pair) => pair,
                Err(err) => {
                    let credits = self.total_spent_credits().saturating_sub(spent_before);
                    let (verdict, refusal, gates) = map_certify_error(err)?;
                    return self
                        .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                }
            };

            if cert.coercivity_margin < min_coercivity_margin {
                prepared.cancel();
                let credits = self.total_spent_credits().saturating_sub(spent_before);
                let gates = GateReport {
                    faraday_ok: true,
                    divergence_ok: true,
                    energy_ok: true,
                    certificate_ok: false,
                    safety_ok: false,
                    budget_ok: true,
                    certificate: None,
                };
                return self.finish_step_refusal(
                    action,
                    VerdictKind::Refuted,
                    RefusalReason::CoercivityFailed {
                        shear_bound: cert.shear_bound,
                        coercivity_deficit: cert.coercivity_deficit,
                    },
                    gates,
                    credits,
                    false,
                );
            }

            // Evaluate outward upper bound on candidate peak current density BEFORE commit so
            // nearest-even rounding cannot hide an exceedance and refusal needs zero rollback.
            let max_j_upper =
                match max_current_density_upper(&hall.model, prepared.candidate_flux()) {
                    Ok(val) => val,
                    Err(err) => {
                        prepared.cancel();
                        let credits = self.total_spent_credits().saturating_sub(spent_before);
                        let (verdict, refusal, gates) = map_hall_error(err)?;
                        return self
                            .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                    }
                };
            if max_j_upper > max_current_density_limit {
                prepared.cancel();
                let credits = self.total_spent_credits().saturating_sub(spent_before);
                let gates = GateReport {
                    faraday_ok: true,
                    divergence_ok: true,
                    energy_ok: true,
                    certificate_ok: true,
                    safety_ok: false,
                    budget_ok: true,
                    certificate: Some(CertificateRecord::ResistiveCoercivity {
                        shear_bound: cert.shear_bound,
                        coercivity_deficit: cert.coercivity_deficit,
                        coercivity_margin: cert.coercivity_margin,
                        hodge_inverse_bound: cert.hodge_inverse_bound,
                        euclidean_inverse_bound: cert.euclidean_inverse_bound,
                    }),
                };
                return self.finish_step_refusal(
                    action,
                    VerdictKind::Refuted,
                    RefusalReason::SafetyLimitExceeded {
                        max_current_density: max_j_upper,
                        limit: max_current_density_limit,
                    },
                    gates,
                    credits,
                    false,
                );
            }

            let band = [target_energy_lo, target_energy_hi];
            let distance = fluctuation_band_distance(&hall.model, prepared.candidate_flux(), band);
            let band_dist = match distance {
                Ok(val) => val,
                Err(err) => {
                    prepared.cancel();
                    let credits = self.total_spent_credits().saturating_sub(spent_before);
                    let (verdict, refusal, gates) = map_hall_error(err)?;
                    return self
                        .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                }
            };

            if hall.cancellation.is_cancelled() {
                prepared.cancel();
                let credits = self.total_spent_credits().saturating_sub(spent_before);
                return self.finish_step_refusal(
                    action,
                    VerdictKind::Cancelled,
                    RefusalReason::Cancelled,
                    GateReport::failed(),
                    credits,
                    true,
                );
            }

            let prev_payload = hall.cached_payload.take();
            let _receipt = prepared.commit();
            (backup, prev_payload, cert, band_dist, hall.state.time())
        };
        let (backup, prev_payload, cert, band_dist, state_time) = step_res;
        let credits = self.total_spent_credits().saturating_sub(spent_before);
        let observation = match self.refresh_observation() {
            Ok(obs) => obs,
            Err(err) => {
                if let EnvBackend::HallCt(hall) = &mut self.backend {
                    hall.state.restore_checkpoint(&backup)?;
                    hall.cached_payload = prev_payload;
                }
                if matches!(err, RlvrError::HallCt(HallCtError::NonFinite(_))) {
                    return self.finish_step_refusal(
                        action,
                        VerdictKind::Refuted,
                        RefusalReason::NonFinite,
                        GateReport::failed(),
                        credits,
                        false,
                    );
                }
                return Err(err);
            }
        };

        self.actions.push(action);
        self.steps_attempted += 1;
        self.steps_accepted += 1;
        self.worst_certified_error = self.worst_certified_error.max(cert.coercivity_deficit);

        let in_band = band_dist == 0.0;
        let scale = target_energy_hi.max(1e-6);
        let progress = if in_band {
            1.0
        } else {
            (1.0 - (band_dist / scale)).clamp(0.0, 0.99)
        };
        let objective = ObjectiveScore {
            progress,
            target_error: band_dist,
            certificate_margin: (cert.coercivity_margin - min_coercivity_margin).max(0.0),
            work_credits: credits,
        };
        self.last_objective = objective;
        self.last_verdict = VerdictKind::Certified;

        let reached_horizon = reaches_horizon(state_time, horizon_time);
        if in_band {
            self.episode_verified = true;
            self.done = true;
        } else if reached_horizon
            || self.steps_attempted >= u64::from(self.task.max_steps)
            || self.remaining_budget() == 0
        {
            self.done = true;
        }

        let gates = GateReport {
            faraday_ok: true,
            divergence_ok: true,
            energy_ok: true,
            certificate_ok: true,
            safety_ok: true,
            budget_ok: true,
            certificate: Some(CertificateRecord::ResistiveCoercivity {
                shear_bound: cert.shear_bound,
                coercivity_deficit: cert.coercivity_deficit,
                coercivity_margin: cert.coercivity_margin,
                hodge_inverse_bound: cert.hodge_inverse_bound,
                euclidean_inverse_bound: cert.euclidean_inverse_bound,
            }),
        };
        Ok(StepOutcome {
            verdict: VerdictKind::Certified,
            gates,
            refusal: None,
            objective,
            done: self.done,
            observation,
        })
    }

    fn step_branch_witness(&mut self, action: Action) -> Result<StepOutcome, RlvrError> {
        let TaskGoal::BranchWitnessSynthesis {
            step_duration,
            target_error_wb,
        } = self.task.goal
        else {
            return Err(RlvrError::InvalidTask);
        };
        let TaskPhysics::HallCt { limits, .. } = self.task.physics else {
            return Err(RlvrError::InvalidTask);
        };
        let Action::BranchWitness {
            slabs,
            attach_point,
        } = action
        else {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction(
                    "BranchWitnessSynthesis requires Action::BranchWitness",
                ),
                GateReport::failed(),
                0,
                false,
            );
        };
        let Some(slabs_nz) = NonZeroU32::new(slabs) else {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("branch slab count must be positive"),
                GateReport::failed(),
                0,
                false,
            );
        };
        let config = match BranchCertifyConfig::from_exact_f64(step_duration, slabs_nz, limits) {
            Ok(cfg) => cfg,
            Err(err) => {
                let (verdict, refusal, gates) = map_certify_error(err)?;
                return self.finish_step_refusal(action, verdict, refusal, gates, 0, false);
            }
        };

        let spent_before = self.total_spent_credits();
        let cert = {
            let EnvBackend::HallCt(hall) = &mut self.backend else {
                return Err(RlvrError::InvalidTask);
            };
            let Some(midpoint) = hall.branch_midpoint.as_deref() else {
                return Err(RlvrError::InvalidTask);
            };
            let ws = hall
                .workspaces
                .get_or_alloc(&hall.model, SolverProposal::Picard)?;
            let live_step = LiveBranchStep {
                live_state: &hall.state,
                solved_midpoint: midpoint,
            };
            match certify_midpoint_branch(live_step, config, ws, &mut hall.budget) {
                Ok(cert) => cert,
                Err(err) => {
                    let credits = self.total_spent_credits().saturating_sub(spent_before);
                    let (verdict, refusal, gates) = map_certify_error(err)?;
                    return self
                        .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                }
            }
        };
        let credits = self.total_spent_credits().saturating_sub(spent_before);
        let point_attached = cert.attached_point().is_some();
        let err_wb = cert.physical_endpoint_l2_error();

        if attach_point && !point_attached {
            let gates = GateReport {
                faraday_ok: true,
                divergence_ok: true,
                energy_ok: true,
                certificate_ok: false,
                safety_ok: true,
                budget_ok: true,
                certificate: None,
            };
            return self.finish_step_refusal(
                action,
                VerdictKind::Refuted,
                RefusalReason::PointAttachmentUnavailable,
                gates,
                credits,
                false,
            );
        }
        if err_wb > target_error_wb {
            let gates = GateReport {
                faraday_ok: true,
                divergence_ok: true,
                energy_ok: true,
                certificate_ok: false,
                safety_ok: true,
                budget_ok: true,
                certificate: None,
            };
            return self.finish_step_refusal(
                action,
                VerdictKind::Refuted,
                RefusalReason::ErrorBoundExceeded {
                    bound: err_wb,
                    limit: target_error_wb,
                },
                gates,
                credits,
                false,
            );
        }

        // Compute observation before recording action or updating counters so any error restores budget cleanly.
        let observation = self.cached_or_refresh_observation()?;

        self.actions.push(action);
        self.steps_attempted += 1;
        self.steps_accepted += 1;
        self.worst_certified_error = self.worst_certified_error.max(err_wb);
        self.episode_verified = true;
        self.done = true;

        let slack = if target_error_wb > 0.0 {
            (1.0 - err_wb / target_error_wb).max(0.0)
        } else {
            1.0
        };
        let objective = ObjectiveScore {
            progress: 1.0,
            target_error: err_wb,
            certificate_margin: slack,
            work_credits: credits,
        };
        self.last_objective = objective;
        self.last_verdict = VerdictKind::Certified;

        let gates = GateReport {
            faraday_ok: true,
            divergence_ok: true,
            energy_ok: true,
            certificate_ok: true,
            safety_ok: true,
            budget_ok: true,
            certificate: Some(CertificateRecord::BranchWitness {
                slabs: cert.slab_count(),
                endpoint_l2_error_wb: err_wb,
                point_attached,
            }),
        };
        Ok(StepOutcome {
            verdict: VerdictKind::Certified,
            gates,
            refusal: None,
            objective,
            done: true,
            observation,
        })
    }

    fn step_material_wave_design(&mut self, action: Action) -> Result<StepOutcome, RlvrError> {
        let TaskGoal::MaterialWaveDesign {
            ref hat_moments,
            ref reference_samples,
            reference,
            horizon_steps,
            max_wave_error,
            max_accumulated_defect,
            hall_coeff_bounds,
            timestep_bounds,
            ..
        } = self.task.goal
        else {
            return Err(RlvrError::InvalidTask);
        };
        let TaskPhysics::HallCt {
            ref initial_flux,
            limits,
            ..
        } = self.task.physics
        else {
            return Err(RlvrError::InvalidTask);
        };
        let Action::MaterialProfile {
            ref hall_coefficients,
            timestep,
        } = action
        else {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("MaterialWaveDesign requires Action::MaterialProfile"),
                GateReport::failed(),
                0,
                false,
            );
        };

        let n = reference_samples.len();
        if hall_coefficients.len() != n {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("material profile length does not match strip length"),
                GateReport::failed(),
                0,
                false,
            );
        }
        if hall_coefficients
            .iter()
            .any(|&k| k < hall_coeff_bounds[0] || k > hall_coeff_bounds[1])
        {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("hall coefficient outside task search bounds"),
                GateReport::failed(),
                0,
                false,
            );
        }
        if timestep < timestep_bounds[0] || timestep > timestep_bounds[1] {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("timestep outside task bounds"),
                GateReport::failed(),
                0,
                false,
            );
        }

        // The defect grows with simulated time. Scale its limit the same way, so that a short
        // timestep cannot hide a wrong profile. The ratio is one at the longest timestep.
        let defect_limit = scale_down(max_accumulated_defect, timestep, timestep_bounds[1]);

        let spent_before = self.total_spent_credits();
        let grid_limits = HallCtGridLimits { max_sites: n };
        let spec = HallCtSpec {
            extents: [n, 1, 1],
            spacing: [1.0; 3],
            hall_coefficient: hall_coefficients.clone(),
            resistivity: 0.0,
        };
        let candidate_model = match spec.build(grid_limits) {
            Ok(m) => m,
            Err(err) => {
                let (verdict, refusal, gates) = map_hall_error(err)?;
                return self.finish_step_refusal(action, verdict, refusal, gates, 0, false);
            }
        };
        let mut candidate_state = HallCtState::new(
            Arc::clone(&candidate_model),
            initial_flux.clone(),
            0.0,
            limits.divergence,
        )?;
        let mut candidate_ws = HallCtWorkspace::for_model(&candidate_model)?;

        let wave_cert = {
            let EnvBackend::HallCt(hall) = &mut self.backend else {
                return Err(RlvrError::InvalidTask);
            };
            let mut run = match WaveRun::new(
                &mut candidate_state,
                reference,
                hat_moments,
                reference_samples,
                &mut hall.budget,
            ) {
                Ok(run) => run,
                Err(err) => {
                    let credits = self.total_spent_credits().saturating_sub(spent_before);
                    let (verdict, refusal, gates) = map_wave_error(err, false)?;
                    return self
                        .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                }
            };
            for _ in 0..horizon_steps {
                if let Err(err) = run.advance(
                    timestep,
                    limits,
                    max_wave_error,
                    &mut candidate_ws,
                    &mut hall.budget,
                ) {
                    let credits = self.total_spent_credits().saturating_sub(spent_before);
                    let (verdict, refusal, gates) = map_wave_error(err, true)?;
                    return self
                        .finish_step_refusal(action, verdict, refusal, gates, credits, false);
                }
            }
            run.certificate()
        };

        let credits = self.total_spent_credits().saturating_sub(spent_before);
        if wave_cert.accumulated_defect > defect_limit {
            let gates = GateReport {
                faraday_ok: true,
                divergence_ok: true,
                energy_ok: true,
                certificate_ok: false,
                safety_ok: true,
                budget_ok: true,
                certificate: None,
            };
            return self.finish_step_refusal(
                action,
                VerdictKind::Refuted,
                RefusalReason::ErrorBoundExceeded {
                    bound: wave_cert.accumulated_defect,
                    limit: defect_limit,
                },
                gates,
                credits,
                false,
            );
        }

        // Validate observation before installing the winning trajectory so failure leaves state intact.
        let remaining = self.remaining_budget();
        let observation = match self.observation_for_hall(&candidate_state, remaining) {
            Ok(obs) => obs,
            Err(RlvrError::HallCt(HallCtError::NonFinite(_))) => {
                return self.finish_step_refusal(
                    action,
                    VerdictKind::Refuted,
                    RefusalReason::NonFinite,
                    GateReport::failed(),
                    credits,
                    false,
                );
            }
            Err(err) => return Err(err),
        };

        if let EnvBackend::HallCt(hall) = &mut self.backend {
            hall.state = candidate_state;
            hall.cached_payload = Some(observation.payload.clone());
        }
        self.actions.push(action);
        self.steps_attempted += 1;
        self.steps_accepted += 1;
        self.worst_certified_error = self.worst_certified_error.max(wave_cert.field_error);
        self.episode_verified = true;
        self.done = true;

        let slack = if defect_limit > 0.0 {
            (1.0 - wave_cert.accumulated_defect / defect_limit).max(0.0)
        } else {
            1.0
        };
        let objective = ObjectiveScore {
            progress: 1.0,
            target_error: wave_cert.accumulated_defect,
            certificate_margin: slack,
            work_credits: credits,
        };
        self.last_objective = objective;
        self.last_verdict = VerdictKind::Certified;

        let gates = GateReport {
            faraday_ok: true,
            divergence_ok: true,
            energy_ok: true,
            certificate_ok: true,
            safety_ok: true,
            budget_ok: true,
            certificate: Some(CertificateRecord::MaterialWave {
                steps: wave_cert.step,
                spatial_bound: wave_cert.spatial,
                initial_bound: wave_cert.initial,
                accumulated_defect: wave_cert.accumulated_defect,
                field_error: wave_cert.field_error,
            }),
        };
        Ok(StepOutcome {
            verdict: VerdictKind::Certified,
            gates,
            refusal: None,
            objective,
            done: true,
            observation,
        })
    }
}

/// Relative slack on every task horizon. A clock that adds equal steps rounds each sum, so it can
/// end a few units in the last place away from the horizon.
const HORIZON_SLACK: f64 = 1e-12;

/// Whether an episode at `time` has reached its horizon.
pub(super) fn reaches_horizon(time: f64, horizon: f64) -> bool {
    time + HORIZON_SLACK * horizon >= horizon
}

/// Whether a step that ends at `time` would leave the horizon behind.
pub(super) fn passes_horizon(time: f64, horizon: f64) -> bool {
    !time.is_finite() || time > horizon + HORIZON_SLACK * horizon
}

/// Largest binary64 value up to `limit * part / whole`, for `whole > 0`. No comparison with a
/// binary64 value changes when this replaces the exact product.
pub(super) fn scale_down(limit: f64, part: f64, whole: f64) -> f64 {
    let (scaled, whole) = (units(limit) * units(part), units(whole));
    let near = nearest(scaled.clone(), whole.magnitude(), -1074);
    if units(near) * whole > scaled {
        near.next_down()
    } else {
        near
    }
}

fn validate_task_spec(task: &TaskSpec) -> Result<(), RlvrError> {
    if task.max_steps == 0 || usize::try_from(task.max_steps).is_err() {
        return Err(RlvrError::InvalidTask);
    }
    let pos = |x: f64| x.is_finite() && x > 0.0;
    let nonneg = |x: f64| x.is_finite() && x >= 0.0;
    match (task.kind, &task.physics, &task.goal) {
        (
            TaskKind::AdaptiveWhistler,
            TaskPhysics::HallCt { model_spec, .. },
            TaskGoal::AdaptiveWhistler {
                horizon_time,
                max_step_temporal_error,
                max_timestep,
                background_k,
            },
        ) => {
            if model_spec.resistivity != 0.0
                || !pos(*horizon_time)
                || !nonneg(*max_step_temporal_error)
                || !pos(*max_timestep)
                || !background_k.is_finite()
            {
                return Err(RlvrError::InvalidTask);
            }
        }
        (
            TaskKind::ResistiveControl,
            TaskPhysics::HallCt { model_spec, .. },
            TaskGoal::ResistiveControl {
                horizon_time,
                target_energy_lo,
                target_energy_hi,
                max_emf_amplitude,
                max_timestep,
                max_current_density_limit,
                min_coercivity_margin,
            },
        ) => {
            if !pos(model_spec.resistivity)
                || !pos(*horizon_time)
                || !nonneg(*target_energy_lo)
                || !nonneg(*target_energy_hi)
                || *target_energy_hi < *target_energy_lo
                || !nonneg(*max_emf_amplitude)
                || !pos(*max_timestep)
                || !nonneg(*max_current_density_limit)
                || !min_coercivity_margin.is_finite()
                || *min_coercivity_margin <= 0.0
                || *min_coercivity_margin > 1.0
            {
                return Err(RlvrError::InvalidTask);
            }
        }
        (
            TaskKind::BranchWitnessSynthesis,
            TaskPhysics::HallCt {
                model_spec, limits, ..
            },
            TaskGoal::BranchWitnessSynthesis {
                step_duration,
                target_error_wb,
            },
        ) => {
            if model_spec.resistivity != 0.0 || !pos(*step_duration) || !nonneg(*target_error_wb) {
                return Err(RlvrError::InvalidTask);
            }
            let one = NonZeroU32::new(1).expect("1 is nonzero");
            BranchCertifyConfig::from_exact_f64(*step_duration, one, *limits)
                .map_err(|_| RlvrError::InvalidTask)?;
        }
        (
            TaskKind::MaterialWaveDesign,
            TaskPhysics::HallCt { model_spec, .. },
            TaskGoal::MaterialWaveDesign {
                target_reciprocal,
                hat_moments: supplied_hats,
                reference_samples,
                reference,
                horizon_steps,
                max_wave_error,
                max_accumulated_defect,
                hall_coeff_bounds,
                timestep_bounds,
            },
        ) => {
            let n = target_reciprocal.len();
            if model_spec.resistivity != 0.0
                || !(3..=super::MAX_DESIGN_CELLS).contains(&n)
                || model_spec.extents != [n, 1, 1]
                // The candidate model, the hats and the energy norm all assume unit cells.
                || model_spec.spacing != [1.0; 3]
                || supplied_hats.len() != n
                || reference_samples.len() != n
                || *horizon_steps == 0
                || !nonneg(*max_wave_error)
                || !nonneg(*max_accumulated_defect)
                || !pos(hall_coeff_bounds[0])
                || !pos(hall_coeff_bounds[1])
                || hall_coeff_bounds[1] < hall_coeff_bounds[0]
                || !pos(timestep_bounds[0])
                || !pos(timestep_bounds[1])
                || timestep_bounds[1] < timestep_bounds[0]
                || !reference.guide.is_finite()
                || reference.resistance_unit != 0.25
                || !pos(reference.coefficient_floor)
                || !nonneg(reference.energy_norm)
            {
                return Err(RlvrError::InvalidTask);
            }
            let mut max_rho = 0u32;
            for i in 0..n {
                let l = target_reciprocal[(i + n - 1) % n];
                let r = target_reciprocal[i];
                if l == 0 || r == 0 {
                    return Err(RlvrError::InvalidTask);
                }
                max_rho = max_rho.max(r);
                let left = l
                    .checked_mul(3)
                    .and_then(|v| v.checked_add(r))
                    .ok_or(RlvrError::InvalidTask)?;
                let right = r
                    .checked_mul(3)
                    .and_then(|v| v.checked_add(l))
                    .ok_or(RlvrError::InvalidTask)?;
                let expected_hat = hat_moments(left, right).ok_or(RlvrError::InvalidTask)?;
                if supplied_hats[i] != expected_hat {
                    return Err(RlvrError::InvalidTask);
                }
            }
            // Continuum physical coefficient on unit cells with resistance_unit = 0.25 is k_i = 1 / rho_i.
            // `mul_add(floor, max_rho, -1.0) > 0.0` tests the exact real inequality `floor * max_rho > 1`.
            if reference
                .coefficient_floor
                .mul_add(f64::from(max_rho), -1.0)
                > 0.0
            {
                return Err(RlvrError::InvalidTask);
            }
            let min_norm = piecewise_linear_form_norm_up(target_reciprocal, reference_samples)?;
            if reference.energy_norm < min_norm {
                return Err(RlvrError::InvalidTask);
            }
        }
        (
            TaskKind::StokesShearControl,
            TaskPhysics::PeriodicStokes {
                shape,
                lengths,
                density,
                viscosity,
                conductivity,
                default_induction,
                initial_velocity,
                limits,
                ..
            },
            TaskGoal::StokesShearControl {
                horizon_time,
                target_kinetic_lo,
                target_kinetic_hi,
                min_ohmic_heat,
                max_cell_ohmic_heat,
                max_induction_tesla,
                max_timestep,
                ..
            },
        ) => {
            let cells = shape[0]
                .checked_mul(shape[1])
                .and_then(|v| v.checked_mul(shape[2]))
                .ok_or(RlvrError::InvalidTask)?;
            let faces = cells.checked_mul(3).ok_or(RlvrError::InvalidTask)?;
            if cells == 0
                || !lengths.iter().all(|&l| pos(l))
                || !pos(*density)
                || !pos(*viscosity)
                || conductivity.len() != faces
                || initial_velocity.len() != faces
                || !default_induction.iter().all(|b| b.is_finite())
                || !nonneg(limits.fluid.momentum)
                || !nonneg(limits.fluid.divergence)
                || !nonneg(limits.fluid.velocity_imaginary)
                || !nonneg(limits.fluid.pressure_imaginary)
                || !nonneg(limits.fluid.work_balance)
                || !nonneg(limits.electric.tolerance_amperes)
                || !nonneg(limits.energy_joules)
                || !pos(*horizon_time)
                || !nonneg(*target_kinetic_lo)
                || !nonneg(*target_kinetic_hi)
                || *target_kinetic_hi < *target_kinetic_lo
                || !nonneg(*min_ohmic_heat)
                || !nonneg(*max_cell_ohmic_heat)
                || !nonneg(*max_induction_tesla)
                || !pos(*max_timestep)
            {
                return Err(RlvrError::InvalidTask);
            }
        }
        _ => return Err(RlvrError::InvalidTask),
    }
    Ok(())
}

pub(super) fn map_hall_error(
    err: HallCtError,
) -> Result<(VerdictKind, RefusalReason, GateReport), RlvrError> {
    let mut gates = GateReport::failed();
    match err {
        HallCtError::Allocation => Err(RlvrError::Allocation),
        HallCtError::DidNotConverge {
            iterations,
            residual,
        } => {
            gates.budget_ok = true;
            Ok((
                VerdictKind::Inconclusive,
                RefusalReason::DidNotConverge {
                    iterations,
                    residual,
                },
                gates,
            ))
        }
        HallCtError::DivergenceExceeded { actual, limit } => {
            gates.faraday_ok = true;
            gates.budget_ok = true;
            Ok((
                VerdictKind::Refuted,
                RefusalReason::DivergenceExceeded { actual, limit },
                gates,
            ))
        }
        HallCtError::EnergyBalanceExceeded { defect, limit } => {
            gates.faraday_ok = true;
            gates.divergence_ok = true;
            gates.budget_ok = true;
            Ok((
                VerdictKind::Refuted,
                RefusalReason::EnergyBalanceExceeded { defect, limit },
                gates,
            ))
        }
        HallCtError::BudgetExhausted {
            requested,
            remaining,
        } => Ok((
            VerdictKind::BudgetExhausted,
            RefusalReason::BudgetExhausted {
                requested: Some(requested),
                remaining,
            },
            gates,
        )),
        HallCtError::Cancelled => Ok((VerdictKind::Cancelled, RefusalReason::Cancelled, gates)),
        HallCtError::NonFinite(_) => Ok((VerdictKind::Refuted, RefusalReason::NonFinite, gates)),
        HallCtError::InvalidTimestep | HallCtError::InvalidLimits => Ok((
            VerdictKind::InvalidAction,
            RefusalReason::InvalidAction("invalid timestep or solver limits"),
            gates,
        )),
        _ => Ok((VerdictKind::Refuted, RefusalReason::VerifierRejected, gates)),
    }
}

pub(super) fn map_certify_error(
    err: CertifyError,
) -> Result<(VerdictKind, RefusalReason, GateReport), RlvrError> {
    let mut gates = GateReport {
        faraday_ok: true,
        divergence_ok: true,
        energy_ok: true,
        certificate_ok: false,
        safety_ok: false,
        budget_ok: true,
        certificate: None,
    };
    match err {
        CertifyError::Allocation => Err(RlvrError::Allocation),
        CertifyError::Solver(hall) => map_hall_error(hall),
        CertifyError::CoercivityBoundFailed {
            shear_bound,
            coercivity_deficit,
        } => Ok((
            VerdictKind::Refuted,
            RefusalReason::CoercivityFailed {
                shear_bound,
                coercivity_deficit,
            },
            gates,
        )),
        CertifyError::ContractionBoundFailed { slab, bound } => Ok((
            VerdictKind::Inconclusive,
            RefusalReason::BranchContractionFailed { slab, bound },
            gates,
        )),
        CertifyError::SlabRadiusSelectionFailed {
            slab,
            proposed_radius,
            previous_endpoint_error,
        } => Ok((
            VerdictKind::Inconclusive,
            RefusalReason::BranchRadiusFailed {
                slab,
                proposed_radius,
                previous_endpoint_error,
            },
            gates,
        )),
        CertifyError::QuantizationOverflow | CertifyError::NonFiniteField => {
            gates.budget_ok = true;
            Ok((VerdictKind::Refuted, RefusalReason::NonFinite, gates))
        }
        _ => Ok((VerdictKind::Refuted, RefusalReason::VerifierRejected, gates)),
    }
}

pub(super) fn map_temporal_error(
    err: TemporalError,
) -> Result<(VerdictKind, RefusalReason, GateReport), RlvrError> {
    let gates = GateReport {
        faraday_ok: true,
        divergence_ok: true,
        energy_ok: true,
        certificate_ok: false,
        safety_ok: true,
        budget_ok: true,
        certificate: None,
    };
    match err {
        TemporalError::Check(c) => map_certify_error(c),
        TemporalError::ToleranceExceeded { upper, limit } => Ok((
            VerdictKind::Refuted,
            RefusalReason::TemporalToleranceExceeded { upper, limit },
            gates,
        )),
        TemporalError::Growth { upper } => Ok((
            VerdictKind::Inconclusive,
            RefusalReason::TemporalGrowthExceeded { upper },
            gates,
        )),
        TemporalError::InvalidLimit => Ok((
            VerdictKind::InvalidAction,
            RefusalReason::InvalidAction("invalid temporal error limit"),
            gates,
        )),
    }
}

pub(super) fn map_frozen_error(
    err: FrozenError,
) -> Result<(VerdictKind, RefusalReason, GateReport), RlvrError> {
    let gates = GateReport {
        faraday_ok: true,
        divergence_ok: true,
        energy_ok: true,
        certificate_ok: false,
        safety_ok: true,
        budget_ok: true,
        certificate: None,
    };
    match err {
        FrozenError::Check(c) => map_certify_error(c),
        FrozenError::NotContractive { upper } => Ok((
            VerdictKind::Inconclusive,
            RefusalReason::NotContractive { upper },
            gates,
        )),
        FrozenError::ResidualTooLarge => Ok((
            VerdictKind::Inconclusive,
            RefusalReason::FrozenResidualTooLarge,
            gates,
        )),
    }
}

pub(super) fn map_wave_error(
    err: WaveError,
    evaluated_solver: bool,
) -> Result<(VerdictKind, RefusalReason, GateReport), RlvrError> {
    let gates = if evaluated_solver {
        GateReport {
            faraday_ok: true,
            divergence_ok: true,
            energy_ok: true,
            certificate_ok: false,
            safety_ok: true,
            budget_ok: true,
            certificate: None,
        }
    } else {
        GateReport::failed()
    };
    match err {
        WaveError::Solver(h) => map_hall_error(h),
        WaveError::Check(c) => map_certify_error(c),
        WaveError::Limit { bound, limit } => Ok((
            VerdictKind::Refuted,
            RefusalReason::ErrorBoundExceeded { bound, limit },
            gates,
        )),
        _ => Ok((VerdictKind::Refuted, RefusalReason::VerifierRejected, gates)),
    }
}
