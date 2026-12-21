//! Interactive RLVR environment, procedural task generator, and parallel batch
//! evaluator for Navier's deterministic integer drop model (`navier::film`).
//!
//! Each tick enforces exact integer volume conservation
//! (`before_nl + arrived_nl == on_pane_nl + runoff_nl + evaporated_nl`) and runs
//! under [`navier_core::Owner`]. Policies choose a bounded horizontal wind
//! drift per tick and may optionally run budgeted speculative lookahead probes
//! (`FilmAction::Probe`), which prepare a tick and cancel it while retaining
//! spent work on the episode's [`navier_core::WorkMeter`].

use std::convert::Infallible;
use std::fmt;
use std::io;
use std::sync::Arc;

use navier::film::{
    Budget as FilmTickBudget, Checkpoint, CheckpointError, ConfigError, DropRegister, FilmLaw,
    MAX_DROPS, Pane, Rain, Receipt as FilmReceipt, Refusal as FilmKernelRefusal,
    RefusalReason as FilmKernelRefusalReason, Seed as FilmSeed, Tick, VolumeBand, Wind,
    Work as FilmTickWork,
};
use navier_core::{
    BudgetExceeded, CanonicalId, FrameError, FrameWriter, Owner, OwnerCounters, PrepareError,
    Verdict, WorkBudget, WorkUsage,
};
use thiserror::Error;

use crate::protocol::{
    Difficulty, Environment, EpisodeStatus, SplitMix64, StepOutcome, eval_batch_parallel,
};

/// Canonical framing tag for [`FilmTask`] identities.
pub const FILM_TASK_ID_TAG: &str = "navier.env.film.task.v1";

/// Maximum encoded canonical identity size for a [`FilmTask`].
pub const MAX_FILM_TASK_ID_BYTES: usize = 2048;

/// Default work budget for `film` control episodes.
pub const DEFAULT_FILM_BUDGET: WorkBudget = WorkBudget::new(20_000, 100_000, 64);

/// Verifiable terminal physical control objective evaluated at `horizon_ticks`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FilmGoal {
    /// Cumulative runoff across the episode must reach at least `min_runoff_nl`.
    RunoffAtLeast { min_runoff_nl: u64 },
    /// Remaining volume on the pane at the horizon must not exceed `max_on_pane_nl`.
    MaxFinalPane { max_on_pane_nl: u64 },
    /// Remaining volume on the pane at the horizon must lie within
    /// `[min_on_pane_nl, max_on_pane_nl]` inclusive.
    RetainWithin {
        min_on_pane_nl: u64,
        max_on_pane_nl: u64,
    },
}

impl FilmGoal {
    /// Checks whether the terminal conserved ledger satisfies this objective.
    pub const fn is_satisfied(self, final_on_pane_nl: u64, total_runoff_nl: u64) -> bool {
        match self {
            Self::RunoffAtLeast { min_runoff_nl } => total_runoff_nl >= min_runoff_nl,
            Self::MaxFinalPane { max_on_pane_nl } => final_on_pane_nl <= max_on_pane_nl,
            Self::RetainWithin {
                min_on_pane_nl,
                max_on_pane_nl,
            } => final_on_pane_nl >= min_on_pane_nl && final_on_pane_nl <= max_on_pane_nl,
        }
    }
}

/// Errors constructing a [`FilmTask`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FilmTaskError {
    /// Invalid `Pane` or `FilmLaw` configuration.
    #[error("invalid film physics configuration: {0:?}")]
    Config(ConfigError),
    /// Horizon must be at least one tick.
    #[error("horizon_ticks must be >= 1")]
    ZeroHorizon,
    /// `min_wind_drift` must not exceed `max_wind_drift`.
    #[error("wind bounds are inverted: min {min} > max {max}")]
    InvalidWindBounds { min: i16, max: i16 },
    /// `RetainWithin` bounds must satisfy `min_on_pane_nl <= max_on_pane_nl`.
    #[error("retain goal bounds are inverted: min {min} > max {max}")]
    InvalidGoalBounds { min: u64, max: u64 },
    /// Canonical identity framing failed.
    #[error("failed to frame canonical film task identity: {0}")]
    Frame(#[from] FrameError),
}

fn frame_film_task(
    initial_checkpoint: &Checkpoint,
    rain_seed: FilmSeed,
    horizon_ticks: u64,
    wind_bounds: (i16, i16),
    per_tick_budget: FilmTickBudget,
    goal: FilmGoal,
) -> Result<CanonicalId, FrameError> {
    let mut writer = FrameWriter::new(FILM_TASK_ID_TAG, MAX_FILM_TASK_ID_BYTES)?;
    writer.write_bytes(initial_checkpoint.as_bytes())?;
    writer.write_u64(rain_seed.0)?;
    writer.write_u64(horizon_ticks)?;
    writer.write_i64(i64::from(wind_bounds.0))?;
    writer.write_i64(i64::from(wind_bounds.1))?;
    writer.write_u32(per_tick_budget.arrivals)?;
    writer.write_u32(per_tick_budget.merges)?;
    writer.write_u32(per_tick_budget.moves)?;
    match goal {
        FilmGoal::RunoffAtLeast { min_runoff_nl } => {
            writer.write_u8(0)?;
            writer.write_u64(min_runoff_nl)?;
        }
        FilmGoal::MaxFinalPane { max_on_pane_nl } => {
            writer.write_u8(1)?;
            writer.write_u64(max_on_pane_nl)?;
        }
        FilmGoal::RetainWithin {
            min_on_pane_nl,
            max_on_pane_nl,
        } => {
            writer.write_u8(2)?;
            writer.write_u64(min_on_pane_nl)?;
            writer.write_u64(max_on_pane_nl)?;
        }
    }
    Ok(writer.finish())
}

/// Validated, canonically identified `navier::film` physical control task.
#[derive(Clone, PartialEq, Eq)]
pub struct FilmTask {
    pane: Pane,
    law: FilmLaw,
    initial_checkpoint: Checkpoint,
    rain_seed: FilmSeed,
    horizon_ticks: u64,
    wind_bounds: (i16, i16),
    per_tick_budget: FilmTickBudget,
    goal: FilmGoal,
    task_id: CanonicalId,
}

impl fmt::Debug for FilmTask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FilmTask")
            .field("pane", &self.pane)
            .field("rain_seed", &self.rain_seed)
            .field("horizon_ticks", &self.horizon_ticks)
            .field("wind_bounds", &self.wind_bounds)
            .field("per_tick_budget", &self.per_tick_budget)
            .field("goal", &self.goal)
            .field("task_id", &self.task_id)
            .finish_non_exhaustive()
    }
}

impl FilmTask {
    /// Validates parameters, builds the canonical initial checkpoint, and frames
    /// the task's [`CanonicalId`].
    pub fn new(
        pane: Pane,
        law: FilmLaw,
        rain_seed: FilmSeed,
        horizon_ticks: u64,
        wind_bounds: (i16, i16),
        per_tick_budget: FilmTickBudget,
        goal: FilmGoal,
    ) -> Result<Self, FilmTaskError> {
        if horizon_ticks == 0 {
            return Err(FilmTaskError::ZeroHorizon);
        }
        if wind_bounds.0 > wind_bounds.1 {
            return Err(FilmTaskError::InvalidWindBounds {
                min: wind_bounds.0,
                max: wind_bounds.1,
            });
        }
        if let FilmGoal::RetainWithin {
            min_on_pane_nl,
            max_on_pane_nl,
        } = goal
            && min_on_pane_nl > max_on_pane_nl
        {
            return Err(FilmTaskError::InvalidGoalBounds {
                min: min_on_pane_nl,
                max: max_on_pane_nl,
            });
        }

        let register = DropRegister::<MAX_DROPS>::new(pane, law).map_err(FilmTaskError::Config)?;
        let initial_checkpoint = register.checkpoint();
        let task_id = frame_film_task(
            &initial_checkpoint,
            rain_seed,
            horizon_ticks,
            wind_bounds,
            per_tick_budget,
            goal,
        )?;

        Ok(Self {
            pane,
            law,
            initial_checkpoint,
            rain_seed,
            horizon_ticks,
            wind_bounds,
            per_tick_budget,
            goal,
            task_id,
        })
    }

    /// Pane geometry.
    pub const fn pane(&self) -> Pane {
        self.pane
    }

    /// Discrete film law.
    pub const fn law(&self) -> FilmLaw {
        self.law
    }

    /// Deterministic rain arrival seed.
    pub const fn rain_seed(&self) -> FilmSeed {
        self.rain_seed
    }

    /// Number of physical ticks required to reach the terminal check.
    pub const fn horizon_ticks(&self) -> u64 {
        self.horizon_ticks
    }

    /// Inclusive `(min_drift, max_drift)` wind action bounds.
    pub const fn wind_bounds(&self) -> (i16, i16) {
        self.wind_bounds
    }

    /// Per-tick kernel work budget passed to `DropRegister::prepare`.
    pub const fn per_tick_budget(&self) -> FilmTickBudget {
        self.per_tick_budget
    }

    /// Verifiable terminal control goal.
    pub const fn goal(&self) -> FilmGoal {
        self.goal
    }

    /// Canonical domain-tagged byte identity of this task.
    pub fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }
}

/// Configuration for [`FilmEnv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilmEnvConfig {
    /// Episode-level logical work ceilings enforced by [`navier_core::WorkMeter`].
    pub budget: WorkBudget,
    /// Whether the policy may invoke [`FilmAction::Probe`] for metered
    /// speculative lookahead without advancing the committed state.
    pub allow_probe: bool,
}

impl Default for FilmEnvConfig {
    fn default() -> Self {
        Self {
            budget: DEFAULT_FILM_BUDGET,
            allow_probe: true,
        }
    }
}

/// Policy action submitted on one turn of a [`FilmEnv`] episode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FilmAction {
    /// Apply `wind_drift` and commit the next physical tick.
    Step { wind_drift: i16 },
    /// Speculatively prepare the next tick under `wind_drift`, inspect its
    /// exact conserved receipt, and cancel installation while retaining spent
    /// work on the meter. Requires [`FilmEnvConfig::allow_probe`].
    Probe { wind_drift: i16 },
}

/// Published drop geometry visible in [`FilmObservation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilmDropObservation {
    /// Calibrated x coordinate in 1/1024 pane thickness.
    pub x: u16,
    /// Calibrated y coordinate in 1/1024 pane thickness.
    pub y: u16,
    /// Drop radius for its volume band.
    pub radius: u16,
    /// Contact angle in thousandths of pi.
    pub contact_permille: u16,
}

/// Summary of one conserved physical tick receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilmTickSummary {
    /// Physical tick ordinal.
    pub tick: u64,
    /// Total volume on the pane before the tick (nanolitres).
    pub before_nl: u64,
    /// Volume arriving as rain during the tick (nanolitres).
    pub arrived_nl: u64,
    /// Total volume remaining on the pane after the tick (nanolitres).
    pub on_pane_nl: u64,
    /// Volume leaving the pane as runoff during the tick (nanolitres).
    pub runoff_nl: u64,
    /// Volume evaporated during the tick (nanolitres).
    pub evaporated_nl: u64,
    /// Exact per-tick kernel work counters.
    pub work: FilmTickWork,
    /// Receipt digest from `navier::film`.
    pub digest: u64,
}

impl From<FilmReceipt> for FilmTickSummary {
    fn from(r: FilmReceipt) -> Self {
        Self {
            tick: r.tick().0,
            before_nl: r.before_nl(),
            arrived_nl: r.arrived_nl(),
            on_pane_nl: r.on_pane_nl(),
            runoff_nl: r.runoff_nl(),
            evaporated_nl: r.evaporated_nl(),
            work: r.work(),
            digest: r.digest(),
        }
    }
}

/// Exact certified terminal receipt proving the control goal was achieved while
/// preserving global integer volume conservation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilmGoalReceipt {
    task_id: CanonicalId,
    goal: FilmGoal,
    ticks_completed: u64,
    final_on_pane_nl: u64,
    total_arrived_nl: u64,
    total_runoff_nl: u64,
    total_evaporated_nl: u64,
    final_receipt: FilmTickSummary,
}

impl FilmGoalReceipt {
    /// Canonical identity of the certified [`FilmTask`].
    pub fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }

    /// Goal verified at the horizon.
    pub const fn goal(&self) -> FilmGoal {
        self.goal
    }

    /// Number of committed ticks (equals `task.horizon_ticks()`).
    pub const fn ticks_completed(&self) -> u64 {
        self.ticks_completed
    }

    /// Final volume remaining on the pane (nanolitres).
    pub const fn final_on_pane_nl(&self) -> u64 {
        self.final_on_pane_nl
    }

    /// Cumulative arrived rain volume (nanolitres).
    pub const fn total_arrived_nl(&self) -> u64 {
        self.total_arrived_nl
    }

    /// Cumulative runoff volume (nanolitres).
    pub const fn total_runoff_nl(&self) -> u64 {
        self.total_runoff_nl
    }

    /// Cumulative evaporated volume (nanolitres).
    pub const fn total_evaporated_nl(&self) -> u64 {
        self.total_evaporated_nl
    }

    /// Final tick receipt.
    pub const fn final_receipt(&self) -> FilmTickSummary {
        self.final_receipt
    }
}

/// Summary emitted when the horizon is reached without satisfying [`FilmGoal`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilmHorizonMissed {
    /// Canonical identity of the assigned [`FilmTask`].
    pub task_id: CanonicalId,
    /// Goal that was not met at the horizon.
    pub goal: FilmGoal,
    /// Committed ticks completed.
    pub ticks_completed: u64,
    /// Final pane volume at the horizon (nanolitres).
    pub final_on_pane_nl: u64,
    /// Cumulative arrived volume (nanolitres).
    pub total_arrived_nl: u64,
    /// Cumulative runoff volume (nanolitres).
    pub total_runoff_nl: u64,
    /// Cumulative evaporated volume (nanolitres).
    pub total_evaporated_nl: u64,
    /// Final tick receipt.
    pub final_receipt: FilmTickSummary,
}

/// Non-certifying valid progress outcomes emitted during a [`FilmEnv`] episode.
///
/// Mapped to [`Verdict::Inconclusive`] so binary graders assign zero reward to
/// intermediate steps, lookahead probes, and missed horizons.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FilmProgress {
    /// Intermediate tick committed before reaching `horizon_ticks`.
    TickCommitted(FilmTickSummary),
    /// Speculative lookahead probe evaluated and cancelled (state unchanged).
    Probed(FilmTickSummary),
    /// Horizon reached with exact conservation, but [`FilmGoal`] was not met.
    HorizonMissed(FilmHorizonMissed),
}

/// Typed refusal reason for one [`FilmEnv`] step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum FilmStepRefusal {
    /// Episode already settled or truncated.
    #[error("episode is already closed")]
    EpisodeClosed,
    /// `FilmAction::Probe` was called while probing is disabled.
    #[error("speculative lookahead probe is disabled for this episode")]
    ProbeDisabled,
    /// Proposed wind drift lies outside `[min, max]`.
    #[error("wind drift {drift} outside allowed range [{min}, {max}]")]
    WindOutOfBounds { drift: i16, min: i16, max: i16 },
    /// Episode work budget exhausted prior to evaluating the tick.
    #[error("work budget exceeded: {0}")]
    Budget(#[from] BudgetExceeded),
    /// Underlying `navier::film` kernel refused the tick (e.g., per-tick
    /// capacity/budget limit or overflow).
    #[error("film kernel refused tick ({reason:?})")]
    Kernel {
        /// Exact kernel refusal cause.
        reason: FilmKernelRefusalReason,
        /// Per-tick kernel work performed before refusal.
        work: FilmTickWork,
    },
    /// Internal checkpoint restoration or cumulative conservation failed.
    #[error("checkpoint or ledger invariant failed: {0:?}")]
    Checkpoint(CheckpointError),
    /// Cumulative episode ledger overflowed `u64` or failed global conservation.
    #[error("cumulative film ledger conservation or overflow failure")]
    LedgerInvariant,
}

/// Four-outcome verification verdict emitted by [`FilmEnv::step`].
pub type FilmVerdict = Verdict<FilmGoalReceipt, Infallible, FilmProgress, FilmStepRefusal>;

/// Structured observation visible to a policy before or after a [`FilmEnv`] step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilmObservation {
    /// Canonical identity of the assigned [`FilmTask`].
    pub task_id: CanonicalId,
    /// Current episode lifecycle status.
    pub status: EpisodeStatus,
    /// Number of committed ticks completed so far.
    pub ticks_completed: u64,
    /// Total ticks required to reach the terminal evaluation.
    pub horizon_ticks: u64,
    /// Allowed `(min_drift, max_drift)` wind range.
    pub wind_bounds: (i16, i16),
    /// Whether `FilmAction::Probe` is enabled.
    pub allow_probe: bool,
    /// Terminal goal being evaluated at `horizon_ticks`.
    pub goal: FilmGoal,
    /// Current volume on the pane (nanolitres).
    pub on_pane_nl: u64,
    /// Cumulative rain volume arrived so far (nanolitres).
    pub total_arrived_nl: u64,
    /// Cumulative runoff volume so far (nanolitres).
    pub total_runoff_nl: u64,
    /// Cumulative evaporated volume so far (nanolitres).
    pub total_evaporated_nl: u64,
    /// Published drops in canonical `(y, x, radius)` order.
    pub drops: Vec<FilmDropObservation>,
    /// Most recent committed tick receipt, if any.
    pub last_receipt: Option<FilmTickSummary>,
    /// Most recent speculative probe receipt, if any.
    pub last_probe: Option<FilmTickSummary>,
    /// Most recent refusal reason, if the last action was refused.
    pub last_refusal: Option<FilmStepRefusal>,
    /// Remaining episode work budget.
    pub remaining: WorkUsage,
    /// Monotonic owner lifecycle counters.
    pub counters: OwnerCounters,
}

#[derive(Clone, PartialEq, Eq)]
struct FilmState {
    checkpoint: Checkpoint,
    ticks_completed: u64,
    on_pane_nl: u64,
    total_arrived_nl: u64,
    total_runoff_nl: u64,
    total_evaporated_nl: u64,
    drops: Vec<FilmDropObservation>,
    last_receipt: Option<FilmTickSummary>,
    settled: bool,
    certified_goal: Option<FilmGoalReceipt>,
}

/// Interactive, forkable, work-metered RLVR control environment for `navier::film`.
#[derive(Clone)]
pub struct FilmEnv {
    task: Arc<FilmTask>,
    allow_probe: bool,
    owner: Owner<FilmState>,
    last_probe: Option<FilmTickSummary>,
    last_refusal: Option<FilmStepRefusal>,
}

/// Conservative upper bound on logical `rounds` required by one
/// `DropRegister::prepare` call given current live drop count and per-tick
/// kernel budget, reserved BEFORE restoring the checkpoint or running physics.
fn reserve_tick_work(
    checkpoint_bytes: usize,
    live_drops: usize,
    per_tick: FilmTickBudget,
) -> (u64, u64) {
    let cap = MAX_DROPS as u32;
    let arrivals = per_tick.arrivals.min(cap);
    let merges = per_tick.merges.min(cap.saturating_sub(1));
    let moves = per_tick.moves.min(cap);
    let read_words = (checkpoint_bytes as u64).div_ceil(8).max(1);
    let max_live = live_drops.saturating_add(arrivals as usize).min(MAX_DROPS) as u64;
    // `coalescence::evaluate` inspects every live pair regardless of merge allowance.
    let max_pairs = max_live.saturating_mul(max_live.saturating_sub(1)) / 2;
    let rounds = 1u64
        .saturating_add(u64::from(arrivals))
        .saturating_add(u64::from(merges))
        .saturating_add(u64::from(moves))
        .saturating_add(max_pairs);
    (read_words, rounds)
}

fn collect_drops(reg: &DropRegister<MAX_DROPS>) -> Vec<FilmDropObservation> {
    reg.published()
        .map(|d| FilmDropObservation {
            x: d.x,
            y: d.y,
            radius: d.radius,
            contact_permille: d.contact_permille,
        })
        .collect()
}

impl FilmEnv {
    /// Creates a fresh episode for `task` under `config`.
    pub fn new(task: FilmTask, config: FilmEnvConfig) -> Self {
        Self::from_shared(Arc::new(task), config)
    }

    /// Creates a fresh episode sharing an `Arc<FilmTask>`.
    pub fn from_shared(task: Arc<FilmTask>, config: FilmEnvConfig) -> Self {
        let initial = FilmState {
            checkpoint: task.initial_checkpoint.clone(),
            ticks_completed: 0,
            on_pane_nl: 0,
            total_arrived_nl: 0,
            total_runoff_nl: 0,
            total_evaporated_nl: 0,
            drops: Vec::new(),
            last_receipt: None,
            settled: false,
            certified_goal: None,
        };
        Self {
            task,
            allow_probe: config.allow_probe,
            owner: Owner::new(initial, config.budget),
            last_probe: None,
            last_refusal: None,
        }
    }

    /// Returns the certified goal receipt if the episode ended with [`FilmGoal`]
    /// satisfied under exact integer conservation.
    pub fn certified_goal(&self) -> Option<&FilmGoalReceipt> {
        self.owner.state().certified_goal.as_ref()
    }

    /// Whether speculative lookahead probing is enabled.
    pub const fn allow_probe(&self) -> bool {
        self.allow_probe
    }

    fn step_verdict(&mut self, action: FilmAction) -> (FilmVerdict, WorkUsage) {
        if self.status().is_done() {
            let reason = FilmStepRefusal::EpisodeClosed;
            self.last_refusal = Some(reason);
            return (Verdict::Refused(reason), WorkUsage::ZERO);
        }

        let usage_before = self.owner.meter().used();
        let task = Arc::clone(&self.task);
        let allow_probe = self.allow_probe;

        let prepared = self.owner.prepare(|state, charge| {
            let (wind_drift, is_probe) = match action {
                FilmAction::Step { wind_drift } => (wind_drift, false),
                FilmAction::Probe { wind_drift } => {
                    if !allow_probe {
                        return Err(PrepareError::Rejected(FilmStepRefusal::ProbeDisabled));
                    }
                    (wind_drift, true)
                }
            };

            let (min_w, max_w) = task.wind_bounds();
            if wind_drift < min_w || wind_drift > max_w {
                return Err(PrepareError::Rejected(FilmStepRefusal::WindOutOfBounds {
                    drift: wind_drift,
                    min: min_w,
                    max: max_w,
                }));
            }

            let (read_words, rounds) = reserve_tick_work(
                state.checkpoint.as_bytes().len(),
                state.drops.len(),
                task.per_tick_budget(),
            );
            charge
                .charge(WorkUsage {
                    read_words,
                    rounds,
                    actions: 0,
                })
                .map_err(PrepareError::Budget)?;

            let mut reg = DropRegister::<MAX_DROPS>::restore(&state.checkpoint)
                .map_err(|e| PrepareError::Rejected(FilmStepRefusal::Checkpoint(e)))?;
            let tick = Tick(state.ticks_completed);
            let pending = reg
                .prepare(
                    tick,
                    task.rain_seed(),
                    Wind { drift: wind_drift },
                    task.per_tick_budget(),
                )
                .map_err(|FilmKernelRefusal { reason, work }| {
                    PrepareError::Rejected(FilmStepRefusal::Kernel { reason, work })
                })?;

            if is_probe {
                // Speculative lookahead: evaluate the receipt on the temporary
                // restored copy, then return it as preparation metadata so the
                // caller cancels `Prepared` via `prep.cancel()`, leaving
                // committed state untouched and billing `OwnerCounters::cancelled`.
                let receipt = DropRegister::commit(pending);
                let summary = FilmTickSummary::from(receipt);
                return Ok((
                    state.clone(),
                    Verdict::Inconclusive(FilmProgress::Probed(summary)),
                ));
            }

            let receipt = DropRegister::commit(pending);
            let summary = FilmTickSummary::from(receipt);
            let next_ticks = state
                .ticks_completed
                .checked_add(1)
                .ok_or(PrepareError::Rejected(FilmStepRefusal::LedgerInvariant))?;
            let total_arrived = state
                .total_arrived_nl
                .checked_add(summary.arrived_nl)
                .ok_or(PrepareError::Rejected(FilmStepRefusal::LedgerInvariant))?;
            let total_runoff = state
                .total_runoff_nl
                .checked_add(summary.runoff_nl)
                .ok_or(PrepareError::Rejected(FilmStepRefusal::LedgerInvariant))?;
            let total_evaporated = state
                .total_evaporated_nl
                .checked_add(summary.evaporated_nl)
                .ok_or(PrepareError::Rejected(FilmStepRefusal::LedgerInvariant))?;

            let accounted = summary
                .on_pane_nl
                .checked_add(total_runoff)
                .and_then(|v| v.checked_add(total_evaporated));
            if accounted != Some(total_arrived) {
                return Err(PrepareError::Rejected(FilmStepRefusal::LedgerInvariant));
            }

            let mut next = FilmState {
                checkpoint: reg.checkpoint(),
                ticks_completed: next_ticks,
                on_pane_nl: summary.on_pane_nl,
                total_arrived_nl: total_arrived,
                total_runoff_nl: total_runoff,
                total_evaporated_nl: total_evaporated,
                drops: collect_drops(&reg),
                last_receipt: Some(summary),
                settled: false,
                certified_goal: None,
            };

            if next_ticks == task.horizon_ticks() {
                next.settled = true;
                if task.goal().is_satisfied(summary.on_pane_nl, total_runoff) {
                    let goal_receipt = FilmGoalReceipt {
                        task_id: task.task_id().clone(),
                        goal: task.goal(),
                        ticks_completed: next_ticks,
                        final_on_pane_nl: summary.on_pane_nl,
                        total_arrived_nl: total_arrived,
                        total_runoff_nl: total_runoff,
                        total_evaporated_nl: total_evaporated,
                        final_receipt: summary,
                    };
                    next.certified_goal = Some(goal_receipt.clone());
                    Ok((next, Verdict::Certified(goal_receipt)))
                } else {
                    let missed = FilmHorizonMissed {
                        task_id: task.task_id().clone(),
                        goal: task.goal(),
                        ticks_completed: next_ticks,
                        final_on_pane_nl: summary.on_pane_nl,
                        total_arrived_nl: total_arrived,
                        total_runoff_nl: total_runoff,
                        total_evaporated_nl: total_evaporated,
                        final_receipt: summary,
                    };
                    Ok((
                        next,
                        Verdict::Inconclusive(FilmProgress::HorizonMissed(missed)),
                    ))
                }
            } else {
                Ok((
                    next,
                    Verdict::Inconclusive(FilmProgress::TickCommitted(summary)),
                ))
            }
        });

        match prepared {
            Ok(prep) => {
                if let Verdict::Inconclusive(FilmProgress::Probed(summary)) = prep.metadata() {
                    let summary = *summary;
                    let cancel = prep.cancel();
                    self.last_probe = Some(summary);
                    self.last_refusal = None;
                    (
                        Verdict::Inconclusive(FilmProgress::Probed(summary)),
                        cancel.charged,
                    )
                } else {
                    let receipt = prep.commit();
                    self.last_refusal = None;
                    (receipt.metadata, receipt.charged)
                }
            }
            Err(PrepareError::Budget(exceeded)) => {
                let reason = FilmStepRefusal::Budget(exceeded);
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

impl Environment for FilmEnv {
    type Task = FilmTask;
    type Action = FilmAction;
    type Observation = FilmObservation;
    type Verdict = FilmVerdict;

    fn task(&self) -> &Self::Task {
        &self.task
    }

    fn task_id(&self) -> &CanonicalId {
        self.task.task_id()
    }

    fn status(&self) -> EpisodeStatus {
        if self.owner.state().settled {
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
        let state = self.owner.state();
        FilmObservation {
            task_id: self.task.task_id().clone(),
            status: self.status(),
            ticks_completed: state.ticks_completed,
            horizon_ticks: self.task.horizon_ticks(),
            wind_bounds: self.task.wind_bounds(),
            allow_probe: self.allow_probe,
            goal: self.task.goal(),
            on_pane_nl: state.on_pane_nl,
            total_arrived_nl: state.total_arrived_nl,
            total_runoff_nl: state.total_runoff_nl,
            total_evaporated_nl: state.total_evaporated_nl,
            drops: state.drops.clone(),
            last_receipt: state.last_receipt,
            last_probe: self.last_probe,
            last_refusal: self.last_refusal,
            remaining: self.remaining(),
            counters: self.counters(),
        }
    }

    fn step(&mut self, action: Self::Action) -> StepOutcome<Self::Observation, Self::Verdict> {
        let (verdict, step_usage) = self.step_verdict(action);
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
}

/// One batch evaluation request pairing a [`FilmTask`] with an action sequence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilmBatchItem {
    /// Assigned film control task.
    pub task: FilmTask,
    /// Episode configuration (budget and probe allowance).
    pub config: FilmEnvConfig,
    /// Ordered actions to apply.
    pub actions: Vec<FilmAction>,
}

/// Summary of one evaluated [`FilmEnv`] batch episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilmBatchResult {
    /// Canonical identity of the assigned task.
    pub task_id: CanonicalId,
    /// Final episode status.
    pub status: EpisodeStatus,
    /// Certified terminal goal receipt if achieved.
    pub certified_goal: Option<FilmGoalReceipt>,
    /// Cumulative logical work billed.
    pub total_usage: WorkUsage,
    /// Monotonic owner lifecycle counters.
    pub counters: OwnerCounters,
    /// Per-step verdicts in execution order.
    pub verdicts: Vec<FilmVerdict>,
}

/// Evaluates a batch of `film` control rollouts in parallel, preserving exact
/// input order and avoiding unused observation allocation.
pub fn evaluate_film_batch(
    items: &[FilmBatchItem],
    max_workers: usize,
) -> io::Result<Vec<FilmBatchResult>> {
    eval_batch_parallel(items, max_workers, |item| {
        let mut env = FilmEnv::new(item.task.clone(), item.config);
        let mut verdicts = Vec::with_capacity(item.actions.len());
        for &action in &item.actions {
            let (verdict, _) = env.step_verdict(action);
            verdicts.push(verdict);
        }
        FilmBatchResult {
            task_id: env.task_id().clone(),
            status: env.status(),
            certified_goal: env.certified_goal().cloned(),
            total_usage: env.usage(),
            counters: env.counters(),
            verdicts,
        }
    })
}

/// Output of [`generate_film_task`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedFilmTask {
    /// Public validated control task.
    pub task: FilmTask,
    /// Seed that deterministically produced this task.
    pub seed: u64,
    /// Curriculum difficulty tier.
    pub difficulty: Difficulty,
    /// Constant wind drift verified during generation to achieve `task.goal()`.
    pub reference_wind_drift: i16,
}

fn default_bands() -> [VolumeBand; 8] {
    [
        VolumeBand {
            max_volume_nl: 50,
            slide_cells_per_tick: 0,
            radius: 1,
            contact_permille: 450,
        },
        VolumeBand {
            max_volume_nl: 120,
            slide_cells_per_tick: 1,
            radius: 2,
            contact_permille: 500,
        },
        VolumeBand {
            max_volume_nl: 250,
            slide_cells_per_tick: 1,
            radius: 3,
            contact_permille: 550,
        },
        VolumeBand {
            max_volume_nl: 450,
            slide_cells_per_tick: 2,
            radius: 4,
            contact_permille: 600,
        },
        VolumeBand {
            max_volume_nl: 800,
            slide_cells_per_tick: 2,
            radius: 5,
            contact_permille: 650,
        },
        VolumeBand {
            max_volume_nl: 1400,
            slide_cells_per_tick: 3,
            radius: 6,
            contact_permille: 700,
        },
        VolumeBand {
            max_volume_nl: 2500,
            slide_cells_per_tick: 4,
            radius: 7,
            contact_permille: 750,
        },
        VolumeBand {
            max_volume_nl: u32::MAX,
            slide_cells_per_tick: 5,
            radius: 8,
            contact_permille: 800,
        },
    ]
}

fn simulate_constant_wind(
    pane: Pane,
    law: FilmLaw,
    rain_seed: FilmSeed,
    horizon_ticks: u64,
    per_tick: FilmTickBudget,
    wind_drift: i16,
) -> Option<(u64, u64)> {
    let mut reg = DropRegister::<MAX_DROPS>::new(pane, law).ok()?;
    let mut total_runoff = 0u64;
    let mut last_on_pane = 0u64;
    for t in 0..horizon_ticks {
        let pending = reg
            .prepare(Tick(t), rain_seed, Wind { drift: wind_drift }, per_tick)
            .ok()?;
        let receipt = DropRegister::commit(pending);
        total_runoff = total_runoff.checked_add(receipt.runoff_nl())?;
        last_on_pane = receipt.on_pane_nl();
    }
    Some((last_on_pane, total_runoff))
}

/// Deterministically generates a validated, guaranteed-solvable [`FilmTask`]
/// calibrated across `(seed, difficulty)`.
pub fn generate_film_task(seed: u64, difficulty: Difficulty) -> GeneratedFilmTask {
    let mut rng = SplitMix64::new(seed ^ 0xF11D_0B00_5EED_2026);

    let (cols, rows, horizon_ticks, wind_bound, attempts, chance_permille, evap) = match difficulty
    {
        Difficulty::Easy => (
            rng.gen_range_usize(8, 12) as u16,
            rng.gen_range_usize(8, 12) as u16,
            rng.gen_range_usize(6, 10) as u64,
            2i16,
            rng.gen_range_usize(2, 4) as u8,
            rng.gen_range_usize(500, 750) as u16,
            rng.gen_range_usize(5, 15) as u32,
        ),
        Difficulty::Medium => (
            rng.gen_range_usize(10, 16) as u16,
            rng.gen_range_usize(10, 16) as u16,
            rng.gen_range_usize(10, 15) as u64,
            3i16,
            rng.gen_range_usize(3, 5) as u8,
            rng.gen_range_usize(550, 800) as u16,
            rng.gen_range_usize(3, 10) as u32,
        ),
        Difficulty::Hard => (
            rng.gen_range_usize(12, 20) as u16,
            rng.gen_range_usize(12, 20) as u16,
            rng.gen_range_usize(14, 20) as u64,
            4i16,
            rng.gen_range_usize(3, 6) as u8,
            rng.gen_range_usize(600, 850) as u16,
            rng.gen_range_usize(2, 8) as u32,
        ),
    };

    let pane = Pane::new(cols, rows, 32).expect("generated pane fits u16 coordinates");
    let rain_seed = FilmSeed(rng.next_u64());
    let wind_bounds = (-wind_bound, wind_bound);
    let per_tick_budget = FilmTickBudget {
        arrivals: MAX_DROPS as u32,
        merges: (MAX_DROPS - 1) as u32,
        moves: MAX_DROPS as u32,
    };

    // Probe candidate constant-wind trajectories `[-wind_bound, 0, +wind_bound]`.
    // If intense rain hits `MAX_DROPS` capacity on every candidate, step down
    // `attempts` deterministically until at least one trajectory completes all
    // `horizon_ticks` without kernel refusal so solvability is guaranteed.
    let candidates = [-wind_bound, 0, wind_bound];
    let mut cur_attempts = attempts;
    let (law, samples) = loop {
        let rain =
            Rain::new(cur_attempts, chance_permille, 120, 420).expect("generated rain is valid");
        let law =
            FilmLaw::new(100, default_bands(), 1, evap, rain).expect("generated law is valid");
        let mut ok_samples = Vec::new();
        for &w in &candidates {
            if let Some((final_pane, runoff)) =
                simulate_constant_wind(pane, law, rain_seed, horizon_ticks, per_tick_budget, w)
            {
                ok_samples.push((w, final_pane, runoff));
            }
        }
        if !ok_samples.is_empty() || cur_attempts <= 1 {
            assert!(
                !ok_samples.is_empty(),
                "film generator could not find a feasible trajectory at attempts=1"
            );
            break (law, ok_samples);
        }
        cur_attempts -= 1;
    };

    let best_runoff = *samples
        .iter()
        .max_by_key(|&&(_, _, runoff)| runoff)
        .expect("non-empty verified samples");
    let best_clean = *samples
        .iter()
        .min_by_key(|&&(_, final_pane, _)| final_pane)
        .expect("non-empty verified samples");
    let mid_sample = samples
        .iter()
        .copied()
        .find(|&(w, _, _)| w == 0)
        .unwrap_or(samples[0]);

    let (goal, reference_wind_drift) = match rng.gen_below(3) {
        0 => (
            FilmGoal::RunoffAtLeast {
                min_runoff_nl: best_runoff.2,
            },
            best_runoff.0,
        ),
        1 => (
            FilmGoal::MaxFinalPane {
                max_on_pane_nl: best_clean.1,
            },
            best_clean.0,
        ),
        _ => {
            let tol = match difficulty {
                Difficulty::Easy => 200u64,
                Difficulty::Medium => 80u64,
                Difficulty::Hard => 20u64,
            };
            let min_nl = mid_sample.1.saturating_sub(tol);
            let max_nl = mid_sample.1.saturating_add(tol);
            (
                FilmGoal::RetainWithin {
                    min_on_pane_nl: min_nl,
                    max_on_pane_nl: max_nl,
                },
                mid_sample.0,
            )
        }
    };

    let task = FilmTask::new(
        pane,
        law,
        rain_seed,
        horizon_ticks,
        wind_bounds,
        per_tick_budget,
        goal,
    )
    .expect("generated film task is valid");

    GeneratedFilmTask {
        task,
        seed,
        difficulty,
        reference_wind_drift,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grader::BinaryVerdictGrader;
    use crate::protocol::replay_episode;

    #[test]
    fn probe_lookahead_fork_conservation_and_settlement_work_end_to_end() {
        let generated = generate_film_task(7, Difficulty::Easy);
        let grader = BinaryVerdictGrader::new(1.0, 0.2).unwrap();
        let mut env = FilmEnv::new(
            generated.task.clone(),
            FilmEnvConfig {
                budget: DEFAULT_FILM_BUDGET,
                allow_probe: true,
            },
        );
        assert_eq!(env.status(), EpisodeStatus::Running);

        // Speculative probe inspects tick 0 receipt without advancing tick count
        // or incrementing committed counter, while honestly billing cancelled work.
        let p = env.step(FilmAction::Probe {
            wind_drift: generated.reference_wind_drift,
        });
        assert_eq!(p.status, EpisodeStatus::Running);
        assert_eq!(p.observation.ticks_completed, 0);
        assert!(matches!(
            p.verdict,
            Verdict::Inconclusive(FilmProgress::Probed(_))
        ));
        assert!(p.observation.last_probe.is_some());
        assert_eq!(p.counters.attempted, 1);
        assert_eq!(p.counters.committed, 0);
        assert_eq!(p.counters.cancelled, 1);
        assert_eq!(p.counters.refused, 0);
        assert!(
            p.step_usage.actions == 1 && p.step_usage.read_words > 0 && p.step_usage.rounds > 0
        );
        assert_eq!(
            grader.grade(&p.verdict, p.total_usage, env.budget()).reward,
            0.0
        );

        // Out-of-bounds wind drift refuses before restoring checkpoint or spending rounds.
        let (min_w, max_w) = generated.task.wind_bounds();
        let oob = env.step(FilmAction::Step {
            wind_drift: max_w + 1,
        });
        assert_eq!(
            oob.verdict,
            Verdict::Refused(FilmStepRefusal::WindOutOfBounds {
                drift: max_w + 1,
                min: min_w,
                max: max_w,
            })
        );
        assert_eq!(oob.step_usage.read_words, 0);
        assert_eq!(oob.step_usage.rounds, 0);
        assert_eq!(oob.step_usage.actions, 1);

        // Fork mid-episode and run the reference wind policy to horizon.
        let mut branch = env.fork();
        let mut last_verdict = None;
        for _ in 0..generated.task.horizon_ticks() {
            let out = branch.step(FilmAction::Step {
                wind_drift: generated.reference_wind_drift,
            });
            // Exact global integer conservation at every tick.
            assert_eq!(
                out.observation.on_pane_nl
                    + out.observation.total_runoff_nl
                    + out.observation.total_evaporated_nl,
                out.observation.total_arrived_nl
            );
            last_verdict = Some(out.verdict);
        }
        assert_eq!(branch.status(), EpisodeStatus::Settled);
        let final_verdict = last_verdict.unwrap();
        let cert = final_verdict
            .certified()
            .expect("reference policy must satisfy generated goal");
        assert_eq!(cert.task_id(), generated.task.task_id());
        assert_eq!(cert.ticks_completed(), generated.task.horizon_ticks());
        assert_eq!(branch.counters().committed, generated.task.horizon_ticks());
        assert_eq!(branch.counters().cancelled, 1);
        assert_eq!(branch.counters().refused, 1);
        assert!(
            grader
                .grade(&final_verdict, branch.usage(), branch.budget())
                .reward
                >= 0.5
        );

        // Original unbranched env is still at tick 0.
        assert_eq!(env.observation().ticks_completed, 0);

        // Closed episode refuses trailing actions with zero charge.
        let closed = branch.step(FilmAction::Step { wind_drift: 0 });
        assert_eq!(
            closed.verdict,
            Verdict::Refused(FilmStepRefusal::EpisodeClosed)
        );
        assert_eq!(closed.step_usage, WorkUsage::ZERO);
    }

    #[test]
    fn missed_horizon_earns_zero_reward_and_probe_disabled_is_enforced() {
        let base = generate_film_task(3, Difficulty::Easy);
        // Impossible runoff goal (`u64::MAX`) guarantees HorizonMissed.
        let impossible = FilmTask::new(
            base.task.pane(),
            base.task.law(),
            base.task.rain_seed(),
            3,
            base.task.wind_bounds(),
            base.task.per_tick_budget(),
            FilmGoal::RunoffAtLeast {
                min_runoff_nl: u64::MAX,
            },
        )
        .unwrap();
        assert_ne!(impossible.task_id(), base.task.task_id());

        let mut env = FilmEnv::new(
            impossible,
            FilmEnvConfig {
                budget: DEFAULT_FILM_BUDGET,
                allow_probe: false,
            },
        );
        let p = env.step(FilmAction::Probe { wind_drift: 0 });
        assert_eq!(p.verdict, Verdict::Refused(FilmStepRefusal::ProbeDisabled));

        let mut final_out = None;
        for _ in 0..3 {
            final_out = Some(env.step(FilmAction::Step { wind_drift: 0 }));
        }
        let last = final_out.unwrap();
        assert_eq!(last.status, EpisodeStatus::Settled);
        assert!(matches!(
            last.verdict,
            Verdict::Inconclusive(FilmProgress::HorizonMissed(_))
        ));
        assert!(env.certified_goal().is_none());
        let grader = BinaryVerdictGrader::default();
        assert_eq!(
            grader
                .grade(&last.verdict, last.total_usage, env.budget())
                .reward,
            0.0
        );
    }

    #[test]
    fn generated_tasks_across_all_difficulties_are_solvable_and_batch_replays_match() {
        let mut batch_items = Vec::new();
        for difficulty in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
            for seed in 0u64..5 {
                let g = generate_film_task(seed, difficulty);
                assert_eq!(g, generate_film_task(seed, difficulty));
                let actions = vec![
                    FilmAction::Step {
                        wind_drift: g.reference_wind_drift,
                    };
                    g.task.horizon_ticks() as usize
                ];
                batch_items.push(FilmBatchItem {
                    task: g.task,
                    config: FilmEnvConfig::default(),
                    actions,
                });
            }
        }

        let results = evaluate_film_batch(&batch_items, 4).unwrap();
        assert_eq!(results.len(), batch_items.len());
        for (item, res) in batch_items.iter().zip(results.iter()) {
            assert_eq!(res.task_id, *item.task.task_id());
            assert_eq!(res.status, EpisodeStatus::Settled);
            assert!(res.certified_goal.is_some());
        }

        // Deterministic replay check on first item.
        let env = FilmEnv::new(batch_items[0].task.clone(), batch_items[0].config);
        let replay = replay_episode(env, batch_items[0].actions.clone());
        assert_eq!(replay.task_id, results[0].task_id);
        assert_eq!(replay.final_status, results[0].status);
        assert_eq!(replay.total_usage, results[0].total_usage);
        assert_eq!(replay.step_verdicts, results[0].verdicts);
    }

    #[test]
    fn tight_budget_and_invalid_task_parameters_refuse_cleanly() {
        let g = generate_film_task(1, Difficulty::Easy);
        assert!(matches!(
            FilmTask::new(
                g.task.pane(),
                g.task.law(),
                g.task.rain_seed(),
                0,
                (-1, 1),
                g.task.per_tick_budget(),
                g.task.goal(),
            ),
            Err(FilmTaskError::ZeroHorizon)
        ));
        assert!(matches!(
            FilmTask::new(
                g.task.pane(),
                g.task.law(),
                g.task.rain_seed(),
                5,
                (2, -1),
                g.task.per_tick_budget(),
                g.task.goal(),
            ),
            Err(FilmTaskError::InvalidWindBounds { min: 2, max: -1 })
        ));
        assert!(matches!(
            FilmTask::new(
                g.task.pane(),
                g.task.law(),
                g.task.rain_seed(),
                5,
                (-1, 1),
                g.task.per_tick_budget(),
                FilmGoal::RetainWithin {
                    min_on_pane_nl: 200,
                    max_on_pane_nl: 100,
                },
            ),
            Err(FilmTaskError::InvalidGoalBounds { min: 200, max: 100 })
        ));

        // Zero per-tick arrival allowance causes a kernel refusal on rainy ticks
        // while preserving tick 0 state and retaining billed work.
        let kernel_refuse_task = FilmTask::new(
            g.task.pane(),
            g.task.law(),
            g.task.rain_seed(),
            4,
            (-1, 1),
            FilmTickBudget {
                arrivals: 0,
                merges: 0,
                moves: 0,
            },
            g.task.goal(),
        )
        .unwrap();
        let mut env_k = FilmEnv::new(kernel_refuse_task, FilmEnvConfig::default());
        let sk = env_k.step(FilmAction::Step { wind_drift: 0 });
        assert!(matches!(
            sk.verdict,
            Verdict::Refused(FilmStepRefusal::Kernel {
                reason: FilmKernelRefusalReason::Arrivals,
                ..
            })
        ));
        assert_eq!(sk.observation.ticks_completed, 0);
        assert!(sk.step_usage.read_words > 0 && sk.step_usage.rounds > 0);
        assert_eq!(sk.counters.refused, 1);

        // Single-field task identity sensitivity checks.
        let t_seed = FilmTask::new(
            g.task.pane(),
            g.task.law(),
            FilmSeed(g.task.rain_seed().0.wrapping_add(1)),
            g.task.horizon_ticks(),
            g.task.wind_bounds(),
            g.task.per_tick_budget(),
            g.task.goal(),
        )
        .unwrap();
        let t_horizon = FilmTask::new(
            g.task.pane(),
            g.task.law(),
            g.task.rain_seed(),
            g.task.horizon_ticks() + 1,
            g.task.wind_bounds(),
            g.task.per_tick_budget(),
            g.task.goal(),
        )
        .unwrap();
        let t_wind = FilmTask::new(
            g.task.pane(),
            g.task.law(),
            g.task.rain_seed(),
            g.task.horizon_ticks(),
            (g.task.wind_bounds().0 - 1, g.task.wind_bounds().1),
            g.task.per_tick_budget(),
            g.task.goal(),
        )
        .unwrap();
        let t_goal = FilmTask::new(
            g.task.pane(),
            g.task.law(),
            g.task.rain_seed(),
            g.task.horizon_ticks(),
            g.task.wind_bounds(),
            g.task.per_tick_budget(),
            FilmGoal::RunoffAtLeast {
                min_runoff_nl: u64::MAX,
            },
        )
        .unwrap();
        assert_ne!(g.task.task_id(), t_seed.task_id());
        assert_ne!(g.task.task_id(), t_horizon.task_id());
        assert_ne!(g.task.task_id(), t_wind.task_id());
        assert_ne!(g.task.task_id(), t_goal.task_id());

        // Zero rounds budget refuses before restoring checkpoint or running physics.
        let mut env = FilmEnv::new(
            g.task,
            FilmEnvConfig {
                budget: WorkBudget::new(1000, 0, 4),
                allow_probe: true,
            },
        );
        let s = env.step(FilmAction::Step { wind_drift: 0 });
        assert!(matches!(
            s.verdict,
            Verdict::Refused(FilmStepRefusal::Budget(BudgetExceeded {
                resource: navier_core::WorkResource::Rounds,
                ..
            }))
        ));
        assert_eq!(s.step_usage.actions, 1);
        assert_eq!(s.step_usage.read_words, 0);
        assert_eq!(s.step_usage.rounds, 0);
        assert_eq!(s.observation.ticks_completed, 0);
    }
}
