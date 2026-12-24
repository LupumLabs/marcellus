//! Interactive RLVR environment, procedural PDE generator, exact width-tightening
//! grader, and parallel batch evaluator for `navier::barrier` moving-sphere
//! cumulative barrier enclosures.
//!
//! Policies submit untrusted `(upper_deficit, lower_deficit)` polynomial-slab
//! histories over a fixed positive horizon. The environment replays every
//! candidate through `navier::barrier::evaluate` under [`navier_core::Owner`],
//! bills exact rational operations (`read_words`) and visited boxes (`rounds`)
//! on both acceptance and refusal, monotonically intersects verified release
//! intervals `[lower, upper]`, and exposes pinpoint PDE stage refusals
//! (`Initial`, `Slope`, `Bulk`, `Kinetic`, `OuterBoundary`, `SpatialJoin`,
//! `TemporalJoin`, `Zero`, `Radius`).

use std::io;
use std::sync::Arc;

use navier::barrier::{
    AmountBounds, Boundary, Budget as BarrierBudget, CheckError, Graph, InputError, Mesh,
    Observation, Pair, Parameters, Problem, Proposal, Refinement, ReleaseInterval, Scalar, Slab,
    StartupError, evaluate, propose_startup,
};
use navier_action::poly::{cmp_canonical_rational, eq_rational_safe};
use navier_core::{
    BudgetExceeded, CanonicalId, FrameError, FrameWriter, OwnerCounters, Verdict, WorkBudget,
    WorkUsage,
};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use thiserror::Error;

use crate::action::eq_opt_rational_safe;
use crate::episode::{Episode, Turn, episode_accessors, outcome};
use crate::grader::{GraderError, TaskBoundReceipt, normalized_work_ratio, unit_ratio_to_f64_rne};
use crate::protocol::{
    Difficulty, Environment, EpisodeStatus, SplitMix64, StepOutcome, eval_batch_parallel,
};

/// Canonical framing tag for [`BarrierTask`] identities.
pub const BARRIER_TASK_ID_TAG: &str = "navier.env.barrier.task.v1";

/// Maximum encoded canonical identity size for a [`BarrierTask`].
pub const MAX_BARRIER_TASK_ID_BYTES: usize = 16 * 1024;

/// Maximum rational operations admitted by one `navier::barrier::evaluate` call.
pub const BARRIER_MAX_OPS_PER_EVAL: u64 = 4_000_000;

/// Maximum Bernstein boxes admitted by one `navier::barrier::evaluate` call.
pub const BARRIER_MAX_BOXES_PER_EVAL: u32 = 4_096;

/// Default work budget for multi-turn `navier::barrier` episodes.
pub const DEFAULT_BARRIER_BUDGET: WorkBudget = WorkBudget::new(
    BARRIER_MAX_OPS_PER_EVAL,
    BARRIER_MAX_BOXES_PER_EVAL as u64,
    8,
);

/// Maximum bit width admitted for an optional `target_width` rational threshold.
const MAX_TARGET_WIDTH_BITS: u64 = 4096;

/// Procedural PDE family for generated [`BarrierTask`] instances.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BarrierTaskFamily {
    /// Empty or low-solute annulus where a curved quadratic lower barrier
    /// strictly raises the certified release lower bound above zero.
    CurvedImproving,
    /// Saturated annulus under a controlled boundary where a stationary pair
    /// certifies exact zero release `[0, 0]`, eliminating the positive fallback width.
    SaturatedZeroRelease,
    /// Multi-shell preparation with nonzero uncertain shell amounts where
    /// multi-slab / multi-patch barriers must satisfy all nine PDE stages.
    MultiShellUncertain,
}

impl BarrierTaskFamily {
    /// Stable machine-readable identifier for logging and curriculum metadata.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CurvedImproving => "curved_improving",
            Self::SaturatedZeroRelease => "saturated_zero_release",
            Self::MultiShellUncertain => "multi_shell_uncertain",
        }
    }
}

/// Errors constructing a [`BarrierTask`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BarrierTaskError {
    /// Underlying problem or horizon failed `navier::barrier` admission.
    #[error("invalid barrier problem or horizon: {0}")]
    Input(#[from] InputError),
    /// Optional `target_width` was negative or exceeded the canonical rational bit cap.
    #[error("target_width must be nonnegative and fit within 4096-bit rational bounds")]
    InvalidTargetWidth,
    /// Canonical task identity framing exceeded capacity or failed encoding.
    #[error("failed to frame canonical barrier task identity: {0}")]
    Frame(#[from] FrameError),
}

fn scalar_to_rational(s: Scalar) -> BigRational {
    BigRational::new(BigInt::from(s.numerator()), BigInt::from(s.denominator()))
}

fn write_scalar(writer: &mut FrameWriter, s: Scalar) -> Result<(), FrameError> {
    writer.write_i64(s.numerator())?;
    writer.write_u64(s.denominator())
}

fn write_rational_checked(
    writer: &mut FrameWriter,
    r: &BigRational,
    cap: usize,
) -> Result<(), FrameError> {
    let num_len = if r.is_zero() {
        0usize
    } else {
        usize::try_from(r.numer().magnitude().bits().div_ceil(8))
            .map_err(|_| FrameError::CapacityExceeded)?
    };
    let den_len = usize::try_from(r.denom().magnitude().bits().div_ceil(8))
        .map_err(|_| FrameError::CapacityExceeded)?;
    if num_len > usize::from(u16::MAX) || den_len > usize::from(u16::MAX) {
        return Err(FrameError::LengthOverflow);
    }
    let needed = writer
        .len()
        .checked_add(5)
        .and_then(|n| n.checked_add(num_len))
        .and_then(|n| n.checked_add(den_len))
        .ok_or(FrameError::CapacityExceeded)?;
    if needed > cap {
        return Err(FrameError::CapacityExceeded);
    }
    let num_be = if r.is_zero() {
        Vec::new()
    } else {
        r.numer().magnitude().to_bytes_be()
    };
    let den_be = r.denom().magnitude().to_bytes_be();
    writer.write_rational_parts(r.is_negative(), &num_be, &den_be)
}

fn frame_barrier_task_id(
    problem: &Problem,
    horizon: Scalar,
    target_width: Option<&BigRational>,
) -> Result<CanonicalId, FrameError> {
    let mut writer = FrameWriter::new(BARRIER_TASK_ID_TAG, MAX_BARRIER_TASK_ID_BYTES)?;
    let p = problem.parameters();
    write_scalar(&mut writer, p.epsilon)?;
    write_scalar(&mut writer, p.kappa)?;
    write_scalar(&mut writer, p.outer_radius)?;
    write_scalar(&mut writer, p.minimum_radius)?;
    match p.boundary {
        Boundary::Closed => writer.write_u8(0)?,
        Boundary::Controlled(c) => {
            writer.write_u8(1)?;
            write_scalar(&mut writer, c)?;
        }
    }
    let obs = problem.observations();
    writer.write_u64(obs.len() as u64)?;
    for o in obs {
        write_scalar(&mut writer, o.outer_radius)?;
        write_rational_checked(&mut writer, o.amount.lower(), MAX_BARRIER_TASK_ID_BYTES)?;
        write_rational_checked(&mut writer, o.amount.upper(), MAX_BARRIER_TASK_ID_BYTES)?;
    }
    write_scalar(&mut writer, horizon)?;
    match target_width {
        None => writer.write_bool(false)?,
        Some(w) => {
            writer.write_bool(true)?;
            write_rational_checked(&mut writer, w, MAX_BARRIER_TASK_ID_BYTES)?;
        }
    }
    Ok(writer.finish())
}

/// Validated, canonically identified `navier::barrier` moving-sphere PDE task.
#[derive(Clone, Debug)]
pub struct BarrierTask {
    problem: Problem,
    horizon: Scalar,
    horizon_exact: BigRational,
    fallback: ReleaseInterval,
    fallback_width: BigRational,
    target_width: Option<BigRational>,
    task_id: CanonicalId,
}

impl PartialEq for BarrierTask {
    fn eq(&self, other: &Self) -> bool {
        self.task_id == other.task_id
    }
}

impl Eq for BarrierTask {}

impl BarrierTask {
    /// Validates that `horizon` is a feasible common horizon for `problem`
    /// (computing and caching the exact fallback release interval), validates
    /// any optional nonnegative `target_width`, and builds a canonical identity.
    pub fn new(
        problem: Problem,
        horizon: Scalar,
        target_width: Option<BigRational>,
    ) -> Result<Self, BarrierTaskError> {
        let fallback = problem.fallback(horizon)?;
        if let Some(ref w) = target_width
            && (w.is_negative()
                || !w.denom().is_positive()
                || w.numer().bits() > MAX_TARGET_WIDTH_BITS
                || w.denom().bits() > MAX_TARGET_WIDTH_BITS
                || !w.numer().magnitude().gcd(w.denom().magnitude()).is_one())
        {
            return Err(BarrierTaskError::InvalidTargetWidth);
        }
        let task_id = frame_barrier_task_id(&problem, horizon, target_width.as_ref())?;
        let horizon_exact = scalar_to_rational(horizon);
        let fallback_width = fallback.upper() - fallback.lower();
        Ok(Self {
            problem,
            horizon,
            horizon_exact,
            fallback,
            fallback_width,
            target_width,
            task_id,
        })
    }

    /// Borrows the validated moving-sphere [`Problem`].
    pub fn problem(&self) -> &Problem {
        &self.problem
    }

    /// Required common positive time horizon for every submitted barrier pair.
    pub fn horizon(&self) -> Scalar {
        self.horizon
    }

    /// Exact rational representation of [`Self::horizon`].
    pub fn horizon_exact(&self) -> &BigRational {
        &self.horizon_exact
    }

    /// Analytic fallback release interval `[0, upper]` at [`Self::horizon`].
    pub fn fallback(&self) -> &ReleaseInterval {
        &self.fallback
    }

    /// Exact width `fallback.upper() - fallback.lower()` of the analytic fallback.
    pub fn fallback_width(&self) -> &BigRational {
        &self.fallback_width
    }

    /// Optional exact width threshold `upper - lower <= target_width` for auto-settlement.
    pub fn target_width(&self) -> Option<&BigRational> {
        self.target_width.as_ref()
    }

    /// Canonical byte identity (`navier.env.barrier.task.v1`).
    pub fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }
}

/// Policy action submitted on one turn of a [`BarrierEnv`] episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BarrierAction {
    /// Submit a candidate `(upper_deficit, lower_deficit)` polynomial-slab history pair.
    SubmitPair(Box<Pair>),
    /// Metered speculative probe invoking `navier::barrier::propose_startup`
    /// without mutating committed episode state (requires `allow_startup_probe`).
    ProposeStartup {
        /// Positive box-averaging smoothing width `rho`.
        smoothing: Scalar,
        /// Positive slab durations summing to `task.horizon()`.
        durations: Vec<Scalar>,
    },
    /// Explicitly settle the episode once at least one certified release interval exists.
    Finish,
}

impl BarrierAction {
    /// Convenience constructor boxing `pair` into [`Self::SubmitPair`].
    pub fn submit_pair(pair: Pair) -> Self {
        Self::SubmitPair(Box::new(pair))
    }

    /// Convenience constructor for [`Self::ProposeStartup`].
    pub fn propose_startup(smoothing: Scalar, durations: Vec<Scalar>) -> Self {
        Self::ProposeStartup {
            smoothing,
            durations,
        }
    }
}

/// Configuration knobs for a [`BarrierEnv`] episode.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BarrierEnvConfig {
    /// Permit metered `BarrierAction::ProposeStartup` probes (default `false`).
    pub allow_startup_probe: bool,
}

/// Inconclusive metered probe output emitted by [`BarrierEnv::step`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BarrierProbe {
    /// Ordered startup barrier pair synthesized by `navier::barrier::propose_startup`.
    /// This pair is unverified until submitted via [`BarrierAction::SubmitPair`].
    StartupPair(Box<Pair>),
}

/// Verifier-issued receipt binding a certified release interval `[lower, upper]`
/// and the task's exact fallback width to the assigned [`BarrierTask`]'s [`CanonicalId`].
///
/// Fields are private so receipts can only be minted by [`BarrierEnv`] after
/// `navier::barrier::evaluate` returns `Refinement::InequalitiesVerified`.
#[derive(Clone, Debug)]
pub struct CertifiedBarrierInterval {
    task_id: CanonicalId,
    lower: BigRational,
    upper: BigRational,
    width: BigRational,
    fallback_width: BigRational,
}

// Shell amounts and `target_width` make widths thousands of bits wide, where
// `Ratio`'s recursive `Ord` and `PartialEq` can exhaust a worker stack. Compare
// two such values only through `cmp_canonical_rational` and `eq_rational_safe`.
// Recursion depth follows the narrower operand, so comparing against a value
// built from a few `Scalar`s, such as a task horizon, is safe either way.
impl PartialEq for CertifiedBarrierInterval {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            task_id,
            lower,
            upper,
            width,
            fallback_width,
        } = self;
        *task_id == other.task_id
            && eq_rational_safe(lower, &other.lower)
            && eq_rational_safe(upper, &other.upper)
            && eq_rational_safe(width, &other.width)
            && eq_rational_safe(fallback_width, &other.fallback_width)
    }
}

impl Eq for CertifiedBarrierInterval {}

impl CertifiedBarrierInterval {
    fn new(
        task_id: CanonicalId,
        lower: BigRational,
        upper: BigRational,
        fallback_width: BigRational,
    ) -> Self {
        let width = &upper - &lower;
        Self {
            task_id,
            lower,
            upper,
            width,
            fallback_width,
        }
    }

    /// Canonical identity of the [`BarrierTask`] this receipt certifies.
    pub fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }

    /// Certified release lower bound.
    pub fn lower(&self) -> &BigRational {
        &self.lower
    }

    /// Certified release upper bound.
    pub fn upper(&self) -> &BigRational {
        &self.upper
    }

    /// Exact certified interval width `upper - lower`.
    pub fn width(&self) -> &BigRational {
        &self.width
    }

    /// Exact analytic fallback width of the certified task.
    pub fn fallback_width(&self) -> &BigRational {
        &self.fallback_width
    }
}

impl TaskBoundReceipt for CertifiedBarrierInterval {
    fn task_id(&self) -> &CanonicalId {
        self.task_id()
    }
}

/// Certified release-interval outcome retained by [`BarrierEnv`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BarrierStepCertified {
    /// A candidate barrier pair passed all nine PDE inequality checks.
    PairVerified {
        /// Verifier-issued receipt for this single submission, bound to `task_id`.
        submission: Box<CertifiedBarrierInterval>,
        /// Verifier-issued receipt for the monotonically intersected best interval.
        best: Box<CertifiedBarrierInterval>,
        /// `true` iff this submission established the first certified interval
        /// or strictly reduced `best.width()`.
        improved: bool,
    },
    /// The episode was explicitly settled with its best certified release interval.
    Finished {
        /// Final verifier-issued receipt bound to `task_id`.
        best: Box<CertifiedBarrierInterval>,
    },
}

impl BarrierStepCertified {
    /// Canonical identity of the certified [`BarrierTask`].
    pub fn task_id(&self) -> &CanonicalId {
        match self {
            Self::PairVerified { best, .. } | Self::Finished { best } => best.task_id(),
        }
    }

    /// Borrows the episode's best certified receipt after this step.
    pub fn best(&self) -> &CertifiedBarrierInterval {
        match self {
            Self::PairVerified { best, .. } | Self::Finished { best } => best,
        }
    }
}

impl TaskBoundReceipt for BarrierStepCertified {
    fn task_id(&self) -> &CanonicalId {
        self.task_id()
    }
}

/// Typed, structured refusal reason for one [`BarrierEnv`] step.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BarrierRefusal {
    /// The episode is already settled or truncated.
    #[error("episode is already closed")]
    EpisodeClosed,
    /// Work budget exhausted prior to or during barrier verification.
    #[error("work budget exceeded: {0}")]
    Budget(#[from] BudgetExceeded),
    /// Submitted pair's upper or lower horizon did not match `task.horizon()`.
    #[error("submitted barrier pair horizon does not match the assigned task horizon")]
    HorizonMismatch,
    /// Underlying `navier::barrier::evaluate` input rejection.
    #[error("barrier input rejected: {0}")]
    Input(#[from] InputError),
    /// Exact PDE inequality violation, unresolved sign box, or kernel resource exhaustion.
    #[error("barrier check unverified: {0}")]
    Check(#[from] CheckError),
    /// `Finish` was called before any pair achieved `InequalitiesVerified`.
    #[error("cannot finish episode before a certified release interval exists")]
    NoCertifiedInterval,
    /// `ProposeStartup` was requested while `allow_startup_probe` is disabled.
    #[error("startup probe is disabled for this episode")]
    StartupProbeDisabled,
    /// `navier::barrier::propose_startup` refused the requested startup geometry or budget.
    #[error("startup proposal refused: {0}")]
    Startup(#[from] StartupError),
}

/// Four-outcome verification verdict emitted by [`BarrierEnv::step`].
pub type BarrierVerdict =
    Verdict<BarrierStepCertified, core::convert::Infallible, BarrierProbe, BarrierRefusal>;

/// Structured observation visible to a policy before or after a [`BarrierEnv`] step.
#[derive(Clone, Debug)]
pub struct BarrierObservation {
    /// Canonical identity of the assigned [`BarrierTask`].
    pub task_id: CanonicalId,
    /// Current episode lifecycle status.
    pub status: EpisodeStatus,
    /// Required common horizon.
    pub horizon: Scalar,
    /// Analytic fallback lower bound.
    pub fallback_lower: BigRational,
    /// Analytic fallback upper bound.
    pub fallback_upper: BigRational,
    /// Analytic fallback width.
    pub fallback_width: BigRational,
    /// Best certified lower bound achieved so far (`None` until first verified pair).
    pub best_lower: Option<BigRational>,
    /// Best certified upper bound achieved so far (`None` until first verified pair).
    pub best_upper: Option<BigRational>,
    /// Best certified width `best_upper - best_lower`.
    pub best_width: Option<BigRational>,
    /// Optional target width for auto-settlement.
    pub target_width: Option<BigRational>,
    /// Most recent refusal diagnostic, if the last action was refused.
    pub last_refusal: Option<BarrierRefusal>,
    /// Remaining work budget.
    pub remaining: WorkUsage,
    /// Monotonic owner lifecycle counters.
    pub counters: OwnerCounters,
}

impl PartialEq for BarrierObservation {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            task_id,
            status,
            horizon,
            fallback_lower,
            fallback_upper,
            fallback_width,
            best_lower,
            best_upper,
            best_width,
            target_width,
            last_refusal,
            remaining,
            counters,
        } = self;
        *task_id == other.task_id
            && *status == other.status
            && *horizon == other.horizon
            && eq_rational_safe(fallback_lower, &other.fallback_lower)
            && eq_rational_safe(fallback_upper, &other.fallback_upper)
            && eq_rational_safe(fallback_width, &other.fallback_width)
            && eq_opt_rational_safe(best_lower.as_ref(), other.best_lower.as_ref())
            && eq_opt_rational_safe(best_upper.as_ref(), other.best_upper.as_ref())
            && eq_opt_rational_safe(best_width.as_ref(), other.best_width.as_ref())
            && eq_opt_rational_safe(target_width.as_ref(), other.target_width.as_ref())
            && *last_refusal == other.last_refusal
            && *remaining == other.remaining
            && *counters == other.counters
    }
}

impl Eq for BarrierObservation {}

#[derive(Clone, Debug, Default)]
struct BarrierState {
    best_receipt: Option<CertifiedBarrierInterval>,
}

/// Interactive, forkable, work-metered RLVR environment for `navier::barrier`.
///
/// Shares the immutable [`BarrierTask`] via [`Arc`] so [`Environment::fork`]
/// clones only the compact best-interval receipt and [`navier_core::Owner`].
#[derive(Clone, Debug)]
pub struct BarrierEnv {
    task: Arc<BarrierTask>,
    config: BarrierEnvConfig,
    episode: Episode<BarrierState, (), BarrierRefusal>,
}

impl BarrierEnv {
    /// Creates a fresh episode for `task` under `budget` with default config.
    pub fn new(task: BarrierTask, budget: WorkBudget) -> Self {
        Self::with_config(task, budget, BarrierEnvConfig::default())
    }

    /// Creates a fresh episode for `task` under `budget` and explicit `config`.
    pub fn with_config(task: BarrierTask, budget: WorkBudget, config: BarrierEnvConfig) -> Self {
        Self::from_shared_with_config(Arc::new(task), budget, config)
    }

    /// Creates a fresh episode sharing an `Arc<BarrierTask>` with default config.
    pub fn from_shared(task: Arc<BarrierTask>, budget: WorkBudget) -> Self {
        Self::from_shared_with_config(task, budget, BarrierEnvConfig::default())
    }

    /// Creates a fresh episode sharing an `Arc<BarrierTask>` with explicit `config`.
    pub fn from_shared_with_config(
        task: Arc<BarrierTask>,
        budget: WorkBudget,
        config: BarrierEnvConfig,
    ) -> Self {
        Self {
            task,
            config,
            episode: Episode::new(BarrierState::default(), budget),
        }
    }

    /// Active episode configuration.
    pub const fn config(&self) -> BarrierEnvConfig {
        self.config
    }

    /// Verifier-issued receipt for the best certified release interval achieved so far.
    pub fn best_receipt(&self) -> Option<&CertifiedBarrierInterval> {
        self.episode.state().best_receipt.as_ref()
    }

    /// Best certified release interval `[lower, upper]` achieved so far.
    pub fn best_interval(&self) -> Option<(&BigRational, &BigRational)> {
        let r = self.best_receipt()?;
        Some((r.lower(), r.upper()))
    }

    /// Exact width of the best certified release interval achieved so far.
    pub fn best_width(&self) -> Option<&BigRational> {
        self.best_receipt().map(CertifiedBarrierInterval::width)
    }

    /// Most recent refusal diagnostic, if the last step was refused.
    pub fn last_refusal(&self) -> Option<&BarrierRefusal> {
        self.episode.last_refusal()
    }

    fn step_verdict_ref(&mut self, action: &BarrierAction) -> (BarrierVerdict, WorkUsage) {
        let rem_before = self.episode.meter().remaining();
        let task = Arc::clone(&self.task);
        let allow_startup_probe = self.config.allow_startup_probe;

        let closed = BarrierRefusal::EpisodeClosed;
        self.episode.step(closed, |state, charge| match action {
            BarrierAction::ProposeStartup {
                smoothing,
                durations,
            } => {
                if !allow_startup_probe {
                    return Err(BarrierRefusal::StartupProbeDisabled);
                }
                if *smoothing <= Scalar::ZERO
                    || !(1..=32).contains(&durations.len())
                    || durations.iter().any(|d| *d <= Scalar::ZERO)
                {
                    return Err(BarrierRefusal::Startup(StartupError::Request));
                }
                let mut sum = BigRational::zero();
                for &d in durations {
                    sum += scalar_to_rational(d);
                }
                if &sum != task.horizon_exact() {
                    return Err(BarrierRefusal::HorizonMismatch);
                }
                if rem_before.read_words == 0 {
                    charge.charge_read_words(1)?;
                }
                let avail_ops = rem_before.read_words.min(BARRIER_MAX_OPS_PER_EVAL);
                let mut kbudget = BarrierBudget::new(avail_ops, 0)
                    .expect("capped ops always fit barrier::Budget ceilings");
                let res = propose_startup(task.problem(), *smoothing, durations, &mut kbudget);
                let spent_ops = avail_ops.saturating_sub(kbudget.remaining_operations());
                charge.charge_read_words(spent_ops)?;
                match res {
                    Ok(pair) => Ok(Turn::Probe(Verdict::Inconclusive(
                        BarrierProbe::StartupPair(Box::new(pair)),
                    ))),
                    Err(err) => Err(BarrierRefusal::Startup(err)),
                }
            }
            BarrierAction::Finish => {
                let Some(best) = state.best_receipt.clone() else {
                    return Err(BarrierRefusal::NoCertifiedInterval);
                };
                Ok(Turn::Settle(
                    state.clone(),
                    (),
                    Verdict::Certified(BarrierStepCertified::Finished {
                        best: Box::new(best),
                    }),
                ))
            }
            BarrierAction::SubmitPair(pair) => {
                if pair.upper_deficit.horizon() != task.horizon_exact()
                    || pair.lower_deficit.horizon() != task.horizon_exact()
                {
                    return Err(BarrierRefusal::HorizonMismatch);
                }
                if rem_before.read_words == 0 {
                    charge.charge_read_words(1)?;
                }
                if rem_before.rounds == 0 {
                    charge.charge_rounds(1)?;
                }

                let avail_ops = rem_before.read_words.min(BARRIER_MAX_OPS_PER_EVAL);
                let avail_boxes =
                    u32::try_from(rem_before.rounds.min(u64::from(BARRIER_MAX_BOXES_PER_EVAL)))
                        .unwrap_or(BARRIER_MAX_BOXES_PER_EVAL);
                let mut kbudget = BarrierBudget::new(avail_ops, avail_boxes)
                    .expect("capped ops/boxes always fit barrier::Budget ceilings");

                let eval =
                    evaluate(task.problem(), pair, &mut kbudget).map_err(BarrierRefusal::Input)?;

                // Always charge exact kernel operations and boxes on both acceptance and refusal.
                charge.charge_read_words(eval.operations())?;
                charge.charge_rounds(u64::from(eval.boxes()))?;

                match eval.refinement() {
                    Refinement::Unverified(check_err) => Err(BarrierRefusal::Check(check_err)),
                    Refinement::InequalitiesVerified => {
                        let ev_lo = eval.interval().lower().clone();
                        let ev_hi = eval.interval().upper().clone();
                        let submission = CertifiedBarrierInterval::new(
                            task.task_id().clone(),
                            ev_lo.clone(),
                            ev_hi.clone(),
                            task.fallback_width().clone(),
                        );
                        let (mut best_lo, mut best_hi) = (ev_lo, ev_hi);
                        if let Some(prev) = &state.best_receipt {
                            if cmp_canonical_rational(prev.lower(), &best_lo).is_gt() {
                                best_lo = prev.lower().clone();
                            }
                            if cmp_canonical_rational(prev.upper(), &best_hi).is_lt() {
                                best_hi = prev.upper().clone();
                            }
                        }
                        if cmp_canonical_rational(&best_lo, &best_hi).is_gt() {
                            return Err(BarrierRefusal::Check(CheckError::EndpointOrder));
                        }
                        let best = CertifiedBarrierInterval::new(
                            task.task_id().clone(),
                            best_lo,
                            best_hi,
                            task.fallback_width().clone(),
                        );
                        let improved = state.best_receipt.as_ref().is_none_or(|prev| {
                            cmp_canonical_rational(best.width(), prev.width()).is_lt()
                        });
                        let settles = best.width().is_zero()
                            || task
                                .target_width()
                                .is_some_and(|tw| cmp_canonical_rational(best.width(), tw).is_le());
                        let next = BarrierState {
                            best_receipt: Some(best.clone()),
                        };
                        let verdict = Verdict::Certified(BarrierStepCertified::PairVerified {
                            submission: Box::new(submission),
                            best: Box::new(best),
                            improved,
                        });
                        Ok(Turn::commit(settles, next, verdict))
                    }
                }
            }
        })
    }

    /// Executes one metered step from a borrowed [`BarrierAction`] without
    /// cloning untrusted proposals prior to verification.
    pub fn step_ref(
        &mut self,
        action: &BarrierAction,
    ) -> StepOutcome<BarrierObservation, BarrierVerdict> {
        let stepped = self.step_verdict_ref(action);
        outcome(self, stepped)
    }
}

impl Environment for BarrierEnv {
    type Task = BarrierTask;
    type Action = BarrierAction;
    type Observation = BarrierObservation;
    type Verdict = BarrierVerdict;

    episode_accessors!();

    fn observation(&self) -> Self::Observation {
        let receipt = self.best_receipt();
        BarrierObservation {
            task_id: self.task.task_id().clone(),
            status: self.status(),
            horizon: self.task.horizon(),
            fallback_lower: self.task.fallback().lower().clone(),
            fallback_upper: self.task.fallback().upper().clone(),
            fallback_width: self.task.fallback_width().clone(),
            best_lower: receipt.map(|r| r.lower().clone()),
            best_upper: receipt.map(|r| r.upper().clone()),
            best_width: receipt.map(|r| r.width().clone()),
            target_width: self.task.target_width().cloned(),
            last_refusal: self.episode.last_refusal().cloned(),
            remaining: self.remaining(),
            counters: self.counters(),
        }
    }

    fn step(&mut self, action: Self::Action) -> StepOutcome<Self::Observation, Self::Verdict> {
        self.step_ref(&action)
    }
}

/// Invalid configuration for [`BarrierWidthGrader`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BarrierGraderError {
    /// Base grader error (`verify_reward` or `efficiency_fraction`).
    #[error(transparent)]
    Base(#[from] GraderError),
    /// `tightening_bonus` must be finite and nonnegative.
    #[error("tightening_bonus must be finite and nonnegative")]
    InvalidTighteningBonus,
    /// `verify_reward + tightening_bonus` overflows `f64`.
    #[error("verify_reward + tightening_bonus must be finite")]
    NonFiniteMaxReward,
}

/// Grading output for a [`BarrierEnv`] episode.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BarrierGradedOutcome {
    /// Final finite scalar reward.
    pub reward: f64,
    /// Whether at least one `InequalitiesVerified` barrier pair was certified.
    pub certified: bool,
    /// Exact RNE relative width reduction in `[0.0, 1.0]`.
    pub tightening: f64,
    /// Finite efficiency deduction applied.
    pub work_penalty: f64,
}

/// Pure, ungameable continuous RLVR grader for [`BarrierEnv`] release enclosures.
///
/// Reward invariants:
/// - No verified barrier pair: `reward = 0.0`, `certified = false`.
/// - Certified release interval of exact width `w <= fallback_width`:
///   - `tightening = 1.0` when `w == 0` or `fallback_width == 0`,
///   - `tightening = 0.0` when `w >= fallback_width > 0`,
///   - `tightening = RNE((fallback_width - w) / fallback_width)` in `(0, 1)` otherwise.
///   - `raw = verify_reward + tightening_bonus * tightening`
///   - `reward = max(raw * (1 - efficiency_fraction * work_ratio), 0.5 * verify_reward)`
/// - Monotone non-decreasing in exact width reduction at fixed work usage; any
///   verified enclosure strictly outscores every unverified attempt.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BarrierWidthGrader {
    verify_reward: f64,
    tightening_bonus: f64,
    efficiency_fraction: f64,
}

impl Default for BarrierWidthGrader {
    fn default() -> Self {
        Self {
            verify_reward: 0.25,
            tightening_bonus: 0.75,
            efficiency_fraction: 0.0,
        }
    }
}

impl BarrierWidthGrader {
    /// Constructs a validated [`BarrierWidthGrader`].
    pub fn new(
        verify_reward: f64,
        tightening_bonus: f64,
        efficiency_fraction: f64,
    ) -> Result<Self, BarrierGraderError> {
        if !verify_reward.is_finite() || verify_reward <= 0.0 {
            return Err(BarrierGraderError::Base(GraderError::InvalidSettledReward));
        }
        if !tightening_bonus.is_finite() || tightening_bonus < 0.0 {
            return Err(BarrierGraderError::InvalidTighteningBonus);
        }
        if !(verify_reward + tightening_bonus).is_finite() {
            return Err(BarrierGraderError::NonFiniteMaxReward);
        }
        if !efficiency_fraction.is_finite() || !(0.0..0.5).contains(&efficiency_fraction) {
            return Err(BarrierGraderError::Base(
                GraderError::InvalidEfficiencyFraction,
            ));
        }
        Ok(Self {
            verify_reward,
            tightening_bonus,
            efficiency_fraction,
        })
    }

    /// Configured base reward for any verified barrier enclosure.
    pub const fn verify_reward(&self) -> f64 {
        self.verify_reward
    }

    /// Configured bonus for 100% relative width reduction (`width == 0`).
    pub const fn tightening_bonus(&self) -> f64 {
        self.tightening_bonus
    }

    /// Configured maximum work-efficiency penalty fraction in `[0.0, 0.5)`.
    pub const fn efficiency_fraction(&self) -> f64 {
        self.efficiency_fraction
    }

    /// Grades an optional verifier-issued [`CertifiedBarrierInterval`] receipt
    /// and exact episode work usage.
    ///
    /// Does not check which task the receipt certifies; see
    /// [`Self::grade_receipt_for_task`].
    pub fn grade_receipt(
        &self,
        receipt: Option<&CertifiedBarrierInterval>,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> BarrierGradedOutcome {
        let Some(receipt) = receipt else {
            return BarrierGradedOutcome {
                reward: 0.0,
                certified: false,
                tightening: 0.0,
                work_penalty: 0.0,
            };
        };
        self.grade_widths(receipt.width(), receipt.fallback_width(), usage, budget)
    }

    /// Grades an optional [`CertifiedBarrierInterval`] receipt only when it is
    /// bound to `expected_task_id`, returning `0.0` (`certified = false`) if a
    /// receipt from a different task is substituted.
    pub fn grade_receipt_for_task(
        &self,
        expected_task_id: &CanonicalId,
        receipt: Option<&CertifiedBarrierInterval>,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> BarrierGradedOutcome {
        match receipt {
            Some(r) if r.task_id() == expected_task_id => {
                self.grade_widths(r.width(), r.fallback_width(), usage, budget)
            }
            _ => BarrierGradedOutcome {
                reward: 0.0,
                certified: false,
                tightening: 0.0,
                work_penalty: 0.0,
            },
        }
    }

    /// Grades a [`BarrierEnv`] directly from its verifier-issued receipt and usage.
    pub fn grade_env(&self, env: &BarrierEnv) -> BarrierGradedOutcome {
        self.grade_receipt_for_task(env.task_id(), env.best_receipt(), env.usage(), env.budget())
    }

    fn grade_widths(
        &self,
        best_width: &BigRational,
        fallback_width: &BigRational,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> BarrierGradedOutcome {
        let tightening = exact_width_tightening_f64(best_width, fallback_width);
        let raw = self.verify_reward + self.tightening_bonus * tightening;
        let work_ratio = normalized_work_ratio(usage, budget);
        let penalty_factor = self.efficiency_fraction * work_ratio;
        let work_penalty = if penalty_factor == 0.0 {
            0.0
        } else {
            raw * penalty_factor
        };
        let reward = (raw - work_penalty).max(0.5 * self.verify_reward);
        BarrierGradedOutcome {
            reward,
            certified: true,
            tightening,
            work_penalty,
        }
    }
}

/// Computes exact RNE relative width reduction in `[0.0, 1.0]`.
fn exact_width_tightening_f64(best_width: &BigRational, fallback_width: &BigRational) -> f64 {
    if !best_width.is_positive() || !fallback_width.is_positive() {
        return 1.0;
    }
    if cmp_canonical_rational(best_width, fallback_width).is_ge() {
        return 0.0;
    }
    let reduction = (fallback_width - best_width) / fallback_width;
    unit_ratio_to_f64_rne(reduction.numer().magnitude(), reduction.denom().magnitude())
}

/// One batch evaluation request pairing a [`BarrierTask`] with an action sequence.
#[derive(Clone, Debug)]
pub struct BarrierBatchItem {
    /// Assigned moving-sphere PDE task.
    pub task: BarrierTask,
    /// Ordered candidate actions to replay.
    pub actions: Vec<BarrierAction>,
    /// Per-episode work budget.
    pub budget: WorkBudget,
}

/// Summary of one evaluated [`BarrierEnv`] batch episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BarrierBatchResult {
    /// Canonical identity of the evaluated [`BarrierTask`].
    pub task_id: CanonicalId,
    /// Final episode lifecycle status.
    pub status: EpisodeStatus,
    /// Verifier-issued receipt for the best certified release interval, if any.
    pub best_receipt: Option<CertifiedBarrierInterval>,
    /// Cumulative logical work billed.
    pub total_usage: WorkUsage,
    /// Owner lifecycle counters.
    pub counters: OwnerCounters,
    /// Per-step verdicts in execution order.
    pub verdicts: Vec<BarrierVerdict>,
}

/// Evaluates a batch of `navier::barrier` trajectories in parallel across up to
/// `max_workers` scoped 2 MiB-stack threads with default [`BarrierEnvConfig`],
/// preserving input order and matching [`crate::protocol::replay_episode`] exactly.
pub fn evaluate_barrier_batch(
    items: &[BarrierBatchItem],
    max_workers: usize,
) -> io::Result<Vec<BarrierBatchResult>> {
    evaluate_barrier_batch_with_config(items, BarrierEnvConfig::default(), max_workers)
}

/// Evaluates a batch of `navier::barrier` trajectories in parallel under an
/// explicit [`BarrierEnvConfig`], preserving input order and matching
/// [`crate::protocol::replay_episode`] verdict-for-verdict.
pub fn evaluate_barrier_batch_with_config(
    items: &[BarrierBatchItem],
    config: BarrierEnvConfig,
    max_workers: usize,
) -> io::Result<Vec<BarrierBatchResult>> {
    eval_batch_parallel(items, max_workers, |item| {
        let mut env = BarrierEnv::with_config(item.task.clone(), item.budget, config);
        let mut verdicts = Vec::with_capacity(item.actions.len());
        for action in &item.actions {
            let (verdict, _) = env.step_verdict_ref(action);
            verdicts.push(verdict);
        }
        BarrierBatchResult {
            task_id: env.task_id().clone(),
            status: env.status(),
            best_receipt: env.best_receipt().cloned(),
            total_usage: env.usage(),
            counters: env.counters(),
            verdicts,
        }
    })
}

/// Output of [`generate_barrier_task`].
#[derive(Clone, Debug)]
pub struct GeneratedBarrierTask {
    /// Validated public [`BarrierTask`] for the policy.
    pub task: BarrierTask,
    /// Seed that deterministically produced this task.
    pub seed: u64,
    /// Requested curriculum difficulty tier.
    pub difficulty: Difficulty,
    /// Structural PDE family of this generated task.
    pub family: BarrierTaskFamily,
    /// Guaranteed-valid reference barrier pair certifying `InequalitiesVerified`.
    pub reference_pair: Pair,
    /// Exact certified width achieved by `reference_pair`.
    pub reference_width: BigRational,
}

fn scalar_exact(n: i64, d: u64) -> Scalar {
    Scalar::ratio(n, d).expect("generator scalar has positive denominator")
}

fn rat_to_scalar(r: &BigRational) -> Scalar {
    let n: i64 = r
        .numer()
        .try_into()
        .expect("generator rational numerator fits i64");
    let d: u64 = r
        .denom()
        .try_into()
        .expect("generator rational denominator fits u64");
    Scalar::ratio(n, d).expect("generator rational denominator is positive")
}

/// Builds an exact local-patch polynomial history `P(t, y) = L(t) * (s * y + q * y^2)`
/// over `outer_radius`, `mesh`, and affine radius endpoints `ends` of equal slab `duration`.
fn build_quadratic_history(
    outer_radius: Scalar,
    mesh: &[Scalar],
    ends: &[Scalar],
    duration: Scalar,
    s: &BigRational,
    q: &BigRational,
) -> Proposal {
    let outer = scalar_to_rational(outer_radius);
    let three = BigRational::from_integer(BigInt::from(3));
    let two = BigRational::from_integer(BigInt::from(2));
    let x = (&outer * &outer * &outer) / &three;
    let mut start = BigRational::from_integer(BigInt::from(1));

    let slabs = ends
        .iter()
        .map(|end| {
            let end_r = scalar_to_rational(*end);
            let delta = &end_r - &start;
            let start2 = &start * &start;
            let start3 = &start2 * &start;
            let delta2 = &delta * &delta;
            let delta3 = &delta2 * &delta;
            let length = [
                &x - &start3 / &three,
                -&start2 * &delta,
                -&start * &delta2,
                -&delta3 / &three,
            ];
            let patches = mesh
                .windows(2)
                .map(|pair| {
                    let left = scalar_to_rational(pair[0]);
                    let right = scalar_to_rational(pair[1]);
                    let width = &right - &left;
                    let space = [
                        s * &left + q * &left * &left,
                        s * &width + &two * q * &left * &width,
                        q * &width * &width,
                        BigRational::zero(),
                    ];
                    Graph::new(std::array::from_fn(|i| {
                        std::array::from_fn(|j| rat_to_scalar(&(&length[i] * &space[j])))
                    }))
                })
                .collect();
            start = end_r;
            Slab::new(duration, *end, patches).expect("generated slab is valid")
        })
        .collect();

    Proposal::new(
        Scalar::ONE,
        Mesh::new(mesh.to_vec()).expect("generated mesh is valid"),
        slabs,
    )
    .expect("generated proposal is valid")
}

/// Computes `n_slabs` equally spaced affine radius endpoints from `1` to `end_r`.
fn linear_ends(end_r: &BigRational, n_slabs: usize) -> Vec<Scalar> {
    let one = BigRational::from_integer(BigInt::from(1));
    let n_rat = BigRational::from_integer(BigInt::from(n_slabs as i64));
    let delta = end_r - &one;
    (1..=n_slabs)
        .map(|k| {
            let k_rat = BigRational::from_integer(BigInt::from(k as i64));
            rat_to_scalar(&(&one + &delta * &k_rat / &n_rat))
        })
        .collect()
}

/// Deterministically generates a validated, guaranteed-solvable moving-sphere
/// PDE cumulative barrier task from `(seed, difficulty)`.
pub fn generate_barrier_task(seed: u64, difficulty: Difficulty) -> GeneratedBarrierTask {
    let mut rng = SplitMix64::new(seed ^ 0xBA22_1E25_7A5C_0001);

    let family = match difficulty {
        Difficulty::Easy => {
            if rng.gen_below(4) == 0 {
                BarrierTaskFamily::SaturatedZeroRelease
            } else {
                BarrierTaskFamily::CurvedImproving
            }
        }
        Difficulty::Medium | Difficulty::Hard => match rng.gen_below(3) {
            0 => BarrierTaskFamily::CurvedImproving,
            1 => BarrierTaskFamily::SaturatedZeroRelease,
            _ => BarrierTaskFamily::MultiShellUncertain,
        },
    };

    // Select clean rational physical parameters across a high-diversity grid
    // (thousands of distinct canonical tasks per difficulty) with small prime
    // denominators so all exact polynomial slab coefficients stay compact.
    let eps_choices: &[(i64, u64)] = match difficulty {
        Difficulty::Easy => &[(1, 3), (1, 4), (1, 5), (1, 6), (2, 7), (2, 9)],
        Difficulty::Medium => &[(1, 4), (1, 5), (1, 6), (1, 7), (2, 7), (2, 9), (3, 10)],
        Difficulty::Hard => &[(1, 5), (1, 6), (1, 7), (1, 8), (2, 9), (2, 11), (3, 10)],
    };
    let (en, ed) = eps_choices[rng.gen_range_usize(0, eps_choices.len() - 1)];
    let epsilon = scalar_exact(en, ed);
    let inv_eps = BigRational::new(BigInt::from(ed), BigInt::from(en));
    let d_slope = &inv_eps - BigRational::from_integer(BigInt::from(1));

    let kappa_choices: &[(i64, u64)] = match difficulty {
        Difficulty::Easy => &[(1, 2), (3, 4), (4, 5), (1, 1), (5, 4), (3, 2)],
        Difficulty::Medium => &[
            (1, 2),
            (2, 3),
            (3, 4),
            (4, 5),
            (1, 1),
            (6, 5),
            (5, 4),
            (3, 2),
        ],
        Difficulty::Hard => &[
            (2, 3),
            (3, 4),
            (4, 5),
            (1, 1),
            (6, 5),
            (5, 4),
            (4, 3),
            (3, 2),
        ],
    };
    let (kn, kd) = kappa_choices[rng.gen_range_usize(0, kappa_choices.len() - 1)];
    let kappa = scalar_exact(kn, kd);
    let kappa_r = scalar_to_rational(kappa);

    let outer_choices: &[(i64, u64)] = match difficulty {
        Difficulty::Easy => &[(6, 5), (5, 4), (4, 3), (11, 8), (3, 2)],
        Difficulty::Medium => &[(6, 5), (5, 4), (4, 3), (11, 8), (7, 5), (3, 2)],
        Difficulty::Hard => &[(6, 5), (5, 4), (4, 3), (11, 8), (7, 5), (3, 2)],
    };
    let (on, od) = outer_choices[rng.gen_range_usize(0, outer_choices.len() - 1)];
    let outer_radius = scalar_exact(on, od);

    let floor_choices: &[(i64, u64)] = &[(1, 3), (2, 5), (1, 2), (3, 5)];
    let (fn_, fd) = floor_choices[rng.gen_range_usize(0, floor_choices.len() - 1)];
    let minimum_radius = scalar_exact(fn_, fd);

    let horizon_choices: &[(i64, u64)] = match difficulty {
        Difficulty::Easy => &[(1, 6), (1, 5), (1, 4), (3, 10), (1, 3)],
        Difficulty::Medium => &[(1, 5), (1, 4), (3, 10), (1, 3), (3, 8)],
        Difficulty::Hard => &[(1, 5), (1, 4), (3, 10), (1, 3), (3, 8)],
    };
    let (hn, hd) = horizon_choices[rng.gen_range_usize(0, horizon_choices.len() - 1)];
    let horizon = scalar_exact(hn, hd);
    let horizon_r = scalar_to_rational(horizon);

    let n_slabs: usize = match difficulty {
        Difficulty::Easy => 1,
        Difficulty::Medium => 2,
        Difficulty::Hard => rng.gen_range_usize(2, 3),
    };
    let slab_duration =
        rat_to_scalar(&(&horizon_r / BigRational::from_integer(BigInt::from(n_slabs as i64))));

    let mesh: Vec<Scalar> = match difficulty {
        Difficulty::Easy => vec![Scalar::ZERO, Scalar::ONE],
        Difficulty::Medium => {
            let split = if rng.gen_bool() {
                scalar_exact(1, 2)
            } else {
                scalar_exact(1, 3)
            };
            vec![Scalar::ZERO, split, Scalar::ONE]
        }
        Difficulty::Hard => {
            if rng.gen_bool() {
                vec![
                    Scalar::ZERO,
                    scalar_exact(1, 3),
                    scalar_exact(2, 3),
                    Scalar::ONE,
                ]
            } else {
                vec![
                    Scalar::ZERO,
                    scalar_exact(1, 4),
                    scalar_exact(3, 4),
                    Scalar::ONE,
                ]
            }
        }
    };

    let three = BigRational::from_integer(BigInt::from(3));
    let one = BigRational::from_integer(BigInt::from(1));
    let outer_r = scalar_to_rational(outer_radius);
    let total_vol = (&outer_r * &outer_r * &outer_r - &one) / &three;

    let (boundary, observations) = match family {
        BarrierTaskFamily::CurvedImproving => {
            let boundary = if rng.gen_bool() {
                Boundary::Closed
            } else {
                Boundary::Controlled(Scalar::ZERO)
            };
            let observations = if difficulty == Difficulty::Easy {
                vec![Observation {
                    outer_radius,
                    amount: AmountBounds::exact(Scalar::ZERO).expect("zero amount valid"),
                }]
            } else {
                // Multi-shell empty annulus (exact zero solute in each concentric shell).
                let mid = rat_to_scalar(
                    &((&one + &outer_r) / BigRational::from_integer(BigInt::from(2))),
                );
                vec![
                    Observation {
                        outer_radius: mid,
                        amount: AmountBounds::exact(Scalar::ZERO).expect("zero amount valid"),
                    },
                    Observation {
                        outer_radius,
                        amount: AmountBounds::exact(Scalar::ZERO).expect("zero amount valid"),
                    },
                ]
            };
            (boundary, observations)
        }
        BarrierTaskFamily::SaturatedZeroRelease => {
            // Controlled(1) gives a strictly positive fallback width while exact saturation
            // allows stationary equilibrium barriers to certify [0, 0] (100% tightening!).
            let boundary = Boundary::Controlled(Scalar::ONE);
            let observations = if difficulty == Difficulty::Easy {
                vec![Observation {
                    outer_radius,
                    amount: AmountBounds::exact(rat_to_scalar(&total_vol))
                        .expect("saturated shell valid"),
                }]
            } else {
                let mid = rat_to_scalar(
                    &((&one + &outer_r) / BigRational::from_integer(BigInt::from(2))),
                );
                let mid_r = scalar_to_rational(mid);
                let vol1 = (&mid_r * &mid_r * &mid_r - &one) / &three;
                let vol2 = &total_vol - &vol1;
                vec![
                    Observation {
                        outer_radius: mid,
                        amount: AmountBounds::exact(rat_to_scalar(&vol1))
                            .expect("saturated inner shell valid"),
                    },
                    Observation {
                        outer_radius,
                        amount: AmountBounds::exact(rat_to_scalar(&vol2))
                            .expect("saturated outer shell valid"),
                    },
                ]
            };
            (boundary, observations)
        }
        BarrierTaskFamily::MultiShellUncertain => {
            let boundary = if rng.gen_bool() {
                Boundary::Closed
            } else {
                let c_choices = [scalar_exact(1, 8), scalar_exact(1, 4)];
                Boundary::Controlled(c_choices[rng.gen_range_usize(0, c_choices.len() - 1)])
            };
            let mid =
                rat_to_scalar(&((&one + &outer_r) / BigRational::from_integer(BigInt::from(2))));
            let mid_r = scalar_to_rational(mid);
            let vol1 = (&mid_r * &mid_r * &mid_r - &one) / &three;
            let vol2 = &total_vol - &vol1;
            let quarter = BigRational::new(BigInt::from(1), BigInt::from(4));
            let half = BigRational::new(BigInt::from(1), BigInt::from(2));
            let lo1 = rat_to_scalar(&(&vol1 * &quarter));
            let hi1 = rat_to_scalar(&(&vol1 * &half));
            let lo2 = rat_to_scalar(&(&vol2 * &quarter));
            let hi2 = rat_to_scalar(&(&vol2 * &half));
            let observations = vec![
                Observation {
                    outer_radius: mid,
                    amount: AmountBounds::new(lo1, hi1).expect("uncertain inner shell valid"),
                },
                Observation {
                    outer_radius,
                    amount: AmountBounds::new(lo2, hi2).expect("uncertain outer shell valid"),
                },
            ];
            (boundary, observations)
        }
    };

    let problem = Problem::new(
        Parameters {
            epsilon,
            kappa,
            outer_radius,
            minimum_radius,
            boundary,
        },
        observations,
    )
    .expect("generated barrier problem is valid");

    let task = BarrierTask::new(problem.clone(), horizon, None)
        .expect("generated barrier task has valid common horizon");

    // Construct a verified reference pair tailored to each family.
    let eps_r = scalar_to_rational(epsilon);
    let upper_end = &one - &eps_r * &kappa_r * &horizon_r;
    let zero_r = BigRational::zero();

    let (reference_pair, reference_width) = match family {
        BarrierTaskFamily::CurvedImproving => {
            // Curved lower deficit: `s = d + 3/8`, `q = 1/4` gives strict margin on
            // `Slope` (`s + 2q = d + 7/8 < 1/eps`) and `OuterBoundary` (`s + q = d + 5/8 < 1/eps`)
            // while conservative inward displacement `eps * kappa * horizon / 16` satisfies both
            // `Kinetic` and `Bulk` diffusion across all parameter combinations.
            let upper_deficit = build_quadratic_history(
                outer_radius,
                &mesh,
                &linear_ends(&upper_end, n_slabs),
                slab_duration,
                &inv_eps,
                &zero_r,
            );
            let s_low = &d_slope + BigRational::new(BigInt::from(3), BigInt::from(8));
            let q_low = BigRational::new(BigInt::from(1), BigInt::from(4));
            let inward =
                (&eps_r * &kappa_r * &horizon_r) / BigRational::from_integer(BigInt::from(16));
            let lower_end = &one - &inward;
            let lower_deficit = build_quadratic_history(
                outer_radius,
                &mesh,
                &linear_ends(&lower_end, n_slabs),
                slab_duration,
                &s_low,
                &q_low,
            );
            // Certified lower release is `(1 - lower_end^3) / (3 * eps)`.
            let lower_release = (&one - &lower_end * &lower_end * &lower_end) / (&three * &eps_r);
            let width = task.fallback().upper() - &lower_release;
            (
                Pair {
                    upper_deficit,
                    lower_deficit,
                },
                width,
            )
        }
        BarrierTaskFamily::SaturatedZeroRelease => {
            let stationary = build_quadratic_history(
                outer_radius,
                &mesh,
                &linear_ends(&one, n_slabs),
                slab_duration,
                &d_slope,
                &zero_r,
            );
            (
                Pair {
                    upper_deficit: stationary.clone(),
                    lower_deficit: stationary,
                },
                BigRational::zero(),
            )
        }
        BarrierTaskFamily::MultiShellUncertain => {
            let upper_deficit = build_quadratic_history(
                outer_radius,
                &mesh,
                &linear_ends(&upper_end, n_slabs),
                slab_duration,
                &inv_eps,
                &zero_r,
            );
            let lower_deficit = build_quadratic_history(
                outer_radius,
                &mesh,
                &linear_ends(&one, n_slabs),
                slab_duration,
                &d_slope,
                &zero_r,
            );
            (
                Pair {
                    upper_deficit,
                    lower_deficit,
                },
                task.fallback_width().clone(),
            )
        }
    };

    GeneratedBarrierTask {
        task,
        seed,
        difficulty,
        family,
        reference_pair,
        reference_width,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::{
        DatasetSplit, EnvironmentDomain, WORKER_STACK_BYTES, replay_episode, run_on_worker_stack,
        split_seed,
    };
    use navier::barrier::{Role, Stage};
    use proptest::prelude::*;

    fn canonical_problem(boundary: Boundary, amount: Scalar) -> Problem {
        Problem::new(
            Parameters {
                epsilon: scalar_exact(1, 5),
                kappa: Scalar::ONE,
                outer_radius: scalar_exact(5, 4),
                minimum_radius: scalar_exact(1, 2),
                boundary,
            },
            vec![Observation {
                outer_radius: scalar_exact(5, 4),
                amount: AmountBounds::exact(amount).unwrap(),
            }],
        )
        .unwrap()
    }

    #[test]
    fn multi_turn_monotone_tightening_stage_refusals_fork_and_exact_grading() {
        let problem = canonical_problem(Boundary::Closed, Scalar::ZERO);
        let horizon = scalar_exact(1, 4);
        let task = BarrierTask::new(problem, horizon, None).unwrap();
        let grader = BarrierWidthGrader::new(0.25, 0.75, 0.1).unwrap();

        let mut env = BarrierEnv::new(task.clone(), DEFAULT_BARRIER_BUDGET);
        assert_eq!(env.status(), EpisodeStatus::Running);
        assert_eq!(grader.grade_env(&env).reward, 0.0);
        assert!(!grader.grade_env(&env).certified);

        // Turn 0: Finish before any certified pair is refused cleanly.
        let r0 = env.step(BarrierAction::Finish);
        assert_eq!(
            r0.verdict,
            Verdict::Refused(BarrierRefusal::NoCertifiedInterval)
        );
        assert_eq!(r0.step_usage.actions, 1);
        assert_eq!(env.status(), EpisodeStatus::Running);

        // Turn 1: Horizon mismatch anti-cheat rejection (smaller horizon than assigned).
        let short_pair = Pair {
            upper_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[scalar_exact(39, 40)],
                scalar_exact(1, 8),
                &BigRational::from_integer(BigInt::from(5)),
                &BigRational::zero(),
            ),
            lower_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[Scalar::ONE],
                scalar_exact(1, 8),
                &BigRational::from_integer(BigInt::from(4)),
                &BigRational::zero(),
            ),
        };
        let short_lower = short_pair.lower_deficit.clone();
        let r1 = env.step(BarrierAction::submit_pair(short_pair));
        assert_eq!(
            r1.verdict,
            Verdict::Refused(BarrierRefusal::HorizonMismatch)
        );
        assert_eq!(r1.step_usage.read_words, 0);
        assert_eq!(r1.step_usage.actions, 1);

        // Turn 2: Pinpoint Stage::Bulk refusal on linear inward lower barrier still bills exact work.
        let bad_bulk_pair = Pair {
            upper_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[scalar_exact(19, 20)],
                horizon,
                &BigRational::from_integer(BigInt::from(5)),
                &BigRational::zero(),
            ),
            lower_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[scalar_exact(79, 80)],
                horizon,
                &BigRational::new(BigInt::from(9), BigInt::from(2)),
                &BigRational::zero(),
            ),
        };
        // One short half is enough.
        let half_short = Pair {
            upper_deficit: bad_bulk_pair.upper_deficit.clone(),
            lower_deficit: short_lower,
        };
        let r_half = env.fork().step(BarrierAction::submit_pair(half_short));
        assert_eq!(r_half.verdict, r1.verdict);
        let r2 = env.step(BarrierAction::submit_pair(bad_bulk_pair));
        assert!(matches!(
            r2.verdict,
            Verdict::Refused(BarrierRefusal::Check(CheckError::Violated {
                role: Role::LowerDeficit,
                stage: Stage::Bulk,
                ..
            }))
        ));
        assert!(r2.step_usage.read_words > 0);
        assert!(r2.step_usage.rounds > 0);
        assert_eq!(r2.step_usage.actions, 1);
        assert!(!grader.grade_env(&env).certified);

        // Turn 3: Elementary fallback pair certifies InequalitiesVerified with tightening = 0.0.
        let fallback_pair = Pair {
            upper_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[scalar_exact(19, 20)],
                horizon,
                &BigRational::from_integer(BigInt::from(5)),
                &BigRational::zero(),
            ),
            lower_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[Scalar::ONE],
                horizon,
                &BigRational::from_integer(BigInt::from(4)),
                &BigRational::zero(),
            ),
        };
        let r3 = env.step(BarrierAction::submit_pair(fallback_pair.clone()));
        assert!(matches!(
            &r3.verdict,
            Verdict::Certified(BarrierStepCertified::PairVerified {
                submission,
                best,
                improved: true,
            }) if submission.task_id() == task.task_id() && best.task_id() == task.task_id()
        ));
        let g_fallback = grader.grade_env(&env);
        assert!(g_fallback.certified);
        assert_eq!(g_fallback.tightening, 0.0);
        assert!(g_fallback.reward >= 0.125 && g_fallback.reward <= 0.25);

        // Fork before submitting the curved improving barrier!
        let mut forked = env.fork();

        // Turn 4 on main: curved improving barrier strictly tightens [lower, upper] and raises reward.
        let improving_pair = Pair {
            upper_deficit: fallback_pair.upper_deficit.clone(),
            lower_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[scalar_exact(79, 80)],
                horizon,
                &BigRational::new(BigInt::from(9), BigInt::from(2)),
                &BigRational::new(BigInt::from(1), BigInt::from(4)),
            ),
        };
        let r4 = env.step(BarrierAction::submit_pair(improving_pair));
        assert!(matches!(
            &r4.verdict,
            Verdict::Certified(BarrierStepCertified::PairVerified {
                best,
                improved: true,
                ..
            }) if best.task_id() == task.task_id()
        ));
        let g_improved = grader.grade_env(&env);
        assert!(g_improved.tightening > 0.2);
        assert!(g_improved.reward > g_fallback.reward);

        // A wider pair does not replace the best one.
        let best = env.best_receipt().cloned();
        let wider = env.step(BarrierAction::submit_pair(fallback_pair));
        assert!(matches!(
            wider.verdict,
            Verdict::Certified(BarrierStepCertified::PairVerified {
                improved: false,
                ..
            })
        ));
        assert_eq!(env.best_receipt(), best.as_ref());

        // Turn 5 on main: Finish settles the episode with a task-bound receipt;
        // subsequent step returns EpisodeClosed with ZERO work.
        let r5 = env.step(BarrierAction::Finish);
        assert!(matches!(
            &r5.verdict,
            Verdict::Certified(BarrierStepCertified::Finished { best })
                if best.task_id() == task.task_id()
        ));
        assert_eq!(env.status(), EpisodeStatus::Settled);
        // Forked branch remained isolated at the fallback width.
        assert_eq!(forked.status(), EpisodeStatus::Running);
        assert_eq!(forked.best_width(), Some(task.fallback_width()));
        let rf = forked.step(BarrierAction::Finish);
        assert!(matches!(
            rf.verdict,
            Verdict::Certified(BarrierStepCertified::Finished { .. })
        ));
    }

    #[test]
    fn generator_produces_verified_and_strictly_improving_tasks_across_all_difficulties() {
        let grader = BarrierWidthGrader::default();
        for difficulty in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
            let mut saw_curved = false;
            let mut saw_zero = false;
            let mut saw_multi_closed = false;
            let mut saw_multi_controlled = false;
            let mut unique_ids = std::collections::HashSet::new();
            for idx in 0..80u64 {
                let seed = split_seed(DatasetSplit::Train, EnvironmentDomain::Barrier, idx);
                let generated = generate_barrier_task(seed, difficulty);
                assert_eq!(generated.seed, seed);
                assert_eq!(generated.difficulty, difficulty);
                unique_ids.insert(generated.task.task_id().clone());

                let mut env = BarrierEnv::new(generated.task.clone(), DEFAULT_BARRIER_BUDGET);
                let out = env.step(BarrierAction::submit_pair(generated.reference_pair.clone()));
                assert!(
                    matches!(
                        &out.verdict,
                        Verdict::Certified(BarrierStepCertified::PairVerified { best, .. })
                            if best.task_id() == generated.task.task_id()
                    ),
                    "reference pair failed for difficulty={difficulty:?} idx={idx}"
                );
                assert_eq!(env.best_width(), Some(&generated.reference_width));

                let grade = grader.grade_env(&env);
                assert!(grade.certified);
                match generated.family {
                    BarrierTaskFamily::CurvedImproving => {
                        saw_curved = true;
                        assert!(
                            &generated.reference_width < generated.task.fallback_width(),
                            "curved family must strictly tighten fallback width"
                        );
                        assert!(grade.tightening > 0.0);
                        assert!(grade.reward > grader.verify_reward());
                    }
                    BarrierTaskFamily::SaturatedZeroRelease => {
                        saw_zero = true;
                        assert!(generated.reference_width.is_zero());
                        assert_eq!(env.status(), EpisodeStatus::Settled);
                        assert_eq!(grade.tightening, 1.0);
                        assert_eq!(grade.reward, 1.0);
                    }
                    BarrierTaskFamily::MultiShellUncertain => {
                        match generated.task.problem().parameters().boundary {
                            Boundary::Closed => saw_multi_closed = true,
                            Boundary::Controlled(_) => saw_multi_controlled = true,
                        }
                        assert!(grade.reward >= grader.verify_reward());
                    }
                }
            }
            assert!(
                unique_ids.len() >= 70,
                "expected high task diversity for {difficulty:?}, got {}",
                unique_ids.len()
            );
            assert!(saw_curved, "missing CurvedImproving for {difficulty:?}");
            assert!(saw_zero, "missing SaturatedZeroRelease for {difficulty:?}");
            if difficulty != Difficulty::Easy {
                assert!(
                    saw_multi_closed,
                    "missing Closed MultiShellUncertain for {difficulty:?}"
                );
                assert!(
                    saw_multi_controlled,
                    "missing Controlled MultiShellUncertain for {difficulty:?}"
                );
            }
        }
    }

    #[test]
    fn parallel_batch_matches_sequential_replay_and_preserves_order() {
        let mut items: Vec<BarrierBatchItem> = (0..6u64)
            .map(|i| {
                let seed = split_seed(DatasetSplit::Validation, EnvironmentDomain::Barrier, i);
                let g = generate_barrier_task(seed, Difficulty::Easy);
                BarrierBatchItem {
                    task: g.task,
                    actions: vec![
                        BarrierAction::submit_pair(g.reference_pair),
                        BarrierAction::Finish,
                        BarrierAction::Finish, // Trailing action after settlement -> EpisodeClosed
                    ],
                    budget: DEFAULT_BARRIER_BUDGET,
                }
            })
            .collect();
        // Also include an initially exhausted action budget item.
        let exhausted_g = generate_barrier_task(
            split_seed(DatasetSplit::Validation, EnvironmentDomain::Barrier, 99),
            Difficulty::Easy,
        );
        items.push(BarrierBatchItem {
            task: exhausted_g.task,
            actions: vec![BarrierAction::Finish],
            budget: WorkBudget::new(1000, 100, 0),
        });

        let results = evaluate_barrier_batch(&items, 4).unwrap();
        assert_eq!(results.len(), items.len());
        for (item, res) in items.iter().zip(results.iter()) {
            let replay = replay_episode(
                BarrierEnv::new(item.task.clone(), item.budget),
                item.actions.clone(),
            );
            assert_eq!(res.task_id, replay.task_id);
            assert_eq!(res.status, replay.final_status);
            assert_eq!(res.total_usage, replay.total_usage);
            assert_eq!(res.counters, replay.counters);
            assert_eq!(res.verdicts, replay.step_verdicts);
        }
        assert_eq!(
            results.last().unwrap().verdicts,
            vec![Verdict::Refused(BarrierRefusal::EpisodeClosed)]
        );
    }

    #[test]
    fn task_id_injectivity_target_width_validation_and_tight_budget_accounting() {
        let p_closed = canonical_problem(Boundary::Closed, Scalar::ZERO);
        let p_ctrl = canonical_problem(Boundary::Controlled(Scalar::ZERO), Scalar::ZERO);
        let h1 = scalar_exact(1, 4);
        let h2 = scalar_exact(1, 5);

        let t_base = BarrierTask::new(p_closed.clone(), h1, None).unwrap();
        let t_ctrl = BarrierTask::new(p_ctrl, h1, None).unwrap();
        let t_h2 = BarrierTask::new(p_closed.clone(), h2, None).unwrap();
        let t_tw = BarrierTask::new(
            p_closed.clone(),
            h1,
            Some(BigRational::new(BigInt::from(1), BigInt::from(4))),
        )
        .unwrap();
        assert_ne!(t_base.task_id(), t_ctrl.task_id());
        assert_ne!(t_base.task_id(), t_h2.task_id());
        assert_ne!(t_base.task_id(), t_tw.task_id());

        // Reject negative, unreduced, oversized target_width, and infeasible horizon.
        assert_eq!(
            BarrierTask::new(
                p_closed.clone(),
                h1,
                Some(BigRational::new(BigInt::from(-1), BigInt::from(4)))
            ),
            Err(BarrierTaskError::InvalidTargetWidth)
        );
        assert_eq!(
            BarrierTask::new(
                p_closed.clone(),
                h1,
                Some(BigRational::new_raw(BigInt::from(2), BigInt::from(4)))
            ),
            Err(BarrierTaskError::InvalidTargetWidth)
        );
        assert_eq!(
            BarrierTask::new(p_closed.clone(), scalar_exact(10, 1), None),
            Err(BarrierTaskError::Input(InputError::CommonHorizon))
        );

        // target_width auto-settlement when fallback pair meets threshold.
        let fallback_pair = Pair {
            upper_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[scalar_exact(19, 20)],
                h1,
                &BigRational::from_integer(BigInt::from(5)),
                &BigRational::zero(),
            ),
            lower_deficit: build_quadratic_history(
                scalar_exact(5, 4),
                &[Scalar::ZERO, Scalar::ONE],
                &[Scalar::ONE],
                h1,
                &BigRational::from_integer(BigInt::from(4)),
                &BigRational::zero(),
            ),
        };
        let mut auto_env = BarrierEnv::new(t_tw, DEFAULT_BARRIER_BUDGET);
        let auto_out = auto_env.step(BarrierAction::submit_pair(fallback_pair.clone()));
        assert!(matches!(
            auto_out.verdict,
            Verdict::Certified(BarrierStepCertified::PairVerified { improved: true, .. })
        ));
        assert_eq!(auto_env.status(), EpisodeStatus::Settled);

        // Cross-task receipt identity isolation and substitution rejection.
        let mut env_closed = BarrierEnv::new(t_base.clone(), DEFAULT_BARRIER_BUDGET);
        env_closed.step(BarrierAction::submit_pair(fallback_pair.clone()));
        let mut env_ctrl = BarrierEnv::new(t_ctrl.clone(), DEFAULT_BARRIER_BUDGET);
        env_ctrl.step(BarrierAction::submit_pair(fallback_pair.clone()));
        let r_closed = env_closed.best_receipt().unwrap();
        let r_ctrl = env_ctrl.best_receipt().unwrap();
        assert_eq!(r_closed.lower(), r_ctrl.lower());
        assert_eq!(r_closed.upper(), r_ctrl.upper());
        assert_ne!(r_closed.task_id(), r_ctrl.task_id());
        let grader = BarrierWidthGrader::default();
        let substituted = grader.grade_receipt_for_task(
            t_ctrl.task_id(),
            Some(r_closed),
            env_closed.usage(),
            DEFAULT_BARRIER_BUDGET,
        );
        assert!(!substituted.certified);
        assert_eq!(substituted.reward, 0.0);
        assert!(
            grader
                .grade_receipt_for_task(
                    t_base.task_id(),
                    Some(r_closed),
                    env_closed.usage(),
                    DEFAULT_BARRIER_BUDGET,
                )
                .certified
        );

        // Tight operations budget bills exact kernel ops on CheckError::Operations, then
        // refuses with BudgetExceeded once read_words reaches zero.
        let tight_ops = WorkBudget::new(50, 100, 4);
        let mut ops_env = BarrierEnv::new(t_base.clone(), tight_ops);
        let o1 = ops_env.step(BarrierAction::submit_pair(fallback_pair.clone()));
        assert_eq!(
            o1.verdict,
            Verdict::Refused(BarrierRefusal::Check(CheckError::Operations))
        );
        assert_eq!(o1.step_usage.read_words, 50);
        assert_eq!(ops_env.remaining().read_words, 0);
        let o2 = ops_env.step(BarrierAction::submit_pair(fallback_pair.clone()));
        assert!(matches!(
            o2.verdict,
            Verdict::Refused(BarrierRefusal::Budget(BudgetExceeded {
                resource: navier_core::WorkResource::ReadWords,
                ..
            }))
        ));

        // Tight box (rounds) budget bills exact visited boxes on CheckError::Boxes, then
        // refuses with BudgetExceeded once rounds reaches zero.
        let tight_boxes = WorkBudget::new(BARRIER_MAX_OPS_PER_EVAL, 2, 4);
        let mut box_env = BarrierEnv::new(t_base.clone(), tight_boxes);
        let b1 = box_env.step(BarrierAction::submit_pair(fallback_pair.clone()));
        assert_eq!(
            b1.verdict,
            Verdict::Refused(BarrierRefusal::Check(CheckError::Boxes))
        );
        assert_eq!(b1.step_usage.rounds, 2);
        assert_eq!(box_env.remaining().rounds, 0);
        let b2 = box_env.step(BarrierAction::submit_pair(fallback_pair));
        assert!(matches!(
            b2.verdict,
            Verdict::Refused(BarrierRefusal::Budget(BudgetExceeded {
                resource: navier_core::WorkResource::Rounds,
                ..
            }))
        ));

        // Grader parameter validation.
        assert!(BarrierWidthGrader::new(0.0, 0.5, 0.0).is_err());
        assert!(BarrierWidthGrader::new(0.5, -0.1, 0.0).is_err());
        assert!(BarrierWidthGrader::new(f64::MAX, f64::MAX, 0.0).is_err());
        assert!(BarrierWidthGrader::new(0.5, 0.5, 0.5).is_err());
    }

    #[test]
    fn startup_probe_gates_bills_cancels_and_certifies_roundtrip() {
        let problem = Problem::new(
            Parameters {
                epsilon: scalar_exact(1, 2),
                kappa: Scalar::ONE,
                outer_radius: Scalar::integer(2),
                minimum_radius: scalar_exact(1, 2),
                boundary: Boundary::Controlled(scalar_exact(1, 2)),
            },
            vec![Observation {
                outer_radius: Scalar::integer(2),
                amount: AmountBounds::exact(scalar_exact(7, 6)).unwrap(),
            }],
        )
        .unwrap();
        let horizon = scalar_exact(1, 8192);
        let smoothing = scalar_exact(1, 8);
        let task = BarrierTask::new(problem, horizon, None).unwrap();

        // Disabled by default -> refused cleanly.
        let mut disabled_env = BarrierEnv::new(task.clone(), DEFAULT_BARRIER_BUDGET);
        let ref_out = disabled_env.step(BarrierAction::propose_startup(smoothing, vec![horizon]));
        assert_eq!(
            ref_out.verdict,
            Verdict::Refused(BarrierRefusal::StartupProbeDisabled)
        );
        assert_eq!(ref_out.step_usage.actions, 1);

        // A batch honours its config, not the default.
        let item = BarrierBatchItem {
            task: task.clone(),
            actions: vec![BarrierAction::propose_startup(smoothing, vec![horizon])],
            budget: DEFAULT_BARRIER_BUDGET,
        };
        let config = BarrierEnvConfig {
            allow_startup_probe: true,
        };
        let batch = evaluate_barrier_batch_with_config(&[item], config, 1).unwrap();
        assert!(batch[0].verdicts[0].inconclusive().is_some());

        // Enabled -> horizon mismatch refused cleanly.
        let mut env = BarrierEnv::with_config(
            task.clone(),
            DEFAULT_BARRIER_BUDGET,
            BarrierEnvConfig {
                allow_startup_probe: true,
            },
        );
        let bad_h = env.step(BarrierAction::propose_startup(
            smoothing,
            vec![scalar_exact(1, 4096)],
        ));
        assert_eq!(
            bad_h.verdict,
            Verdict::Refused(BarrierRefusal::HorizonMismatch)
        );

        // Valid probe succeeds via cancel(), bills exact ops, leaves committed state untouched,
        // and the returned pair verifies when submitted.
        let probe_out = env.step(BarrierAction::propose_startup(smoothing, vec![horizon]));
        assert!(probe_out.step_usage.read_words > 0);
        assert_eq!(probe_out.step_usage.actions, 1);
        assert_eq!(env.counters().cancelled, 1);
        assert_eq!(env.counters().committed, 0);
        assert!(env.best_receipt().is_none());
        let Verdict::Inconclusive(BarrierProbe::StartupPair(pair)) = probe_out.verdict else {
            panic!(
                "expected StartupPair probe verdict, got {:?}",
                probe_out.verdict
            );
        };

        let sub_out = env.step(BarrierAction::SubmitPair(pair));
        assert!(matches!(
            &sub_out.verdict,
            Verdict::Certified(BarrierStepCertified::PairVerified { best, .. })
                if best.task_id() == task.task_id()
        ));
        assert_eq!(env.counters().committed, 1);

        // Tight ops budget on startup probe refuses while retaining exact spent kernel ops.
        let mut tight_env = BarrierEnv::with_config(
            task,
            WorkBudget::new(10, 10, 4),
            BarrierEnvConfig {
                allow_startup_probe: true,
            },
        );
        let tight_out = tight_env.step(BarrierAction::propose_startup(smoothing, vec![horizon]));
        assert_eq!(
            tight_out.verdict,
            Verdict::Refused(BarrierRefusal::Startup(StartupError::Work(
                CheckError::Operations
            )))
        );
        assert_eq!(tight_out.step_usage.read_words, 10);
        assert_eq!(tight_env.remaining().read_words, 0);
    }

    /// Consecutive Fibonacci ratios, which agree on `depth` partial quotients.
    fn golden_pair(depth: usize) -> (BigRational, BigRational) {
        let (mut a, mut b) = (BigInt::one(), BigInt::one());
        for _ in 0..depth {
            (a, b) = (b.clone(), a + b);
        }
        let c = &a + &b;
        (
            BigRational::new_raw(a, b.clone()),
            BigRational::new_raw(b, c),
        )
    }

    /// Second-to-last convergent of `x`, with the length of its continued
    /// fraction: the recursion depth of `Ratio`'s comparison between the two.
    fn hostile_neighbour(x: &BigRational) -> (BigRational, usize) {
        let (mut num, mut den) = (x.numer().clone(), x.denom().clone());
        let (mut p, mut q) = (BigInt::zero(), BigInt::one());
        let (mut p_next, mut q_next) = (BigInt::one(), BigInt::zero());
        let mut length = 0;
        while !den.is_zero() {
            let (quotient, rem) = num.div_mod_floor(&den);
            (p, p_next) = (p_next.clone(), &quotient * &p_next + p);
            (q, q_next) = (q_next.clone(), &quotient * &q_next + q);
            (num, den) = (den, rem);
            length += 1;
        }
        (BigRational::new(p, q), length)
    }

    /// A closed preparation whose fallback width is about 3500 bits wide: each
    /// of 56 shells puts one more coprime 63-bit denominator under the capacity
    /// bound `(volume - sum(lower)) / (1 - eps)`.
    fn wide_width_problem() -> Problem {
        let volume = |from: Scalar, to: Scalar| {
            let cube = |r| scalar_to_rational(r).pow(3);
            rat_to_scalar(&((cube(to) - cube(from)) / BigInt::from(3)))
        };
        let radii: Vec<Scalar> = (0..=56).map(|i| scalar_exact(64 + i, 16)).collect();
        let mut moduli: Vec<u64> = Vec::new();
        let mut candidate = i64::MAX as u64;
        while moduli.len() < 56 {
            if moduli.iter().all(|m| m.gcd(&candidate) == 1) {
                moduli.push(candidate);
            }
            candidate -= 2;
        }

        let inner = AmountBounds::new(Scalar::ZERO, volume(Scalar::ONE, radii[0])).unwrap();
        let mut observations = vec![Observation {
            outer_radius: radii[0],
            amount: inner,
        }];
        for (shell, &modulus) in radii.windows(2).zip(&moduli) {
            let lower = scalar_exact(1, modulus);
            observations.push(Observation {
                outer_radius: shell[1],
                amount: AmountBounds::new(lower, volume(shell[0], shell[1])).unwrap(),
            });
        }
        let parameters = Parameters {
            epsilon: scalar_exact(1, 1000),
            kappa: Scalar::integer(500),
            outer_radius: radii[56],
            minimum_radius: scalar_exact(1, 10),
            boundary: Boundary::Closed,
        };
        Problem::new(parameters, observations).unwrap()
    }

    /// Regression: the target test recursed once per shared partial quotient
    /// and aborted the process. A steered width exhausts all 2 MiB of the worker
    /// stack; ballast makes this ordinary one do so at every opt-level.
    #[test]
    fn wide_target_width_does_not_exhaust_the_worker_stack() {
        let problem = wide_width_problem();
        let fallback = problem.fallback(Scalar::ONE).unwrap();
        let (target, depth) = hostile_neighbour(&(fallback.upper() - fallback.lower()));
        assert!(depth > 1_900, "{depth} levels are too few to overflow");
        let task = BarrierTask::new(problem, Scalar::ONE, Some(target.clone())).unwrap();

        let history = |end, slope: i64| {
            build_quadratic_history(
                scalar_exact(15, 2),
                &[Scalar::ZERO, Scalar::ONE],
                &[end],
                Scalar::ONE,
                &BigRational::from_integer(BigInt::from(slope)),
                &BigRational::zero(),
            )
        };
        let elementary = Pair {
            upper_deficit: history(scalar_exact(1, 2), 1000),
            lower_deficit: history(Scalar::ONE, 999),
        };
        run_on_worker_stack(|| {
            let ballast = [0u8; WORKER_STACK_BYTES / 4 * 3];
            std::hint::black_box(&ballast);
            let mut env = BarrierEnv::new(task.clone(), DEFAULT_BARRIER_BUDGET);
            let out = env.step(BarrierAction::submit_pair(elementary));
            std::hint::black_box(&ballast);
            assert!(out.verdict.certified().is_some(), "{:?}", out.verdict);
            assert_eq!(env.best_width(), Some(task.fallback_width()));
            let reached = cmp_canonical_rational(task.fallback_width(), &target).is_le();
            assert_eq!(out.status == EpisodeStatus::Settled, reached);
        })
        .unwrap();
    }

    #[test]
    fn wide_equality_and_tightening_do_not_exhaust_the_worker_stack() {
        let task = BarrierTask::new(
            canonical_problem(Boundary::Closed, Scalar::ZERO),
            scalar_exact(1, 4),
            None,
        )
        .unwrap();
        let (a, b) = golden_pair(20_000);
        let receipt = |upper: &BigRational| {
            CertifiedBarrierInterval::new(
                task.task_id().clone(),
                BigRational::zero(),
                upper.clone(),
                b.clone(),
            )
        };
        let observation = |width: &BigRational| BarrierObservation {
            best_width: Some(width.clone()),
            ..BarrierEnv::new(task.clone(), DEFAULT_BARRIER_BUDGET).observation()
        };
        run_on_worker_stack(|| {
            assert_eq!(receipt(&a), receipt(&a));
            assert_ne!(receipt(&a), receipt(&b));
            assert_eq!(observation(&a), observation(&a));
            assert_ne!(observation(&a), observation(&b));
            let (low, high) = if cmp_canonical_rational(&a, &b).is_lt() {
                (&a, &b)
            } else {
                (&b, &a)
            };
            assert_eq!(exact_width_tightening_f64(high, low), 0.0);
            assert!(exact_width_tightening_f64(low, high) < f64::MIN_POSITIVE);
        })
        .unwrap();
    }

    proptest! {
        #[test]
        fn grader_is_monotone_in_width_and_strictly_dominates_unverified(
            verify_reward in 0.05f64..10.0,
            tightening_bonus in 0.0f64..10.0,
            eff in 0.0f64..0.49,
            fb_num in 1u64..10_000,
            w_a in 0u64..10_000,
            w_b in 0u64..10_000,
        ) {
            let grader = BarrierWidthGrader::new(verify_reward, tightening_bonus, eff).unwrap();
            let fb = BigRational::from_integer(BigInt::from(fb_num));
            let lo_w = BigRational::from_integer(BigInt::from(w_a.min(w_b).min(fb_num)));
            let hi_w = BigRational::from_integer(BigInt::from(w_a.max(w_b).min(fb_num)));
            let usage = WorkUsage { read_words: 100, rounds: 10, actions: 1 };
            let budget = DEFAULT_BARRIER_BUDGET;

            let unverified = grader.grade_receipt(None, usage, budget);
            let g_lo = grader.grade_widths(&lo_w, &fb, usage, budget);
            let g_hi = grader.grade_widths(&hi_w, &fb, usage, budget);

            prop_assert_eq!(unverified.reward, 0.0);
            prop_assert!(!unverified.certified);
            prop_assert!(g_lo.certified && g_hi.certified);
            prop_assert!(g_lo.tightening >= g_hi.tightening);
            prop_assert!(g_lo.reward >= g_hi.reward);
            prop_assert!(g_hi.reward >= 0.5 * verify_reward);
        }
    }
}
