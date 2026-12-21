//! Interactive RLVR environment, procedural `SlabModel` generator, exact gap
//! grader, and parallel batch evaluator for `navier-action` optimal-control
//! dual/primal bracket certification.
//!
//! Policies submit untrusted [`DualArcCertificate`] lower bounds and
//! [`PrimalPathWitness`] upper bounds over one or more turns. The environment
//! replays every certificate through `navier-action`'s trusted exact checkers
//! under [`navier_core::Owner`], monotonically retains the tightest certified
//! `[lower, upper]` bracket bound to `model.canonical_id()`, and exposes cached
//! exact rational gaps and structured refusal diagnostics.

use std::io;
use std::sync::Arc;

use navier_action::benchmarks::{
    anisotropic_corner_model, forced_jump_model, one_cell_radial_model, two_cell_stopping_model,
};
use navier_action::poly::{
    RationalError, cmp_canonical_rational, eq_rational_safe, rational_words, try_rat,
    validate_rational,
};
use navier_action::{
    ActionError, CertifiedBracket, CertifiedLowerBound, CertifiedUpperBound, DualArcCertificate,
    DualArcRefusal, ModelError, Point2, PrimalPathWitness, PrimalRefusal, RatTerm, SlabModel,
    verify_dual_arc, verify_primal_path,
};
use navier_core::{
    BudgetExceeded, CanonicalId, FrameError, FrameWriter, Owner, OwnerCounters, PrepareError,
    Verdict, WorkBudget, WorkCharge, WorkUsage,
};
use num_bigint::BigUint;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use thiserror::Error;

use crate::grader::{GraderError, normalized_work_ratio, unit_ratio_to_f64_rne};
use crate::protocol::{
    Difficulty, Environment, EpisodeStatus, SplitMix64, StepOutcome, eval_batch_parallel,
};

/// Canonical framing tag for [`ActionTask`] identities (binding both the
/// canonical `SlabModel` identity and optional settlement `target_gap`).
pub const ACTION_TASK_ID_TAG: &str = "navier.env.action.task.v1";

/// Maximum encoded canonical identity size for an [`ActionTask`].
pub const MAX_ACTION_TASK_ID_BYTES: usize = 32 * 1024;

/// Default work budget for multi-turn `navier-action` episodes (sized for
/// `navier-action`'s conservative limb-level read-word reservations across
/// multiple dual/primal submissions).
pub const DEFAULT_ACTION_BUDGET: WorkBudget = WorkBudget::new(2_000_000_000, 100_000, 16);

/// Built-in canonical Lean-calibrated calibration benchmarks from `navier-action`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ActionBenchmarkKind {
    /// Diagonal forced-jump guard (`G = I`, exact optimum `8/3`).
    ForcedJump,
    /// Anisotropic metric corner guard (exact zero-gap rational optimum).
    AnisotropicCorner,
    /// Two-cell stopping model (exact zero-gap rational optimum).
    TwoCellStopping,
    /// One-cell radial perspective model (irrational optimum; closed to tight gap).
    OneCellRadial,
}

impl ActionBenchmarkKind {
    /// Returns the underlying validated [`SlabModel`] for this benchmark.
    pub fn model(self) -> SlabModel {
        match self {
            Self::ForcedJump => forced_jump_model(),
            Self::AnisotropicCorner => anisotropic_corner_model(),
            Self::TwoCellStopping => two_cell_stopping_model(),
            Self::OneCellRadial => one_cell_radial_model(),
        }
    }

    /// Stable machine-readable benchmark identifier.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ForcedJump => "forced_jump",
            Self::AnisotropicCorner => "anisotropic_corner",
            Self::TwoCellStopping => "two_cell_stopping",
            Self::OneCellRadial => "one_cell_radial",
        }
    }
}

/// Errors constructing an [`ActionTask`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ActionTaskError {
    /// The supplied `SlabModel` failed structural or canonical-identity validation.
    #[error("invalid slab model: {0}")]
    Model(#[from] ModelError),
    /// The requested `target_gap` was non-canonical or unrepresentable.
    #[error("invalid target gap rational: {0:?}")]
    InvalidTargetGap(RationalError),
    /// The requested `target_gap` was strictly negative.
    #[error("target gap must be nonnegative")]
    NegativeTargetGap,
    /// Canonical task identity framing exceeded capacity or failed encoding.
    #[error("failed to frame canonical action task identity: {0}")]
    Frame(#[from] FrameError),
}

fn eq_opt_rational_safe(a: Option<&BigRational>, b: Option<&BigRational>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => eq_rational_safe(x, y),
        _ => false,
    }
}

fn frame_action_task_id(
    model_id: &CanonicalId,
    target_gap: Option<&BigRational>,
) -> Result<CanonicalId, FrameError> {
    let mut writer = FrameWriter::new(ACTION_TASK_ID_TAG, MAX_ACTION_TASK_ID_BYTES)?;
    writer.write_bytes(model_id.as_bytes())?;
    match target_gap {
        None => writer.write_bool(false)?,
        Some(gap) => {
            // Preflight exact encoded rational length before allocating magnitude byte vectors.
            let num_len = if gap.is_zero() {
                0usize
            } else {
                usize::try_from(gap.numer().magnitude().bits().div_ceil(8))
                    .map_err(|_| FrameError::CapacityExceeded)?
            };
            let den_len = usize::try_from(gap.denom().magnitude().bits().div_ceil(8))
                .map_err(|_| FrameError::CapacityExceeded)?;
            if num_len > usize::from(u16::MAX) || den_len > usize::from(u16::MAX) {
                return Err(FrameError::LengthOverflow);
            }
            let needed = writer
                .len()
                .checked_add(1 + 5)
                .and_then(|n| n.checked_add(num_len))
                .and_then(|n| n.checked_add(den_len))
                .ok_or(FrameError::CapacityExceeded)?;
            if needed > MAX_ACTION_TASK_ID_BYTES {
                return Err(FrameError::CapacityExceeded);
            }

            writer.write_bool(true)?;
            let num_be = if gap.is_zero() {
                Vec::new()
            } else {
                gap.numer().magnitude().to_bytes_be()
            };
            let den_be = gap.denom().magnitude().to_bytes_be();
            writer.write_rational_parts(gap.is_negative(), &num_be, &den_be)?;
        }
    }
    Ok(writer.finish())
}

/// Validated, canonically identified `navier-action` optimal-control task.
#[derive(Clone, Debug)]
pub struct ActionTask {
    model: SlabModel,
    model_id: CanonicalId,
    task_id: CanonicalId,
    target_gap: Option<BigRational>,
}

impl PartialEq for ActionTask {
    fn eq(&self, other: &Self) -> bool {
        self.task_id == other.task_id
            && self.model_id == other.model_id
            && self.model == other.model
            && eq_opt_rational_safe(self.target_gap.as_ref(), other.target_gap.as_ref())
    }
}

impl Eq for ActionTask {}

impl ActionTask {
    /// Validates `model`, computes both its model identity and full task
    /// identity (including `target_gap`), and validates any optional
    /// nonnegative `target_gap` settlement threshold.
    pub fn new(model: SlabModel, target_gap: Option<BigRational>) -> Result<Self, ActionTaskError> {
        model.validate()?;
        let model_id = model.canonical_id()?;
        if let Some(ref gap) = target_gap {
            validate_rational(gap).map_err(ActionTaskError::InvalidTargetGap)?;
            if gap.is_negative() {
                return Err(ActionTaskError::NegativeTargetGap);
            }
        }
        let task_id = frame_action_task_id(&model_id, target_gap.as_ref())?;
        Ok(Self {
            model,
            model_id,
            task_id,
            target_gap,
        })
    }

    /// Builds a task from one of Navier's four Lean-calibrated benchmarks.
    pub fn benchmark(
        kind: ActionBenchmarkKind,
        target_gap: Option<BigRational>,
    ) -> Result<Self, ActionTaskError> {
        Self::new(kind.model(), target_gap)
    }

    /// Borrows the validated [`SlabModel`].
    pub fn model(&self) -> &SlabModel {
        &self.model
    }

    /// Canonical byte identity of the underlying `SlabModel`
    /// (`navier.action.slab-model.v1`), matching `CertifiedBracket::model_id()`.
    pub fn model_id(&self) -> &CanonicalId {
        &self.model_id
    }

    /// Canonical byte identity of this environment task
    /// (`navier.env.action.task.v1`), binding both `model_id` and `target_gap`.
    pub fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }

    /// Optional exact rational absolute-gap threshold `upper - lower <= target_gap`
    /// that automatically settles the episode once certified.
    pub fn target_gap(&self) -> Option<&BigRational> {
        self.target_gap.as_ref()
    }
}

/// Policy action submitted on one turn of an [`ActionEnv`] episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActionStep {
    /// Submit an untrusted dual-arc lower-bound certificate.
    SubmitDual(DualArcCertificate),
    /// Submit an untrusted primal-path upper-bound witness.
    SubmitPrimal(PrimalPathWitness),
    /// Finalize the episode, locking in the current certified `[lower, upper]`
    /// bracket. Refused if no complete certified bracket has been achieved yet.
    Finish,
}

/// Exact certified outcome of an accepted [`ActionEnv`] step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActionStepCertified {
    /// A valid dual lower bound was certified.
    Dual {
        /// Newly verified lower bound.
        bound: CertifiedLowerBound,
        /// `true` iff this bound strictly increased the episode's best lower bound
        /// (or established the first lower bound).
        improved: bool,
        /// Updated certified bracket if a primal upper bound is also present.
        bracket: Option<CertifiedBracket>,
    },
    /// A valid primal upper bound was certified.
    Primal {
        /// Newly verified upper bound.
        bound: CertifiedUpperBound,
        /// `true` iff this bound strictly decreased the episode's best upper bound
        /// (or established the first upper bound).
        improved: bool,
        /// Updated certified bracket if a dual lower bound is also present.
        bracket: Option<CertifiedBracket>,
    },
    /// The episode was explicitly settled with its best certified bracket.
    Finished {
        /// Final certified `[lower, upper]` bracket.
        bracket: CertifiedBracket,
    },
}

/// Typed, structured refusal reason for one [`ActionEnv`] step.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ActionStepRefusal {
    /// The episode is already settled or truncated.
    #[error("episode is already closed")]
    EpisodeClosed,
    /// Work budget exhausted prior to or during verification or bracket assembly.
    #[error("work budget exceeded: {0}")]
    Budget(#[from] BudgetExceeded),
    /// Dual certificate rejected by `verify_dual_arc`.
    #[error("dual certificate refused: {0}")]
    Dual(#[from] DualArcRefusal),
    /// Primal witness rejected by `verify_primal_path`.
    #[error("primal witness refused: {0}")]
    Primal(#[from] PrimalRefusal),
    /// Pairing certified lower and upper bounds failed.
    #[error("bracket pairing refused: {0}")]
    Bracket(#[from] ActionError),
    /// `Finish` was called before both a lower and upper bound were certified.
    #[error("cannot finish episode before a certified [lower, upper] bracket exists")]
    IncompleteBracket,
}

/// Four-outcome verification verdict emitted by [`ActionEnv::step`].
pub type ActionVerdict =
    Verdict<ActionStepCertified, core::convert::Infallible, (), ActionStepRefusal>;

/// Structured observation visible to a policy before or after an [`ActionEnv`] step.
#[derive(Clone, Debug)]
pub struct ActionObservation {
    /// Canonical identity of the assigned [`ActionTask`].
    pub task_id: CanonicalId,
    /// Canonical identity of the underlying `SlabModel`.
    pub model_id: CanonicalId,
    /// Current episode lifecycle status.
    pub status: EpisodeStatus,
    /// Best certified exact rational lower bound achieved so far.
    pub best_lower: Option<BigRational>,
    /// Best certified exact rational upper bound achieved so far.
    pub best_upper: Option<BigRational>,
    /// Cached exact rational duality gap `best_upper - best_lower` computed
    /// under budget when the best bracket was installed.
    pub absolute_gap: Option<BigRational>,
    /// Optional target gap threshold for automatic settlement.
    pub target_gap: Option<BigRational>,
    /// Most recent refusal diagnostic, if the last action was refused.
    pub last_refusal: Option<ActionStepRefusal>,
    /// Remaining work budget.
    pub remaining: WorkUsage,
    /// Monotonic owner lifecycle counters.
    pub counters: OwnerCounters,
}

impl PartialEq for ActionObservation {
    fn eq(&self, other: &Self) -> bool {
        self.task_id == other.task_id
            && self.model_id == other.model_id
            && self.status == other.status
            && eq_opt_rational_safe(self.best_lower.as_ref(), other.best_lower.as_ref())
            && eq_opt_rational_safe(self.best_upper.as_ref(), other.best_upper.as_ref())
            && eq_opt_rational_safe(self.absolute_gap.as_ref(), other.absolute_gap.as_ref())
            && eq_opt_rational_safe(self.target_gap.as_ref(), other.target_gap.as_ref())
            && self.last_refusal == other.last_refusal
            && self.remaining == other.remaining
            && self.counters == other.counters
    }
}

impl Eq for ActionObservation {}

#[derive(Clone, Debug, Default)]
struct ActionState {
    best_lower: Option<CertifiedLowerBound>,
    best_upper: Option<CertifiedUpperBound>,
    best_bracket: Option<CertifiedBracket>,
    best_gap: Option<BigRational>,
    settled: bool,
}

/// Interactive, forkable, work-metered RLVR environment for `navier-action`.
///
/// Shares the immutable [`ActionTask`] via [`Arc`] so [`Environment::fork`]
/// clones only the compact best-bound state and [`navier_core::Owner`].
///
/// Note on stack depth: replays rely on `navier_arith::unit_sign` (up to ~460 KiB
/// stack in unoptimized builds). Callers on small-stack threads should run steps
/// through [`crate::protocol::run_on_worker_stack`] or [`evaluate_action_batch`].
#[derive(Clone, Debug)]
pub struct ActionEnv {
    task: Arc<ActionTask>,
    owner: Owner<ActionState>,
    last_refusal: Option<ActionStepRefusal>,
}

fn rational_cmp_words(a: &BigRational, b: &BigRational) -> u64 {
    let w = rational_words(a).saturating_add(rational_words(b)).max(1);
    w.saturating_mul(w)
}

/// Conservative work bound for subtracting two canonical rationals and reducing
/// their difference (`upper - lower`).
fn rational_sub_words(upper: &BigRational, lower: &BigRational) -> u64 {
    let w = rational_words(upper)
        .saturating_add(rational_words(lower))
        .max(1);
    w.saturating_mul(w).saturating_mul(2)
}

/// Exact dyadic representation `mantissa * 2^exp` of a finite strictly positive `f64`.
fn exact_f64_dyadic(x: f64) -> (u64, i32) {
    debug_assert!(x.is_finite() && x > 0.0);
    let bits = x.to_bits();
    let biased = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & 0x000f_ffff_ffff_ffff;
    if biased == 0 {
        // Subnormal: `frac * 2^-1074`.
        (frac, -1074)
    } else {
        // Normal: `(2^52 + frac) * 2^(biased - 1023 - 52)`.
        ((1u64 << 52) | frac, biased - 1075)
    }
}

/// Computes exact bounded tightness `t = gap_scale / (gap_scale + gap)` in
/// `(0, 1]` using exact rational arithmetic with the exact binary value of
/// `gap_scale`, followed by a single correctly rounded `f64` conversion.
fn exact_tightness_f64(gap: &BigRational, gap_scale: f64) -> f64 {
    if gap.is_zero() {
        return 1.0;
    }
    let (m, e) = exact_f64_dyadic(gap_scale);
    let g_num = gap.numer().magnitude();
    let g_den = gap.denom().magnitude();
    let mg_den = g_den * BigUint::from(m);
    let (num, den) = if e >= 0 {
        let num = mg_den << (e as usize);
        let den = &num + g_num;
        (num, den)
    } else {
        let den = &mg_den + (g_num << ((-e) as usize));
        (mg_den, den)
    };
    unit_ratio_to_f64_rne(&num, &den)
}

fn pair_and_check_target(
    lower: CertifiedLowerBound,
    upper: CertifiedUpperBound,
    target_gap: Option<&BigRational>,
    charge: &mut WorkCharge<'_>,
) -> Result<(CertifiedBracket, BigRational, bool), PrepareError<ActionStepRefusal>> {
    let paired = CertifiedBracket::new_metered(lower, upper, charge.remaining_budget());
    charge.charge(paired.usage).map_err(PrepareError::Budget)?;
    let bracket = match paired.verdict {
        Verdict::Certified(bracket) => bracket,
        Verdict::Refused(ActionError::Budget(b)) => return Err(PrepareError::Budget(b)),
        Verdict::Refused(err) => {
            return Err(PrepareError::Rejected(ActionStepRefusal::Bracket(err)));
        }
        Verdict::Refuted(never) | Verdict::Inconclusive(never) => match never {},
    };

    // Always reserve and compute `absolute_gap` once inside `Owner::prepare`,
    // caching it in `ActionState` so later observations and closed steps never
    // run unbilled exact rational arithmetic.
    let sub_w = rational_sub_words(bracket.upper().action(), bracket.lower().price());
    charge
        .charge_read_words(sub_w)
        .map_err(PrepareError::Budget)?;
    let gap = bracket.absolute_gap();

    let mut hit_target = false;
    if let Some(target) = target_gap {
        let cmp_w = rational_cmp_words(&gap, target);
        charge
            .charge_read_words(cmp_w)
            .map_err(PrepareError::Budget)?;
        if cmp_canonical_rational(&gap, target).is_le() {
            hit_target = true;
        }
    }
    Ok((bracket, gap, hit_target))
}

impl ActionEnv {
    /// Creates a fresh episode for `task` under `budget`.
    pub fn new(task: ActionTask, budget: WorkBudget) -> Self {
        Self {
            task: Arc::new(task),
            owner: Owner::new(ActionState::default(), budget),
            last_refusal: None,
        }
    }

    /// Creates a fresh episode sharing an `Arc<ActionTask>`.
    pub fn from_shared(task: Arc<ActionTask>, budget: WorkBudget) -> Self {
        Self {
            task,
            owner: Owner::new(ActionState::default(), budget),
            last_refusal: None,
        }
    }

    /// Best certified lower bound retained so far.
    pub fn best_lower(&self) -> Option<&CertifiedLowerBound> {
        self.owner.state().best_lower.as_ref()
    }

    /// Best certified upper bound retained so far.
    pub fn best_upper(&self) -> Option<&CertifiedUpperBound> {
        self.owner.state().best_upper.as_ref()
    }

    /// Best certified `[lower, upper]` bracket retained so far.
    pub fn best_bracket(&self) -> Option<&CertifiedBracket> {
        self.owner.state().best_bracket.as_ref()
    }

    /// Cached exact rational gap `upper - lower` of [`Self::best_bracket`].
    pub fn best_gap(&self) -> Option<&BigRational> {
        self.owner.state().best_gap.as_ref()
    }

    /// Executes one metered step from a borrowed [`ActionStep`] and returns
    /// only the verdict and step usage without constructing an observation.
    fn step_verdict_ref(&mut self, action: &ActionStep) -> (ActionVerdict, WorkUsage) {
        if self.status().is_done() {
            let reason = ActionStepRefusal::EpisodeClosed;
            self.last_refusal = Some(reason.clone());
            return (Verdict::Refused(reason), WorkUsage::ZERO);
        }

        let usage_before = self.owner.meter().used();
        let task = Arc::clone(&self.task);

        let prepared = self.owner.prepare(|state, charge| match action {
            ActionStep::SubmitDual(cert) => {
                let checked = verify_dual_arc(task.model(), cert, charge.remaining_budget());
                // Debit exact checker work whether certified or refused.
                charge.charge(checked.usage).map_err(PrepareError::Budget)?;
                let bound = match checked.verdict {
                    Verdict::Certified(bound) => bound,
                    Verdict::Refused(DualArcRefusal::Budget(b)) => {
                        return Err(PrepareError::Budget(b));
                    }
                    Verdict::Refused(refusal) => {
                        return Err(PrepareError::Rejected(ActionStepRefusal::Dual(refusal)));
                    }
                    Verdict::Refuted(never) | Verdict::Inconclusive(never) => match never {},
                };

                let improved = match &state.best_lower {
                    None => true,
                    Some(prev) => {
                        let cmp_w = rational_cmp_words(bound.price(), prev.price());
                        charge
                            .charge_read_words(cmp_w)
                            .map_err(PrepareError::Budget)?;
                        cmp_canonical_rational(bound.price(), prev.price()).is_gt()
                    }
                };

                let mut next = state.clone();
                if improved {
                    next.best_lower = Some(bound.clone());
                    if let Some(upper) = next.best_upper.clone() {
                        let (bracket, gap, hit_target) =
                            pair_and_check_target(bound.clone(), upper, task.target_gap(), charge)?;
                        if hit_target {
                            next.settled = true;
                        }
                        next.best_bracket = Some(bracket);
                        next.best_gap = Some(gap);
                    }
                }
                let bracket = next.best_bracket.clone();
                Ok((
                    next,
                    Verdict::Certified(ActionStepCertified::Dual {
                        bound,
                        improved,
                        bracket,
                    }),
                ))
            }
            ActionStep::SubmitPrimal(witness) => {
                let checked = verify_primal_path(task.model(), witness, charge.remaining_budget());
                charge.charge(checked.usage).map_err(PrepareError::Budget)?;
                let bound = match checked.verdict {
                    Verdict::Certified(bound) => bound,
                    Verdict::Refused(PrimalRefusal::Budget(b)) => {
                        return Err(PrepareError::Budget(b));
                    }
                    Verdict::Refused(refusal) => {
                        return Err(PrepareError::Rejected(ActionStepRefusal::Primal(refusal)));
                    }
                    Verdict::Refuted(never) | Verdict::Inconclusive(never) => match never {},
                };

                let improved = match &state.best_upper {
                    None => true,
                    Some(prev) => {
                        let cmp_w = rational_cmp_words(bound.action(), prev.action());
                        charge
                            .charge_read_words(cmp_w)
                            .map_err(PrepareError::Budget)?;
                        cmp_canonical_rational(bound.action(), prev.action()).is_lt()
                    }
                };

                let mut next = state.clone();
                if improved {
                    next.best_upper = Some(bound.clone());
                    if let Some(lower) = next.best_lower.clone() {
                        let (bracket, gap, hit_target) =
                            pair_and_check_target(lower, bound.clone(), task.target_gap(), charge)?;
                        if hit_target {
                            next.settled = true;
                        }
                        next.best_bracket = Some(bracket);
                        next.best_gap = Some(gap);
                    }
                }
                let bracket = next.best_bracket.clone();
                Ok((
                    next,
                    Verdict::Certified(ActionStepCertified::Primal {
                        bound,
                        improved,
                        bracket,
                    }),
                ))
            }
            ActionStep::Finish => {
                let Some(bracket) = state.best_bracket.clone() else {
                    return Err(PrepareError::Rejected(ActionStepRefusal::IncompleteBracket));
                };
                let mut next = state.clone();
                next.settled = true;
                Ok((
                    next,
                    Verdict::Certified(ActionStepCertified::Finished { bracket }),
                ))
            }
        });

        match prepared {
            Ok(prep) => {
                let receipt = prep.commit();
                self.last_refusal = None;
                (receipt.metadata, receipt.charged)
            }
            Err(PrepareError::Budget(exceeded)) => {
                let reason = ActionStepRefusal::Budget(exceeded);
                self.last_refusal = Some(reason.clone());
                let step_usage = self
                    .owner
                    .meter()
                    .used()
                    .checked_sub(usage_before)
                    .expect("WorkMeter usage is strictly monotonic");
                (Verdict::Refused(reason), step_usage)
            }
            Err(PrepareError::Rejected(reason)) => {
                self.last_refusal = Some(reason.clone());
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

    /// Executes one metered step from a borrowed [`ActionStep`] without cloning
    /// untrusted certificate payloads prior to verification and budget admission.
    pub fn step_ref(
        &mut self,
        action: &ActionStep,
    ) -> StepOutcome<ActionObservation, ActionVerdict> {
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
}

impl Environment for ActionEnv {
    type Task = ActionTask;
    type Action = ActionStep;
    type Observation = ActionObservation;
    type Verdict = ActionVerdict;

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
        ActionObservation {
            task_id: self.task.task_id().clone(),
            model_id: self.task.model_id().clone(),
            status: self.status(),
            best_lower: state.best_lower.as_ref().map(|b| b.price().clone()),
            best_upper: state.best_upper.as_ref().map(|b| b.action().clone()),
            absolute_gap: state.best_gap.clone(),
            target_gap: self.task.target_gap().cloned(),
            last_refusal: self.last_refusal.clone(),
            remaining: self.remaining(),
            counters: self.counters(),
        }
    }

    fn step(&mut self, action: Self::Action) -> StepOutcome<Self::Observation, Self::Verdict> {
        self.step_ref(&action)
    }
}

/// Pure, ungameable continuous RLVR grader for [`ActionEnv`] brackets.
///
/// Reward invariants:
/// - Without a certified `[lower, upper]` bracket: `reward = 0.0`.
/// - With a certified bracket of exact width `g = upper - lower >= 0`:
///   `raw = bracket_reward + gap_bonus / (1 + g / gap_scale)` (guaranteed finite)
///   `reward = max(raw * (1 - efficiency_fraction * work_ratio), 0.5 * bracket_reward)`
/// - Monotone non-decreasing in exact gap closure at fixed work usage (and
///   strictly increasing up to IEEE-754 precision when `gap_bonus > 0`); an
///   exact zero-gap bracket (`g == 0`) attains `bracket_reward + gap_bonus`
///   before efficiency deduction.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ActionGapGrader {
    bracket_reward: f64,
    gap_bonus: f64,
    gap_scale: f64,
    efficiency_fraction: f64,
}

/// Invalid configuration for [`ActionGapGrader`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ActionGraderError {
    /// Base grader error.
    #[error(transparent)]
    Base(#[from] GraderError),
    /// `gap_bonus` must be finite and nonnegative.
    #[error("gap_bonus must be finite and nonnegative")]
    InvalidGapBonus,
    /// `gap_scale` must be finite and strictly positive.
    #[error("gap_scale must be finite and strictly positive")]
    InvalidGapScale,
    /// `bracket_reward + gap_bonus` overflows `f64`.
    #[error("bracket_reward + gap_bonus must be finite")]
    NonFiniteMaxReward,
}

/// Grading output for an [`ActionEnv`] episode or step.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ActionGradedOutcome {
    /// Final finite scalar reward.
    pub reward: f64,
    /// Whether a complete certified `[lower, upper]` bracket was achieved.
    pub has_bracket: bool,
    /// Gap tightness score in `[0.0, 1.0]` (`1.0` when exact zero gap).
    pub tightness: f64,
    /// Finite efficiency deduction applied.
    pub work_penalty: f64,
}

impl Default for ActionGapGrader {
    fn default() -> Self {
        Self {
            bracket_reward: 0.4,
            gap_bonus: 0.6,
            gap_scale: 1.0,
            efficiency_fraction: 0.0,
        }
    }
}

impl ActionGapGrader {
    /// Constructs a validated [`ActionGapGrader`].
    pub fn new(
        bracket_reward: f64,
        gap_bonus: f64,
        gap_scale: f64,
        efficiency_fraction: f64,
    ) -> Result<Self, ActionGraderError> {
        if !bracket_reward.is_finite() || bracket_reward <= 0.0 {
            return Err(ActionGraderError::Base(GraderError::InvalidSettledReward));
        }
        if !gap_bonus.is_finite() || gap_bonus < 0.0 {
            return Err(ActionGraderError::InvalidGapBonus);
        }
        if !(bracket_reward + gap_bonus).is_finite() {
            return Err(ActionGraderError::NonFiniteMaxReward);
        }
        if !gap_scale.is_finite() || gap_scale <= 0.0 {
            return Err(ActionGraderError::InvalidGapScale);
        }
        if !efficiency_fraction.is_finite() || !(0.0..0.5).contains(&efficiency_fraction) {
            return Err(ActionGraderError::Base(
                GraderError::InvalidEfficiencyFraction,
            ));
        }
        Ok(Self {
            bracket_reward,
            gap_bonus,
            gap_scale,
            efficiency_fraction,
        })
    }

    /// Grades an optional [`CertifiedBracket`] and exact episode work usage.
    pub fn grade(
        &self,
        bracket: Option<&CertifiedBracket>,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> ActionGradedOutcome {
        let Some(bracket) = bracket else {
            return ActionGradedOutcome {
                reward: 0.0,
                has_bracket: false,
                tightness: 0.0,
                work_penalty: 0.0,
            };
        };
        self.grade_certified_gap(&bracket.absolute_gap(), usage, budget)
    }

    /// Grades an [`ActionEnv`] using its cached certified gap (returning `0.0`
    /// with `has_bracket = false` when no certified bracket has been achieved).
    pub fn grade_env(&self, env: &ActionEnv) -> ActionGradedOutcome {
        let Some(gap) = env.best_gap() else {
            return ActionGradedOutcome {
                reward: 0.0,
                has_bracket: false,
                tightness: 0.0,
                work_penalty: 0.0,
            };
        };
        self.grade_certified_gap(gap, env.usage(), env.budget())
    }

    fn grade_certified_gap(
        &self,
        gap: &BigRational,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> ActionGradedOutcome {
        let tightness = exact_tightness_f64(gap, self.gap_scale);
        let raw = self.bracket_reward + self.gap_bonus * tightness;
        let work_ratio = normalized_work_ratio(usage, budget);
        let penalty_factor = self.efficiency_fraction * work_ratio;
        let work_penalty = if penalty_factor == 0.0 {
            0.0
        } else {
            raw * penalty_factor
        };
        let reward = (raw - work_penalty).max(0.5 * self.bracket_reward);
        ActionGradedOutcome {
            reward,
            has_bracket: true,
            tightness,
            work_penalty,
        }
    }
}

/// One batch evaluation request pairing a task with an ordered action sequence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionBatchItem {
    /// Assigned optimal-control task.
    pub task: ActionTask,
    /// Sequence of candidate actions (e.g., dual then primal, or iterative refinement).
    pub actions: Vec<ActionStep>,
    /// Per-episode work budget.
    pub budget: WorkBudget,
}

/// Summary of one evaluated batch episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionBatchResult {
    /// Canonical identity of the evaluated [`ActionTask`].
    pub task_id: CanonicalId,
    /// Canonical identity of the underlying `SlabModel`.
    pub model_id: CanonicalId,
    /// Final episode lifecycle status.
    pub status: EpisodeStatus,
    /// Best certified bracket achieved during the episode, if any.
    pub bracket: Option<CertifiedBracket>,
    /// Cumulative logical work billed.
    pub total_usage: WorkUsage,
    /// Owner lifecycle counters.
    pub counters: OwnerCounters,
    /// Verdicts for every step in execution order.
    pub verdicts: Vec<ActionVerdict>,
}

/// Evaluates a batch of `navier-action` trajectories in parallel across up to
/// `max_workers` scoped threads (2 MiB stacks), preserving input order and
/// avoiding untrusted certificate cloning or unused observation allocation.
pub fn evaluate_action_batch(
    items: &[ActionBatchItem],
    max_workers: usize,
) -> io::Result<Vec<ActionBatchResult>> {
    eval_batch_parallel(items, max_workers, |item| {
        let mut env = ActionEnv::new(item.task.clone(), item.budget);
        let mut verdicts = Vec::with_capacity(item.actions.len());
        for action in &item.actions {
            let (verdict, _) = env.step_verdict_ref(action);
            verdicts.push(verdict);
        }
        ActionBatchResult {
            task_id: env.task_id().clone(),
            model_id: env.task().model_id().clone(),
            status: env.status(),
            bracket: env.best_bracket().cloned(),
            total_usage: env.usage(),
            counters: env.counters(),
            verdicts,
        }
    })
}

/// Output of [`generate_action_task`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedActionTask {
    /// Validated public `ActionTask` for the policy.
    pub task: ActionTask,
    /// Seed that deterministically produced this task.
    pub seed: u64,
    /// Requested curriculum difficulty tier.
    pub difficulty: Difficulty,
    /// Exact contact point on `conv(model.touch)` guaranteed reachable by a
    /// forward piecewise-linear trajectory from `start` to `finish`.
    pub feasible_contact: Point2,
}

/// Deterministically generates a validated, strictly feasible `SlabModel` task
/// from `(seed, difficulty)`.
///
/// Every generated model has:
/// - `start = (0, 0)` and `finish = (fx, fy)` with strictly positive coordinates;
/// - positive definite symmetric perspective matrices `S_i`, with at least one
///   term having nonzero off-diagonal coupling `s12 != 0` on `Medium` and `Hard`;
/// - strictly positive affine mass `m_i(x, y) > 0` across every vertex of both
///   slabs, with at least one term having a nonzero slope on `Medium` and `Hard`;
/// - a diagonal guard segment `touch` lying inside `first` and `second` with a
///   guaranteed forward-monotone feasible contact point.
pub fn generate_action_task(seed: u64, difficulty: Difficulty) -> GeneratedActionTask {
    let mut rng = SplitMix64::new(seed ^ 0xAC71_0B00_51AB_2026);

    let fx_num = rng.gen_range_i128(1, 3) as i64;
    let fy_num = rng.gen_range_i128(1, 3) as i64;
    let fx = try_rat(fx_num, 1).unwrap();
    let fy = try_rat(fy_num, 1).unwrap();

    // Contact time tau = num / den strictly inside (0, horizon).
    let (tau_num, tau_den, horizon_num) = match difficulty {
        Difficulty::Easy => {
            let den = rng.gen_range_i128(2, 4) as i64;
            let num = rng.gen_range_i128(1, i128::from(den - 1)) as i64;
            (num, den, 1i64)
        }
        Difficulty::Medium => {
            let den = rng.gen_range_i128(3, 6) as i64;
            let num = rng.gen_range_i128(1, i128::from(den - 1)) as i64;
            (num, den, rng.gen_range_i128(1, 2) as i64)
        }
        Difficulty::Hard => {
            let den = rng.gen_range_i128(4, 8) as i64;
            let num = rng.gen_range_i128(1, i128::from(den - 1)) as i64;
            (num, den, rng.gen_range_i128(1, 2) as i64)
        }
    };
    let contact = try_rat(tau_num, tau_den).unwrap();
    let horizon = try_rat(horizon_num, 1).unwrap();

    // Guard segment endpoints `(gx, 0)` and `(0, gy)` with `0 < gx <= fx`, `0 < gy <= fy`.
    // Every convex combination `lambda * (gx, 0) + (1 - lambda) * (0, gy)` is
    // componentwise in `[0, fx] x [0, fy]` and strictly forward from `(0, 0)`.
    let gx_den = 2i64;
    let gy_den = 2i64;
    let gx_num = rng.gen_range_i128(1, i128::from(2 * fx_num)) as i64;
    let gy_num = rng.gen_range_i128(1, i128::from(2 * fy_num)) as i64;
    let gx = try_rat(gx_num, gx_den).unwrap();
    let gy = try_rat(gy_num, gy_den).unwrap();

    let zero = try_rat(0, 1).unwrap();
    let start = Point2::new(zero.clone(), zero.clone());
    let finish = Point2::new(fx.clone(), fy.clone());
    let touch_a = Point2::new(gx.clone(), zero.clone());
    let touch_b = Point2::new(zero.clone(), gy.clone());
    // Midpoint of `touch` is strictly forward from `start` and componentwise <= `finish`.
    let feasible_contact = Point2::new(
        try_rat(gx_num, 2 * gx_den).unwrap(),
        try_rat(gy_num, 2 * gy_den).unwrap(),
    );

    let first = vec![start.clone(), touch_a.clone(), touch_b.clone()];
    let second = vec![
        start.clone(),
        Point2::new(fx.clone(), zero.clone()),
        finish.clone(),
        Point2::new(zero.clone(), fy.clone()),
    ];
    let touch = vec![touch_a, touch_b];

    let term_count = match difficulty {
        Difficulty::Easy => 1,
        Difficulty::Medium => rng.gen_range_usize(1, 2),
        Difficulty::Hard => rng.gen_range_usize(2, 3),
    };

    let mut terms = Vec::with_capacity(term_count);
    for idx in 0..term_count {
        let require_features =
            idx == 0 && matches!(difficulty, Difficulty::Medium | Difficulty::Hard);
        let min_diag = if require_features { 2 } else { 1 };
        let s11 = rng.gen_range_i128(min_diag, 5) as i64;
        let s22 = rng.gen_range_i128(min_diag, 5) as i64;

        // Choose `s12` with `s12^2 < s11 * s22` for strict positive definiteness.
        let mut bound = 0i64;
        while (bound + 1) * (bound + 1) < s11 * s22 {
            bound += 1;
        }
        let s12 = match difficulty {
            Difficulty::Easy => 0i64,
            Difficulty::Medium | Difficulty::Hard => {
                if require_features {
                    debug_assert!(bound >= 1);
                    let mag = rng.gen_range_i128(1, i128::from(bound)) as i64;
                    if rng.gen_bool() { mag } else { -mag }
                } else if bound > 0 {
                    rng.gen_range_i128(i128::from(-bound), i128::from(bound)) as i64
                } else {
                    0
                }
            }
        };

        let (base, mut slope_x, mut slope_y) = match difficulty {
            Difficulty::Easy => (rng.gen_range_i128(1, 3) as i64, 0i64, 0i64),
            Difficulty::Medium => (
                rng.gen_range_i128(1, 4) as i64,
                rng.gen_range_i128(0, 2) as i64,
                rng.gen_range_i128(0, 2) as i64,
            ),
            Difficulty::Hard => (
                rng.gen_range_i128(1, 4) as i64,
                rng.gen_range_i128(0, 3) as i64,
                rng.gen_range_i128(0, 3) as i64,
            ),
        };
        if require_features && slope_x == 0 && slope_y == 0 {
            let bump =
                rng.gen_range_i128(1, if difficulty == Difficulty::Hard { 3 } else { 2 }) as i64;
            if rng.gen_bool() {
                slope_x = bump;
            } else {
                slope_y = bump;
            }
        }

        terms.push(RatTerm {
            s11: try_rat(s11, 1).unwrap(),
            s12: try_rat(s12, 1).unwrap(),
            s22: try_rat(s22, 1).unwrap(),
            base: try_rat(base, 1).unwrap(),
            slope: Point2::new(try_rat(slope_x, 2).unwrap(), try_rat(slope_y, 2).unwrap()),
        });
    }

    let model = SlabModel {
        terms,
        start,
        finish,
        contact,
        horizon,
        first,
        second,
        touch,
    };

    let task = ActionTask::new(model, None).expect("generated SlabModel is valid by construction");
    GeneratedActionTask {
        task,
        seed,
        difficulty,
        feasible_contact,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::{replay_episode, run_on_worker_stack};
    use navier_action::poly::RatPoly;
    use navier_action::producer::{
        RawDualPiece, RawPrimalPiece, synthesize_dual_certificate, synthesize_primal_witness,
    };
    use num_bigint::BigInt;

    /// Builds exact zero-gap dual and primal certificates for `forced_jump_model()`
    /// directly via `navier-action`'s untrusted synthesizer so tests exercise real
    /// untrusted submission through `ActionEnv`.
    fn forced_jump_exact_certificates() -> (DualArcCertificate, PrimalPathWitness) {
        let model = forced_jump_model();
        let tau = try_rat(1, 4).unwrap();
        let one = try_rat(1, 1).unwrap();
        let zero = try_rat(0, 1).unwrap();

        let opt_dual = synthesize_dual_certificate(
            &model,
            1,
            vec![
                RawDualPiece {
                    stop: tau.clone(),
                    costate: [
                        RatPoly::constant(try_rat(4, 1).unwrap()),
                        RatPoly::constant(try_rat(4, 1).unwrap()),
                    ],
                    tests: vec![[
                        RatPoly::constant(try_rat(2, 1).unwrap()),
                        RatPoly::constant(try_rat(2, 1).unwrap()),
                    ]],
                    envelope: RatPoly::constant(try_rat(8, 1).unwrap()),
                },
                RawDualPiece {
                    stop: one.clone(),
                    costate: [
                        RatPoly::constant(try_rat(4, 3).unwrap()),
                        RatPoly::constant(try_rat(4, 3).unwrap()),
                    ],
                    tests: vec![[
                        RatPoly::constant(try_rat(2, 3).unwrap()),
                        RatPoly::constant(try_rat(2, 3).unwrap()),
                    ]],
                    envelope: RatPoly::constant(try_rat(8, 9).unwrap()),
                },
            ],
        )
        .unwrap();

        let opt_primal = synthesize_primal_witness(
            &model,
            1,
            vec![
                RawPrimalPiece {
                    stop: tau,
                    path: [
                        RatPoly::from_coeffs(vec![zero.clone(), try_rat(1, 2).unwrap()]),
                        RatPoly::from_coeffs(vec![zero.clone(), try_rat(1, 2).unwrap()]),
                    ],
                    term_upper: vec![RatPoly::constant(try_rat(1, 2).unwrap())],
                },
                RawPrimalPiece {
                    stop: one,
                    path: [
                        RatPoly::from_coeffs(vec![try_rat(1, 2).unwrap(), try_rat(1, 2).unwrap()]),
                        RatPoly::from_coeffs(vec![try_rat(1, 2).unwrap(), try_rat(1, 2).unwrap()]),
                    ],
                    term_upper: vec![RatPoly::constant(try_rat(1, 2).unwrap())],
                },
            ],
        )
        .unwrap();

        (opt_dual, opt_primal)
    }

    fn forced_jump_trivial_zero_dual() -> DualArcCertificate {
        let model = forced_jump_model();
        let zero = try_rat(0, 1).unwrap();
        synthesize_dual_certificate(
            &model,
            1,
            vec![
                RawDualPiece {
                    stop: try_rat(1, 4).unwrap(),
                    costate: [
                        RatPoly::constant(zero.clone()),
                        RatPoly::constant(zero.clone()),
                    ],
                    tests: vec![[
                        RatPoly::constant(zero.clone()),
                        RatPoly::constant(zero.clone()),
                    ]],
                    envelope: RatPoly::constant(zero.clone()),
                },
                RawDualPiece {
                    stop: try_rat(1, 1).unwrap(),
                    costate: [
                        RatPoly::constant(zero.clone()),
                        RatPoly::constant(zero.clone()),
                    ],
                    tests: vec![[
                        RatPoly::constant(zero.clone()),
                        RatPoly::constant(zero.clone()),
                    ]],
                    envelope: RatPoly::constant(zero),
                },
            ],
        )
        .unwrap()
    }

    #[test]
    fn multi_turn_monotonic_bracket_refinement_fork_and_grading() {
        run_on_worker_stack(|| {
            let task =
                ActionTask::benchmark(ActionBenchmarkKind::ForcedJump, Some(BigRational::zero()))
                    .unwrap();
            let (opt_dual, opt_primal) = forced_jump_exact_certificates();
            let zero_dual = forced_jump_trivial_zero_dual();
            let grader = ActionGapGrader::new(0.4, 0.6, 1.0, 0.1).unwrap();

            let mut env = ActionEnv::new(task.clone(), DEFAULT_ACTION_BUDGET);
            assert_eq!(env.status(), EpisodeStatus::Running);

            // Turn 1: Finish before certifying a bracket is refused cleanly.
            let s0 = env.step_ref(&ActionStep::Finish);
            assert_eq!(
                s0.verdict,
                Verdict::Refused(ActionStepRefusal::IncompleteBracket)
            );
            assert_eq!(s0.counters.refused, 1);

            // Turn 2: Submit suboptimal dual (price = 0).
            let s1 = env.step_ref(&ActionStep::SubmitDual(zero_dual.clone()));
            assert_eq!(s1.status, EpisodeStatus::Running);
            assert!(matches!(
                s1.verdict,
                Verdict::Certified(ActionStepCertified::Dual {
                    improved: true,
                    bracket: None,
                    ..
                })
            ));
            assert_eq!(s1.observation.best_lower, Some(BigRational::zero()));

            // Before a bracket exists, grade_env returns zero with has_bracket = false.
            let grade_none = grader.grade_env(&env);
            assert!(!grade_none.has_bracket && grade_none.reward == 0.0);

            // Turn 3: Submit optimal primal (action = 8/3) -> forms valid bracket [0, 8/3],
            // gap = 8/3 > target_gap 0 so episode keeps running.
            let s2 = env.step_ref(&ActionStep::SubmitPrimal(opt_primal.clone()));
            assert_eq!(s2.status, EpisodeStatus::Running);
            assert_eq!(s2.observation.absolute_gap, Some(try_rat(8, 3).unwrap()));
            let grade_wide = grader.grade_env(&env);
            assert!(grade_wide.has_bracket && grade_wide.reward > 0.2);

            // Fork before tightening: branch A finishes with wide bracket; branch B tightens to 0.
            let mut branch_finish = env.fork();
            let sf = branch_finish.step_ref(&ActionStep::Finish);
            assert_eq!(sf.status, EpisodeStatus::Settled);
            assert!(matches!(
                sf.verdict,
                Verdict::Certified(ActionStepCertified::Finished { .. })
            ));

            // Turn 4 (branch B): re-submitting zero_dual must NOT regress and reports improved: false.
            let s3 = env.step_ref(&ActionStep::SubmitDual(zero_dual));
            assert!(matches!(
                s3.verdict,
                Verdict::Certified(ActionStepCertified::Dual {
                    improved: false,
                    ..
                })
            ));

            // Turn 5 (branch B): submit optimal dual (price = 8/3) -> exact gap 0 -> auto-settles!
            let s4 = env.step_ref(&ActionStep::SubmitDual(opt_dual));
            assert_eq!(s4.status, EpisodeStatus::Settled);
            assert_eq!(s4.observation.absolute_gap, Some(BigRational::zero()));
            let grade_exact = grader.grade_env(&env);
            assert_eq!(grade_exact.tightness, 1.0);
            assert!(grade_exact.reward > grade_wide.reward);

            // Closed episode refuses further steps without charging.
            let s5 = env.step_ref(&ActionStep::Finish);
            assert_eq!(
                s5.verdict,
                Verdict::Refused(ActionStepRefusal::EpisodeClosed)
            );
            assert_eq!(s5.step_usage, WorkUsage::ZERO);
        })
        .unwrap();
    }

    #[test]
    fn batch_evaluation_and_replay_match_and_verify_generated_models() {
        let (opt_dual, opt_primal) = forced_jump_exact_certificates();
        let task = ActionTask::benchmark(ActionBenchmarkKind::ForcedJump, None).unwrap();

        let items = vec![
            ActionBatchItem {
                task: task.clone(),
                actions: vec![
                    ActionStep::SubmitDual(opt_dual.clone()),
                    ActionStep::SubmitPrimal(opt_primal.clone()),
                    ActionStep::Finish,
                    // Trailing step after closure must cleanly emit EpisodeClosed.
                    ActionStep::Finish,
                ],
                budget: DEFAULT_ACTION_BUDGET,
            },
            ActionBatchItem {
                task: task.clone(),
                actions: vec![ActionStep::Finish],
                budget: DEFAULT_ACTION_BUDGET,
            },
        ];

        let results = evaluate_action_batch(&items, 2).unwrap();
        assert_eq!(results.len(), 2);
        assert_eq!(results[0].status, EpisodeStatus::Settled);
        assert_eq!(results[0].task_id, *task.task_id());
        assert_eq!(results[0].model_id, *task.model_id());
        assert_eq!(
            results[0].bracket.as_ref().unwrap().absolute_gap(),
            BigRational::zero()
        );
        assert_eq!(
            results[0].verdicts[3],
            Verdict::Refused(ActionStepRefusal::EpisodeClosed)
        );
        assert_eq!(results[1].status, EpisodeStatus::Running);
        assert!(results[1].bracket.is_none());

        // Replay determinism check.
        run_on_worker_stack(|| {
            let env = ActionEnv::new(task.clone(), DEFAULT_ACTION_BUDGET);
            let replay = replay_episode(env, items[0].actions.clone());
            assert_eq!(replay.task_id, *task.task_id());
            assert_eq!(replay.final_status, results[0].status);
            assert_eq!(replay.total_usage, results[0].total_usage);
            assert_eq!(replay.step_verdicts, results[0].verdicts);
        })
        .unwrap();

        // Generated models across all difficulties are valid and admit a certified
        // piecewise-linear primal witness + trivial zero dual bracket.
        run_on_worker_stack(|| {
            let zero = try_rat(0, 1).unwrap();
            for difficulty in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
                for seed in 0u64..4 {
                    let generated = generate_action_task(seed, difficulty);
                    assert_eq!(generated, generate_action_task(seed, difficulty));
                    let model = generated.task.model();

                    let n_terms = model.terms.len();
                    let dual = synthesize_dual_certificate(
                        model,
                        1,
                        vec![
                            RawDualPiece {
                                stop: model.contact.clone(),
                                costate: [
                                    RatPoly::constant(zero.clone()),
                                    RatPoly::constant(zero.clone()),
                                ],
                                tests: vec![
                                    [
                                        RatPoly::constant(zero.clone()),
                                        RatPoly::constant(zero.clone())
                                    ];
                                    n_terms
                                ],
                                envelope: RatPoly::constant(zero.clone()),
                            },
                            RawDualPiece {
                                stop: model.horizon.clone(),
                                costate: [
                                    RatPoly::constant(zero.clone()),
                                    RatPoly::constant(zero.clone()),
                                ],
                                tests: vec![
                                    [
                                        RatPoly::constant(zero.clone()),
                                        RatPoly::constant(zero.clone())
                                    ];
                                    n_terms
                                ],
                                envelope: RatPoly::constant(zero.clone()),
                            },
                        ],
                    )
                    .unwrap();

                    let c = &generated.feasible_contact;
                    let dx0 = c.x.clone();
                    let dy0 = c.y.clone();
                    let dx1 = &model.finish.x - &c.x;
                    let dy1 = &model.finish.y - &c.y;

                    let piece_upper = |dx: &BigRational, dy: &BigRational| -> Vec<RatPoly> {
                        model
                            .terms
                            .iter()
                            .map(|t| {
                                let quad = &t.s11 * dx * dx
                                    + try_rat(2, 1).unwrap() * &t.s12 * dx * dy
                                    + &t.s22 * dy * dy;
                                RatPoly::constant(quad / &t.base)
                            })
                            .collect()
                    };

                    let primal = synthesize_primal_witness(
                        model,
                        1,
                        vec![
                            RawPrimalPiece {
                                stop: model.contact.clone(),
                                path: [
                                    RatPoly::from_coeffs(vec![zero.clone(), dx0.clone()]),
                                    RatPoly::from_coeffs(vec![zero.clone(), dy0.clone()]),
                                ],
                                term_upper: piece_upper(&dx0, &dy0),
                            },
                            RawPrimalPiece {
                                stop: model.horizon.clone(),
                                path: [
                                    RatPoly::from_coeffs(vec![c.x.clone(), dx1.clone()]),
                                    RatPoly::from_coeffs(vec![c.y.clone(), dy1.clone()]),
                                ],
                                term_upper: piece_upper(&dx1, &dy1),
                            },
                        ],
                    )
                    .unwrap();

                    let mut env = ActionEnv::new(generated.task.clone(), DEFAULT_ACTION_BUDGET);
                    let r_dual = env.step_ref(&ActionStep::SubmitDual(dual));
                    assert!(r_dual.verdict.certified().is_some());
                    let r_primal = env.step_ref(&ActionStep::SubmitPrimal(primal));
                    assert!(r_primal.verdict.certified().is_some());
                    assert!(env.best_bracket().is_some());
                }
            }
        })
        .unwrap();
    }

    #[test]
    fn task_id_distinguishes_target_gap_while_preserving_model_id() {
        let t_none = ActionTask::benchmark(ActionBenchmarkKind::ForcedJump, None).unwrap();
        let t_zero =
            ActionTask::benchmark(ActionBenchmarkKind::ForcedJump, Some(BigRational::zero()))
                .unwrap();
        let t_one = ActionTask::benchmark(
            ActionBenchmarkKind::ForcedJump,
            Some(try_rat(1, 1).unwrap()),
        )
        .unwrap();

        assert_eq!(t_none.model_id(), t_zero.model_id());
        assert_eq!(t_zero.model_id(), t_one.model_id());
        assert_ne!(t_none.task_id(), t_zero.task_id());
        assert_ne!(t_zero.task_id(), t_one.task_id());
        assert_ne!(t_none.task_id(), t_one.task_id());
    }

    #[test]
    fn wide_fibonacci_rational_equality_never_overflows_small_stack() {
        // Build two distinct valid Fibonacci ratios F_{n+1}/F_n and F_{n+2}/F_{n+1}
        // with a very long shared continued-fraction prefix that overflows
        // `num_rational::Ratio`'s recursive PartialEq on small stacks.
        let mut a = BigInt::from(1u8);
        let mut b = BigInt::from(1u8);
        for _ in 0..4000 {
            let next = &a + &b;
            a = b;
            b = next;
        }
        let c = &a + &b;
        let fib_a = BigRational::new_raw(b.clone(), a);
        let fib_b = BigRational::new_raw(c, b);

        let t1 =
            ActionTask::benchmark(ActionBenchmarkKind::ForcedJump, Some(fib_a.clone())).unwrap();
        let t2 =
            ActionTask::benchmark(ActionBenchmarkKind::ForcedJump, Some(fib_b.clone())).unwrap();
        let obs1 = ActionEnv::new(t1.clone(), DEFAULT_ACTION_BUDGET).observation();
        let obs2 = ActionEnv::new(t2.clone(), DEFAULT_ACTION_BUDGET).observation();

        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                assert_ne!(t1, t2);
                assert_eq!(t1, t1.clone());
                assert_ne!(obs1, obs2);
                assert_eq!(obs1, obs1.clone());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn grader_preserves_order_for_coprime_wide_and_unequal_width_rationals_and_finite_max() {
        // Overflowing bracket_reward + gap_bonus is rejected.
        assert_eq!(
            ActionGapGrader::new(f64::MAX, f64::MAX, 1.0, 0.0),
            Err(ActionGraderError::NonFiniteMaxReward)
        );
        assert!(ActionGapGrader::new(0.0, 0.5, 1.0, 0.0).is_err());
        assert!(ActionGapGrader::new(0.5, -0.1, 1.0, 0.0).is_err());
        assert!(ActionGapGrader::new(0.5, 0.5, 0.0, 0.0).is_err());
        assert!(ActionGapGrader::new(0.5, 0.5, 1.0, 0.5).is_err());

        // Extreme finite configuration produces finite reward and finite penalty.
        let max_grader = ActionGapGrader::new(f64::MAX, 0.0, 1.0, 0.25).unwrap();
        let g_max = max_grader.grade_certified_gap(
            &BigRational::zero(),
            WorkUsage {
                read_words: 5,
                rounds: 5,
                actions: 5,
            },
            WorkBudget::new(10, 10, 10),
        );
        assert!(g_max.reward.is_finite() && g_max.work_penalty.is_finite());

        // Regression test: exact RNE tightness never inverts reward ordering on
        // near-53-bit rationals `5/2 < 22517998136852498/9007199254740999`.
        let default_grader = ActionGapGrader::default();
        let gap_tighter = try_rat(5, 2).unwrap();
        let gap_slightly_wider = BigRational::new(
            BigInt::from(22_517_998_136_852_498i64),
            BigInt::from(9_007_199_254_740_999i64),
        );
        assert!(cmp_canonical_rational(&gap_tighter, &gap_slightly_wider).is_lt());
        let out_t = default_grader.grade_certified_gap(
            &gap_tighter,
            WorkUsage::ZERO,
            WorkBudget::UNBOUNDED,
        );
        let out_w = default_grader.grade_certified_gap(
            &gap_slightly_wider,
            WorkUsage::ZERO,
            WorkBudget::UNBOUNDED,
        );
        assert!(
            out_t.reward >= out_w.reward,
            "reward inversion: {} < {}",
            out_t.reward,
            out_w.reward
        );

        // Coprime wide rational `(2^1500 + 3) / (2^1500 + 1)` does NOT reduce to small
        // integers and still produces exact tightness ~0.5 at gap_scale = 1.0.
        let base = BigInt::from(1u8) << 1500usize;
        let coprime_wide = BigRational::new(&base + 3u8, &base + 1u8);
        assert!(coprime_wide.numer().bits() > 1400 && coprime_wide.denom().bits() > 1400);
        let t_wide = exact_tightness_f64(&coprime_wide, 1.0);
        assert!((t_wide - 0.5).abs() < 1e-12);

        // Unequal operand widths across the 900-bit threshold:
        // `gap_small = 1 / 2^899` vs `gap_wider = 5 / 2^901 = 1.25 / 2^899` with `gap_scale = 2^-899`.
        let scale = f64::from_bits(((1023i64 - 899) as u64) << 52);
        let gap_small = BigRational::new(BigInt::from(1u8), BigInt::from(1u8) << 899usize);
        let gap_wider = BigRational::new(BigInt::from(5u8), BigInt::from(1u8) << 901usize);
        let grader = ActionGapGrader::new(0.4, 0.6, scale, 0.0).unwrap();
        let out_small =
            grader.grade_certified_gap(&gap_small, WorkUsage::ZERO, WorkBudget::UNBOUNDED);
        let out_wider =
            grader.grade_certified_gap(&gap_wider, WorkUsage::ZERO, WorkBudget::UNBOUNDED);
        assert!((out_small.tightness - 0.5).abs() < 1e-12);
        assert!((out_wider.tightness - (1.0 / 2.25)).abs() < 1e-12);
        assert!(out_small.reward > out_wider.reward);

        // Subnormal `gap_scale` also preserves exact ordering.
        let sub_scale = f64::from_bits(1u64 << 20); // 2^-1054
        let g_sub_a = BigRational::new(BigInt::from(1u8), BigInt::from(1u8) << 1054usize);
        let g_sub_b = BigRational::new(BigInt::from(3u8), BigInt::from(1u8) << 1054usize);
        let sub_grader = ActionGapGrader::new(0.4, 0.6, sub_scale, 0.0).unwrap();
        let sa = sub_grader.grade_certified_gap(&g_sub_a, WorkUsage::ZERO, WorkBudget::UNBOUNDED);
        let sb = sub_grader.grade_certified_gap(&g_sub_b, WorkUsage::ZERO, WorkBudget::UNBOUNDED);
        assert!((sa.tightness - 0.5).abs() < 1e-12);
        assert!((sb.tightness - 0.25).abs() < 1e-12);
        assert!(sa.reward > sb.reward);
    }

    #[test]
    fn generator_guarantees_anisotropy_and_varying_mass_on_medium_and_hard() {
        for (difficulty, seeds) in [
            (Difficulty::Medium, vec![0, 1, 12, 13, 42, 99]),
            (Difficulty::Hard, vec![0, 1, 12, 154, 155, 256]),
        ] {
            for seed in seeds {
                let g = generate_action_task(seed, difficulty);
                let terms = &g.task.model().terms;
                assert!(
                    terms.iter().any(|t| !t.s12.is_zero()),
                    "seed {seed} ({difficulty:?}) lacked off-diagonal anisotropy"
                );
                assert!(
                    terms
                        .iter()
                        .any(|t| !t.slope.x.is_zero() || !t.slope.y.is_zero()),
                    "seed {seed} ({difficulty:?}) lacked spatially varying mass"
                );
            }
        }
    }

    #[test]
    fn tight_budget_retains_checker_usage_and_rolls_back_on_pairing_exhaustion() {
        run_on_worker_stack(|| {
            let task =
                ActionTask::benchmark(ActionBenchmarkKind::ForcedJump, Some(BigRational::zero()))
                    .unwrap();
            let (opt_dual, opt_primal) = forced_jump_exact_certificates();

            // 1. Tight budget refuses dual during verification and retains read words.
            let mut env_tight = ActionEnv::new(task.clone(), WorkBudget::new(100, 100, 4));
            let s = env_tight.step_ref(&ActionStep::SubmitDual(opt_dual.clone()));
            assert!(matches!(
                s.verdict,
                Verdict::Refused(ActionStepRefusal::Budget(_))
            ));
            assert_eq!(s.step_usage.actions, 1);
            assert!(s.step_usage.read_words > 0);
            assert!(env_tight.best_lower().is_none());
            assert_eq!(s.counters.refused, 1);

            // 2. Measure exact checker usage for dual + primal alone, then cap budget
            // so primal verification succeeds but pairing/gap subtraction exhausts
            // read_words: Owner must roll back `best_upper` while retaining spent work.
            let mut probe_env = ActionEnv::new(task.clone(), DEFAULT_ACTION_BUDGET);
            let d_out = probe_env.step_ref(&ActionStep::SubmitDual(opt_dual.clone()));
            assert!(d_out.verdict.certified().is_some());
            let dual_words = d_out.total_usage.read_words;
            let primal_only_words =
                verify_primal_path(task.model(), &opt_primal, DEFAULT_ACTION_BUDGET)
                    .usage
                    .read_words;

            // Give exact budget for dual + primal verification, leaving 0 words for pairing/gap.
            let mut env_pair_fail = ActionEnv::new(
                task,
                WorkBudget::new(dual_words + primal_only_words, 100_000, 4),
            );
            assert!(
                env_pair_fail
                    .step_ref(&ActionStep::SubmitDual(opt_dual))
                    .verdict
                    .certified()
                    .is_some()
            );
            let p_fail = env_pair_fail.step_ref(&ActionStep::SubmitPrimal(opt_primal));
            assert!(matches!(
                p_fail.verdict,
                Verdict::Refused(ActionStepRefusal::Budget(_))
            ));
            assert!(env_pair_fail.best_upper().is_none());
            assert!(env_pair_fail.best_bracket().is_none());
            assert!(p_fail.step_usage.read_words >= primal_only_words);
        })
        .unwrap();
    }
}
