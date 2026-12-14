//! Dissolving grains on the periodic ring, with a detected extinction event.
//!
//! One dissolved field and at most 64 grains. Each grain has a stable id, a
//! stock and a position. Stock dissolves continuously; the radius follows
//! from stock and sets the Stokes slip. The guard `s_i <= s_min` enables the
//! single Petri transition `extinguish`. Its reset splits the residual stock
//! into rounded cell additions and removes the grain. An active guard must
//! fire before the next delay.
//!
//! A delay uses Strang splitting: the exact field flow `exp(τA)` around a
//! grain step. The grain step is exact for the three sink laws and explicit
//! midpoint for the field-coupled law. The stock decrement and its split are
//! exact for the stored words. Each addition to the dissolved field rounds.
//! Event stock readings follow the analytic closed flow or a fixed affine
//! midpoint interpolant. Both are nonincreasing. Minerva's `CrossingSearch`
//! checks a bracket for the first threshold contact of that trajectory, and
//! the delay installs the candidate at its upper end with the same stock words.
//!
//! This owner is outside the generated-source lane. Its receipts are measured
//! diagnostics or exact ledger predicates on stored words, not certified
//! endpoint errors.

use std::{convert::Infallible, fmt, mem, slice};

use minerva::metis::{
    CROSSING_MAX_GUARDS, CrossingBracket, PetriAllocationError, PetriExecution, PetriFiring,
    PetriLimits, PetriNet, PetriSelectionError, PetriTransition, PetriValidationError,
};

use super::{
    DelayBudget, DelayRefusal, MassTolerance, PreparedDelay,
    interval::DelayInterval,
    preparation::{PreparationError, prepare_delay},
};
use crate::{
    NumericalError,
    inventory::{
        InventoryBudget, InventoryError, InventoryPolicy, InventorySide, Ledger, LedgerReport,
    },
    positive,
};

mod event;
mod extinguish;
mod flow;
mod model;
#[cfg(test)]
mod tests;

pub use model::{Fluid, Kinetics, Model, Regime, Sherwood, Solid, Stepping};

use event::{Delay, measure};
use flow::Provider;
use model::Laws;

static GRAIN_COUNTS: [u64; GrainId::LIMIT as usize + 1] = {
    let mut counts = [0; GrainId::LIMIT as usize + 1];
    let mut index = 0;
    while index < counts.len() {
        counts[index] = index as u64;
        index += 1;
    }
    counts
};

static EXTINGUISH: [PetriTransition<'static>; 1] = [PetriTransition {
    pre: &[1],
    post: &[0],
}];

// Crossing guard `i` is grain id `i`, so every id has a guard.
const _: () = assert!(GrainId::LIMIT as usize <= CROSSING_MAX_GUARDS);

/// Caller-assigned grain identity below 64. Ids are never reused.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GrainId(u8);

impl GrainId {
    /// Exclusive upper bound on ids.
    pub const LIMIT: u8 = 64;

    /// Returns `None` for `id >= 64`.
    pub fn new(id: u8) -> Option<Self> {
        (id < Self::LIMIT).then_some(Self(id))
    }

    /// The raw id.
    pub fn get(self) -> u8 {
        self.0
    }
}

impl fmt::Display for GrainId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "grain {}", self.0)
    }
}

/// One grain: id, position on `[0, L)` (m) and solid stock (mol).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Grain {
    /// Stable identity.
    pub id: GrainId,
    /// Position on the ring (m).
    pub position: f64,
    /// Solid formula units (mol).
    pub stock: f64,
}

/// Committed physical state. Grains are sorted by id.
///
/// Every stock is above the residual, except the pending grains at an event cut.
#[derive(Debug, Clone, PartialEq)]
pub struct SuspensionState {
    time: f64,
    dissolved: Vec<f64>,
    grains: Vec<Grain>,
}

impl SuspensionState {
    /// Physical time (s).
    pub fn time(&self) -> f64 {
        self.time
    }

    /// Salt-pair amount of each equal-volume cell (mol).
    pub fn dissolved(&self) -> &[f64] {
        &self.dissolved
    }

    /// Present grains, sorted by id.
    pub fn grains(&self) -> &[Grain] {
        &self.grains
    }

    /// Measured `Σ n + Σ s` (mol), rounded.
    pub fn total_salt(&self) -> f64 {
        self.dissolved.iter().sum::<f64>() + self.grains.iter().map(|g| g.stock).sum::<f64>()
    }

    fn stocks(&self) -> Vec<f64> {
        self.grains.iter().map(|grain| grain.stock).collect()
    }
}

/// Bit set of grain ids with an active guard. Iteration is by ascending id.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct Pending(u64);

impl Pending {
    fn of(grains: &[Grain], residual: f64) -> Self {
        let mut pending = Self::default();
        for grain in grains.iter().filter(|grain| grain.stock <= residual) {
            pending.0 |= 1 << grain.id.0;
        }
        pending
    }

    /// Smallest pending id: the only one that may be extinguished next.
    pub fn first(self) -> Option<GrainId> {
        (self.0 != 0).then(|| GrainId(self.0.trailing_zeros() as u8))
    }

    /// Membership test.
    pub fn contains(self, id: GrainId) -> bool {
        self.0 & (1 << id.0) != 0
    }

    /// Number of pending grains.
    pub fn len(self) -> u32 {
        self.0.count_ones()
    }

    /// True if no guard is active.
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Pending ids in ascending order.
    pub fn iter(self) -> impl Iterator<Item = GrainId> {
        (0..GrainId::LIMIT)
            .map(GrainId)
            .filter(move |id| self.contains(*id))
    }
}

/// Work allowance: one unit per sub-step evaluation, halving or event trial.
#[derive(Debug, PartialEq, Eq)]
pub struct SubstepBudget {
    remaining: u64,
}

impl SubstepBudget {
    /// An allowance of `units` evaluations.
    pub fn new(units: u64) -> Self {
        Self { remaining: units }
    }

    /// Units left.
    pub fn remaining(&self) -> u64 {
        self.remaining
    }

    fn spend(&mut self) -> Result<(), SuspensionError> {
        let Some(remaining) = self.remaining.checked_sub(1) else {
            return Err(SuspensionError::Substeps);
        };
        self.remaining = remaining;
        Ok(())
    }
}

/// A Minerva-checked numerical-trajectory bracket: `stock_lo > s_min >= stock_hi`.
/// Closed-only steps use analytic stock flow; midpoint steps use fixed affine dense output.
///
/// [`crossing`](Self::crossing) is the checked record. Its ticks are time-word
/// bits and guard `i` reads the stock of grain id `i`. The public words repeat
/// its ends for the event grain. The width is not a bound on the reference
/// crossing time.
#[derive(Debug, Clone, PartialEq)]
pub struct Bracket {
    /// Last evaluated time word with every guard inactive (s).
    pub lo: f64,
    /// First evaluated time word with an active guard (s); the arrival.
    pub hi: f64,
    /// Stock of the event grain at `lo` (mol).
    pub stock_lo: f64,
    /// Stock of the event grain at `hi` (mol).
    pub stock_hi: f64,
    crossing: CrossingBracket<f64>,
}

impl Bracket {
    /// The bracket that `CrossingSearch` checked on the sub-step with the crossing.
    ///
    /// Thresholds are `s_min`. An absent id reads `+∞`. `lower` and `upper` are
    /// the stocks that the search read at `lo` and `hi`.
    pub fn crossing(&self) -> &CrossingBracket<f64> {
        &self.crossing
    }

    /// The only grain with an active guard at `hi`, if exactly one is active.
    ///
    /// That grain crosses first on the read samples. With two or more, the
    /// smallest id is a declared priority, not a finding.
    pub fn sole(&self) -> Option<GrainId> {
        let sole = self.crossing.sole()?;
        u8::try_from(sole).ok().and_then(GrainId::new)
    }
}

/// Where a delay stopped.
#[derive(Debug, Clone, PartialEq)]
pub enum Arrival {
    /// The target word `at`, with every guard inactive.
    Horizon {
        /// Candidate time word (s).
        at: f64,
    },
    /// The upper bracket end `at <= target`, with the guard of `grain` active.
    Event {
        /// Candidate time word, equal to `bracket.hi` (s).
        at: f64,
        /// Smallest pending id: the least index in contact at `bracket.hi`.
        grain: GrainId,
        /// Checked bracket of that grain.
        bracket: Bracket,
        /// Every grain with stock at or below the residual at `at`.
        pending: Pending,
    },
}

impl Arrival {
    /// Candidate time word (s).
    pub fn at(&self) -> f64 {
        match *self {
            Self::Horizon { at } | Self::Event { at, .. } => at,
        }
    }
}

/// Measured delay receipt, without an accuracy claim.
#[derive(Debug, Clone, PartialEq)]
pub struct DelayReceipt {
    /// Source time word (s).
    pub from: f64,
    /// Stop reason and candidate time word.
    pub arrival: Arrival,
    /// Accepted scan sub-steps.
    pub substeps: u32,
    /// Scan evaluations retried for excessive stock loss or midpoint rate decrease.
    pub halvings: u32,
    /// Localization evaluations.
    pub event_trials: u32,
    /// `Σ_i (s_i − s'_i)` (mol), rounded.
    pub deposited: f64,
    /// Measured `Σ n' + Σ s'` (mol).
    pub total_salt: f64,
    /// `|total_salt − initial inventory|` (mol).
    pub mass_error: f64,
    /// `min_j n'_j` (mol), nonnegative.
    pub minimum_dissolved: f64,
    /// `min_i s'_i` (mol); `None` without grains.
    pub minimum_stock: Option<f64>,
    /// Largest `|Δx| / h` of one grain in one accepted sub-step.
    pub max_cell_fraction: f64,
}

/// Measured extinction receipt. The reset keeps the time word.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ExtinctionReceipt {
    /// Unchanged time word (s).
    pub at: f64,
    /// Removed grain.
    pub grain: GrainId,
    /// Its position (m).
    pub position: f64,
    /// Transferred stock word (mol), at most the residual: the recorded approximation.
    pub residual: f64,
    /// Major cell and its deposited word.
    pub major: (usize, f64),
    /// Minor cell and its deposited word; `major.1 + minor.1 == residual` exactly.
    pub minor: (usize, f64),
    /// Measured `Σ n' + Σ s'` (mol).
    pub total_salt: f64,
    /// `|total_salt − initial inventory|` (mol).
    pub mass_error: f64,
    /// `min_j n'_j` (mol).
    pub minimum_dissolved: f64,
    /// Marking after commit.
    pub remaining_grains: u64,
}

/// A measured receipt plus the exact INV1 ledger over cells and stocks.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Checked<Measured> {
    /// Measured diagnostics.
    pub measured: Measured,
    /// Exact ledger predicate on the stored words.
    pub ledger: LedgerReport,
}

/// Refusals. None changes the committed state, marking or success allowances.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum SuspensionError {
    /// Ledger checker refusal.
    #[error(transparent)]
    InventoryCheck(#[from] InventoryError),
    /// Invalid data or an unrepresentable result.
    #[error(transparent)]
    Numerical(#[from] NumericalError),
    /// Petri selection refusal.
    #[error(transparent)]
    Selection(#[from] PetriSelectionError),
    /// Petri storage refusal.
    #[error(transparent)]
    Allocation(#[from] PetriAllocationError),
    /// Petri net shape refusal.
    #[error(transparent)]
    Net(#[from] PetriValidationError),
    /// The target is not finite and strictly later than the current time.
    #[error("the target time must be finite and strictly later than the current time")]
    Time,
    /// No numerical attempt remains.
    #[error("numerical attempt budget exhausted")]
    Attempts,
    /// No accepted delay remains.
    #[error("accepted-delay budget exhausted")]
    Delays,
    /// The sub-step work allowance is exhausted.
    #[error("sub-step work budget exhausted")]
    Substeps,
    /// An urgent extinction must fire before time passes.
    #[error("{grain} must be extinguished before a delay")]
    PendingExtinction {
        /// Smallest pending id.
        grain: GrainId,
    },
    /// The id is not present.
    #[error("{grain} is not present")]
    UnknownGrain {
        /// Requested id.
        grain: GrainId,
    },
    /// The stock is above the residual.
    #[error("{grain} has stock {stock} above the residual")]
    GuardInactive {
        /// Requested id.
        grain: GrainId,
        /// Its stock (mol).
        stock: f64,
    },
    /// Pending grains extinguish in ascending id order.
    #[error("{expected} must be extinguished first")]
    ExtinctionOrder {
        /// Smallest pending id.
        expected: GrainId,
    },
    /// The Minerva crossing checker refused a stock reading.
    #[error("the crossing check refused the stock of {grain}: {refusal}")]
    CrossingCheck {
        /// Grain id of the refused guard.
        grain: GrainId,
        /// Refused evidence.
        refusal: GuardRefusal,
    },
    /// Localization used every allowed trial.
    #[error("event localization ended with the bracket [{lo}, {hi}]")]
    EventUnresolved {
        /// Last lower word (s).
        lo: f64,
        /// Last upper word (s).
        hi: f64,
    },
    /// More than 16 halvings, or a localization trial exceeding step limits.
    #[error("a sub-step exceeds the stock-loss or midpoint rate-decrease limit")]
    StepTooLong,
    /// A computed loss is negative.
    #[error("{grain} has a negative computed loss")]
    NegativeLoss {
        /// Grain id.
        grain: GrainId,
    },
    /// A dimensionless group is outside the admitted regime.
    #[error("{what} {value} is outside the admitted regime")]
    Regime {
        /// Group name.
        what: &'static str,
        /// Measured value.
        value: f64,
    },
    /// Measured drift exceeds the tolerance.
    #[error("inventory drift {error} exceeds tolerance {allowed}")]
    Inventory {
        /// Measured drift (mol).
        error: f64,
        /// Allowed drift (mol).
        allowed: f64,
    },
}

/// Stock evidence that the crossing checker refuses.
#[derive(Debug, Clone, Copy, PartialEq, thiserror::Error)]
pub enum GuardRefusal {
    /// The stock word increases between two read time words.
    #[error("it increases from t = {from} to t = {to}")]
    Increasing {
        /// Earlier time word (s).
        from: f64,
        /// Later time word with the larger stock (s).
        to: f64,
    },
    /// The stock word has no order against a threshold or a recorded stock.
    #[error("it has no order at t = {at}")]
    Incomparable {
        /// Time word of the reading (s).
        at: f64,
    },
}

impl SuspensionError {
    fn admission(error: PreparationError<Self>) -> Self {
        match error {
            PreparationError::Budget(DelayRefusal::Attempts) => Self::Attempts,
            PreparationError::Budget(DelayRefusal::Delays) => Self::Delays,
            PreparationError::Build(error) => error,
        }
    }
}

/// Immutable parts that every preparation reads.
struct Context {
    model: Model,
    laws: Laws,
    provider: Provider,
    initial_inventory: f64,
    tolerance: MassTolerance,
}

/// Owner of the grain controller, the model and the physical state.
///
/// No accessor returns mutable state. Initial time is zero.
pub struct Suspension {
    gate: PetriExecution<'static, ()>,
    context: Context,
    state: SuspensionState,
    budget: DelayBudget,
}

impl Suspension {
    /// Validates the data and starts the one-place net at marking `[G]`.
    ///
    /// Refuses unsorted or duplicate ids, a position outside `[0, L)`, a stock
    /// at or below the residual, `action_budget < G`, a field-coupled law with
    /// zero axial diffusivity, and a regime violation at `t = 0`.
    pub fn new(
        model: Model,
        regime: Regime,
        dissolved: Vec<f64>,
        grains: Vec<(Grain, Kinetics)>,
        action_budget: u64,
        budget: DelayBudget,
        tolerance: MassTolerance,
    ) -> Result<Self, SuspensionError> {
        let parameter = |name| Err(NumericalError::Parameter(name).into());
        if [tolerance.absolute, tolerance.relative]
            .iter()
            .any(|value| !value.is_finite() || *value < 0.0)
        {
            return parameter("mass tolerance");
        }
        let (mut laws, mut records, mut previous) = (Laws::default(), Vec::new(), None);
        for (grain, kinetics) in grains {
            if previous >= Some(grain.id) {
                return parameter("grain ids sorted and unique");
            }
            previous = Some(grain.id);
            let length = model.transport().length();
            if !grain.position.is_finite() || grain.position < 0.0 || grain.position >= length {
                return parameter("grain position in [0,L)");
            }
            if !grain.stock.is_finite() || grain.stock <= model.residual() {
                return parameter("grain stock above the residual");
            }
            model.validate(&kinetics)?;
            laws.insert(grain.id, kinetics);
            records.push(grain);
        }
        regime.check(&model, &records)?;
        if action_budget < records.len() as u64 {
            return parameter("action budget below the grain count");
        }
        let Some(count) = GRAIN_COUNTS.get(records.len()) else {
            return parameter("at most 64 grains");
        };
        let limits = PetriLimits {
            places: 1,
            transitions: 1,
        };
        let net = PetriNet::check(slice::from_ref(count), &EXTINGUISH, limits)?;
        let state = SuspensionState {
            time: 0.0,
            dissolved,
            grains: records,
        };
        let initial_inventory = state.total_salt();
        positive(initial_inventory, "initial inventory")?;
        let context = Context {
            model,
            laws,
            provider: Provider::default(),
            initial_inventory,
            tolerance,
        };
        measure(&context, &state)?;
        Ok(Self {
            gate: net.start((), action_budget)?,
            context,
            state,
            budget,
        })
    }

    /// Committed state.
    pub fn state(&self) -> &SuspensionState {
        &self.state
    }

    /// Immutable model.
    pub fn model(&self) -> &Model {
        &self.context.model
    }

    /// Rate law of a grain id given at construction.
    pub fn kinetics(&self, grain: GrainId) -> Option<Kinetics> {
        self.context.laws.get(grain).ok()
    }

    /// Marking `[G]` of the one-place net.
    pub fn marking(&self) -> &[u64] {
        self.gate.marking()
    }

    /// Remaining extinction firings.
    pub fn remaining_actions(&self) -> u64 {
        self.gate.remaining()
    }

    /// Remaining delay allowances.
    pub fn delay_budget(&self) -> DelayBudget {
        self.budget
    }

    /// Initial `Σ n + Σ s` (mol), the reference of the measured check.
    pub fn initial_inventory(&self) -> f64 {
        self.context.initial_inventory
    }

    /// Grains with an active guard at the committed cut.
    pub fn pending(&self) -> Pending {
        Pending::of(&self.state.grains, self.context.model.residual())
    }

    /// Prepares a delay to `target_time`, or to the first extinction before it.
    ///
    /// Preflight: the time interval, then pending extinctions; neither spends
    /// an attempt. Then one attempt is charged. Refusal or cancellation keeps
    /// the state, the marking and both success allowances; charged work stays.
    pub fn prepare_until(
        &mut self,
        target_time: f64,
        work: &mut SubstepBudget,
    ) -> Result<PreparedDelay<'_, SuspensionState, DelayReceipt>, SuspensionError> {
        self.delay(target_time, work, |_, candidate, receipt| {
            Ok((candidate, receipt))
        })
    }

    /// Adds the exact INV1 ledger to [`Suspension::prepare_until`]; no fallback.
    ///
    /// The policy dimension must cover `N + G` entries. That shape check comes
    /// first and spends nothing. The ledger check runs after numerical success
    /// and spends one checker credit.
    pub fn prepare_until_checked(
        &mut self,
        target_time: f64,
        work: &mut SubstepBudget,
        policy: InventoryPolicy,
        checks: &mut InventoryBudget,
    ) -> Result<PreparedDelay<'_, SuspensionState, Checked<DelayReceipt>>, SuspensionError> {
        self.ledger_width(policy)?;
        self.delay(target_time, work, |source, candidate, measured| {
            let ledger = ledger(policy, checks, source, &candidate)?;
            Ok((candidate, Checked { measured, ledger }))
        })
    }

    /// Prepares the extinction of `grain` at the current time.
    ///
    /// Order: `UnknownGrain`, `GuardInactive`, `ExtinctionOrder`, the Petri
    /// selection, then the exact residual deposit and the measured check.
    /// The live firing is held until commit or cancellation.
    pub fn prepare_extinguish(
        &mut self,
        grain: GrainId,
    ) -> Result<PreparedExtinction<'_>, SuspensionError> {
        self.extinction(grain, |_, _, receipt| Ok(receipt))
    }

    /// Adds the exact INV1 ledger to [`Suspension::prepare_extinguish`]; no fallback.
    pub fn prepare_extinguish_checked(
        &mut self,
        grain: GrainId,
        policy: InventoryPolicy,
        checks: &mut InventoryBudget,
    ) -> Result<PreparedExtinction<'_, Checked<ExtinctionReceipt>>, SuspensionError> {
        self.ledger_width(policy)?;
        self.extinction(grain, |source, candidate, measured| {
            let ledger = ledger(policy, checks, source, candidate)?;
            Ok(Checked { measured, ledger })
        })
    }

    fn delay<Report>(
        &mut self,
        target_time: f64,
        work: &mut SubstepBudget,
        finish: impl FnOnce(
            &SuspensionState,
            SuspensionState,
            DelayReceipt,
        ) -> Result<(SuspensionState, Report), SuspensionError>,
    ) -> Result<PreparedDelay<'_, SuspensionState, Report>, SuspensionError> {
        let Ok(interval) = DelayInterval::new(self.state.time, target_time) else {
            return Err(SuspensionError::Time);
        };
        if let Some(grain) = self.pending().first() {
            return Err(SuspensionError::PendingExtinction { grain });
        }
        let delay = Delay::new(&self.context, interval.target_time());
        prepare_delay(&mut self.state, &mut self.budget, |source| {
            let (candidate, receipt) = delay.build(source, work)?;
            finish(source, candidate, receipt)
        })
        .map_err(SuspensionError::admission)
    }

    fn extinction<Report>(
        &mut self,
        grain: GrainId,
        finish: impl FnOnce(
            &SuspensionState,
            &SuspensionState,
            ExtinctionReceipt,
        ) -> Result<Report, SuspensionError>,
    ) -> Result<PreparedExtinction<'_, Report>, SuspensionError> {
        let Some(record) = self.state.grains.iter().find(|record| record.id == grain) else {
            return Err(SuspensionError::UnknownGrain { grain });
        };
        if record.stock > self.context.model.residual() {
            let stock = record.stock;
            return Err(SuspensionError::GuardInactive { grain, stock });
        }
        if let Some(expected) = self.pending().first().filter(|first| *first != grain) {
            return Err(SuspensionError::ExtinctionOrder { expected });
        }
        let firing = self.gate.prepare(0)?;
        let (candidate, measured) = extinguish::build(&self.context, &self.state, grain)?;
        let receipt = finish(&self.state, &candidate, measured)?;
        Ok(PreparedExtinction {
            firing,
            state: &mut self.state,
            candidate,
            receipt,
        })
    }

    fn ledger_width(&self, policy: InventoryPolicy) -> Result<(), SuspensionError> {
        let entries = self.state.dissolved.len() + self.state.grains.len();
        if policy.cells() < entries {
            let (side, expected) = (InventorySide::Source, policy.cells());
            return Err(InventoryError::Shape {
                side,
                expected,
                actual: entries,
            }
            .into());
        }
        Ok(())
    }
}

fn ledger(
    policy: InventoryPolicy,
    checks: &mut InventoryBudget,
    source: &SuspensionState,
    candidate: &SuspensionState,
) -> Result<LedgerReport, InventoryError> {
    let (source_stocks, candidate_stocks) = (source.stocks(), candidate.stocks());
    policy.check_ledger(
        Ledger {
            cells: &source.dissolved,
            stocks: &source_stocks,
        },
        Ledger {
            cells: &candidate.dissolved,
            stocks: &candidate_stocks,
        },
        checks,
    )
}

/// A checked extinction bound to the live Minerva firing. Cancels on drop.
pub struct PreparedExtinction<'a, Report = ExtinctionReceipt> {
    firing: PetriFiring<'a, ()>,
    state: &'a mut SuspensionState,
    candidate: SuspensionState,
    receipt: Report,
}

impl<Report> PreparedExtinction<'_, Report> {
    /// The checked candidate.
    pub fn candidate(&self) -> &SuspensionState {
        &self.candidate
    }

    /// The receipt of the checked candidate.
    pub fn receipt(&self) -> &Report {
        &self.receipt
    }

    /// Fires the transition and installs the candidate; returns the retired state.
    pub fn commit(self) -> (SuspensionState, Report) {
        // No provider, user code, allocation, or destructor between these
        // two state writes. Exclusive ownership hides the intermediate state.
        match self.firing.apply(|_, _, _| Ok::<(), Infallible>(())) {
            Ok(()) => {}
            Err(impossible) => match impossible {},
        }
        let retired = mem::replace(self.state, self.candidate);
        (retired, self.receipt)
    }
}
