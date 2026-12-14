//! Conditional history custody and atomic publication of actual numerical and
//! checked-radius words. The initial PDE discrepancy is an explicit premise.
use super::arithmetic::{Context, Large, Nat, parts};
use super::radius::{
    DimensionalRadius, RadiusAssessment, RadiusCandidates, kernel::evaluate_radius, propose_radius,
};
use super::*;
use crate::free_surface::response::piecewise_flow::{
    PiecewiseCoefficients, PiecewiseOperator, PiecewisePrepared, PiecewiseReceipt, PiecewiseState,
    charge as spend,
};
use crate::free_surface::response::residual::arithmetic::compare;
use crate::free_surface::response::{Budget, WAVES};
use std::cmp::Ordering;

type ModeWords = [super::super::PiecewiseModeWords; 3];
type LoadWords = [[[u64; 2]; 3]; 3];

/// Exact signed numerator in the fixed physical-time unit 2^-1074 seconds.
/// This accumulates original binary64 durations, independently of clock words.
#[derive(Clone, Debug)]
pub struct ExactPhysicalTime {
    value: Large,
}

impl ExactPhysicalTime {
    fn from_word(word: u64) -> Result<Self, PiecewiseChargeError> {
        let (mantissa, power, negative) = parts(word)?;
        let mut ctx = Context::new();
        let value = ctx.natural::<160>(mantissa)?;
        let value = ctx.shift(&value, (power + 1074) as usize)?;
        Ok(Self {
            value: Large::signed(value, negative),
        })
    }

    fn add_duration(&self, word: u64) -> Result<Self, PiecewiseChargeError> {
        let (mantissa, _, negative) = parts(word)?;
        if mantissa == 0 || negative {
            return Err(ChargeRefusal::Nonpositive.into());
        }
        let duration = Self::from_word(word)?;
        let mut ctx = Context::new();
        Ok(Self {
            value: ctx.add(&self.value, &duration.value)?,
        })
    }

    pub const fn fractional_bits(&self) -> u32 {
        1074
    }
    pub fn magnitude(&self) -> &crate::reference::Register<CHARGE_LIMBS> {
        &self.value.magnitude
    }
    pub const fn negative(&self) -> bool {
        self.value.negative
    }

    /// Representable approximate diagnostic output; no decision uses this.
    pub fn approximate(&self) -> Option<f64> {
        diagnostic_dyadic(&self.value.magnitude, self.value.negative, 1074)
    }
}

#[derive(Clone, Debug)]
struct Snapshot {
    words: ModeWords,
    recorded_time: u64,
    steps: u64,
}

fn words(values: &PiecewiseCoefficients) -> ModeWords {
    values.map(|m| super::super::PiecewiseModeWords {
        poloidal: m.poloidal.map(|v| v.map(f64::to_bits)),
        transverse: m.transverse.map(|v| v.map(f64::to_bits)),
        height: m.height.map(f64::to_bits),
    })
}

fn snapshot(state: &PiecewiseState<'_>) -> Snapshot {
    Snapshot {
        words: words(state.values()),
        recorded_time: state.time().to_bits(),
        steps: state.steps(),
    }
}

fn same_snapshot(left: &Snapshot, right: &Snapshot) -> bool {
    left.steps == right.steps
        && left.recorded_time == right.recorded_time
        && left.words == right.words
}

/// The caller assumes the actual PDE solution's initial error-energy root is
/// at most `radius` at this semantic start. Runtime checks bind the native
/// snapshot and admitted words; they cannot establish that PDE premise.
#[derive(Debug)]
pub struct InitialDiscrepancyAssumption<'o> {
    operator: &'o PiecewiseOperator,
    parameters: [u64; 6],
    snapshot: Snapshot,
    semantic_start: ExactPhysicalTime,
    radius: DimensionalRadius,
}

impl<'o> InitialDiscrepancyAssumption<'o> {
    pub fn bind(
        state: &PiecewiseState<'o>,
        radius: DimensionalRadius,
    ) -> Result<Self, PiecewiseChargeError> {
        DimensionalRadius::admit(radius.words())?;
        Ok(Self {
            operator: state.operator(),
            parameters: state.operator().parameters().bits(),
            snapshot: snapshot(state),
            semantic_start: ExactPhysicalTime::from_word(state.time().to_bits())?,
            radius,
        })
    }

    /// Assumes the actual PDE solution starts at this same rest state. Checking
    /// native rest does not prove equality with the actual PDE initial trace.
    pub fn assume_same_rest(state: &PiecewiseState<'o>) -> Result<Self, PiecewiseChargeError> {
        let rest = state.values().iter().all(|m| {
            m.poloidal
                .iter()
                .chain(&m.transverse)
                .flatten()
                .chain(&m.height)
                .all(|v| *v == 0.0)
        });
        if !rest {
            return Err(PiecewiseChargeError::InitialAssumption);
        }
        Self::bind(state, DimensionalRadius::ZERO)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TractionJoin {
    Continuous,
    /// Both finite left/right endpoint words are retained; no state impulse or
    /// error-radius reset is introduced by this declaration.
    DeclaredJump,
}

#[derive(Clone, Debug)]
struct Witness {
    energy: ExactChargeRatio,
    time: ExactPhysicalTime,
    cell: u64,
}

#[derive(Clone, Debug)]
struct HistoryState {
    snapshot: Snapshot,
    semantic_end: ExactPhysicalTime,
    radius: DimensionalRadius,
    maximum: DimensionalRadius,
    cells: u64,
    last_load: Option<LoadWords>,
    endpoint_energy: Option<ExactChargeRatio>,
    witness: Option<Witness>,
}

/// Conditional envelope for its stored reference trajectory prefix. Mutating
/// the numerical state through a legacy path makes the next assessment stale;
/// no method appends caller-supplied I,K or guessed radius words.
#[derive(Debug)]
pub struct ConditionalHistory<'o> {
    initial: InitialDiscrepancyAssumption<'o>,
    current: Box<HistoryState>,
}

impl<'o> ConditionalHistory<'o> {
    pub fn new(
        state: &PiecewiseState<'o>,
        initial: InitialDiscrepancyAssumption<'o>,
        limits: PiecewiseChargeLimits,
    ) -> Result<Self, PiecewiseChargeError> {
        admit_limits(limits)?;
        if !std::ptr::eq(state.operator(), initial.operator)
            || state.operator().parameters().bits() != initial.parameters
            || !same_snapshot(&snapshot(state), &initial.snapshot)
        {
            return Err(PiecewiseChargeError::InitialAssumption);
        }
        let current = HistoryState {
            snapshot: initial.snapshot.clone(),
            semantic_end: initial.semantic_start.clone(),
            radius: initial.radius,
            maximum: initial.radius,
            cells: 0,
            last_load: None,
            endpoint_energy: None,
            witness: None,
        };
        Ok(Self {
            initial,
            current: Box::new(current),
        })
    }

    pub fn radius(&self) -> DimensionalRadius {
        self.current.radius
    }
    pub fn maximum_radius(&self) -> DimensionalRadius {
        self.current.maximum
    }
    pub fn cells(&self) -> u64 {
        self.current.cells
    }
    pub fn steps(&self) -> u64 {
        self.current.snapshot.steps
    }
    pub fn recorded_end_word(&self) -> u64 {
        self.current.snapshot.recorded_time
    }
    pub const fn semantic_start(&self) -> &ExactPhysicalTime {
        &self.initial.semantic_start
    }
    pub fn semantic_end(&self) -> &ExactPhysicalTime {
        &self.current.semantic_end
    }
    pub fn endpoint_energy(&self) -> Option<&ExactChargeRatio> {
        self.current.endpoint_energy.as_ref()
    }
    pub fn witness_energy(&self) -> Option<&ExactChargeRatio> {
        self.current.witness.as_ref().map(|v| &v.energy)
    }
    pub fn witness_time(&self) -> Option<&ExactPhysicalTime> {
        self.current.witness.as_ref().map(|v| &v.time)
    }

    /// Exact strict tests on this stored prefix and its selected endpoint
    /// witness. This supplies no global peak proof or unconditional PDE claim.
    pub fn acceptance(
        &self,
        budget: &mut Budget,
    ) -> Result<HistoryAcceptance, PiecewiseChargeError> {
        let energy = self
            .endpoint_energy()
            .ok_or(PiecewiseChargeError::NoWitness)?;
        let witness = self
            .current
            .witness
            .as_ref()
            .ok_or(PiecewiseChargeError::NoWitness)?;
        spend(budget, PIECEWISE_RADIUS_CHECK_WORK)?;
        let final_pass = scaled_square_less(self.current.radius, 101, 1, energy)?;
        let history_pass = scaled_square_less(self.current.maximum, 400, 9, &witness.energy)?;
        spend(budget, 0)?;
        Ok(HistoryAcceptance {
            final_pass,
            history_pass,
            witness_cell: witness.cell,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub struct HistoryAcceptance {
    /// (101 X_final)^2 < E_ref(final).
    pub final_pass: bool,
    /// (400 X_max)^2 < 9 E_ref(selected endpoint witness).
    pub history_pass: bool,
    pub witness_cell: u64,
}

fn radius_greater(left: DimensionalRadius, right: DimensionalRadius) -> bool {
    let a = left.words();
    let b = right.words();
    if b.significand == 0 {
        a.significand != 0
    } else if a.significand == 0 {
        false
    } else {
        (a.exponent, a.significand) > (b.exponent, b.significand)
    }
}

fn greater_ratio(
    left: &ExactChargeRatio,
    right: &ExactChargeRatio,
) -> Result<bool, PiecewiseChargeError> {
    let mut ctx = Context::new();
    let a: Nat = ctx.mul_nat(left.numerator(), right.denominator().register())?;
    let b: Nat = ctx.mul_nat(right.numerator(), left.denominator().register())?;
    Ok(matches!(compare(&a, &b), Ordering::Greater))
}

fn scaled_square_less(
    radius: DimensionalRadius,
    multiplier: u64,
    energy_multiplier: u64,
    energy: &ExactChargeRatio,
) -> Result<bool, PiecewiseChargeError> {
    let words = radius.words();
    let mut ctx = Context::new();
    let m = ctx.natural::<160>(words.significand)?;
    let square: Nat = ctx.mul_nat(&m, &m)?;
    let square = ctx.word_nat(&square, multiplier * multiplier)?;
    let mut left: Nat = ctx.mul_nat(&square, energy.denominator().register())?;
    let mut right = ctx.word_nat(energy.numerator(), energy_multiplier)?;
    if words.exponent >= 0 {
        left = ctx.shift(&left, 2 * words.exponent as usize)?;
    } else {
        right = ctx.shift(&right, (-2 * words.exponent) as usize)?;
    }
    Ok(matches!(compare(&left, &right), Ordering::Less))
}

fn binding(
    pending: &PiecewisePrepared<'_, '_>,
    history: &ConditionalHistory<'_>,
    packet: &PiecewiseCellWordsV1,
    join: TractionJoin,
) -> Result<(), PiecewiseChargeError> {
    if !std::ptr::eq(pending.receipt().operator(), history.initial.operator) {
        return Err(PiecewiseChargeError::History("operator owner"));
    }
    if pending.state.steps() != history.current.snapshot.steps
        || pending.state.steps() == u64::MAX
        || packet.start != history.current.snapshot.recorded_time
        || pending.state.time().to_bits() != packet.start
    {
        return Err(PiecewiseChargeError::History(
            "recorded clock or step counter",
        ));
    }
    if packet.parameters != history.initial.parameters
        || packet.integer_waves != WAVES
        || packet.source != history.current.snapshot.words
        || words(pending.state.values()) != packet.source
    {
        return Err(PiecewiseChargeError::History(
            "parameters, waves or predecessor words",
        ));
    }
    if join == TractionJoin::Continuous
        && history
            .current
            .last_load
            .is_some_and(|left| left != packet.endpoint_load[0])
    {
        return Err(PiecewiseChargeError::LoadJoin);
    }
    Ok(())
}

#[derive(Debug)]
struct Candidate {
    next: Box<HistoryState>,
    charge: Box<ExactCellCharge>,
    radius: RadiusAssessment,
    radius_candidates: RadiusCandidates,
    previous_load: Option<LoadWords>,
}

fn after_cell(
    history: &ConditionalHistory<'_>,
    packet: &PiecewiseCellWordsV1,
    charge: ExactCellCharge,
    budget: &mut Budget,
) -> Result<Candidate, PiecewiseChargeError> {
    // This post-call check leaves both states unchanged if cancellation arrived
    // during the bounded uninterruptible pure evaluator.
    spend(budget, 0)?;
    spend(budget, PIECEWISE_RADIUS_PROPOSAL_WORK)?;
    let proposed = propose_radius(&history.current.radius, packet.duration, &charge)?;
    spend(budget, 0)?;
    spend(budget, PIECEWISE_RADIUS_CHECK_WORK)?;
    let radius = evaluate_radius(&history.current.radius, packet.duration, &charge, &proposed)?;
    spend(budget, 0)?;
    let mut next = history.current.clone();
    next.semantic_end = next.semantic_end.add_duration(packet.duration)?;
    next.cells = next
        .cells
        .checked_add(1)
        .ok_or(PiecewiseChargeError::History("cell counter"))?;
    next.snapshot = Snapshot {
        words: packet.stages[1],
        recorded_time: packet.stage_times[1],
        steps: next
            .snapshot
            .steps
            .checked_add(1)
            .ok_or(PiecewiseChargeError::History("step counter"))?,
    };
    next.radius = radius.radius();
    if radius_greater(next.radius, next.maximum) {
        next.maximum = next.radius;
    }
    next.last_load = Some(packet.endpoint_load[1]);
    next.endpoint_energy = Some(charge.endpoint_energy().clone());
    let replace = match &next.witness {
        None => true,
        Some(old) => greater_ratio(charge.endpoint_energy(), &old.energy)?,
    };
    if replace {
        next.witness = Some(Witness {
            energy: charge.endpoint_energy().clone(),
            time: next.semantic_end.clone(),
            cell: next.cells,
        });
    }
    spend(budget, 0)?;
    Ok(Candidate {
        next,
        charge: Box::new(charge),
        radius,
        radius_candidates: proposed,
        previous_load: history.current.last_load,
    })
}

/// Exclusive numerical-state and conditional-history installation authority.
/// Drop/cancel/refusal preserve both; consumed work is never refunded.
#[derive(Debug)]
#[must_use = "commit publishes state and history together; drop/cancel preserves both"]
pub struct AssessedPiecewisePrepared<'s, 'h, 'o> {
    pending: PiecewisePrepared<'s, 'o>,
    history: &'h mut ConditionalHistory<'o>,
    candidate: Candidate,
    dual: Box<DualNodeWords>,
    join: TractionJoin,
}

impl<'s, 'o> PiecewisePrepared<'s, 'o> {
    pub fn assess<'h>(
        self,
        history: &'h mut ConditionalHistory<'o>,
        dual: &DualNodeWords,
        join: TractionJoin,
        limits: PiecewiseChargeLimits,
        budget: &mut Budget,
    ) -> Result<AssessedPiecewisePrepared<'s, 'h, 'o>, PiecewiseChargeError> {
        admit_limits(limits)?;
        let packet = Box::new(self.receipt().capture());
        binding(&self, history, &packet, join)?;
        spend(budget, PIECEWISE_CELL_CHARGE_WORK)?;
        let charge = kernel::evaluate_cell(&packet, dual)?;
        let candidate = after_cell(history, &packet, charge, budget)?;
        Ok(AssessedPiecewisePrepared {
            pending: self,
            history,
            candidate,
            dual: Box::new(dual.clone()),
            join,
        })
    }
}

impl<'o> AssessedPiecewisePrepared<'_, '_, 'o> {
    pub fn receipt(&self) -> &PiecewiseReceipt<'o> {
        self.pending.receipt()
    }
    pub fn charge(&self) -> &ExactCellCharge {
        &self.candidate.charge
    }
    pub const fn radius(&self) -> RadiusAssessment {
        self.candidate.radius
    }
    pub fn cancel(self) {}

    pub fn commit(
        self,
        budget: &mut Budget,
    ) -> Result<CheckedPiecewiseReceipt<'o>, PiecewiseChargeError> {
        // Last fallible action. Exclusive borrows prevent stale installation.
        spend(budget, 0)?;
        let Self {
            pending,
            history,
            candidate,
            dual,
            join,
        } = self;
        let receipt = pending.commit();
        history.current = candidate.next;
        Ok(CheckedPiecewiseReceipt {
            receipt,
            charge: candidate.charge,
            radius: candidate.radius,
            radius_candidates: candidate.radius_candidates,
            dual,
            join,
            previous_load: candidate.previous_load,
        })
    }
}

#[derive(Debug)]
pub struct CheckedPiecewiseReceipt<'o> {
    receipt: PiecewiseReceipt<'o>,
    charge: Box<ExactCellCharge>,
    radius: RadiusAssessment,
    radius_candidates: RadiusCandidates,
    dual: Box<DualNodeWords>,
    join: TractionJoin,
    previous_load: Option<LoadWords>,
}

impl<'o> CheckedPiecewiseReceipt<'o> {
    pub const fn receipt(&self) -> &PiecewiseReceipt<'o> {
        &self.receipt
    }
    pub fn charge(&self) -> &ExactCellCharge {
        &self.charge
    }
    pub const fn radius(&self) -> RadiusAssessment {
        self.radius
    }
    pub fn dual(&self) -> &DualNodeWords {
        &self.dual
    }
    pub const fn radius_candidates(&self) -> RadiusCandidates {
        self.radius_candidates
    }
    pub const fn traction_join(&self) -> TractionJoin {
        self.join
    }
    pub const fn previous_endpoint_load_words(&self) -> Option<&LoadWords> {
        self.previous_load.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::free_surface::response::piecewise_flow::{PiecewiseFlowLimits, PiecewiseRadauPlan};
    use crate::free_surface::response::{Cancellation, Parameters, Traction};

    #[test]
    fn cancellation_after_actual_cell_return_preserves_source_and_conditional_history() {
        let mut setup = Budget::new(1 << 60);
        let limits = PiecewiseFlowLimits::default();
        let cl = PiecewiseChargeLimits::default();
        let op = PiecewiseOperator::new(
            Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]).unwrap(),
            limits,
            &mut setup,
        )
        .unwrap();
        let plan = PiecewiseRadauPlan::new(&op, 1.0 / 256.0, limits, &mut setup).unwrap();
        let mut state = op.rest(0.0).unwrap();
        let initial = InitialDiscrepancyAssumption::assume_same_rest(&state).unwrap();
        let history = ConditionalHistory::new(&state, initial, cl).unwrap();
        let zero = [Traction::ZERO; 3];
        let mut end = zero;
        end[0].normal[0] = 1.0;
        let cell = op.traction_cell(0.0, 1.0 / 256.0, zero, end).unwrap();
        let pending = state.prepare(&plan, &cell, limits, &mut setup).unwrap();
        let packet = pending.receipt().capture();
        let cancellation = Cancellation::default();
        let mut budget = Budget::with_cancellation(1 << 60, cancellation.clone());
        spend(&mut budget, PIECEWISE_CELL_CHARGE_WORK).unwrap();
        let charge = kernel::evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
        let remaining = budget.remaining();
        cancellation.cancel();
        assert!(matches!(
            after_cell(&history, &packet, charge, &mut budget),
            Err(PiecewiseChargeError::Flow(
                super::super::super::PiecewiseFlowError::Cancelled
            ))
        ));
        assert_eq!(budget.remaining(), remaining);
        assert_eq!(history.cells(), 0);
        assert!(history.radius().is_zero());
        pending.cancel();
        assert_eq!(state.steps(), 0);
        assert_eq!(state.time(), 0.0);
    }
}

pub mod mixed;
