//! Atomic comparison of two complete bounds on one unchanged stored trajectory.
use super::*;
use crate::free_surface::response::piecewise_flow::charge::{
    ExactMixedCellCharge,
    kernel::mixed::evaluate_cell as evaluate_mixed_cell,
    radius::{
        MixedRadiusCandidates, kernel::mixed::evaluate_radius as evaluate_mixed_radius,
        propose_mixed_radius,
    },
};

/// Common original-word custody and incoming assumption, with independently
/// propagated complete baseline and mixed envelopes. A minimum is reporting
/// only; neither stored recurrence borrows a favorable term from the other.
#[derive(Debug)]
pub struct ComparedHistory<'o> {
    baseline: ConditionalHistory<'o>,
    mixed_radius: DimensionalRadius,
    mixed_maximum: DimensionalRadius,
}

impl<'o> ComparedHistory<'o> {
    pub fn new(
        state: &PiecewiseState<'o>,
        initial: InitialDiscrepancyAssumption<'o>,
        limits: PiecewiseChargeLimits,
    ) -> Result<Self, PiecewiseChargeError> {
        let baseline = ConditionalHistory::new(state, initial, limits)?;
        Ok(Self {
            mixed_radius: baseline.radius(),
            mixed_maximum: baseline.maximum_radius(),
            baseline,
        })
    }

    pub const fn baseline(&self) -> &ConditionalHistory<'o> {
        &self.baseline
    }
    pub const fn mixed_radius(&self) -> DimensionalRadius {
        self.mixed_radius
    }
    pub const fn mixed_maximum_radius(&self) -> DimensionalRadius {
        self.mixed_maximum
    }
    pub fn minimum_radius(&self) -> DimensionalRadius {
        if radius_greater(self.baseline.radius(), self.mixed_radius) {
            self.mixed_radius
        } else {
            self.baseline.radius()
        }
    }

    pub fn acceptance(
        &self,
        budget: &mut Budget,
    ) -> Result<ComparedAcceptance, PiecewiseChargeError> {
        let baseline = self.baseline.acceptance(budget)?;
        let energy = self
            .baseline
            .endpoint_energy()
            .ok_or(PiecewiseChargeError::NoWitness)?;
        let witness = self
            .baseline
            .current
            .witness
            .as_ref()
            .ok_or(PiecewiseChargeError::NoWitness)?;
        spend(budget, PIECEWISE_RADIUS_CHECK_WORK)?;
        let final_pass = scaled_square_less(self.mixed_radius, 101, 1, energy)?;
        let history_pass = scaled_square_less(self.mixed_maximum, 400, 9, &witness.energy)?;
        let tenfold_final_gain = tenfold_gain(self.mixed_radius, self.baseline.radius())?;
        spend(budget, 0)?;
        Ok(ComparedAcceptance {
            baseline,
            mixed: HistoryAcceptance {
                final_pass,
                history_pass,
                witness_cell: witness.cell,
            },
            tenfold_final_gain,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ComparedAcceptance {
    pub baseline: HistoryAcceptance,
    pub mixed: HistoryAcceptance,
    /// Diagnostic hypothesis, not a condition for soundness or publication.
    pub tenfold_final_gain: bool,
}

fn tenfold_gain(
    mixed: DimensionalRadius,
    baseline: DimensionalRadius,
) -> Result<bool, PiecewiseChargeError> {
    if baseline.is_zero() {
        return Ok(false);
    }
    let x = mixed.words();
    let y = baseline.words();
    let mut ctx = Context::new();
    let left = ctx.natural::<160>(x.significand)?;
    let mut left = ctx.word_nat(&left, 10)?;
    let mut right = ctx.natural::<160>(y.significand)?;
    if x.exponent >= y.exponent {
        left = ctx.shift(&left, (x.exponent - y.exponent) as usize)?;
    } else {
        right = ctx.shift(&right, (y.exponent - x.exponent) as usize)?;
    }
    Ok(!matches!(compare(&left, &right), Ordering::Greater))
}

#[derive(Debug)]
struct MixedCandidate {
    charge: Box<ExactMixedCellCharge>,
    radius: RadiusAssessment,
    proposed: MixedRadiusCandidates,
    maximum: DimensionalRadius,
}

fn after_mixed_cell(
    history: &ComparedHistory<'_>,
    packet: &PiecewiseCellWordsV1,
    charge: ExactMixedCellCharge,
    budget: &mut Budget,
) -> Result<MixedCandidate, PiecewiseChargeError> {
    // Cancellation during the pure call cannot publish the already computed
    // baseline candidate or either conditional envelope.
    spend(budget, 0)?;
    spend(budget, PIECEWISE_RADIUS_PROPOSAL_WORK)?;
    let proposed = propose_mixed_radius(&history.mixed_radius, packet.duration, &charge)?;
    spend(budget, 0)?;
    spend(budget, PIECEWISE_RADIUS_CHECK_WORK)?;
    let radius = evaluate_mixed_radius(&history.mixed_radius, packet.duration, &charge, &proposed)?;
    spend(budget, 0)?;
    let maximum = if radius_greater(radius.radius(), history.mixed_maximum) {
        radius.radius()
    } else {
        history.mixed_maximum
    };
    Ok(MixedCandidate {
        charge: Box::new(charge),
        radius,
        proposed,
        maximum,
    })
}

#[derive(Debug)]
#[must_use = "commit publishes the numerical state and both complete histories; drop preserves all"]
pub struct AssessedComparedPiecewisePrepared<'s, 'h, 'o> {
    pending: PiecewisePrepared<'s, 'o>,
    history: &'h mut ComparedHistory<'o>,
    baseline: Candidate,
    mixed: MixedCandidate,
    baseline_dual: Box<DualNodeWords>,
    mixed_dual: Box<DualNodeWords>,
    join: TractionJoin,
}

impl<'s, 'o> PiecewisePrepared<'s, 'o> {
    pub fn assess_compared<'h>(
        self,
        history: &'h mut ComparedHistory<'o>,
        baseline_dual: &DualNodeWords,
        mixed_dual: &DualNodeWords,
        join: TractionJoin,
        limits: PiecewiseChargeLimits,
        budget: &mut Budget,
    ) -> Result<AssessedComparedPiecewisePrepared<'s, 'h, 'o>, PiecewiseChargeError> {
        admit_limits(limits)?;
        let packet = Box::new(self.receipt().capture());
        binding(&self, &history.baseline, &packet, join)?;
        spend(budget, PIECEWISE_CELL_CHARGE_WORK)?;
        let charge = kernel::evaluate_cell(&packet, baseline_dual)?;
        let baseline = after_cell(&history.baseline, &packet, charge, budget)?;
        spend(budget, PIECEWISE_CELL_CHARGE_WORK)?;
        let charge = evaluate_mixed_cell(&packet, mixed_dual)?;
        let mixed = after_mixed_cell(history, &packet, charge, budget)?;
        spend(budget, 0)?;
        Ok(AssessedComparedPiecewisePrepared {
            pending: self,
            history,
            baseline,
            mixed,
            baseline_dual: Box::new(baseline_dual.clone()),
            mixed_dual: Box::new(mixed_dual.clone()),
            join,
        })
    }
}

impl<'o> AssessedComparedPiecewisePrepared<'_, '_, 'o> {
    pub fn receipt(&self) -> &PiecewiseReceipt<'o> {
        self.pending.receipt()
    }
    pub fn baseline_charge(&self) -> &ExactCellCharge {
        &self.baseline.charge
    }
    pub fn mixed_charge(&self) -> &ExactMixedCellCharge {
        &self.mixed.charge
    }
    pub const fn baseline_radius(&self) -> RadiusAssessment {
        self.baseline.radius
    }
    pub const fn mixed_radius(&self) -> RadiusAssessment {
        self.mixed.radius
    }
    pub fn cancel(self) {}

    pub fn commit(
        self,
        budget: &mut Budget,
    ) -> Result<CheckedComparedPiecewiseReceipt<'o>, PiecewiseChargeError> {
        spend(budget, 0)?;
        let Self {
            pending,
            history,
            baseline,
            mixed,
            baseline_dual,
            mixed_dual,
            join,
        } = self;
        let receipt = pending.commit();
        history.baseline.current = baseline.next;
        history.mixed_radius = mixed.radius.radius();
        history.mixed_maximum = mixed.maximum;
        Ok(CheckedComparedPiecewiseReceipt {
            baseline: CheckedPiecewiseReceipt {
                receipt,
                charge: baseline.charge,
                radius: baseline.radius,
                radius_candidates: baseline.radius_candidates,
                dual: baseline_dual,
                join,
                previous_load: baseline.previous_load,
            },
            mixed_charge: mixed.charge,
            mixed_radius: mixed.radius,
            mixed_candidates: mixed.proposed,
            mixed_dual,
        })
    }
}

#[derive(Debug)]
pub struct CheckedComparedPiecewiseReceipt<'o> {
    baseline: CheckedPiecewiseReceipt<'o>,
    mixed_charge: Box<ExactMixedCellCharge>,
    mixed_radius: RadiusAssessment,
    mixed_candidates: MixedRadiusCandidates,
    mixed_dual: Box<DualNodeWords>,
}

impl<'o> CheckedComparedPiecewiseReceipt<'o> {
    pub const fn baseline(&self) -> &CheckedPiecewiseReceipt<'o> {
        &self.baseline
    }
    pub fn receipt(&self) -> &PiecewiseReceipt<'o> {
        self.baseline.receipt()
    }
    pub fn mixed_charge(&self) -> &ExactMixedCellCharge {
        &self.mixed_charge
    }
    pub const fn mixed_radius(&self) -> RadiusAssessment {
        self.mixed_radius
    }
    pub const fn mixed_radius_candidates(&self) -> MixedRadiusCandidates {
        self.mixed_candidates
    }
    pub fn mixed_dual(&self) -> &DualNodeWords {
        &self.mixed_dual
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::free_surface::response::piecewise_flow::{PiecewiseFlowLimits, PiecewiseRadauPlan};
    use crate::free_surface::response::{Cancellation, Parameters, Traction};

    #[test]
    fn cancellation_after_actual_mixed_return_publishes_neither_candidate() {
        let mut budget = Budget::new(1 << 60);
        let limits = PiecewiseFlowLimits::default();
        let cl = PiecewiseChargeLimits::default();
        let op = PiecewiseOperator::new(
            Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]).unwrap(),
            limits,
            &mut budget,
        )
        .unwrap();
        let dt = 1.0 / 256.0;
        let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
        let mut state = op.rest(0.0).unwrap();
        let initial = InitialDiscrepancyAssumption::assume_same_rest(&state).unwrap();
        let history = ComparedHistory::new(&state, initial, cl).unwrap();
        let original = *state.values();
        let zero = [Traction::ZERO; 3];
        let mut end = zero;
        end[0].normal[0] = 1.0;
        let cell = op.traction_cell(0.0, dt, zero, end).unwrap();
        let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
        let packet = pending.receipt().capture();
        let charge = kernel::evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
        let _baseline_candidate =
            after_cell(&history.baseline, &packet, charge, &mut budget).unwrap();
        let mixed = evaluate_mixed_cell(&packet, &DualNodeWords::ZERO).unwrap();
        let cancellation = Cancellation::default();
        let mut cb = Budget::with_cancellation(1 << 60, cancellation.clone());
        let before = cb.remaining();
        cancellation.cancel();
        assert!(after_mixed_cell(&history, &packet, mixed, &mut cb).is_err());
        assert_eq!(cb.remaining(), before);
        pending.cancel();
        assert_eq!(*state.values(), original);
        assert_eq!(state.steps(), 0);
        assert_eq!(history.baseline().cells(), 0);
        assert!(history.baseline().radius().is_zero());
        assert!(history.mixed_radius().is_zero());
    }
}
