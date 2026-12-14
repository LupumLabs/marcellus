use super::{AmountThreshold, ThresholdDecision};
use crate::{
    binary64::Finite,
    hybrid::{ObservedDelay, State},
    reference::{Register, observation::classify, transport::periodic::audit::EndpointReport},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CellObservationError {
    #[error("cell-amount observation cell {cell} is outside {cells} cells")]
    Cell { cell: usize, cells: usize },
}

/// A local cell-amount decision bound to one installed delay and its assessment.
///
/// The reference is the report's stored transport operator evolved from its
/// captured native source for its stored duration. The L1 radius bounds this
/// cell's amount in moles. Inherited, parameter, clock and continuum errors are
/// separate; this is neither concentration nor an autonomous event-time claim.
///
/// ```compile_fail
/// use navier::hybrid::{AmountThreshold, ObservedDelay};
/// fn detach(observed: ObservedDelay<'_>) {
///     let threshold = AmountThreshold::from_bits(1.0_f64.to_bits()).unwrap();
///     let reading = observed.cell_amount(0, threshold).unwrap();
///     let history = observed.finish();
///     println!("{:?}", reading.decision());
/// }
/// ```
pub struct CellAmountReading<'a> {
    installed: &'a State,
    assessment: &'a EndpointReport,
    cell: usize,
    threshold: AmountThreshold,
    decision: ThresholdDecision,
}

impl CellAmountReading<'_> {
    pub fn installed(&self) -> &State {
        self.installed
    }

    pub fn assessment(&self) -> &EndpointReport {
        self.assessment
    }

    pub fn cell(&self) -> usize {
        self.cell
    }

    pub fn center_bits(&self) -> u64 {
        self.assessment.candidate()[self.cell]
    }

    /// Exact radius in moles, in units of `2^-4297`.
    pub fn radius_numerator(&self) -> &Register<132> {
        self.assessment.numerator()
    }

    pub fn threshold(&self) -> AmountThreshold {
        self.threshold
    }

    pub fn decision(&self) -> ThresholdDecision {
        self.decision
    }
}

impl ObservedDelay<'_> {
    /// Decides `threshold <= reference_cell_amount` using the local L1 bound.
    ///
    /// A read allocates nothing, debits no allowance and has no cancellation
    /// points. Its work is bounded by fixed 132-limb operations. Unresolved is
    /// a successful reading; malformed cell queries leave this installed view.
    pub fn cell_amount(
        &self,
        cell: usize,
        threshold: AmountThreshold,
    ) -> Result<CellAmountReading<'_>, CellObservationError> {
        let assessment = self.assessment();
        let word = match assessment.candidate().get(cell) {
            Some(word) => *word,
            None => {
                return Err(CellObservationError::Cell {
                    cell,
                    cells: assessment.candidate().len(),
                });
            }
        };
        // EndpointReport construction has checked every candidate word.
        let center = Finite::from_bits(word).expect("audited endpoint candidate is finite");
        Ok(CellAmountReading {
            installed: self.installed(),
            assessment,
            cell,
            threshold,
            decision: classify(center, assessment.numerator(), threshold),
        })
    }
}
