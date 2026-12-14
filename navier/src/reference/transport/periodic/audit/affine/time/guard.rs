use super::{AffineBound, Audit, place};
use crate::{
    binary64::{Finite, Nonnegative},
    reference::{
        Register,
        duration::Duration,
        history::{AmountRadius, HistoryError},
        observation::Threshold,
        signed::{Capacity, SignedSum},
    },
};
use std::cmp::Ordering;

#[cfg(test)]
mod tests;

/// One credit reserves a whole-interval check of one captured cell.
#[derive(Debug, PartialEq, Eq)]
pub struct CellGuardBudget {
    remaining: usize,
}

impl CellGuardBudget {
    pub const fn new(remaining: usize) -> Self {
        Self { remaining }
    }

    pub fn remaining(&self) -> usize {
        self.remaining
    }

    pub(in crate::reference::transport::periodic::audit) fn charge(
        &mut self,
    ) -> Result<(), CellGuardError> {
        if self.remaining == 0 {
            return Err(CellGuardError::Exhausted);
        }
        self.remaining -= 1;
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CellGuardField {
    Source,
    Derivative,
    Threshold,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CellGuardError {
    #[error("cell guard credit exhausted")]
    Exhausted,
    #[error("guard cell {cell} is outside the captured {cells}-cell field")]
    Cell { cell: usize, cells: usize },
    #[error("nonfinite captured guard {field:?} word at cell {cell}")]
    Nonfinite { field: CellGuardField, cell: usize },
    #[error("cell guard arithmetic exceeded its admitted capacity")]
    Capacity,
    #[error(transparent)]
    History(#[from] HistoryError),
}

impl From<Capacity> for CellGuardError {
    fn from(_: Capacity) -> Self {
        Self::Capacity
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CellGuardConclusion {
    /// The affine path and total radius remain strictly below the threshold.
    StrictlyBelow,
    /// This bound does not establish whole-interval separation.
    Unresolved,
}

/// An audited comparison of one captured cell over `[0, duration]`.
///
/// The inherited radius must bound the same captured source and stored-rate
/// reference family. That association is a caller premise. This reading grants
/// neither complete event coverage nor endpoint installation authority.
#[derive(Debug)]
pub struct CellGuardBound<'a, 'r> {
    audit: &'a Audit,
    inherited: &'r AmountRadius,
    duration: Duration,
    cell: usize,
    threshold: Threshold,
    local: Register<132>,
    total: AmountRadius,
    conclusion: CellGuardConclusion,
}

impl CellGuardBound<'_, '_> {
    pub fn audit(&self) -> &Audit {
        self.audit
    }

    pub fn inherited(&self) -> &AmountRadius {
        self.inherited
    }

    pub fn duration(&self) -> Duration {
        self.duration
    }

    pub fn cell(&self) -> usize {
        self.cell
    }

    pub fn threshold(&self) -> Threshold {
        self.threshold
    }

    /// Exact local trajectory charge in units of `2^-4297`.
    pub fn local_numerator(&self) -> &Register<132> {
        &self.local
    }

    pub fn total_radius(&self) -> &AmountRadius {
        &self.total
    }

    pub fn conclusion(&self) -> CellGuardConclusion {
        self.conclusion
    }
}

pub(in crate::reference::transport::periodic::audit) fn finite(
    word: u64,
    field: CellGuardField,
    cell: usize,
) -> Result<Finite, CellGuardError> {
    match Finite::from_bits(word) {
        Some(value) => Ok(value),
        None => Err(CellGuardError::Nonfinite { field, cell }),
    }
}

pub(in crate::reference::transport::periodic::audit) fn below(
    source: Finite,
    derivative: Finite,
    duration: Nonnegative,
    radius: &Register<132>,
    threshold: Finite,
) -> Result<bool, Capacity> {
    let mut gap = SignedSum {
        positive: Register { limbs: [0; 66] },
        negative: Register { limbs: [0; 66] },
    };
    gap.product(Nonnegative::ONE, threshold, false)?;
    gap.product(Nonnegative::ONE, source, true)?;
    if !derivative.is_negative() {
        gap.product(duration, derivative, true)?;
    }
    if !matches!(gap.positive.compare(&gap.negative), Ordering::Greater) {
        return Ok(false);
    }
    gap.positive.subtract(&gap.negative);
    // The gap uses 2^-2148; the total amount radius uses 2^-4297.
    let aligned = place(&gap.positive, 2149);
    Ok(matches!(radius.compare(&aligned), Ordering::Less))
}

pub(super) fn evaluate<'a, 'r>(
    bound: &AffineBound<'a>,
    cell: usize,
    inherited: &'r AmountRadius,
    threshold: Threshold,
    budget: &mut CellGuardBudget,
) -> Result<CellGuardBound<'a, 'r>, CellGuardError> {
    budget.charge()?;
    let words = bound.audit.words();
    if cell >= words.source.len() {
        return Err(CellGuardError::Cell {
            cell,
            cells: words.source.len(),
        });
    }
    let source = finite(words.source[cell], CellGuardField::Source, cell)?;
    let derivative = finite(words.derivative[cell], CellGuardField::Derivative, cell)?;
    let decoded_threshold = finite(threshold.to_bits(), CellGuardField::Threshold, cell)?;
    let total = inherited.after_delay(&bound.numerator)?;
    let separated = below(
        source,
        derivative,
        bound.duration.magnitude(),
        total.numerator(),
        decoded_threshold,
    )?;
    Ok(CellGuardBound {
        audit: bound.audit,
        inherited,
        duration: bound.duration,
        cell,
        threshold,
        local: bound.numerator.clone(),
        total,
        conclusion: if separated {
            CellGuardConclusion::StrictlyBelow
        } else {
            CellGuardConclusion::Unresolved
        },
    })
}
