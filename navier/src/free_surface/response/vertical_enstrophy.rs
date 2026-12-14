//! Modal vertical enstrophy of the finite reference-slab receipt polynomial.

use super::residual::arithmetic::Capacity;
use super::{Budget, BudgetCoreFailure, CellLocalTime, Equation, MODES, Receipt, RowWords};
use crate::reference::Register;

mod kernel;
#[cfg(test)]
mod tests;

/// Number of least-significant-first 64-bit limbs in an exact numerator.
pub const VERTICAL_ENSTROPHY_LIMBS: usize = 140;

/// Fixed source-work allowance for the receipt capture and exact form.
///
/// A credit covers one scalar step or a scan of up to 320 limbs. The allowance
/// covers up to 48 interpolants, 36 integrated shape pairs and 384 signed Gram
/// terms. All queries spend the same allowance.
pub const VERTICAL_ENSTROPHY_WORK_BOUND: u64 = 1 << 17;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerticalEnstrophyRefusal {
    Context,
    ArithmeticCapacity,
    Budget,
    Cancelled,
}

impl From<Capacity> for VerticalEnstrophyRefusal {
    fn from(_: Capacity) -> Self {
        Self::ArithmeticCapacity
    }
}

/// Original receipt rows in catalogue order and cosine/sine phase order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerticalEnstrophyWords {
    pub rows: [[RowWords; 2]; MODES],
    pub time: CellLocalTime,
}

type Numerator = Register<VERTICAL_ENSTROPHY_LIMBS>;

/// Exact nonnegative vertical enstrophy in metres per second squared.
///
/// Its value equals `numerator * 2^binary_exponent / odd_denominator`.
/// The scale is shared within a reading and can differ between readings.
#[derive(Clone, Copy, Debug)]
pub struct VerticalEnstrophyRatio<'a> {
    numerator: &'a Numerator,
    binary_exponent: i32,
}

impl<'a> VerticalEnstrophyRatio<'a> {
    pub const fn numerator(self) -> &'a Register<VERTICAL_ENSTROPHY_LIMBS> {
        self.numerator
    }
    pub const fn binary_exponent(self) -> i32 {
        self.binary_exponent
    }
    pub const fn odd_denominator(self) -> u64 {
        kernel::ODD_DENOMINATOR
    }
}

/// Exact modal account borrowing the receipt that supplied all its operands.
#[derive(Debug)]
#[must_use = "the reading borrows the receipt that supplied its operands"]
pub struct VerticalEnstrophy<'r, 'o> {
    receipt: &'r Receipt<'o>,
    words: VerticalEnstrophyWords,
    components: kernel::Components,
}

impl<'r, 'o> VerticalEnstrophy<'r, 'o> {
    pub const fn receipt(&self) -> &'r Receipt<'o> {
        self.receipt
    }
    pub const fn words(&self) -> &VerticalEnstrophyWords {
        &self.words
    }
    pub const fn time(&self) -> CellLocalTime {
        self.words.time
    }
    /// Both real phases of the selected mode in `WAVES` order.
    pub fn mode(&self, mode: usize) -> Option<VerticalEnstrophyRatio<'_>> {
        Some(self.ratio(self.components.modes.get(mode)?))
    }
    /// Sum over all three horizontal modes.
    pub const fn total(&self) -> VerticalEnstrophyRatio<'_> {
        self.ratio(&self.components.total)
    }
    const fn ratio<'a>(&self, numerator: &'a Numerator) -> VerticalEnstrophyRatio<'a> {
        VerticalEnstrophyRatio {
            numerator,
            binary_exponent: self.components.binary_exponent,
        }
    }
}

fn charge(budget: &mut Budget, work: u64) -> Result<(), VerticalEnstrophyRefusal> {
    match budget.charge_core(work) {
        Ok(()) => Ok(()),
        Err(BudgetCoreFailure::Work) => Err(VerticalEnstrophyRefusal::Budget),
        Err(BudgetCoreFailure::Cancelled) => Err(VerticalEnstrophyRefusal::Cancelled),
    }
}

fn capture(
    receipt: &Receipt<'_>,
    mode: usize,
    phase: usize,
) -> Result<RowWords, VerticalEnstrophyRefusal> {
    match receipt.capture(mode, phase, 0, Equation::Kinematic) {
        Some(row) => Ok(row),
        None => Err(VerticalEnstrophyRefusal::Context),
    }
}

fn capture_words(
    receipt: &Receipt<'_>,
    time: CellLocalTime,
) -> Result<VerticalEnstrophyWords, VerticalEnstrophyRefusal> {
    Ok(VerticalEnstrophyWords {
        rows: [
            [capture(receipt, 0, 0)?, capture(receipt, 0, 1)?],
            [capture(receipt, 1, 0)?, capture(receipt, 1, 1)?],
            [capture(receipt, 2, 0)?, capture(receipt, 2, 1)?],
        ],
        time,
    })
}

impl<'o> Receipt<'o> {
    /// Evaluate one half of the depth integral of squared vertical vorticity,
    /// averaged over the full horizontal area, at the original cell-local time.
    ///
    /// This uses the two orthonormal real phases of each catalogue mode and the
    /// original words of this reference-slab receipt. The recorded start and
    /// stage clocks accompany the reading as provenance. Cancellation is checked
    /// after the fixed debit and again before the complete reading is returned.
    pub fn vertical_enstrophy(
        &self,
        time: CellLocalTime,
        budget: &mut Budget,
    ) -> Result<VerticalEnstrophy<'_, 'o>, VerticalEnstrophyRefusal> {
        charge(budget, VERTICAL_ENSTROPHY_WORK_BOUND)?;
        let words = capture_words(self, time)?;
        let components = kernel::evaluate(&words)?;
        charge(budget, 0)?;
        Ok(VerticalEnstrophy {
            receipt: self,
            words,
            components,
        })
    }
}

pub(super) mod transfer;

pub(super) use kernel::CellInterpolation;
