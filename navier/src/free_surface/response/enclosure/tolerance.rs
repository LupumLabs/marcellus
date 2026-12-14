//! The statistical allowance of a calibration, kept apart from every
//! enclosure: its tolerance sentence and nothing else.

use super::{LedgerRefusal, Premise, Premises, WindSpeed};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::calibration::{
    CalibratedAllowance, FractionV1, LevelV1,
};
use core::fmt;

/// The fewest held-out starts a tolerance admits, at any level: the count
/// the maximum rule needs at `epsilon = delta = 1/20`.
pub const TOLERANCE_MIN_STARTS: usize = 59;

/// What `evaluate_calibration` grants (Lean
/// `ToleranceLevel.certificate_of_check`) for three wind speeds calibrated
/// as triplets: each held-out start is one joint score over its runs at the
/// three speeds, and its cells are those runs in order, one third each.
///
/// It is a statistical event of the calibration draw, not an enclosure: it
/// carries no radius, no issued word, and no conversion into a reading.
///
/// ```compile_fail,E0308
/// use navier::free_surface::response::enclosure::*;
/// fn enclose(tolerance: Tolerance) -> Reading<JointErrorRoot, WindClosure> {
///     tolerance
/// }
/// ```
///
/// ```compile_fail,E0277
/// use navier::free_surface::response::enclosure::*;
/// fn enclose(tolerance: Tolerance) -> Reading<JointErrorRoot, WindClosure> {
///     tolerance.into()
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tolerance {
    winds: [WindSpeed; 3],
    level: LevelV1,
    starts: usize,
    cells: usize,
}

impl Tolerance {
    /// Refuses fewer than [`TOLERANCE_MIN_STARTS`] held-out starts, and a
    /// cell count that is not three runs of one positive length.
    pub fn triplets<const C: usize>(
        winds: [WindSpeed; 3],
        allowance: &CalibratedAllowance<C>,
    ) -> Result<Self, LedgerRefusal> {
        let starts = allowance.starts();
        if starts < TOLERANCE_MIN_STARTS {
            return Err(LedgerRefusal::Starts(starts));
        }
        if C == 0 || !C.is_multiple_of(3) {
            return Err(LedgerRefusal::Triplet(C));
        }
        Ok(Self {
            winds,
            level: allowance.level(),
            starts,
            cells: C / 3,
        })
    }

    pub const fn winds(&self) -> [WindSpeed; 3] {
        self.winds
    }

    pub const fn level(&self) -> LevelV1 {
        self.level
    }

    /// Held-out starts.
    pub const fn starts(&self) -> usize {
        self.starts
    }

    /// Cells of each wind speed's run.
    pub const fn cells(&self) -> usize {
        self.cells
    }

    pub const fn premises(&self) -> Premises {
        Premises::of(&[
            Premise::IidStarts,
            Premise::IntegralWords,
            Premise::TripletScore,
        ])
    }
}

struct Fraction(FractionV1);

impl fmt::Display for Fraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.0.numerator, self.0.denominator)
    }
}

impl fmt::Display for Tolerance {
    /// One line in the fields of a reading, with the sentence in place of
    /// a radius.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [a, b, c] = self.winds;
        write!(
            f,
            "residual allowance at U10 = {a}, {b}, {c} m/s, {} cells each: with confidence \
             at least 1 - {} over {} held-out starts, a fresh start's allowance is within the \
             issued words on every cell with probability at least 1 - {} \
             | statistical, not an enclosure (meaning ToleranceLevel.certificate_of_check) \
             | premises: {}",
            self.cells,
            Fraction(self.level.delta),
            self.starts,
            Fraction(self.level.epsilon),
            self.premises()
        )
    }
}
