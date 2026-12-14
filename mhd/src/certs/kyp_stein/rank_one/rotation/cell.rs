//! Closed coefficient cells on the nonnegative transverse branch.

use super::kernel::{ChartError, Position, RotationSlice, locate};

/// Coordinatewise bounds for real pencil coefficients, in one common unit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RotationCell {
    /// Inclusive lower bounds.
    pub lo: RotationSlice,
    /// Inclusive upper bounds.
    pub hi: RotationSlice,
}

/// A failed cell guard or an invalid scalar comparison.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CellError {
    /// At least one lower bound exceeds its upper bound.
    Reversed,
    /// The two-corner rule requires nonnegative V throughout the cell.
    NegativeV,
    /// The full cell and the cut must satisfy the scalar chart guards.
    Chart(ChartError),
}

/// Position of one cut relative to both attained extrema of compatible Y.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CutRange {
    minimum: Position,
    maximum: Position,
}

impl CutRange {
    /// Compare the cut with the smallest Y in the cell.
    pub const fn at_minimum(self) -> Position {
        self.minimum
    }

    /// Compare the cut with the largest Y in the cell.
    pub const fn at_maximum(self) -> Position {
        self.maximum
    }

    /// Some real coefficient tuple in the cell has exactly this Y.
    /// The tuple may lie off the integer grid. PSD is a separate test.
    pub const fn is_attained(self) -> bool {
        attained(self)
    }
}

const fn attained(range: CutRange) -> bool {
    !matches!(range.minimum, Position::Below) && !matches!(range.maximum, Position::Above)
}

fn ordered(lo: RotationSlice, hi: RotationSlice) -> bool {
    lo.z <= hi.z && lo.v <= hi.v && lo.p <= hi.p && lo.b <= hi.b && lo.h <= hi.h && lo.k <= hi.k
}

/// Compare a nonnegative cut to the full interval of compatible Y values.
/// Requires Z > V ≥ 0 and positive P and B throughout the closed cell.
pub fn locate_cell(cell: RotationCell, cut: i16) -> Result<CutRange, CellError> {
    let lo = cell.lo;
    let hi = cell.hi;
    if !ordered(lo, hi) {
        return Err(CellError::Reversed);
    }
    if lo.v < 0 {
        return Err(CellError::NegativeV);
    }

    // Y increases with Z and B and decreases with V, P, H and K.
    let minimum = RotationSlice {
        z: lo.z,
        b: lo.b,
        ..hi
    };
    let maximum = RotationSlice {
        z: hi.z,
        b: hi.b,
        ..lo
    };
    let minimum = match locate(minimum, cut) {
        Ok(side) => side,
        Err(error) => return Err(CellError::Chart(error)),
    };
    match locate(maximum, cut) {
        Ok(maximum) => Ok(CutRange { minimum, maximum }),
        Err(error) => Err(CellError::Chart(error)),
    }
}
