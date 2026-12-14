//! Exact cuts on a common pair of rotations.
//!
//! Fix Z, V and four affine pencil coefficients. Compatibility determines
//! one positive pair (X, Y) with Y = −T. This comparison locates Y without
//! approximating X. A separating vector can then rule out positive
//! semidefiniteness throughout a closed coefficient cell.

mod cell;
mod exclusion;
mod kernel;

pub use cell::{CellError, CutRange, RotationCell, locate_cell};
pub use exclusion::{CellProbe, ExclusionError, PencilBlock, verify_cell_exclusion};
pub use kernel::{ChartError, Position, RotationSlice, locate};

impl core::fmt::Display for ChartError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Transverse => f.write_str("rotation slice requires Z > |V|"),
            Self::Product => f.write_str("rotation products P and B must be positive"),
            Self::Cut => f.write_str("the Y cut must be nonnegative"),
        }
    }
}

impl std::error::Error for ChartError {}

impl core::fmt::Display for CellError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Reversed => f.write_str("reversed rotation cell interval"),
            Self::NegativeV => f.write_str("rotation cell requires nonnegative V"),
            Self::Chart(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for CellError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Chart(error) => Some(error),
            Self::Reversed | Self::NegativeV => None,
        }
    }
}

impl core::fmt::Display for ExclusionError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ZeroGrid => f.write_str("rotation grid denominator must be positive"),
            Self::Cell(error) => error.fmt(f),
            Self::Inconclusive => f.write_str("probe does not exclude the rotation cell"),
        }
    }
}

impl std::error::Error for ExclusionError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Cell(error) => Some(error),
            Self::ZeroGrid | Self::Inconclusive => None,
        }
    }
}

#[cfg(test)]
mod tests;
