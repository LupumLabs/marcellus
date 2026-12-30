//! Kuhn decomposition of Cartesian cells with x-fastest indexing.
//!
//! Axis order is right handed. Volume elements have positive determinant.
//! The two triangles on an internal grid face agree up to orientation.

mod contour;
mod lattice;
mod nerve;
mod parent;
mod ray;
mod staggered;
mod streams;
pub(crate) mod vector;
mod whitney;

pub use contour::{ContourError, MAX_TRIANGLES, Surface, SurfaceFlux, SurfaceVertex, Volume};
pub use lattice::{Lattice, Plane};
pub use nerve::{CellTet, cube, square};
pub use parent::{EnergyModel, Rt0, UnitEnergy};
pub use ray::{Chord, Ray, RayError};
pub use staggered::{ClosedFaces, EdgeField, FaceField};
pub use streams::{MAX_STEPS, StreamField, TraceError, Tracer};
pub use whitney::{Integral, WhitneyOne, WhitneyTwo};

use core::fmt;
use hce::BudgetExceeded;

// A binary64 coordinate times a binary32 cochain value can be as
// small as 2^(-1074-149). Keep the product exact until metric division.
// Stream directions use the corresponding integer unit 2^-711.
const COCHAIN_SCALE: f64 = f64::from_bits((1023 + 512) << 52);

/// Maximum logical corners, including a lattice's outermost planes.
pub const MAX_VERTICES: u32 = 524_288;
/// Maximum tetrahedra after decomposition, before any mask is applied.
pub const MAX_TETRAHEDRA: u32 = 2_097_152;

/// A positive Cartesian direction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Axis {
    /// Fastest coordinate.
    X,
    /// Middle coordinate.
    Y,
    /// Slowest coordinate.
    Z,
}

impl Axis {
    /// Cartesian component, in x, y, z order.
    pub const fn index(self) -> usize {
        match self {
            Self::X => 0,
            Self::Y => 1,
            Self::Z => 2,
        }
    }

    /// Tangent directions whose ordered cross product points along this axis.
    pub const fn tangents(self) -> [Self; 2] {
        match self {
            Self::X => [Self::Y, Self::Z],
            Self::Y => [Self::Z, Self::X],
            Self::Z => [Self::X, Self::Y],
        }
    }
}

/// A refused grid or computation. Errors carry no sample values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum GeometryError {
    /// Every cell extent must be positive.
    Empty(Axis),
    /// The grid exceeds the vertex ceiling.
    Vertices,
    /// Six tetrahedra per cell exceed the volume ceiling.
    Tetrahedra,
    /// This vertex plane lies beyond the grid.
    Plane {
        /// Plane normal.
        axis: Axis,
        /// Requested zero-based plane.
        index: u32,
    },
    /// Cell width must be finite and strictly positive.
    Spacing(Axis),
    /// A unit-cell measurement was requested on a nonunit axis.
    NonUnit(Axis),
    /// The staggered field must fill the three blocks exactly.
    SampleCount {
        /// Expected values across all three blocks.
        expected: usize,
        /// Number of values supplied.
        actual: usize,
    },
    /// Input samples must be finite.
    NonFinite {
        /// Offset in the supplied buffer.
        at: usize,
    },
    /// A cell index lies outside the grid.
    Cell([u32; 3]),
    /// A point lies outside the selected closed reference element.
    Outside,
    /// Exact accumulation failed.
    Arithmetic(hce::ExactSumError),
    /// A reservation exceeded a work dimension.
    Budget(BudgetExceeded),
    /// Output storage could not be reserved.
    Allocation,
}

impl From<hce::ExactSumError> for GeometryError {
    fn from(value: hce::ExactSumError) -> Self {
        Self::Arithmetic(value)
    }
}

impl From<BudgetExceeded> for GeometryError {
    fn from(value: BudgetExceeded) -> Self {
        Self::Budget(value)
    }
}

impl fmt::Display for GeometryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty(axis) => write!(f, "empty {axis:?} extent"),
            Self::Vertices => f.write_str("lattice vertex limit exceeded"),
            Self::Tetrahedra => f.write_str("lattice tetrahedron limit exceeded"),
            Self::Plane { axis, index } => write!(f, "{axis:?} plane {index} outside lattice"),
            Self::Spacing(axis) => write!(f, "invalid {axis:?} spacing"),
            Self::NonUnit(axis) => write!(f, "expected unit spacing on {axis:?}"),
            Self::SampleCount { expected, actual } => {
                write!(f, "expected {expected} samples, received {actual}")
            }
            Self::NonFinite { at } => write!(f, "non-finite sample at offset {at}"),
            Self::Cell(index) => write!(f, "cell {index:?} outside lattice"),
            Self::Outside => f.write_str("point outside reference element"),
            Self::Arithmetic(reason) => reason.fmt(f),
            Self::Budget(reason) => reason.fmt(f),
            Self::Allocation => f.write_str("geometry allocation failed"),
        }
    }
}

impl core::error::Error for GeometryError {}
