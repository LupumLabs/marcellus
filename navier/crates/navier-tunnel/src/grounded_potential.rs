use core::fmt;

use crate::domain::{FaceConnection, OUTLET_CONDUCTANCE};
use crate::{Domain, Face, Grid};

use row_words::{RowColumn, row_is_balanced};

mod row_words;

/// A nonnegative numerator or denominator in four little-endian base-2⁶⁴ limbs.
pub type GroundedNumerator = [u64; 4];

/// A signed face numerator. The magnitude uses five little-endian limbs for
/// widened scaling. Every checked face numerator fits in the first four limbs.
/// A zero numerator has a nonnegative sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroundedSignedNumerator {
    negative: bool,
    magnitude: [u64; 5],
}

impl GroundedSignedNumerator {
    pub fn is_negative(self) -> bool {
        self.negative
    }

    pub fn magnitude(self) -> [u64; 5] {
        self.magnitude
    }
}

/// The occupancy and grounded numerator at one grid cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroundedVoxel {
    Solid,
    Enclosed,
    Active(GroundedNumerator),
}

/// Candidate for the outlet-grounded field with unit inlet forcing.
///
/// Each active numerator divided by the common denominator is the
/// dimensionless grounded potential
/// `(outlet_reference_potential - cell_potential) / (inlet_speed * cell_width)`.
/// Velocity is the gradient of the physical velocity potential, which is
/// measured in square metres per second. `inlet_speed` is the positive
/// prescribed +X speed in metres per second, and `cell_width` is the grid's
/// cell size in metres.
#[derive(Clone, Copy)]
pub struct GroundedPotentialWitness<'a> {
    pub dimensions: [usize; 3],
    /// Common positive denominator of all active numerators.
    pub denominator: GroundedNumerator,
    /// One entry per cell in the X-fast order of [`Grid::index`].
    pub voxels: &'a [GroundedVoxel],
}

impl fmt::Debug for GroundedPotentialWitness<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GroundedPotentialWitness")
            .field("dimensions", &self.dimensions)
            .field("denominator", &self.denominator)
            .field("voxel_count", &self.voxels.len())
            .finish()
    }
}

/// Failure to establish an exact grounded field or extract a shared face.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroundedPotentialError {
    WrongDimensions,
    WrongVoxelCount { expected: usize, actual: usize },
    ZeroDenominator,
    MaskMismatch { cell: [usize; 3] },
    MissingPotential { cell: [usize; 3] },
    InactivePotential { cell: [usize; 3] },
    UnbalancedRow { cell: [usize; 3] },
    NotSharedFace { cell: [usize; 3], face: Face },
}

impl fmt::Display for GroundedPotentialError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::WrongDimensions => write!(f, "witness dimensions differ from the domain"),
            Self::WrongVoxelCount { expected, actual } => {
                write!(f, "expected {expected} witness voxels, received {actual}")
            }
            Self::ZeroDenominator => write!(f, "the grounded denominator must be positive"),
            Self::MaskMismatch { cell } => write!(f, "occupancy differs at {cell:?}"),
            Self::MissingPotential { cell } => write!(f, "active cell {cell:?} has no potential"),
            Self::InactivePotential { cell } => {
                write!(f, "inactive cell {cell:?} has a potential")
            }
            Self::UnbalancedRow { cell } => write!(f, "grounded row at {cell:?} is unbalanced"),
            Self::NotSharedFace { cell, face } => {
                write!(f, "{face:?} of {cell:?} is not shared by active cells")
            }
        }
    }
}

impl std::error::Error for GroundedPotentialError {}

/// Exact grounded solution borrowed together with the domain it was checked on.
pub struct GroundedPotential<'a> {
    domain: &'a Domain,
    witness: GroundedPotentialWitness<'a>,
}

impl fmt::Debug for GroundedPotential<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GroundedPotential")
            .field("grid", &self.domain.grid())
            .field("denominator", &self.witness.denominator)
            .field("voxel_count", &self.witness.voxels.len())
            .finish()
    }
}

/// Checks every original finite-volume row on the outlet-connected active set.
///
/// Each row is `(degree + 2*outlet) * numerator = inlet * denominator +
/// sum(neighbor numerators)`. Inlet and outlet indicators and shared faces come
/// from the domain. The witness also describes the complete solid and enclosed
/// mask, which must match the domain exactly.
pub fn replay_grounded_potential<'a>(
    domain: &'a Domain,
    witness: GroundedPotentialWitness<'a>,
) -> Result<GroundedPotential<'a>, GroundedPotentialError> {
    if witness.dimensions != domain.grid.dimensions() {
        return Err(GroundedPotentialError::WrongDimensions);
    }
    if witness.voxels.len() != domain.grid.cell_count() {
        return Err(GroundedPotentialError::WrongVoxelCount {
            expected: domain.grid.cell_count(),
            actual: witness.voxels.len(),
        });
    }
    if witness.denominator == [0; 4] {
        return Err(GroundedPotentialError::ZeroDenominator);
    }

    for (index, &voxel) in witness.voxels.iter().enumerate() {
        let solid = domain.solid_mask()[index];
        let active = domain.stencils[index] != 0;
        match (solid, active, voxel) {
            (true, false, GroundedVoxel::Solid)
            | (false, false, GroundedVoxel::Enclosed)
            | (false, true, GroundedVoxel::Active(_)) => {}
            (false, true, GroundedVoxel::Enclosed) => {
                return Err(GroundedPotentialError::MissingPotential {
                    cell: domain.grid.cell_at_index(index),
                });
            }
            (false, false, GroundedVoxel::Active(_)) => {
                return Err(GroundedPotentialError::InactivePotential {
                    cell: domain.grid.cell_at_index(index),
                });
            }
            _ => {
                return Err(GroundedPotentialError::MaskMismatch {
                    cell: domain.grid.cell_at_index(index),
                });
            }
        }
    }

    let potential = GroundedPotential { domain, witness };
    for (index, voxel) in witness.voxels.iter().enumerate() {
        if let GroundedVoxel::Active(center) = *voxel
            && !potential.row_is_balanced(index, center)
        {
            return Err(GroundedPotentialError::UnbalancedRow {
                cell: domain.grid.cell_at_index(index),
            });
        }
    }
    Ok(potential)
}

/// Exact flux data for the two cells sharing a complete voxel face.
///
/// The normal points from the first trace cell into the second. Each trace
/// uses its own outward face normals. A signed numerator divided by the
/// denominator gives the outward volume flux in units of
/// `inlet_speed * cell_width²`, or equivalently the outward normal velocity
/// in units of inlet speed. For a pair of opposing faces of either trace, let
/// `q_-` and `q_+` be their dimensionless outward fluxes in negative and
/// positive axis order. The normalized positive-axis velocity component
/// at signed distance `s` from the cell centre, measured in cell widths, is
/// `(q_+ - q_-)/2 + (q_+ + q_-)*s`. Multiply this component by the inlet
/// speed for dimensional velocity.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GroundedFace {
    grid: Grid,
    normal: Face,
    midpoint_half_cells: [usize; 3],
    denominator: GroundedNumerator,
    traces: [GroundedFaceTrace; 2],
}

impl GroundedFace {
    pub fn grid(&self) -> Grid {
        self.grid
    }

    pub fn normal(&self) -> Face {
        self.normal
    }

    /// Midpoint relative to the grid origin, in half-cell units.
    /// The face extends half a cell from this midpoint in both tangential axes.
    pub fn midpoint_half_cells(&self) -> [usize; 3] {
        self.midpoint_half_cells
    }

    pub fn denominator(&self) -> GroundedNumerator {
        self.denominator
    }

    /// Traces in order from the requested cell to the neighbour.
    pub fn traces(&self) -> &[GroundedFaceTrace; 2] {
        &self.traces
    }
}

/// All six exact outward fluxes for one side of a shared face.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroundedFaceTrace {
    cell: [usize; 3],
    outward: [GroundedSignedNumerator; 6],
}

impl GroundedFaceTrace {
    pub fn cell(&self) -> [usize; 3] {
        self.cell
    }

    /// Divide by the shared face's denominator for the normalized outward flux.
    pub fn outward_numerator(&self, face: Face) -> GroundedSignedNumerator {
        self.outward[face as usize]
    }
}

impl GroundedPotential<'_> {
    /// Extracts the full traces at the requested shared face of an active cell.
    pub fn face(
        &self,
        cell: [usize; 3],
        normal: Face,
    ) -> Result<GroundedFace, GroundedPotentialError> {
        let error = GroundedPotentialError::NotSharedFace { cell, face: normal };
        let center = self.domain.fluid_index(cell).ok_or(error)?;
        let FaceConnection::Shared(neighbor) = self.domain.face_connection(center, normal) else {
            return Err(error);
        };
        let grid = self.domain.grid;
        let other = grid.cell_at_index(neighbor);

        Ok(GroundedFace {
            grid,
            normal,
            midpoint_half_cells: core::array::from_fn(|axis| cell[axis] + other[axis] + 1),
            denominator: self.witness.denominator,
            traces: [self.trace(center, cell), self.trace(neighbor, other)],
        })
    }

    fn active_numerator(&self, index: usize) -> GroundedNumerator {
        // The complete inventory is checked before any rows or traces are read.
        let GroundedVoxel::Active(numerator) = self.witness.voxels[index] else {
            unreachable!("active domain index has a checked numerator");
        };
        numerator
    }

    fn row_is_balanced(&self, index: usize, center: GroundedNumerator) -> bool {
        let mut inlet = [0; 4];
        let mut diagonal = 0;
        let mut neighbors = [[0; 4]; 6];
        for face in Face::ALL {
            match self.domain.face_connection(index, face) {
                FaceConnection::Shared(neighbor) => {
                    diagonal += 1;
                    neighbors[face as usize] = self.active_numerator(neighbor);
                }
                FaceConnection::Inlet => inlet = self.witness.denominator,
                FaceConnection::Outlet => diagonal += OUTLET_CONDUCTANCE as u8,
                FaceConnection::Sealed => {}
            }
        }
        let [low, mid_low, mid_high, high] = core::array::from_fn(|limb| {
            let [x_min, x_max, y_min, y_max, z_min, z_max] = neighbors.map(|value| value[limb]);
            RowColumn {
                center: center[limb],
                inlet: inlet[limb],
                x_min,
                x_max,
                y_min,
                y_max,
                z_min,
                z_max,
            }
        });
        row_is_balanced(diagonal, low, mid_low, mid_high, high)
    }

    fn trace(&self, index: usize, cell: [usize; 3]) -> GroundedFaceTrace {
        let center = self.active_numerator(index);
        let outward = Face::ALL.map(|face| match self.domain.face_connection(index, face) {
            FaceConnection::Shared(neighbor) => {
                difference_numerators(center, self.active_numerator(neighbor))
            }
            FaceConnection::Inlet => GroundedSignedNumerator {
                negative: true,
                magnitude: scale_numerator(self.witness.denominator, 1),
            },
            FaceConnection::Outlet => GroundedSignedNumerator {
                negative: false,
                magnitude: scale_numerator(center, OUTLET_CONDUCTANCE as u8),
            },
            FaceConnection::Sealed => GroundedSignedNumerator {
                negative: false,
                magnitude: [0; 5],
            },
        });
        GroundedFaceTrace { cell, outward }
    }
}

fn scale_numerator(value: GroundedNumerator, factor: u8) -> [u64; 5] {
    let mut magnitude = [0; 5];
    let mut carry = 0;
    for (digit, limb) in magnitude.iter_mut().zip(value) {
        let scaled = u128::from(limb) * u128::from(factor) + carry;
        *digit = scaled as u64;
        carry = scaled >> 64;
    }
    magnitude[4] = carry as u64;
    magnitude
}

fn difference_numerators(
    left: GroundedNumerator,
    right: GroundedNumerator,
) -> GroundedSignedNumerator {
    let negative = left.iter().rev().cmp(right.iter().rev()).is_lt();
    let (greater, lesser) = if negative {
        (right, left)
    } else {
        (left, right)
    };
    let mut magnitude = [0; 5];
    let mut borrow = false;
    for ((digit, left), right) in magnitude.iter_mut().zip(greater).zip(lesser) {
        let (adjusted, from_difference) = left.overflowing_sub(right);
        let (difference, from_borrow) = adjusted.overflowing_sub(u64::from(borrow));
        *digit = difference;
        borrow = from_difference || from_borrow;
    }
    debug_assert!(!borrow);
    GroundedSignedNumerator {
        negative,
        magnitude,
    }
}
