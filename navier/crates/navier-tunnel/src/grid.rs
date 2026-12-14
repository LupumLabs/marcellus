pub(crate) mod precision;

use crate::Error;

use precision::{Compensated, rounding::round_sum};

/// Maximum number of cells in the fixed-resolution tunnel.
pub const MAX_CELLS: usize = 1 << 22;

/// Face of a voxel in the tunnel frame, with +X downstream and +Z up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Face {
    XMin,
    XMax,
    YMin,
    YMax,
    ZMin,
    ZMax,
}

impl Face {
    pub(crate) const ALL: [Self; 6] = [
        Self::XMin,
        Self::XMax,
        Self::YMin,
        Self::YMax,
        Self::ZMin,
        Self::ZMax,
    ];
    pub(crate) const PAIRS: [[Self; 2]; 3] = [
        [Self::XMin, Self::XMax],
        [Self::YMin, Self::YMax],
        [Self::ZMin, Self::ZMax],
    ];

    pub(crate) const fn bit(self) -> u8 {
        1 << self as u8
    }

    pub(crate) const fn uniform_flow(self) -> i8 {
        match self {
            Self::XMin => -1,
            Self::XMax => 1,
            _ => 0,
        }
    }

    pub(crate) const fn opposite(self) -> Self {
        Self::ALL[self as usize ^ 1]
    }

    const fn axis(self) -> usize {
        self as usize / 2
    }

    const fn positive(self) -> bool {
        self as usize % 2 == 1
    }
}

/// A uniform grid of cubic cells. Indices are zero based, with X varying fastest.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Grid {
    origin_m: [f64; 3],
    dimensions: [usize; 3],
    cell_size_m: f64,
    upper_m: [f64; 3],
    cell_count: usize,
    strides: [usize; 3],
}

impl Grid {
    /// Constructs the grid from its lower corner and cell edge length in metres.
    ///
    /// At least two X cells are needed for distinct inlet and outlet planes.
    /// World coordinates must have sufficient precision to distinguish cell
    /// centres from their faces.
    pub fn new(
        origin_m: [f64; 3],
        dimensions: [usize; 3],
        cell_size_m: f64,
    ) -> Result<Self, Error> {
        let [nx, ny, nz] = dimensions;
        let face_area = cell_size_m * cell_size_m;
        if nx < 2
            || ny == 0
            || nz == 0
            || cell_size_m <= 0.0
            || !face_area.is_finite()
            || face_area == 0.0
        {
            return Err(Error::InvalidGrid);
        }
        let xy_cells = nx.checked_mul(ny).ok_or(Error::TooManyCells)?;
        let cell_count = xy_cells.checked_mul(nz).ok_or(Error::TooManyCells)?;
        if cell_count > MAX_CELLS {
            return Err(Error::TooManyCells);
        }
        let mut upper_m = [0.0; 3];
        for axis in 0..3 {
            let lower = origin_m[axis];
            let upper = (dimensions[axis] as f64).mul_add(cell_size_m, lower);
            if !lower.is_finite()
                || !upper.is_finite()
                || lower + 0.25 * cell_size_m == lower
                || upper - 0.25 * cell_size_m == upper
            {
                return Err(Error::InvalidGrid);
            }
            upper_m[axis] = upper;
        }
        Ok(Self {
            origin_m,
            dimensions,
            cell_size_m,
            upper_m,
            cell_count,
            strides: [1, nx, xy_cells],
        })
    }

    pub fn origin_m(self) -> [f64; 3] {
        self.origin_m
    }

    /// Rounded world coordinates of the nominal upper faces.
    pub fn upper_m(self) -> [f64; 3] {
        self.upper_m
    }

    pub fn dimensions(self) -> [usize; 3] {
        self.dimensions
    }

    pub fn cell_size_m(self) -> f64 {
        self.cell_size_m
    }

    pub fn cell_count(self) -> usize {
        self.cell_count
    }

    /// Returns the flat occupancy index of an in-bounds cell.
    pub fn index(self, cell: [usize; 3]) -> Option<usize> {
        let [x, y, z] = cell;
        let [nx, ny, nz] = self.dimensions;
        (x < nx && y < ny && z < nz).then(|| x + nx * y + self.strides[2] * z)
    }

    pub fn cell_center_m(self, cell: [usize; 3]) -> Option<[f64; 3]> {
        self.index(cell)?;
        Some(core::array::from_fn(|axis| {
            self.origin_m[axis] + (cell[axis] as f64 + 0.5) * self.cell_size_m
        }))
    }

    /// Uses nominal half-open grid bounds in each coordinate. A rounded
    /// [`Self::upper_m`] coordinate belongs to the last cell if it lies below the
    /// nominal upper face.
    pub fn cell_at_m(self, position_m: [f64; 3]) -> Option<[usize; 3]> {
        self.cell_and_offsets_m(position_m).map(|(cell, _)| cell)
    }

    pub(crate) fn cell_and_offsets_m(
        self,
        position_m: [f64; 3],
    ) -> Option<([usize; 3], [Compensated; 3])> {
        let mut cell = [0; 3];
        let mut offsets_m = [Compensated::ZERO; 3];
        for axis in 0..3 {
            let p = position_m[axis];
            if !(self.origin_m[axis]..=self.upper_m[axis]).contains(&p) {
                return None;
            }
            let offset_m = self.offset_m(axis, p);
            let count = self.dimensions[axis];
            let mut index = ((offset_m.rounded() / self.cell_size_m) as usize).min(count - 1);
            // Verify against nominal faces, including when the rounded
            // upper bound is strictly inside the last cell.
            let bounds = self.cell_axis(index);
            if offset_m < bounds.lower_m {
                index = index.checked_sub(1)?;
            } else if offset_m >= bounds.upper_m {
                index += 1;
            }
            if index >= count {
                return None;
            }
            cell[axis] = index;
            offsets_m[axis] = offset_m;
        }
        Some((cell, offsets_m))
    }

    pub(crate) fn offset_m(self, axis: usize, coordinate_m: f64) -> Compensated {
        Compensated::sum(coordinate_m, -self.origin_m[axis])
    }

    pub(crate) fn world_m(self, axis: usize, offset_m: Compensated, fine_m: Compensated) -> f64 {
        round_sum(
            [self.origin_m[axis], offset_m.rounded(), offset_m.residual()],
            [fine_m.rounded(), fine_m.residual()],
        )
    }

    pub(crate) fn plane_offset_m(self, plane: usize) -> Compensated {
        Compensated::product(self.cell_size_m, plane as f64)
    }

    pub(crate) fn cell_axis(self, index: usize) -> CellAxis {
        CellAxis {
            lower_m: self.plane_offset_m(index),
            upper_m: self.plane_offset_m(index + 1),
            size_m: self.cell_size_m,
        }
    }

    pub(crate) fn cell_at_index(self, index: usize) -> [usize; 3] {
        [
            index % self.dimensions[0],
            index / self.dimensions[0] % self.dimensions[1],
            index / self.strides[2],
        ]
    }

    pub(crate) fn has_neighbor(self, cell: [usize; 3], face: Face) -> bool {
        let axis = face.axis();
        if face.positive() {
            cell[axis] + 1 < self.dimensions[axis]
        } else {
            cell[axis] > 0
        }
    }

    /// Only valid after the corresponding neighbor has been admitted.
    pub(crate) fn neighbor_index(self, index: usize, face: Face) -> usize {
        let stride = self.strides[face.axis()];
        if face.positive() {
            index + stride
        } else {
            index - stride
        }
    }
}

/// Opposing nominal grid planes, in metres relative to the grid origin.
#[derive(Clone, Copy)]
pub(crate) struct CellAxis {
    pub(crate) lower_m: Compensated,
    pub(crate) upper_m: Compensated,
    pub(crate) size_m: f64,
}

impl CellAxis {
    pub(crate) fn distances_to_faces_m(self, offset_m: Compensated) -> [Compensated; 2] {
        // Compute both distances directly. Taking 1 minus the other weight
        // would lose tiny nonzero distances at the upper face.
        [self.upper_m.minus(offset_m), offset_m.minus(self.lower_m)]
    }
}
