use crate::scaled::Scaled;

use super::grid::GridLimits;

mod layout;
pub(super) mod stencil;
pub(super) mod stress;
pub(super) mod stretching;

use layout::Layout3;

/// A component of a three-dimensional Cartesian grid.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Axis3 {
    X,
    Y,
    Z,
}

impl Axis3 {
    /// The component's position in a shape, length, or spacing array.
    pub fn index(self) -> usize {
        match self {
            Self::X => 0,
            Self::Y => 1,
            Self::Z => 2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum Grid3Error {
    #[error("invalid periodic Cartesian dimensions or overflowing cell/face count")]
    Dimensions,
    #[error("Cartesian cell count {requested} exceeds limit {limit}")]
    Cells { requested: usize, limit: usize },
    #[error("Cartesian face count {requested} exceeds limit {limit}")]
    Faces { requested: usize, limit: usize },
    #[error("invalid Cartesian domain length on {axis:?}")]
    Length { axis: Axis3 },
    #[error("unrepresentable Cartesian spacing on {axis:?}")]
    Spacing { axis: Axis3 },
    #[error("Cartesian cell volume is unrepresentable")]
    Volume,
}

/// A fully periodic uniform Cartesian grid with positive finite geometry.
///
/// Cells are ordered by `x + nx * (y + ny * z)`. Its positive faces are
/// ordered in three component blocks: all X faces, all Y faces, then all Z
/// faces, with each block following the cell order of its face's tail.
#[derive(Debug, Clone)]
pub struct Grid3 {
    layout: Layout3,
    lengths: [f64; 3],
    spacing: [f64; 3],
    volume: f64,
}

/// One positive-oriented face between distinct periodic cells.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Face3 {
    tail: usize,
    head: usize,
    axis: Axis3,
}

impl Face3 {
    pub fn tail(self) -> usize {
        self.tail
    }

    pub fn head(self) -> usize {
        self.head
    }

    pub fn axis(self) -> Axis3 {
        self.axis
    }
}

fn grid3_nonpositive_length(length: f64) -> bool {
    length <= 0.0
}

fn grid3_count_word(count: usize) -> f64 {
    count as f64
}

fn grid3_axis_spacing(axis: Axis3, length: f64, count: usize) -> Result<f64, Grid3Error> {
    if !length.is_finite() || grid3_nonpositive_length(length) {
        return Err(Grid3Error::Length { axis });
    }
    Scaled::new(length)
        .div(Scaled::new(grid3_count_word(count)))
        .round()
        .map_err(|_| Grid3Error::Spacing { axis })
}

fn grid3_geometry(shape: [usize; 3], lengths: [f64; 3]) -> Result<([f64; 3], f64), Grid3Error> {
    let [nx, ny, nz] = shape;
    let [lx, ly, lz] = lengths;
    let sx = grid3_axis_spacing(Axis3::X, lx, nx)?;
    let sy = grid3_axis_spacing(Axis3::Y, ly, ny)?;
    let sz = grid3_axis_spacing(Axis3::Z, lz, nz)?;
    let volume = Scaled::new(sx)
        .mul(Scaled::new(sy))
        .mul(Scaled::new(sz))
        .round()
        .map_err(|_| Grid3Error::Volume)?;
    Ok(([sx, sy, sz], volume))
}

impl Grid3 {
    /// Lengths are in metres. Every axis requires at least three cells.
    ///
    /// Axis counts must be at most 2^53 so their conversion to binary64 is
    /// exact. Cell and face counts are checked before geometry is admitted;
    /// `limits` bounds field storage and one complete face traversal.
    pub fn new(
        shape: [usize; 3],
        lengths: [f64; 3],
        limits: GridLimits,
    ) -> Result<Self, Grid3Error> {
        let layout = Layout3::new(shape).ok_or(Grid3Error::Dimensions)?;
        let cells = layout.cells();
        let faces = layout.face_count();
        if cells > limits.cells {
            return Err(Grid3Error::Cells {
                requested: cells,
                limit: limits.cells,
            });
        }
        if faces > limits.faces {
            return Err(Grid3Error::Faces {
                requested: faces,
                limit: limits.faces,
            });
        }
        let (spacing, volume) = grid3_geometry(shape, lengths)?;
        Ok(Self {
            layout,
            lengths,
            spacing,
            volume,
        })
    }

    pub fn shape(&self) -> [usize; 3] {
        self.layout.shape()
    }

    /// The original domain lengths supplied at construction.
    pub fn lengths(&self) -> [f64; 3] {
        self.lengths
    }

    pub fn spacing(&self) -> [f64; 3] {
        self.spacing
    }

    pub fn cells(&self) -> usize {
        self.layout.cells()
    }

    pub fn face_count(&self) -> usize {
        self.layout.face_count()
    }

    pub fn cell_volume(&self) -> f64 {
        self.volume
    }

    /// The cell at these coordinates, or `None` outside the domain.
    pub fn cell_index(&self, coordinates: [usize; 3]) -> Option<usize> {
        self.layout.cell_index(coordinates)
    }

    /// Coordinates of an admitted cell, or `None` for an invalid cell index.
    pub fn coordinates(&self, cell: usize) -> Option<[usize; 3]> {
        self.layout.coordinates(cell)
    }

    /// The adjacent cell in the chosen direction, wrapping across the seam.
    pub fn neighbor(&self, cell: usize, axis: Axis3, forward: bool) -> Option<usize> {
        self.layout.neighbor(cell, axis, forward)
    }

    pub(super) fn momentum_stencil(&self, face: usize) -> Option<stencil::MomentumStencil3> {
        stencil::MomentumStencil3::new(&self.layout, face)
    }

    pub(super) fn stress_velocity_pair(
        &self,
        cell: usize,
        component: Axis3,
        direction: Axis3,
        forward: bool,
    ) -> Option<stress::StressDifference3> {
        stress::velocity_pair(&self.layout, cell, component, direction, forward)
    }

    pub(super) fn stress_force_sites(&self, face: usize) -> Option<stress::StressForceSites3> {
        stress::force_sites(&self.layout, face)
    }

    pub(super) fn stretching_sites(
        &self,
        cell: usize,
        component: Axis3,
        direction: Axis3,
    ) -> Option<stretching::StretchingSites3> {
        stretching::stretching_sites(&self.layout, cell, component, direction)
    }

    /// Index of the cell's positive face in the chosen component block.
    pub fn face_index(&self, cell: usize, axis: Axis3) -> Option<usize> {
        self.layout.face_index(cell, axis)
    }

    /// All positive faces in X, Y, Z component blocks, with each seam once.
    pub fn faces(&self) -> impl ExactSizeIterator<Item = Face3> + DoubleEndedIterator + '_ {
        (0..self.face_count()).map(move |index| {
            let axis = [Axis3::X, Axis3::Y, Axis3::Z][index / self.cells()];
            let tail = index % self.cells();
            // The admitted face range contains exactly three complete cell blocks.
            let head = self.neighbor(tail, axis, true).unwrap();
            Face3 { tail, head, axis }
        })
    }

    /// The center of a cell, or `None` for an invalid cell index.
    ///
    /// Coordinates use fractions of the original lengths, which keeps them
    /// finite even when a rounded spacing multiplied by a count would overflow.
    pub fn cell_center(&self, cell: usize) -> Option<[f64; 3]> {
        let coordinates = self.coordinates(cell)?;
        Some(std::array::from_fn(|i| {
            self.lengths[i] * ((coordinates[i] as f64 + 0.5) / self.shape()[i] as f64)
        }))
    }

    /// The center of a cell's positive face, or `None` for an invalid cell.
    ///
    /// The seam's representative coordinate on its normal axis is the original
    /// domain length, rather than zero; its head cell still wraps to coordinate
    /// zero. Tangential coordinates are those of the tail cell's center.
    pub fn face_center(&self, cell: usize, axis: Axis3) -> Option<[f64; 3]> {
        let coordinates = self.coordinates(cell)?;
        let mut center = self.cell_center(cell)?;
        let i = axis.index();
        center[i] = if coordinates[i] + 1 == self.shape()[i] {
            self.lengths[i]
        } else {
            self.lengths[i] * ((coordinates[i] + 1) as f64 / self.shape()[i] as f64)
        };
        Some(center)
    }
}
