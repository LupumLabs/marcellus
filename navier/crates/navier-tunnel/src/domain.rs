use std::collections::VecDeque;

use crate::{Error, Face, Grid};

const INLET: u8 = 1 << 6;
pub(crate) const OUTLET: u8 = 1 << 7;
pub(crate) const OUTLET_CONDUCTANCE: i8 = 2;
const NEIGHBORS: u8 = INLET - 1;

pub(crate) enum FaceConnection {
    Shared(usize),
    Inlet,
    Outlet,
    Sealed,
}

impl FaceConnection {
    pub(crate) fn baseline(&self, face: Face) -> i8 {
        match self {
            Self::Shared(_) | Self::Inlet | Self::Outlet => face.uniform_flow(),
            Self::Sealed => 0,
        }
    }
}

/// The tunnel and its stationary voxel obstacles.
///
/// A fluid cell is active when it connects to the outlet by a chain of shared
/// faces. Enclosed, unoccupied cells have no forced motion and are excluded from
/// the solve and from sampling.
#[derive(Debug)]
pub struct Domain {
    pub(crate) grid: Grid,
    solid: Vec<bool>,
    /// The lower six bits admit neighbors. The upper bits denote open end faces.
    /// A zero stencil denotes a solid voxel or a sealed cavity.
    pub(crate) stencils: Vec<u8>,
}

impl Domain {
    /// Takes an X-fast occupancy mask with `true` for solid voxels.
    ///
    /// The inlet and outlet planes must be fully open. At least one path must
    /// connect both planes using fluid cells that share faces.
    pub fn new(grid: Grid, solid: Vec<bool>) -> Result<Self, Error> {
        if solid.len() != grid.cell_count() {
            return Err(Error::WrongMaskLength {
                expected: grid.cell_count(),
                actual: solid.len(),
            });
        }
        let nx = grid.dimensions()[0];
        if solid.chunks_exact(nx).any(|row| row[0] || row[nx - 1]) {
            return Err(Error::BlockedOpening);
        }

        let mut stencils = vec![0; grid.cell_count()];
        // Start from one outlet cell. The entire open plane shares faces, so
        // this reaches every connected component that can carry through flow.
        stencils[nx - 1] = OUTLET;
        let mut queue = VecDeque::from([nx - 1]);
        while let Some(index) = queue.pop_front() {
            let cell = grid.cell_at_index(index);
            if cell[0] == nx - 1 {
                stencils[index] |= OUTLET;
            } else if cell[0] == 0 {
                stencils[index] |= INLET;
            }
            for face in Face::ALL {
                if !grid.has_neighbor(cell, face) {
                    continue;
                }
                let neighbor = grid.neighbor_index(index, face);
                if solid[neighbor] {
                    continue;
                }
                stencils[index] |= face.bit();
                if stencils[neighbor] == 0 {
                    stencils[neighbor] = face.opposite().bit();
                    queue.push_back(neighbor);
                }
            }
        }
        if stencils[0] == 0 {
            return Err(Error::DisconnectedInlet);
        }
        Ok(Self {
            grid,
            solid,
            stencils,
        })
    }

    pub fn grid(&self) -> Grid {
        self.grid
    }

    pub fn solid_mask(&self) -> &[bool] {
        &self.solid
    }

    pub fn is_fluid(&self, cell: [usize; 3]) -> bool {
        self.fluid_index(cell).is_some()
    }

    /// Certifies a straight step by checking the box of all cell indices
    /// between its endpoints. Conservative near solid corners, where it can
    /// reject a step that could pass on a different or shorter segment.
    pub fn segment_is_fluid(&self, start_m: [f64; 3], end_m: [f64; 3]) -> bool {
        let (Some(start), Some(end)) = (self.grid.cell_at_m(start_m), self.grid.cell_at_m(end_m))
        else {
            return false;
        };
        let first: [usize; 3] = core::array::from_fn(|axis| start[axis].min(end[axis]));
        let last: [usize; 3] = core::array::from_fn(|axis| start[axis].max(end[axis]));
        for z in first[2]..=last[2] {
            for y in first[1]..=last[1] {
                for x in first[0]..=last[0] {
                    if !self.is_fluid([x, y, z]) {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub(crate) fn fluid_index(&self, cell: [usize; 3]) -> Option<usize> {
        self.grid
            .index(cell)
            .filter(|&index| self.stencils[index] != 0)
    }

    pub(crate) fn face_connection(&self, index: usize, face: Face) -> FaceConnection {
        let stencil = self.stencils[index];
        if stencil & face.bit() != 0 {
            FaceConnection::Shared(self.grid.neighbor_index(index, face))
        } else {
            match face {
                Face::XMin if stencil & INLET != 0 => FaceConnection::Inlet,
                Face::XMax if stencil & OUTLET != 0 => FaceConnection::Outlet,
                _ => FaceConnection::Sealed,
            }
        }
    }

    pub(crate) fn normalized_face_velocity(
        &self,
        correction: &[f64],
        index: usize,
        face: Face,
    ) -> f64 {
        let connection = self.face_connection(index, face);
        let base = f64::from(connection.baseline(face));
        match connection {
            FaceConnection::Shared(neighbor) => base + (correction[neighbor] - correction[index]),
            FaceConnection::Outlet => base - f64::from(OUTLET_CONDUCTANCE) * correction[index],
            FaceConnection::Inlet | FaceConnection::Sealed => base,
        }
    }

    pub(crate) fn inlet_face_count(&self) -> usize {
        self.grid.cell_count() / self.grid.dimensions()[0]
    }

    pub(crate) fn relative_outlet_change(&self, correction: &[f64]) -> f64 {
        let nx = self.grid.dimensions()[0];
        let correction_sum: f64 = correction[nx - 1..].iter().step_by(nx).sum();
        -f64::from(OUTLET_CONDUCTANCE) * correction_sum / self.inlet_face_count() as f64
    }
}

pub(crate) fn inverse_diagonal(stencil: u8) -> f64 {
    const INVERSES: [f64; 9] = [
        0.0,
        1.0,
        0.5,
        1.0 / 3.0,
        0.25,
        0.2,
        1.0 / 6.0,
        1.0 / 7.0,
        0.125,
    ];
    let diagonal = (stencil & NEIGHBORS).count_ones()
        + OUTLET_CONDUCTANCE as u32 * u32::from(stencil & OUTLET != 0);
    INVERSES[diagonal as usize]
}
