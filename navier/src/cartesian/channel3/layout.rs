use super::super::Axis3;

/// Compact channel incidence, independent of floating geometry and storage.
///
/// X/Z faces have one sample per cell. Y faces contain only the interior
/// samples; prescribed zero exterior normal velocities are not stored.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ChannelLayout3 {
    shape: [usize; 3],
    cells: usize,
    normal_faces: usize,
    faces: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct ChannelFace3 {
    axis: Axis3,
    tail: usize,
    head: usize,
}

/// Multiple of the wall-normal viscous rate at one separately tagged wall.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WallCoefficient3 {
    One,
    Two,
}

impl ChannelFace3 {
    pub(super) fn axis(self) -> Axis3 {
        self.axis
    }

    pub(super) fn tail(self) -> usize {
        self.tail
    }

    pub(super) fn head(self) -> usize {
        self.head
    }
}

impl ChannelLayout3 {
    #[allow(clippy::question_mark)] // Pinned Aeneas requires explicit Option branches.
    pub(super) fn new(shape: [usize; 3]) -> Option<Self> {
        const MAX_EXACT_AXIS_COUNT: u128 = 1_u128 << 53;
        let [nx, ny, nz] = shape;
        if nx < 3
            || (nx as u128) > MAX_EXACT_AXIS_COUNT
            || ny < 1
            || (ny as u128) > MAX_EXACT_AXIS_COUNT
            || nz < 3
            || (nz as u128) > MAX_EXACT_AXIS_COUNT
        {
            return None;
        }
        let Some(xy) = nx.checked_mul(ny) else {
            return None;
        };
        let Some(cells) = xy.checked_mul(nz) else {
            return None;
        };
        let Some(xv) = nx.checked_mul(ny - 1) else {
            return None;
        };
        let Some(normal_faces) = xv.checked_mul(nz) else {
            return None;
        };
        let Some(xy_faces) = cells.checked_add(normal_faces) else {
            return None;
        };
        let Some(faces) = xy_faces.checked_add(cells) else {
            return None;
        };
        Some(Self {
            shape,
            cells,
            normal_faces,
            faces,
        })
    }

    pub(super) fn shape(&self) -> [usize; 3] {
        self.shape
    }

    pub(super) fn cells(&self) -> usize {
        self.cells
    }

    pub(super) fn normal_faces(&self) -> usize {
        self.normal_faces
    }

    pub(super) fn face_count(&self) -> usize {
        self.faces
    }

    pub(super) fn cell_index(&self, coordinates: [usize; 3]) -> Option<usize> {
        let [x, y, z] = coordinates;
        let [nx, ny, nz] = self.shape;
        if x >= nx || y >= ny || z >= nz {
            return None;
        }
        Some(x + nx * (y + ny * z))
    }

    pub(super) fn coordinates(&self, cell: usize) -> Option<[usize; 3]> {
        if cell >= self.cells {
            return None;
        }
        let yz = cell / self.shape[0];
        Some([cell % self.shape[0], yz % self.shape[1], yz / self.shape[1]])
    }

    /// Positive face with this tail cell; a Y face at the upper wall is absent.
    #[allow(clippy::question_mark)] // Keep source codec calls explicit for Aeneas.
    pub(super) fn face_index(&self, tail: usize, axis: Axis3) -> Option<usize> {
        let Some([x, y, z]) = self.coordinates(tail) else {
            return None;
        };
        match axis {
            Axis3::X => Some(tail),
            Axis3::Y => {
                if y + 1 == self.shape[1] {
                    None
                } else {
                    Some(self.cells + x + self.shape[0] * (y + (self.shape[1] - 1) * z))
                }
            }
            Axis3::Z => Some(self.cells + self.normal_faces + tail),
        }
    }

    /// Refuse before decoding the possibly empty normal-face block.
    #[allow(clippy::question_mark)] // Keep source codec calls explicit for Aeneas.
    pub(super) fn face(&self, face: usize) -> Option<ChannelFace3> {
        if face >= self.faces {
            return None;
        }
        let [nx, ny, nz] = self.shape;
        if face < self.cells {
            let Some([x, y, z]) = self.coordinates(face) else {
                return None;
            };
            let next_x = if x + 1 == nx { 0 } else { x + 1 };
            let Some(head) = self.cell_index([next_x, y, z]) else {
                return None;
            };
            Some(ChannelFace3 {
                axis: Axis3::X,
                tail: face,
                head,
            })
        } else if face < self.cells + self.normal_faces {
            // This branch is empty when ny=1: its row divisor is then unused.
            let local = face - self.cells;
            let yz = local / nx;
            let x = local % nx;
            let y = yz % (ny - 1);
            let z = yz / (ny - 1);
            let Some(tail) = self.cell_index([x, y, z]) else {
                return None;
            };
            Some(ChannelFace3 {
                axis: Axis3::Y,
                tail,
                head: tail + nx,
            })
        } else {
            let tail = face - self.cells - self.normal_faces;
            let Some([x, y, z]) = self.coordinates(tail) else {
                return None;
            };
            let next_z = if z + 1 == nz { 0 } else { z + 1 };
            let Some(head) = self.cell_index([x, y, next_z]) else {
                return None;
            };
            Some(ChannelFace3 {
                axis: Axis3::Z,
                tail,
                head,
            })
        }
    }

    /// Adjacent same-component sample, with periodic X/Z and closed Y rows.
    #[allow(clippy::question_mark)] // Keep all source codec calls explicit for Aeneas.
    pub(super) fn component_neighbor(
        &self,
        face: usize,
        axis: Axis3,
        forward: bool,
    ) -> Option<usize> {
        let Some(decoded) = self.face(face) else {
            return None;
        };
        let Some(mut coordinates) = self.coordinates(decoded.tail) else {
            return None;
        };
        let direction = axis.index();
        let rows = if decoded.axis == Axis3::Y {
            self.shape[1] - 1
        } else {
            self.shape[1]
        };
        if axis == Axis3::Y {
            if forward {
                if coordinates[1] + 1 == rows {
                    return None;
                }
                coordinates[1] += 1;
            } else {
                if coordinates[1] == 0 {
                    return None;
                }
                coordinates[1] -= 1;
            }
        } else if forward {
            coordinates[direction] = if coordinates[direction] + 1 == self.shape[direction] {
                0
            } else {
                coordinates[direction] + 1
            };
        } else {
            coordinates[direction] = if coordinates[direction] == 0 {
                self.shape[direction] - 1
            } else {
                coordinates[direction] - 1
            };
        }
        let Some(tail) = self.cell_index(coordinates) else {
            return None;
        };
        self.face_index(tail, decoded.axis)
    }

    /// Lower and upper calls remain independent even when their rows coincide.
    #[allow(clippy::question_mark)] // Keep all source codec calls explicit for Aeneas.
    pub(super) fn wall(&self, face: usize, lower: bool) -> Option<WallCoefficient3> {
        let Some(decoded) = self.face(face) else {
            return None;
        };
        let Some([_, y, _]) = self.coordinates(decoded.tail) else {
            return None;
        };
        let rows = if decoded.axis == Axis3::Y {
            self.shape[1] - 1
        } else {
            self.shape[1]
        };
        if (lower && y == 0) || (!lower && y + 1 == rows) {
            Some(if decoded.axis == Axis3::Y {
                WallCoefficient3::One
            } else {
                WallCoefficient3::Two
            })
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests;
