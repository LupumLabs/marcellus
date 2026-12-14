use super::Axis3;

/// Admitted integer layout, independent of floating geometry and storage policy.
#[derive(Debug, Clone)]
pub(super) struct Layout3 {
    shape: [usize; 3],
    cells: usize,
    faces: usize,
}

impl Layout3 {
    #[allow(clippy::question_mark)] // Pinned Aeneas requires explicit Option branches.
    pub(super) fn new(shape: [usize; 3]) -> Option<Self> {
        const MAX_EXACT_AXIS_COUNT: u128 = 1_u128 << 53;
        let [nx, ny, nz] = shape;
        if nx < 3
            || (nx as u128) > MAX_EXACT_AXIS_COUNT
            || ny < 3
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
        let Some(faces) = cells.checked_mul(3) else {
            return None;
        };
        Some(Self {
            shape,
            cells,
            faces,
        })
    }

    pub(super) fn shape(&self) -> [usize; 3] {
        self.shape
    }

    pub(super) fn cells(&self) -> usize {
        self.cells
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

    #[allow(clippy::question_mark)] // Pinned Aeneas requires explicit Option branches.
    pub(super) fn neighbor(&self, cell: usize, axis: Axis3, forward: bool) -> Option<usize> {
        let Some(mut coordinates) = self.coordinates(cell) else {
            return None;
        };
        let i = axis.index();
        coordinates[i] = if forward {
            if coordinates[i] + 1 == self.shape[i] {
                0
            } else {
                coordinates[i] + 1
            }
        } else if coordinates[i] == 0 {
            self.shape[i] - 1
        } else {
            coordinates[i] - 1
        };
        self.cell_index(coordinates)
    }

    pub(super) fn face_index(&self, cell: usize, axis: Axis3) -> Option<usize> {
        if cell < self.cells {
            Some(axis.index() * self.cells + cell)
        } else {
            None
        }
    }
}
