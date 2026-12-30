#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Axis {
    X,
    Y,
}

impl Axis {
    /// Position of this axis in per-axis arrays: X is 0, Y is 1.
    pub fn index(self) -> usize {
        match self {
            Self::X => 0,
            Self::Y => 1,
        }
    }
}

/// The two opposing domain boundaries on one axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Boundary {
    Periodic,
    Insulated,
}

/// Admission bounds for field storage and one complete face traversal.
#[derive(Debug, Clone, Copy)]
pub struct GridLimits {
    pub cells: usize,
    pub faces: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum GridError {
    #[error("invalid Cartesian dimensions or overflowing cell/face count")]
    Dimensions,
    #[error("Cartesian cell count {requested} exceeds limit {limit}")]
    Cells { requested: usize, limit: usize },
    #[error("Cartesian face count {requested} exceeds limit {limit}")]
    Faces { requested: usize, limit: usize },
    #[error("invalid or unrepresentable Cartesian spacing on {axis:?}")]
    Spacing { axis: Axis },
    #[error("Cartesian cell area is unrepresentable")]
    Area,
}

/// Uniform rectangles, ordered by `y * nx + x`, with positive finite geometry.
#[derive(Debug, Clone)]
pub struct Grid2 {
    shape: [usize; 2],
    spacing: [f64; 2],
    boundary: [Boundary; 2],
    cells: usize,
    faces: usize,
    area: f64,
}

/// One oriented face between distinct cells of the grid that produced it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Face {
    tail: usize,
    head: usize,
    axis: Axis,
}

impl Face {
    pub fn tail(self) -> usize {
        self.tail
    }

    pub fn head(self) -> usize {
        self.head
    }

    pub fn axis(self) -> Axis {
        self.axis
    }
}

impl Grid2 {
    /// Lengths are in metres; amounts and fluxes are per metre of omitted depth.
    /// Periodic axes need three cells; insulated axes may have one.
    pub fn new(
        shape: [usize; 2],
        lengths: [f64; 2],
        boundary: [Boundary; 2],
        limits: GridLimits,
    ) -> Result<Self, GridError> {
        for (&count, &kind) in shape.iter().zip(&boundary) {
            if count < if kind == Boundary::Periodic { 3 } else { 1 }
                || (count as u128) > (1_u128 << 53)
            {
                return Err(GridError::Dimensions);
            }
        }
        let cells = shape[0]
            .checked_mul(shape[1])
            .ok_or(GridError::Dimensions)?;
        if cells > limits.cells {
            return Err(GridError::Cells {
                requested: cells,
                limit: limits.cells,
            });
        }
        let spans = core::array::from_fn::<_, 2, _>(|i| {
            shape[i] - usize::from(boundary[i] == Boundary::Insulated)
        });
        let faces = spans[0]
            .checked_mul(shape[1])
            .and_then(|x| {
                spans[1]
                    .checked_mul(shape[0])
                    .and_then(|y| x.checked_add(y))
            })
            .ok_or(GridError::Dimensions)?;
        if faces > limits.faces {
            return Err(GridError::Faces {
                requested: faces,
                limit: limits.faces,
            });
        }
        let mut spacing = [0.0; 2];
        for axis in [Axis::X, Axis::Y] {
            let i = axis.index();
            spacing[i] = lengths[i] / shape[i] as f64;
            if !spacing[i].is_finite() || spacing[i] <= 0.0 {
                return Err(GridError::Spacing { axis });
            }
        }
        // One correctly rounded product, refused if it overflows or rounds to zero.
        let area = spacing[0] * spacing[1];
        if !area.is_finite() || area == 0.0 {
            return Err(GridError::Area);
        }
        Ok(Self {
            shape,
            spacing,
            boundary,
            cells,
            faces,
            area,
        })
    }

    pub fn shape(&self) -> [usize; 2] {
        self.shape
    }

    pub fn spacing(&self) -> [f64; 2] {
        self.spacing
    }

    pub fn boundaries(&self) -> [Boundary; 2] {
        self.boundary
    }

    pub fn cells(&self) -> usize {
        self.cells
    }

    pub fn face_count(&self) -> usize {
        self.faces
    }

    pub fn cell_area(&self) -> f64 {
        self.area
    }

    /// Each cell contributes its positive-x face, then its positive-y face.
    /// Periodic seams occur once; insulated exterior faces are absent.
    pub fn faces(&self) -> impl Iterator<Item = Face> + '_ {
        (0..self.cells).flat_map(move |tail| {
            [Axis::X, Axis::Y].into_iter().filter_map(move |axis| {
                let (i, coordinate, stride) = match axis {
                    Axis::X => (0, tail % self.shape[0], 1),
                    Axis::Y => (1, tail / self.shape[0], self.shape[0]),
                };
                let head = if coordinate + 1 < self.shape[i] {
                    tail + stride
                } else if self.boundary[i] == Boundary::Periodic {
                    tail - coordinate * stride
                } else {
                    return None;
                };
                Some(Face { tail, head, axis })
            })
        })
    }
}
