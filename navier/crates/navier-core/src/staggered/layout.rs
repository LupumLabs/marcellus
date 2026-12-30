use core::{array::from_fn, ops::Range};

mod geometry;

#[cfg(test)]
mod tests;

/// The range of a single layer. Empty for the last of all numbers, which no layer has.
pub(super) fn one(layer: usize) -> Range<usize> {
    layer..layer.saturating_add(1)
}

/// What happens at one impermeable wall of an axis.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Boundary<const D: usize> {
    /// No-slip wall sliding in its own plane at this velocity (normal component zero).
    NoSlip([f64; D]),
    /// Stress-free (free-slip / symmetry) wall: zero normal velocity and zero tangential
    /// shear stress.
    FreeSlip,
}

/// What bounds one axis.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Ends<const D: usize> {
    /// The last cell borders the first.
    Periodic,
    /// Two no-slip walls and the velocity of each. A wall slides in its own
    /// plane: its velocity along the axis is zero.
    Walls { lower: [f64; D], upper: [f64; D] },
    /// Two impermeable walls whose lower and upper boundaries may independently be
    /// no-slip or free-slip.
    Mixed {
        lower: Boundary<D>,
        upper: Boundary<D>,
    },
}

impl<const D: usize> Ends<D> {
    /// Returns `[lower, upper]` wall boundaries, or `None` if periodic.
    pub fn boundaries(self) -> Option<[Boundary<D>; 2]> {
        match self {
            Self::Periodic => None,
            Self::Walls { lower, upper } => {
                Some([Boundary::NoSlip(lower), Boundary::NoSlip(upper)])
            }
            Self::Mixed { lower, upper } => Some([lower, upper]),
        }
    }
}

/// One of the two walls across an axis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Wall {
    /// Where the axis starts.
    Lower,
    /// Where it ends.
    Upper,
}

/// Why a [`Layout`] was refused. Axes count from zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum LayoutError {
    #[error("axis {axis} has {cells} cells; it needs at least 3")]
    Cells { axis: usize, cells: usize },
    #[error("the length of axis {axis} is not finite and positive")]
    Length { axis: usize },
    #[error("the spacing of axis {axis} has no normal inverse square")]
    Spacing { axis: usize },
    #[error("a wall of axis {axis} has a velocity that is not finite and tangential")]
    Wall { axis: usize },
    #[error("axis {axis} is out of range for {dimensions} dimensions")]
    Axis { axis: usize, dimensions: usize },
    #[error("the {wall:?} wall of axis {axis} is not a no-slip wall")]
    NotNoSlipWall { axis: usize, wall: Wall },
    #[error("the cell volume is not a normal number")]
    Volume,
    #[error("one padded component exceeds isize::MAX bytes")]
    Size,
}

/// A uniform grid of `D` axes, 2 or 3: cell counts, spacing and ends.
///
/// Every field carries the layout it was made for, and operators refuse to
/// combine fields whose layouts differ in any part.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Layout<const D: usize> {
    cells: [usize; D],
    spacing: [f64; D],
    ends: [Ends<D>; D],
}

impl<const D: usize> Layout<D> {
    /// `lengths` are those of the whole domain. Each axis needs three cells, so
    /// that the two neighbours of a cell are distinct.
    pub fn new(
        cells: [usize; D],
        lengths: [f64; D],
        ends: [Ends<D>; D],
    ) -> Result<Self, LayoutError> {
        const { assert!(D == 2 || D == 3, "a layout has 2 or 3 axes") }
        for axis in 0..D {
            if cells[axis] < 3 {
                let cells = cells[axis];
                return Err(LayoutError::Cells { axis, cells });
            }
            if !(lengths[axis].is_finite() && lengths[axis] > 0.0) {
                return Err(LayoutError::Length { axis });
            }
            if let Some(bounds) = ends[axis].boundaries() {
                let valid = |bound: Boundary<D>| match bound {
                    Boundary::NoSlip(wall) => {
                        wall[axis] == 0.0 && wall.iter().all(|w| w.is_finite())
                    }
                    Boundary::FreeSlip => true,
                };
                if !bounds.into_iter().all(valid) {
                    return Err(LayoutError::Wall { axis });
                }
            }
        }
        let spacing = from_fn(|axis| lengths[axis] / cells[axis] as f64);
        let layout = Self {
            cells,
            spacing,
            ends,
        };
        // Normal, not only nonzero: a subnormal weight would lose its digits.
        let inverse = layout.inverse_spacing();
        if let Some(axis) = (0..D).find(|&b| !(inverse[b] * inverse[b]).is_normal()) {
            return Err(LayoutError::Spacing { axis });
        }
        if !layout.cell_volume().is_normal() {
            return Err(LayoutError::Volume);
        }
        if !geometry::fits(&cells, isize::MAX as usize / size_of::<f64>()) {
            return Err(LayoutError::Size);
        }
        Ok(layout)
    }

    pub fn cells(&self) -> [usize; D] {
        self.cells
    }

    pub fn spacing(&self) -> [f64; D] {
        self.spacing
    }

    pub fn ends(&self) -> [Ends<D>; D] {
        self.ends
    }

    /// Returns a copy of this layout with the tangential velocity of one no-slip wall
    /// updated, preserving grid dimensions, spacing, and wall topology.
    ///
    /// Refuses out-of-range axes, periodic axes, free-slip walls, or non-finite /
    /// non-tangential velocities.
    pub fn with_wall_velocity(
        mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<Self, LayoutError> {
        if axis >= D {
            return Err(LayoutError::Axis {
                axis,
                dimensions: D,
            });
        }
        let slot = match &mut self.ends[axis] {
            Ends::Periodic => return Err(LayoutError::NotNoSlipWall { axis, wall }),
            Ends::Walls { lower, upper } => match wall {
                Wall::Lower => lower,
                Wall::Upper => upper,
            },
            Ends::Mixed { lower, upper } => {
                let target = match wall {
                    Wall::Lower => lower,
                    Wall::Upper => upper,
                };
                match target {
                    Boundary::NoSlip(slot) => slot,
                    Boundary::FreeSlip => return Err(LayoutError::NotNoSlipWall { axis, wall }),
                }
            }
        };
        if velocity[axis] != 0.0 || !velocity.iter().all(|w| w.is_finite()) {
            return Err(LayoutError::Wall { axis });
        }
        *slot = velocity;
        Ok(self)
    }

    /// The volume of one cell; an area in two dimensions.
    pub fn cell_volume(&self) -> f64 {
        self.spacing.iter().product()
    }

    /// The point where component `axis` of index `index` sits. An index equal to
    /// the cell count gives the upper wall, up to rounding.
    ///
    /// # Panics
    ///
    /// If `axis` is not below `D`.
    pub fn face_position(&self, axis: usize, index: [usize; D]) -> [f64; D] {
        let mut position = self.cell_position(index);
        position[axis] = index[axis] as f64 * self.spacing[axis];
        position
    }

    pub fn cell_position(&self, index: [usize; D]) -> [f64; D] {
        from_fn(|b| (index[b] as f64 + 0.5) * self.spacing[b])
    }

    /// `4 nu sum 1/h^2`: no mode decays faster under viscosity `nu`. A
    /// checkerboard decays at this rate if every axis is periodic with an even
    /// number of cells.
    pub fn viscous_rate(&self, nu: f64) -> f64 {
        // Scaled before the sum, which alone could overflow.
        let rates = self.inverse_spacing().map(|g| nu * (g * g));
        4.0 * rates.iter().sum::<f64>()
    }

    pub(super) fn inverse_spacing(&self) -> [f64; D] {
        self.spacing.map(|h| 1.0 / h)
    }

    /// Entries of one padded block.
    pub(super) fn padded_len(&self) -> usize {
        geometry::span(&self.cells, 0)
    }

    /// Steps between neighbours along each axis of a padded block.
    pub(super) fn strides(&self) -> [usize; D] {
        from_fn(|b| geometry::span(&self.cells, b + 1))
    }

    /// The entries of some layers across the first axis in a padded block, their ghosts
    /// along the other axes included. There are none past the last layer.
    pub(super) fn padded_layers(&self, layers: &Range<usize>) -> Range<usize> {
        let (n, stride) = (self.cells[0], self.strides()[0]);
        let start = layers.start.min(n);
        let end = layers.end.clamp(start, n);
        (start + 1) * stride..(end + 1) * stride
    }

    /// Splits the layers across the first axis into runs of `thickness`. The last may be
    /// shorter.
    pub(super) fn layers(&self, thickness: usize) -> impl Iterator<Item = Range<usize>> + use<D> {
        let (n, thickness) = (self.cells[0], thickness.max(1));
        (0..n)
            .step_by(thickness)
            .map(move |start| start..n.min(start.saturating_add(thickness)))
    }

    /// The entry of `index` in a padded block.
    pub(super) fn padded(&self, index: [usize; D]) -> usize {
        geometry::offset(&self.cells, &index, true)
    }

    /// The index of an entry of a padded block that is no ghost.
    pub(super) fn index(&self, padded: usize) -> [usize; D] {
        let strides = self.strides();
        from_fn(|b| geometry::coordinate(padded, strides[b], self.cells[b]))
    }

    /// The entry of `index` in a block without ghosts.
    pub(super) fn dense(&self, index: [usize; D]) -> usize {
        geometry::offset(&self.cells, &index, false)
    }

    pub(super) fn contains(&self, index: [usize; D]) -> bool {
        geometry::contains(&self.cells, &index)
    }

    /// The first index of component `axis` that moves: a wall face does not.
    pub(super) fn first_moving(&self, axis: usize) -> [usize; D] {
        from_fn(|b| usize::from(b == axis && self.ends[b] != Ends::Periodic))
    }

    /// The first index of each row from `first` on, in lexicographic order.
    pub(super) fn rows(&self, first: [usize; D]) -> impl Iterator<Item = [usize; D]> + use<D> {
        self.rows_in(first, 0..self.cells[0])
    }

    /// Those of [`Layout::rows`] that lie in some layers across the first axis. There are
    /// none past the last.
    pub(super) fn rows_in(
        &self,
        mut first: [usize; D],
        layers: Range<usize>,
    ) -> impl Iterator<Item = [usize; D]> + use<D> {
        first[0] = first[0].max(layers.start);
        let mut cells = self.cells;
        cells[0] = cells[0].min(layers.end);
        let mut next = (first[0] < cells[0]).then_some(first);
        core::iter::from_fn(move || {
            let row = next?;
            let mut after = row;
            next = (0..D - 1).rev().find_map(|b| {
                after[b] += 1;
                let carries = after[b] == cells[b];
                if carries {
                    after[b] = first[b];
                }
                (!carries).then_some(after)
            });
            Some(row)
        })
    }

    /// Whether this row of a padded block holds data, not ghosts alone.
    pub(super) fn holds_data(&self, mut row: usize) -> bool {
        self.cells[..D - 1].iter().rev().all(|&n| {
            let index = row % (n + 2);
            row /= n + 2;
            (1..=n).contains(&index)
        })
    }
}
