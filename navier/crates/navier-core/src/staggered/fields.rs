use alloc::{collections::TryReserveError, vec::Vec};
use core::{array::from_fn, mem::take, ops::Range};

use super::{Boundary, Layout, LayoutError, Wall, stencil};

/// The fields given to an operator have different layouts. Nothing was written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("the fields belong to different layouts")]
pub struct LayoutMismatch;

/// One value per face and component, with no promise about the ghosts.
///
/// On a walled axis the lower wall's faces have entries at index zero, which
/// [`Faces::close`] sets to zero. The upper wall's faces have none.
#[derive(Debug, Clone)]
pub struct Faces<const D: usize> {
    layout: Layout<D>,
    blocks: [Vec<f64>; D],
}

/// One value per cell, in lexicographic order, last axis contiguous.
#[derive(Debug, Clone)]
pub struct Cells<const D: usize> {
    layout: Layout<D>,
    values: Vec<f64>,
}

/// Faces whose ghosts and wall faces are current.
///
/// Made by [`Faces::close`] and changed by [`Velocity::update`], which closes
/// the faces again.
#[derive(Debug, Clone)]
pub struct Velocity<const D: usize>(Faces<D>);

/// Some layers of [`Faces`] across the first axis, to write: all of them, or those of
/// one of several threads.
#[derive(Debug)]
pub struct FacesPart<'a, const D: usize> {
    layout: Layout<D>,
    layers: Range<usize>,
    /// Those layers of each padded block.
    blocks: [&'a mut [f64]; D],
}

/// Some layers of [`Cells`] across the first axis, to write, as [`FacesPart`].
#[derive(Debug)]
pub struct CellsPart<'a, const D: usize> {
    layout: Layout<D>,
    layers: Range<usize>,
    values: &'a mut [f64],
}

/// Owned storage for a contiguous range of layers of [`Cells`], reusable across steps.
#[derive(Debug, Clone)]
pub struct CellsSlab<const D: usize> {
    layout: Layout<D>,
    layers: Range<usize>,
    values: Vec<f64>,
}

/// Owned storage for a contiguous range of layers of [`Faces`], reusable across steps.
#[derive(Debug, Clone)]
pub struct FacesSlab<const D: usize> {
    layout: Layout<D>,
    layers: Range<usize>,
    blocks: [Vec<f64>; D],
}

impl<const D: usize> Faces<D> {
    pub fn zeros(layout: &Layout<D>) -> Result<Self, TryReserveError> {
        let mut blocks = from_fn(|_| Vec::new());
        for block in &mut blocks {
            *block = zeros(layout.padded_len())?;
        }
        Ok(Self {
            layout: *layout,
            blocks,
        })
    }

    /// Calls `value(axis, position)` on every face that moves, in row order.
    /// Wall faces are zero.
    pub fn sample(
        layout: &Layout<D>,
        value: impl FnMut(usize, [f64; D]) -> f64,
    ) -> Result<Self, TryReserveError> {
        let mut faces = Self::zeros(layout)?;
        faces.resample(value);
        Ok(faces)
    }

    /// Overwrites every moving face by calling `value(axis, position)` in row order,
    /// leaving wall faces and ghosts zero, without allocating.
    pub fn resample(&mut self, mut value: impl FnMut(usize, [f64; D]) -> f64) {
        let layout = self.layout;
        for (axis, block) in self.blocks.iter_mut().enumerate() {
            block.fill(0.0);
            for mut index in layout.rows(layout.first_moving(axis)) {
                for last in index[D - 1]..layout.cells()[D - 1] {
                    index[D - 1] = last;
                    block[layout.padded(index)] = value(axis, layout.face_position(axis, index));
                }
            }
        }
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// Updates one no-slip wall's tangential velocity in this field's layout without
    /// reallocating. Does not refresh ghosts; see [`Velocity::set_wall_velocity`].
    pub fn set_wall_velocity(
        &mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<(), LayoutError> {
        self.layout = self.layout.with_wall_velocity(axis, wall, velocity)?;
        Ok(())
    }

    /// Component `axis` at `index`, or `None` outside the grid.
    pub fn get(&self, axis: usize, index: [usize; D]) -> Option<f64> {
        let block = self.blocks.get(axis)?;
        self.layout
            .contains(index)
            .then(|| block[self.layout.padded(index)])
    }

    /// Every row of values with its component, in the order reductions use.
    pub fn rows(&self) -> impl Iterator<Item = (usize, &[f64])> {
        self.rows_in(0..self.layout.cells()[0])
    }

    /// Moving faces in the order [`Faces::sample`] visits them. A row along
    /// a walled normal starts one face later, after the fixed lower face.
    pub fn moving_rows(&self) -> impl Iterator<Item = (usize, &[f64])> {
        let layout = &self.layout;
        self.blocks
            .iter()
            .enumerate()
            .flat_map(move |(axis, block)| {
                let first = layout.first_moving(axis);
                let width = layout.cells()[D - 1] - first[D - 1];
                layout.rows(first).map(move |index| {
                    let start = layout.padded(index);
                    (axis, &block[start..start + width])
                })
            })
    }

    /// Those of [`Faces::rows`] in some layers across the first axis. There are none past
    /// the last.
    pub fn rows_in(&self, layers: Range<usize>) -> impl Iterator<Item = (usize, &[f64])> {
        let (layout, n) = (&self.layout, self.layout.cells()[D - 1]);
        let places = layout.padded_layers(&layers);
        let first = places.start / (n + 2);
        let blocks = self.blocks.iter().enumerate();
        blocks.flat_map(move |(axis, block)| {
            let rows = block[places.clone()].chunks_exact(n + 2).enumerate();
            rows.filter(move |&(row, _)| layout.holds_data(first + row))
                .map(move |(_, row)| (axis, &row[1..=n]))
        })
    }

    /// The rows of [`Faces::rows`], to write.
    pub fn rows_mut(&mut self) -> impl Iterator<Item = (usize, &mut [f64])> {
        let (layout, n) = (&self.layout, self.layout.cells()[D - 1]);
        self.blocks
            .iter_mut()
            .enumerate()
            .flat_map(move |(axis, block)| {
                let rows = block.chunks_exact_mut(n + 2).enumerate();
                rows.filter(|&(row, _)| layout.holds_data(row))
                    .map(move |(_, row)| (axis, &mut row[1..=n]))
            })
    }

    /// Splits the faces into parts of `thickness` layers. The last may be thinner.
    pub fn parts_mut(&mut self, thickness: usize) -> impl Iterator<Item = FacesPart<'_, D>> {
        let layout = self.layout;
        let all = layout.padded_layers(&(0..layout.cells()[0]));
        let mut rest = self.blocks.each_mut().map(|block| &mut block[all.clone()]);
        layout.layers(thickness).map(move |layers| {
            let len = layout.padded_layers(&layers).len();
            FacesPart {
                layout,
                layers,
                blocks: rest.each_mut().map(|rest| split_off(rest, len)),
            }
        })
    }

    /// Writes the ghosts and sets every wall-normal face to zero, whatever it
    /// held.
    ///
    /// A tangential ghost behind a no-slip wall is `2 w - u`, so the wall velocity `w`
    /// is met half a cell outside the first face. Behind a free-slip wall it is `u`,
    /// enforcing zero tangential shear stress.
    pub fn close(mut self) -> Velocity<D> {
        self.write_ends();
        Velocity(self)
    }

    fn write_ends(&mut self) {
        let (cells, strides) = (self.layout.cells(), self.layout.strides());
        for (axis, block) in self.blocks.iter_mut().enumerate() {
            // Each axis covers the ghosts of the ones before it, corners included.
            // Ghosts beside a face that lies in a wall depend on this order, and
            // no kernel reads them.
            for (b, ends) in self.layout.ends().into_iter().enumerate() {
                let (n, s) = (cells[b], strides[b]);
                for slab in block.chunks_exact_mut((n + 2) * s) {
                    for x in 0..s {
                        let (first, last) = (slab[s + x], slab[n * s + x]);
                        let (below, above) = match ends.boundaries() {
                            None => (last, first),
                            Some(_) if b == axis => {
                                slab[s + x] = 0.0;
                                (0.0, 0.0)
                            }
                            Some([lower, upper]) => {
                                let held = |bound: Boundary<D>| match bound {
                                    Boundary::NoSlip(wall) => Some(wall[axis]),
                                    Boundary::FreeSlip => None,
                                };
                                (
                                    stencil::ghost(first, held(lower)),
                                    stencil::ghost(last, held(upper)),
                                )
                            }
                        };
                        slab[x] = below;
                        slab[(n + 1) * s + x] = above;
                    }
                }
            }
        }
    }

    pub(super) fn blocks(&self) -> &[Vec<f64>; D] {
        &self.blocks
    }

    pub(super) fn blocks_mut(&mut self) -> &mut [Vec<f64>; D] {
        &mut self.blocks
    }
}

impl<const D: usize> Velocity<D> {
    pub fn faces(&self) -> &Faces<D> {
        &self.0
    }

    /// Lets `change` write the faces, then closes them again, also if it panics.
    pub fn update<R>(&mut self, change: impl FnOnce(&mut Faces<D>) -> R) -> R {
        struct Close<'a, const D: usize>(&'a mut Faces<D>);
        impl<const D: usize> Drop for Close<'_, D> {
            fn drop(&mut self) {
                self.0.write_ends();
            }
        }
        let open = Close(&mut self.0);
        change(open.0)
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.0.layout
    }

    /// Updates one no-slip wall's tangential velocity in place and refreshes all ghost
    /// layers without allocating. Leaves the velocity unchanged on error.
    pub fn set_wall_velocity(
        &mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<(), LayoutError> {
        self.0.set_wall_velocity(axis, wall, velocity)?;
        self.0.write_ends();
        Ok(())
    }
}

impl<const D: usize> Cells<D> {
    pub fn zeros(layout: &Layout<D>) -> Result<Self, TryReserveError> {
        let values = zeros(layout.cells().iter().product())?;
        Ok(Self {
            layout: *layout,
            values,
        })
    }

    /// Calls `value(position)` on every cell in order.
    pub fn sample(
        layout: &Layout<D>,
        value: impl FnMut([f64; D]) -> f64,
    ) -> Result<Self, TryReserveError> {
        let mut cells = Self::zeros(layout)?;
        cells.resample(value);
        Ok(cells)
    }

    /// Replaces every cell in the same order as [`Cells::sample`], without allocating.
    pub fn resample(&mut self, mut value: impl FnMut([f64; D]) -> f64) {
        let n = self.layout.cells()[D - 1];
        for (mut index, row) in self
            .layout
            .rows([0; D])
            .zip(self.values.chunks_exact_mut(n))
        {
            for (last, cell) in row.iter_mut().enumerate() {
                index[D - 1] = last;
                *cell = value(self.layout.cell_position(index));
            }
        }
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// Updates one no-slip wall's tangential velocity in this field's layout without
    /// reallocating.
    pub fn set_wall_velocity(
        &mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<(), LayoutError> {
        self.layout = self.layout.with_wall_velocity(axis, wall, velocity)?;
        Ok(())
    }

    /// The value at `index`, or `None` outside the grid.
    pub fn get(&self, index: [usize; D]) -> Option<f64> {
        self.layout
            .contains(index)
            .then(|| self.values[self.layout.dense(index)])
    }

    pub fn values(&self) -> &[f64] {
        &self.values
    }

    pub fn values_mut(&mut self) -> &mut [f64] {
        &mut self.values
    }

    /// Splits the cells into parts of `thickness` layers. The last may be thinner.
    pub fn parts_mut(&mut self, thickness: usize) -> impl Iterator<Item = CellsPart<'_, D>> {
        let layout = self.layout;
        let beside: usize = layout.cells()[1..].iter().product();
        let mut rest = self.values.as_mut_slice();
        layout.layers(thickness).map(move |layers| CellsPart {
            layout,
            values: split_off(&mut rest, layers.len() * beside),
            layers,
        })
    }
}

impl<const D: usize> FacesPart<'_, D> {
    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// The indices along the first axis.
    pub fn layers(&self) -> Range<usize> {
        self.layers.clone()
    }

    /// The rows of [`Faces::rows_in`] for these layers.
    pub fn rows(&self) -> impl Iterator<Item = (usize, &[f64])> {
        let (layout, n) = (&self.layout, self.layout.cells()[D - 1]);
        let first = self.start() / (n + 2);
        let blocks = self.blocks.iter().enumerate();
        blocks.flat_map(move |(axis, block)| {
            let rows = block.chunks_exact(n + 2).enumerate();
            rows.filter(move |&(row, _)| layout.holds_data(first + row))
                .map(move |(_, row)| (axis, &row[1..=n]))
        })
    }

    /// Those rows, to write.
    pub fn rows_mut(&mut self) -> impl Iterator<Item = (usize, &mut [f64])> {
        let (layout, n) = (&self.layout, self.layout.cells()[D - 1]);
        let first = self.start() / (n + 2);
        let blocks = self.blocks.iter_mut().enumerate();
        blocks.flat_map(move |(axis, block)| {
            let rows = block.chunks_exact_mut(n + 2).enumerate();
            rows.filter(move |&(row, _)| layout.holds_data(first + row))
                .map(move |(_, row)| (axis, &mut row[1..=n]))
        })
    }

    /// The place in a padded block where these layers start.
    pub(super) fn start(&self) -> usize {
        self.layout.padded_layers(&self.layers).start
    }

    /// These layers of each component.
    pub(super) fn blocks_mut(&mut self) -> impl Iterator<Item = &mut [f64]> {
        self.blocks.iter_mut().map(|block| &mut **block)
    }
}

impl<const D: usize> CellsPart<'_, D> {
    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// The indices along the first axis.
    pub fn layers(&self) -> Range<usize> {
        self.layers.clone()
    }

    pub fn values_mut(&mut self) -> &mut [f64] {
        self.values
    }
}

impl<const D: usize> CellsSlab<D> {
    /// Allocates zeroed storage for `layers` across the first axis, clamped to the layout.
    pub fn zeros(layout: &Layout<D>, layers: Range<usize>) -> Result<Self, TryReserveError> {
        let n = layout.cells()[0];
        let start = layers.start.min(n);
        let end = layers.end.clamp(start, n);
        let beside: usize = layout.cells()[1..].iter().product();
        Ok(Self {
            layout: *layout,
            layers: start..end,
            values: zeros((end - start) * beside)?,
        })
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// Updates one no-slip wall's tangential velocity in this slab's layout without
    /// reallocating.
    pub fn set_wall_velocity(
        &mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<(), LayoutError> {
        self.layout = self.layout.with_wall_velocity(axis, wall, velocity)?;
        Ok(())
    }

    pub fn layers(&self) -> Range<usize> {
        self.layers.clone()
    }

    pub fn values(&self) -> &[f64] {
        &self.values
    }

    pub fn values_mut(&mut self) -> &mut [f64] {
        &mut self.values
    }

    /// Borrows this slab as a [`CellsPart`] for its own layers.
    pub fn as_part_mut(&mut self) -> CellsPart<'_, D> {
        CellsPart {
            layout: self.layout,
            layers: self.layers.clone(),
            values: &mut self.values,
        }
    }

    /// Borrows this slab's storage as a [`CellsPart`] for any clamped `layers` run that
    /// fits within its allocated length, or `None` if more layers are requested.
    pub fn as_part_for_mut(&mut self, layers: Range<usize>) -> Option<CellsPart<'_, D>> {
        let n = self.layout.cells()[0];
        let start = layers.start.min(n);
        let end = layers.end.clamp(start, n);
        let beside: usize = self.layout.cells()[1..].iter().product();
        let len = (end - start) * beside;
        let values = self.values.get_mut(..len)?;
        Some(CellsPart {
            layout: self.layout,
            layers: start..end,
            values,
        })
    }

    /// Copies these layers into `dest`.
    pub fn copy_into(&self, dest: &mut Cells<D>) -> Result<(), LayoutMismatch> {
        matched(&self.layout, &dest.layout)?;
        let beside: usize = self.layout.cells()[1..].iter().product();
        let start = self.layers.start * beside;
        let end = self.layers.end * beside;
        dest.values[start..end].copy_from_slice(&self.values);
        Ok(())
    }
}

impl<const D: usize> FacesSlab<D> {
    /// Allocates zeroed storage for `layers` across the first axis, clamped to the layout.
    pub fn zeros(layout: &Layout<D>, layers: Range<usize>) -> Result<Self, TryReserveError> {
        let n = layout.cells()[0];
        let start = layers.start.min(n);
        let end = layers.end.clamp(start, n);
        let layers = start..end;
        let len = layout.padded_layers(&layers).len();
        let mut blocks = from_fn(|_| Vec::new());
        for block in &mut blocks {
            *block = zeros(len)?;
        }
        Ok(Self {
            layout: *layout,
            layers,
            blocks,
        })
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// Updates one no-slip wall's tangential velocity in this slab's layout without
    /// reallocating.
    pub fn set_wall_velocity(
        &mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<(), LayoutError> {
        self.layout = self.layout.with_wall_velocity(axis, wall, velocity)?;
        Ok(())
    }

    pub fn layers(&self) -> Range<usize> {
        self.layers.clone()
    }

    /// The interior rows of these layers, matching [`Faces::rows_in`].
    pub fn rows(&self) -> impl Iterator<Item = (usize, &[f64])> {
        let (layout, n) = (&self.layout, self.layout.cells()[D - 1]);
        let first = layout.padded_layers(&self.layers).start / (n + 2);
        let blocks = self.blocks.iter().enumerate();
        blocks.flat_map(move |(axis, block)| {
            let rows = block.chunks_exact(n + 2).enumerate();
            rows.filter(move |&(row, _)| layout.holds_data(first + row))
                .map(move |(_, row)| (axis, &row[1..=n]))
        })
    }

    /// Borrows this slab as a [`FacesPart`] for its own layers.
    pub fn as_part_mut(&mut self) -> FacesPart<'_, D> {
        FacesPart {
            layout: self.layout,
            layers: self.layers.clone(),
            blocks: self.blocks.each_mut().map(Vec::as_mut_slice),
        }
    }

    /// Copies these layers into `dest`.
    pub fn copy_into(&self, dest: &mut Faces<D>) -> Result<(), LayoutMismatch> {
        matched(&self.layout, &dest.layout)?;
        let places = self.layout.padded_layers(&self.layers);
        for (src, dst) in self.blocks.iter().zip(&mut dest.blocks) {
            dst[places.clone()].copy_from_slice(src);
        }
        Ok(())
    }
}

impl<'a, const D: usize> From<&'a mut Faces<D>> for FacesPart<'a, D> {
    fn from(faces: &'a mut Faces<D>) -> Self {
        let layout = faces.layout;
        let layers = 0..layout.cells()[0];
        let places = layout.padded_layers(&layers);
        Self {
            layout,
            layers,
            blocks: (faces.blocks.each_mut()).map(|block| &mut block[places.clone()]),
        }
    }
}

impl<'a, const D: usize> From<&'a mut Cells<D>> for CellsPart<'a, D> {
    fn from(cells: &'a mut Cells<D>) -> Self {
        Self {
            layout: cells.layout,
            layers: 0..cells.layout.cells()[0],
            values: &mut cells.values,
        }
    }
}

/// To write one part several times.
impl<'a, const D: usize> From<&'a mut FacesPart<'_, D>> for FacesPart<'a, D> {
    fn from(part: &'a mut FacesPart<'_, D>) -> Self {
        Self {
            layout: part.layout,
            layers: part.layers.clone(),
            blocks: part.blocks.each_mut().map(|block| &mut **block),
        }
    }
}

/// To write one part several times.
impl<'a, const D: usize> From<&'a mut CellsPart<'_, D>> for CellsPart<'a, D> {
    fn from(part: &'a mut CellsPart<'_, D>) -> Self {
        Self {
            layout: part.layout,
            layers: part.layers.clone(),
            values: &mut *part.values,
        }
    }
}

/// Takes the first `len` entries off `rest`.
fn split_off<'a>(rest: &mut &'a mut [f64], len: usize) -> &'a mut [f64] {
    let (part, after) = take(rest).split_at_mut(len);
    *rest = after;
    part
}

pub(super) fn zeros(len: usize) -> Result<Vec<f64>, TryReserveError> {
    let mut values = Vec::new();
    values.try_reserve_exact(len)?;
    values.resize(len, 0.0);
    Ok(values)
}

pub(super) fn matched<const D: usize>(
    one: &Layout<D>,
    other: &Layout<D>,
) -> Result<(), LayoutMismatch> {
    if one == other {
        Ok(())
    } else {
        Err(LayoutMismatch)
    }
}
