use alloc::{collections::TryReserveError, vec::Vec};
use core::{array::from_fn, ops::Range};

use super::fields::{matched, zeros};
use super::stencil;
use super::sum::scaled_sum_product;
use super::{Ends, ExactSum, FacesPart, Layout, LayoutError, LayoutMismatch, Velocity, Wall};

/// A force `rate (velocity - u)` per unit mass on the fluid at some faces, each
/// with a rate in 1/s and a velocity of its own.
///
/// High rates inside a shape and none outside make a solid of it, by volume
/// penalization. Low ones make a porous medium.
#[derive(Debug, Clone, PartialEq)]
pub struct Drag<const D: usize> {
    layout: Layout<D>,
    /// The faces of each component in rising order. In all there is at least one.
    held: [Vec<Held>; D],
}

pub(super) mod kernel;

type Held = kernel::Held<f64>;

/// One held face inside [`MergedDrags`], preserving original drag order for deterministic
/// accumulation when multiple drags share a face.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct MergedEntry {
    pub(super) at: usize,
    order: usize,
    pub(super) rate: f64,
    pub(super) velocity: f64,
}

/// All held faces of a slice of [`Drag`]s merged into one sorted table per axis, enabling
/// O(faces + held) single-cursor traversal in [`push_exact`](super::push_exact) with zero
/// per-step allocation.
#[derive(Debug, Clone)]
pub struct MergedDrags<const D: usize> {
    layout: Layout<D>,
    held: [Vec<MergedEntry>; D],
}

impl<const D: usize> MergedDrags<D> {
    /// Fallibly builds a merged drag table for `drags` on `layout`.
    pub fn new(layout: &Layout<D>, drags: &[Drag<D>]) -> Result<Self, DragError> {
        for drag in drags {
            matched(layout, &drag.layout)?;
        }
        let mut held: [Vec<MergedEntry>; D] = from_fn(|_| Vec::new());
        for (axis, slot) in held.iter_mut().enumerate() {
            let count: usize = drags.iter().map(|d| d.held[axis].len()).sum();
            slot.try_reserve_exact(count)?;
            for (order, drag) in drags.iter().enumerate() {
                for &h in &drag.held[axis] {
                    slot.push(MergedEntry {
                        at: h.at,
                        order,
                        rate: h.rate,
                        velocity: h.velocity,
                    });
                }
            }
            // In-place unstable sort allocates nothing; `(at, order)` keeps original drag
            // order for faces held by more than one drag.
            slot.sort_unstable_by_key(|e| (e.at, e.order));
        }
        Ok(Self {
            layout: *layout,
            held,
        })
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// Updates one no-slip wall's tangential velocity in this table's layout without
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

    pub(super) fn held_in(&self, axis: usize, layers: &Range<usize>) -> &[MergedEntry] {
        let (held, places) = (&self.held[axis], self.layout.padded_layers(layers));
        let [start, end] =
            [places.start, places.end].map(|place| held.partition_point(|e| e.at < place));
        &held[start..end]
    }
}

/// One face of a [`Drag`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DragFace<const D: usize> {
    pub axis: usize,
    pub index: [usize; D],
    /// In 1/s, finite and above zero.
    pub rate: f64,
    /// In m/s, finite.
    pub velocity: f64,
}

/// Why a [`Drag`] could not be made.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum DragError {
    #[error("no face has a rate above zero")]
    Empty,
    #[error("more than {most} faces have a rate above zero")]
    Full { most: usize },
    #[error("a rate must be finite and not negative, not {rate} at some face of axis {axis}")]
    Rate { axis: usize, rate: f64 },
    #[error("a face of axis {axis} is listed with a rate of zero")]
    Idle { axis: usize },
    #[error("a velocity must be finite, not {velocity} at some face of axis {axis}")]
    Velocity { axis: usize, velocity: f64 },
    #[error("a face of axis {axis} does not exist, lies in a wall or is out of order")]
    Face { axis: usize },
    #[error(transparent)]
    Layout(#[from] LayoutMismatch),
    #[error("not enough memory for the rates")]
    Memory(#[from] TryReserveError),
}

impl<const D: usize> Drag<D> {
    /// Calls `rate(axis, position)` on every face that moves, in row order, and
    /// `velocity` with the same arguments where the rate is above zero.
    pub fn sample(
        layout: &Layout<D>,
        rate: impl FnMut(usize, [f64; D]) -> f64,
        velocity: impl FnMut(usize, [f64; D]) -> f64,
    ) -> Result<Self, DragError> {
        Self::sample_within(layout, usize::MAX, rate, velocity)
    }

    /// [`Drag::sample`], but refused at the first face beyond the `most` that it may hold.
    pub fn sample_within(
        layout: &Layout<D>,
        most: usize,
        mut rate: impl FnMut(usize, [f64; D]) -> f64,
        mut velocity: impl FnMut(usize, [f64; D]) -> f64,
    ) -> Result<Self, DragError> {
        let mut drag = Self::none(layout);
        let mut left = most;
        for axis in 0..D {
            for mut index in layout.rows(layout.first_moving(axis)) {
                for last in index[D - 1]..layout.cells()[D - 1] {
                    index[D - 1] = last;
                    let position = layout.face_position(axis, index);
                    let rate = rate(axis, position);
                    check_rate(axis, rate)?;
                    if rate > 0.0 {
                        left = left.checked_sub(1).ok_or(DragError::Full { most })?;
                        let velocity = velocity(axis, position);
                        drag.push(DragFace {
                            axis,
                            index,
                            rate,
                            velocity,
                        })?;
                    }
                }
            }
        }
        drag.checked()
    }

    /// From faces in the order of [`Drag::faces`].
    pub fn from_faces(
        layout: &Layout<D>,
        faces: impl IntoIterator<Item = DragFace<D>>,
    ) -> Result<Self, DragError> {
        let mut drag = Self::none(layout);
        for face in faces {
            drag.push(face)?;
        }
        drag.checked()
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// Updates one no-slip wall's tangential velocity in this drag's layout without
    /// reallocating. Moving-face topology is unchanged.
    pub fn set_wall_velocity(
        &mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<(), LayoutError> {
        self.layout = self.layout.with_wall_velocity(axis, wall, velocity)?;
        Ok(())
    }

    /// How many faces it holds, at least one.
    pub fn face_count(&self) -> usize {
        self.held.iter().map(Vec::len).sum()
    }

    /// Component by component, and by rising index in each.
    pub fn faces(&self) -> impl Iterator<Item = DragFace<D>> {
        self.held.iter().enumerate().flat_map(move |(axis, held)| {
            held.iter().map(move |held| DragFace {
                axis,
                index: self.layout.index(held.at),
                rate: held.rate,
                velocity: held.velocity,
            })
        })
    }

    /// The highest rate at any face, where those of all `drags` add up.
    pub fn highest_rate(drags: &[Self]) -> Result<f64, DragError> {
        let Some(first) = drags.first() else {
            return Ok(0.0);
        };
        for drag in drags {
            matched(&first.layout, &drag.layout)?;
        }
        let mut highest = 0.0_f64;
        for axis in 0..D {
            let mut total = zeros(first.layout.padded_len())?;
            for held in drags.iter().flat_map(|drag| &drag.held[axis]) {
                total[held.at] += held.rate;
                highest = highest.max(total[held.at]);
            }
        }
        Ok(highest)
    }

    /// The held faces of one component in some layers across the first axis.
    fn held_in(&self, axis: usize, layers: &Range<usize>) -> &[Held] {
        let (held, places) = (&self.held[axis], self.layout.padded_layers(layers));
        let [start, end] =
            [places.start, places.end].map(|place| held.partition_point(|held| held.at < place));
        &held[start..end]
    }

    /// Splits held faces of one component by the row they lie in.
    fn rows<'a>(&self, held: &'a [Held]) -> impl Iterator<Item = &'a [Held]> + use<'a, D> {
        let len = self.layout.cells()[D - 1] + 2;
        held.chunk_by(move |one, next| one.at / len == next.at / len)
    }

    fn none(layout: &Layout<D>) -> Self {
        Self {
            layout: *layout,
            held: from_fn(|_| Vec::new()),
        }
    }

    fn push(&mut self, face: DragFace<D>) -> Result<(), DragError> {
        let DragFace {
            axis,
            index,
            rate,
            velocity,
        } = face;
        let layout = &self.layout;
        let moves = |axis: usize| index[axis] > 0 || layout.ends()[axis] == Ends::Periodic;
        if !(axis < D && layout.contains(index) && moves(axis)) {
            return Err(DragError::Face { axis });
        }
        check_rate(axis, rate)?;
        if rate == 0.0 {
            return Err(DragError::Idle { axis });
        }
        if !velocity.is_finite() {
            return Err(DragError::Velocity { axis, velocity });
        }
        let at = layout.padded(index);
        let rises = self.held[axis].last().is_none_or(|last| last.at < at);
        if !rises || self.held[axis + 1..].iter().any(|held| !held.is_empty()) {
            return Err(DragError::Face { axis });
        }
        self.held[axis].try_reserve(1)?;
        self.held[axis].push(Held { at, rate, velocity });
        Ok(())
    }

    fn checked(self) -> Result<Self, DragError> {
        if self.held.iter().all(Vec::is_empty) {
            return Err(DragError::Empty);
        }
        Ok(self)
    }
}

/// Refuses what no face may have. Zero leaves a face free.
fn check_rate(axis: usize, rate: f64) -> Result<(), DragError> {
    if rate.is_finite() && rate >= 0.0 {
        Ok(())
    } else {
        Err(DragError::Rate { axis, rate })
    }
}

/// Adds the acceleration that `drag` gives the fluid.
pub fn add_drag<'a, const D: usize>(
    velocity: &Velocity<D>,
    drag: &Drag<D>,
    out: impl Into<FacesPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    let mut out = out.into();
    matched(velocity.layout(), out.layout())?;
    matched(velocity.layout(), drag.layout())?;
    let (layers, start) = (out.layers(), out.start());
    let blocks = velocity.faces().blocks().iter().zip(out.blocks_mut());
    for (a, (u, out)) in blocks.enumerate() {
        for held in drag.held_in(a, &layers) {
            out[held.at - start] += stencil::difference(held.rate, u[held.at], held.velocity);
        }
    }
    Ok(())
}

/// The places of the faces of component `axis` that `drag` holds, and four terms whose exact
/// sum is what [`add_drag`] rounds.
pub(super) fn pulls<const D: usize>(
    velocity: &Velocity<D>,
    drag: &Drag<D>,
    axis: usize,
) -> impl Iterator<Item = (usize, [f64; 4])> {
    let u = &velocity.faces().blocks()[axis];
    drag.held[axis].iter().map(|held| {
        (
            held.at,
            scaled_sum_product(held.rate, held.velocity, -u[held.at], false),
        )
    })
}

/// The highest magnitude along each axis of the acceleration that `drag` gives the
/// fluid. A nonfinite pull gives infinity on its axis.
pub fn highest_drag<const D: usize>(
    velocity: &Velocity<D>,
    drag: &Drag<D>,
) -> Result<[f64; D], LayoutMismatch> {
    matched(velocity.layout(), drag.layout())?;
    let blocks = velocity.faces().blocks();
    Ok(from_fn(|a| {
        f64::from_bits(kernel::highest_drag(
            &drag.held[a],
            &blocks[a],
            f64::to_bits,
        ))
    }))
}

/// The force of the fluid on what drags it, per unit density: the sum of
/// `V rate (u - velocity)` over the faces of each component, with `V` the cell
/// volume. Finite products are summed exactly and scaled before a single rounding.
/// The velocity difference itself need not fit in a `f64`.
pub fn drag_force<const D: usize>(
    velocity: &Velocity<D>,
    drag: &Drag<D>,
) -> Result<[f64; D], LayoutMismatch> {
    matched(velocity.layout(), drag.layout())?;
    let (blocks, volume) = (velocity.faces().blocks(), drag.layout.cell_volume());
    Ok(from_fn(|a| {
        let mut sum = ExactSum::ZERO;
        kernel::drag_force(&drag.held[a], &blocks[a], &mut |rate, speed| {
            sum.add_product(rate, speed);
        });
        sum.scaled_total(volume, 1.0)
    }))
}

/// Exact sum of `rate (target - u) u` on held faces in first-axis layers.
/// Merge disjoint parts in any order before applying the time and cell volume
/// with `sum.scaled_total(span, velocity.layout().cell_volume())`.
pub fn drag_power_in<const D: usize>(
    velocity: &Velocity<D>,
    drag: &Drag<D>,
    layers: Range<usize>,
) -> Result<ExactSum, LayoutMismatch> {
    matched(velocity.layout(), drag.layout())?;
    let mut sum = ExactSum::ZERO;
    for (axis, field) in velocity.faces().blocks().iter().enumerate() {
        let held = drag.held_in(axis, &layers);
        kernel::drag_power(held, field, &mut |rate, speed, u| {
            sum.add_scaled_product(rate, speed, u);
        });
    }
    Ok(sum)
}

/// The work of `drag` on the fluid if this velocity holds for a time `span`.
/// Finite inputs round once, after multiplying by the time and cell volume.
/// Never positive for a drag towards rest over a nonnegative span.
pub fn drag_work<const D: usize>(
    velocity: &Velocity<D>,
    drag: &Drag<D>,
    span: f64,
) -> Result<f64, LayoutMismatch> {
    let power = drag_power_in(velocity, drag, 0..usize::MAX)?;
    Ok(power.scaled_total(span, drag.layout.cell_volume()))
}

/// The layer and work per cell volume of each nonempty row of held faces,
/// in component and row order. Each row rounds separately after time scaling.
/// To reproduce [`drag_work`] across partitions use [`drag_power_in`].
pub fn drag_work_rows<const D: usize>(
    velocity: &Velocity<D>,
    drag: &Drag<D>,
    span: f64,
    layers: Range<usize>,
) -> Result<impl Iterator<Item = (usize, f64)>, LayoutMismatch> {
    matched(velocity.layout(), drag.layout())?;
    let (blocks, layout) = (velocity.faces().blocks(), &drag.layout);
    let stride = layout.strides()[0];
    Ok((0..D).flat_map(move |a| {
        let rows = drag.rows(drag.held_in(a, &layers));
        rows.map(move |row| {
            let mut sum = ExactSum::ZERO;
            let layer = kernel::drag_work_row(row, &blocks[a], stride, &mut |rate, speed, u| {
                sum.add_scaled_product(rate, speed, u);
            });
            (layer, sum.scaled_total(span, 1.0))
        })
    }))
}

/// Visits each row of held faces in `layers` across the first axis (component by
/// component, rows in order), yielding `(layer, row)` where `row` yields
/// `(rate, target_velocity, velocity)` for each held face in that row using direct
/// padded-slab indexing without reconstructing multidimensional indices.
pub fn drag_rows_in<'a, const D: usize>(
    velocity: &'a Velocity<D>,
    drag: &'a Drag<D>,
    layers: Range<usize>,
) -> Result<
    impl Iterator<Item = (usize, impl Iterator<Item = (f64, f64, f64)> + 'a)> + 'a,
    LayoutMismatch,
> {
    matched(velocity.layout(), drag.layout())?;
    let (blocks, layout) = (velocity.faces().blocks(), &drag.layout);
    let stride = layout.strides()[0];
    Ok((0..D).flat_map(move |a| {
        let block = &blocks[a];
        let rows = drag.rows(drag.held_in(a, &layers));
        // The ghosts take a layer of their own before the first.
        rows.map(move |row| {
            let layer = row[0].at / stride - 1;
            let faces = row
                .iter()
                .map(move |held| (held.rate, held.velocity, block[held.at]));
            (layer, faces)
        })
    }))
}
