use alloc::{collections::TryReserveError, vec::Vec};
use core::{array::from_fn, ops::Range};

use super::fields::{matched, zeros};
use super::operators::{convection_row, viscosity_row};
use super::stencil;
use super::{
    Cells, CellsPart, Ends, ExactSum, FacesPart, Layout, LayoutError, LayoutMismatch, Velocity,
    Wall,
};

/// What a scalar meets at a wall.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Side {
    /// The wall stays at this value.
    Held(f64),
    /// Nothing passes through the wall.
    Insulated,
    /// A prescribed inward flux (scalar per unit area and time) enters the fluid across
    /// the wall; negative removes scalar.
    Flux(f64),
}

/// A scalar such as a temperature or a concentration, one value per cell, together
/// with what it meets at the walls.
#[derive(Debug, Clone)]
pub struct Scalar<const D: usize> {
    layout: Layout<D>,
    /// The lower and the upper side of each axis; `None` where it is periodic.
    sides: [Option<[Side; 2]>; D],
    /// Padded as a component of [`super::Faces`], with current ghosts. Those in corners
    /// between two walls mean nothing, and no kernel reads them.
    pub(super) values: Vec<f64>,
}

/// Why a [`Scalar`] could not be made or updated.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum ScalarError {
    #[error("axis {axis} has no scalar wall")]
    NoWall { axis: usize },
    #[error("a wall across axis {axis} is held at {value}, which is not finite")]
    Held { axis: usize, value: f64 },
    #[error("a wall across axis {axis} has flux {value}, which is not finite")]
    Flux { axis: usize, value: f64 },
    #[error("not enough memory for the scalar")]
    Memory(#[from] TryReserveError),
}

impl Side {
    /// Checks the prescribed value or flux. The axis identifies the wall in errors.
    pub fn validate(self, axis: usize) -> Result<(), ScalarError> {
        match self {
            Self::Held(value) if !value.is_finite() => Err(ScalarError::Held { axis, value }),
            Self::Flux(value) if !value.is_finite() => Err(ScalarError::Flux { axis, value }),
            _ => Ok(()),
        }
    }
}

impl<const D: usize> Scalar<D> {
    /// Zero in every cell. Asks `side(axis, wall)` once for every wall.
    pub fn zeros(
        layout: &Layout<D>,
        mut side: impl FnMut(usize, Wall) -> Side,
    ) -> Result<Self, ScalarError> {
        let mut sides = [None; D];
        for (axis, ends) in layout.ends().into_iter().enumerate() {
            if ends == Ends::Periodic {
                continue;
            }
            let both = [Wall::Lower, Wall::Upper].map(|wall| side(axis, wall));
            for side in both {
                side.validate(axis)?;
            }
            sides[axis] = Some(both);
        }
        let mut scalar = Self {
            layout: *layout,
            sides,
            values: zeros(layout.padded_len())?,
        };
        scalar.write_ends();
        Ok(scalar)
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    /// Updates one no-slip wall's tangential velocity in this scalar's layout without
    /// reallocating. Scalar boundary sides and ghosts are unaffected.
    pub fn set_wall_velocity(
        &mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<(), LayoutError> {
        self.layout = self.layout.with_wall_velocity(axis, wall, velocity)?;
        Ok(())
    }

    /// What the scalar meets at a wall across `axis`, or `None` if there is no wall.
    pub fn side(&self, axis: usize, wall: Wall) -> Option<Side> {
        let [lower, upper] = (*self.sides.get(axis)?)?;
        Some(match wall {
            Wall::Lower => lower,
            Wall::Upper => upper,
        })
    }

    /// Replaces one wall condition and refreshes its ghosts, preserving every cell.
    /// A missing wall or a nonfinite value leaves the scalar unchanged.
    pub fn set_side(&mut self, axis: usize, wall: Wall, side: Side) -> Result<(), ScalarError> {
        let [lower, upper] = self
            .sides
            .get_mut(axis)
            .and_then(Option::as_mut)
            .ok_or(ScalarError::NoWall { axis })?;
        side.validate(axis)?;
        match wall {
            Wall::Lower => *lower = side,
            Wall::Upper => *upper = side,
        }
        self.write_ends();
        Ok(())
    }

    /// Takes the value of every cell from `cells`.
    pub fn set(&mut self, cells: &Cells<D>) -> Result<(), LayoutMismatch> {
        matched(&self.layout, cells.layout())?;
        let n = self.layout.cells()[D - 1];
        let rows = self.layout.rows([0; D]);
        for (row, cells) in rows.zip(cells.values().chunks_exact(n)) {
            self.values[self.layout.padded(row)..][..n].copy_from_slice(cells);
        }
        self.write_ends();
        Ok(())
    }

    /// Behind a wall held at `w` a ghost is `2 w - c`, so that `w` is met half a cell
    /// outside the first centre. Insulated and flux walls copy `c` because
    /// prescribed flux enters the transport rate separately.
    fn write_ends(&mut self) {
        let (cells, strides) = (self.layout.cells(), self.layout.strides());
        for (b, sides) in self.sides.into_iter().enumerate() {
            let (n, s) = (cells[b], strides[b]);
            for slab in self.values.chunks_exact_mut((n + 2) * s) {
                for x in 0..s {
                    let (first, last) = (slab[s + x], slab[n * s + x]);
                    let (below, above) = match sides {
                        None => (last, first),
                        Some([lower, upper]) => (lower.ghost(first), upper.ghost(last)),
                    };
                    slab[x] = below;
                    slab[(n + 1) * s + x] = above;
                }
            }
        }
    }
}

impl Side {
    fn ghost(self, beside: f64) -> f64 {
        let held = match self {
            Self::Held(wall) => Some(wall),
            Self::Insulated | Self::Flux(_) => None,
        };
        stencil::ghost(beside, held)
    }
}

/// Adds what a flow and diffusion change `scalar` by: minus the divergence of
/// `u c`, with `c` averaged to each face, plus `diffusivity` times the Laplacian, plus
/// any prescribed [`Side::Flux`] wall injections.
///
/// Every flux leaves one cell for the next, so the sum over all cells changes only by
/// what passes through held or flux walls. Without diffusion or flux walls, the centred
/// average keeps the sum of the squares, too, if the velocity is free of divergence. It
/// can overshoot where the scalar changes much within a few cells.
pub fn add_transport<'a, const D: usize>(
    velocity: &Velocity<D>,
    scalar: &Scalar<D>,
    diffusivity: f64,
    out: impl Into<CellsPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    transport(velocity, scalar, diffusivity, None, out.into())
}

/// Overwrites `out` with the transport rate and a cell-centred source.
/// Forms convection and diffusion first. At a wall, adds that result, the
/// source and every incident prescribed flux rate with one final rounding.
/// All layouts are checked before writing the first cell.
pub fn sourced_transport<'a, const D: usize>(
    velocity: &Velocity<D>,
    scalar: &Scalar<D>,
    diffusivity: f64,
    source: &Cells<D>,
    out: impl Into<CellsPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    matched(velocity.layout(), source.layout())?;
    transport(velocity, scalar, diffusivity, Some(source), out.into())
}

fn transport<const D: usize>(
    velocity: &Velocity<D>,
    scalar: &Scalar<D>,
    diffusivity: f64,
    source: Option<&Cells<D>>,
    mut out: CellsPart<'_, D>,
) -> Result<(), LayoutMismatch> {
    let layout = velocity.layout();
    matched(layout, &scalar.layout)?;
    matched(layout, out.layout())?;
    let (cells, strides) = (layout.cells(), layout.strides());
    let n = cells[D - 1];
    let inverse = layout.inverse_spacing();
    // The row kernel averages its carrier too, here of a face with itself.
    let quarter = inverse.map(|g| 0.25 * g);
    let rates = inverse.map(|g| diffusivity * (g * g));
    let blocks = velocity.faces().blocks();
    let rows = layout
        .rows_in([0; D], out.layers())
        .zip(out.values_mut().chunks_exact_mut(n));
    for (row, out) in rows {
        if source.is_some() {
            out.fill(0.0);
        }
        let at = layout.padded(row);
        let line = |at: usize| &scalar.values[at..][..n];
        let [down, up] = [
            from_fn(|b| line(at - strides[b])),
            from_fn(|b| line(at + strides[b])),
        ];
        for b in 0..D {
            let carrier = |at: usize| [&blocks[b][at..][..n]; 2];
            let (lower, upper) = (carrier(at), carrier(at + strides[b]));
            convection_row(out, [down[b], line(at), up[b]], lower, upper, quarter[b]);
        }
        viscosity_row(out, line(at), down, up, rates);
        let mut shared = [0.0; D];
        let mut edge = [0.0; 2];
        for (b, sides) in scalar.sides.into_iter().enumerate() {
            let Some([lower, upper]) = sides else {
                continue;
            };
            let fixed = (b != D - 1).then_some(row[b]);
            for (plane, side) in [(0, lower), (cells[b] - 1, upper)] {
                if let Side::Flux(q) = side
                    && q != 0.0
                {
                    let rate = q * inverse[b];
                    let range = stencil::at_wall(fixed, n, plane);
                    if source.is_none() {
                        stencil::add_flux(out, range, rate);
                    } else if fixed.is_none() {
                        edge[usize::from(plane != 0)] = rate;
                    } else if !range.is_empty() {
                        shared[b] = rate;
                    }
                }
            }
        }
        if let Some(source) = source {
            let start = layout.dense(row);
            inject(out, &source.values()[start..][..n], shared, edge);
        }
    }
    Ok(())
}

// Every extent is at least three, so a cell touches at most one wall
// per axis. The two ends of a row see different last-axis injections.
fn inject<const D: usize>(out: &mut [f64], source: &[f64], shared: [f64; D], edge: [f64; 2]) {
    let common = shared != [0.0; D];
    stencil::inject_row(out, source, edge, common, |cell, rate, side| {
        let mut sum = ExactSum::ZERO;
        sum.add_terms([cell, rate, side]);
        sum.add_terms(shared);
        sum.total()
    });
}

/// Adds an acceleration of `per_unit` times what `scalar` is above `neutral` to the faces
/// that move, with the scalar averaged to each face.
pub fn add_buoyancy<'a, const D: usize>(
    scalar: &Scalar<D>,
    per_unit: [f64; D],
    neutral: f64,
    out: impl Into<FacesPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    let (layout, mut out) = (&scalar.layout, out.into());
    matched(layout, out.layout())?;
    let (layers, start) = (out.layers(), out.start());
    let (n, strides) = (layout.cells()[D - 1], layout.strides());
    for (a, out) in out.blocks_mut().enumerate() {
        let half = 0.5 * per_unit[a];
        if half == 0.0 {
            continue;
        }
        for row in layout.rows_in(layout.first_moving(a), layers.clone()) {
            let (at, m) = (layout.padded(row), n - row[D - 1]);
            let [below, above] = [at - strides[a], at].map(|at| &scalar.values[at..][..m]);
            let samples = below.iter().zip(above);
            for (out, (&lo, &hi)) in out[at - start..][..m].iter_mut().zip(samples) {
                *out += stencil::buoyancy(half, lo, hi, neutral);
            }
        }
    }
    Ok(())
}

/// Accumulates `weight`-weighted buoyancy power into `dst` over the moving faces in
/// `layers` across the first axis without rounding the scalar average or buoyancy product
/// first.
///
/// On periodic axes the full scalar average `0.5 * (c0 + c1)` contributes
/// (`weight * per_unit[a] * 0.5 * (c0 + c1) * u`). On walled or mixed axes the uniform
/// hydrostatic part `neutral` is subtracted before scaling
/// (`weight * per_unit[a] * 0.5 * ((c0 - neutral) + (c1 - neutral)) * u`).
pub fn add_buoyancy_work_in<const D: usize>(
    scalar: &Scalar<D>,
    velocity: &Velocity<D>,
    per_unit: [f64; D],
    neutral: f64,
    weight: f64,
    layers: Range<usize>,
    dst: &mut ExactSum,
) -> Result<(), LayoutMismatch> {
    let layout = &scalar.layout;
    matched(layout, velocity.layout())?;
    let (n, strides) = (layout.cells()[D - 1], layout.strides());
    let ends = layout.ends();
    let blocks = velocity.faces().blocks();
    let mut axis_sum = ExactSum::ZERO;
    let mut u_sum = ExactSum::ZERO;
    let mut scaled = ExactSum::ZERO;
    for (a, &b) in per_unit.iter().enumerate() {
        if b == 0.0 {
            continue;
        }
        let subtract_neutral = !matches!(ends[a], Ends::Periodic) && neutral != 0.0;
        axis_sum.clear();
        if subtract_neutral {
            u_sum.clear();
        }
        let mut any_face = false;
        for row in layout.rows_in(layout.first_moving(a), layers.clone()) {
            let (at, m) = (layout.padded(row), n - row[D - 1]);
            if m == 0 {
                continue;
            }
            any_face = true;
            let below = &scalar.values[at - strides[a]..][..m];
            let above = &scalar.values[at..][..m];
            let vel = &blocks[a][at..][..m];
            if subtract_neutral {
                for ((&c0, &c1), &u) in below.iter().zip(above).zip(vel) {
                    axis_sum.add_scaled_product(1.0, c0, u);
                    axis_sum.add_scaled_product(1.0, c1, u);
                    u_sum.add(u);
                }
            } else {
                for ((&c0, &c1), &u) in below.iter().zip(above).zip(vel) {
                    axis_sum.add_scaled_product(1.0, c0, u);
                    axis_sum.add_scaled_product(1.0, c1, u);
                }
            }
        }
        if !any_face {
            continue;
        }
        if subtract_neutral {
            axis_sum.add_scaled_exact(-1.0, &u_sum, neutral);
            axis_sum.add_scaled_exact(-1.0, &u_sum, neutral);
        }
        scaled.clear();
        scaled.add_scaled_exact(0.5, &axis_sum, b);
        dst.add_scaled_exact(weight, &scaled, 1.0);
    }
    Ok(())
}

/// Visits each wall-adjacent cell once, in row order. Returns the face count.
#[inline]
fn wall_rows<const D: usize>(
    scalar: &Scalar<D>,
    axis: usize,
    wall: Wall,
    mut visit: impl FnMut(&[f64]),
) -> usize {
    let layout = &scalar.layout;
    let cells = layout.cells();
    let beside = match wall {
        Wall::Lower => 0,
        Wall::Upper => cells[axis] - 1,
    };
    for mut row in layout.rows([0; D]) {
        // Along the last axis a row meets the wall in a single cell.
        let len = if axis == D - 1 {
            row[axis] = beside;
            1
        } else if row[axis] == beside {
            cells[D - 1]
        } else {
            continue;
        };
        let line = &scalar.values[layout.padded(row)..][..len];
        visit(line);
    }
    (0..D).filter(|&b| b != axis).map(|b| cells[b]).product()
}

/// The mean over one wall across `axis` of `(w - c) / (h / 2)`, with `w` the value at
/// the wall and `c` that of the cell beside it. Zero if the wall is insulated, and
/// `None` if there is no wall there or the wall prescribes [`Side::Flux`] (whose
/// gradient depends on diffusivity; see [`wall_flux`]).
///
/// The step ledger uses this row-wise reduction. For a measurement with one
/// final rounding, use [`wall_flux`].
pub fn wall_gradient<const D: usize>(scalar: &Scalar<D>, axis: usize, wall: Wall) -> Option<f64> {
    let held = match scalar.side(axis, wall)? {
        Side::Held(held) => held,
        Side::Insulated => return Some(0.0),
        Side::Flux(_) => return None,
    };
    let mut gaps = 0.0;
    let area = wall_rows(scalar, axis, wall, |line| {
        gaps = stencil::held_row(gaps, held, line);
    });
    Some(stencil::held_gradient(
        scalar.layout.inverse_spacing()[axis],
        gaps,
        area as f64,
    ))
}

/// The mean inward flux (scalar per unit area and time) entering the fluid across one
/// wall of `axis`, or `None` if there is no wall there.
///
/// For [`Side::Held`], scales the mean wall gap by twice the grid's inverse
/// spacing and the diffusivity, then rounds once. Zero at zero diffusivity
/// or for [`Side::Insulated`]. Returns the prescribed flux for [`Side::Flux`].
pub fn wall_flux<const D: usize>(
    scalar: &Scalar<D>,
    diffusivity: f64,
    axis: usize,
    wall: Wall,
) -> Option<f64> {
    match scalar.side(axis, wall)? {
        Side::Held(_) if diffusivity == 0.0 => Some(0.0),
        Side::Held(_) if !diffusivity.is_finite() => {
            Some(diffusivity * wall_gradient(scalar, axis, wall)?)
        }
        Side::Held(held) => {
            let mut gaps = ExactSum::ZERO;
            let area = wall_rows(scalar, axis, wall, |line| {
                for &cell in line {
                    gaps.add_terms([held, -cell]);
                }
            });
            let faces = core::num::NonZeroU64::new(area as u64).expect("a wall has cells");
            // Layout bounds the square of the inverse spacing to a normal value.
            let mut flux = ExactSum::ZERO;
            flux.add_scaled_exact(
                2.0 * scalar.layout.inverse_spacing()[axis],
                &gaps,
                diffusivity,
            );
            Some(flux.divided_total(&[faces]))
        }
        Side::Insulated => Some(0.0),
        Side::Flux(flux) => Some(flux),
    }
}
