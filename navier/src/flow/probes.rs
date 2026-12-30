//! Cell velocities, point and line probes, planar profiles and streaming averages.

pub(super) mod cell;
mod interpolate;
mod line;
mod stats;

use std::array::from_fn;

use navier_core::staggered::{Boundary, Cells, Ends, ExactSum, Layout, LayoutMismatch, Velocity};

use super::Flow;
pub use cell::CellVelocityError;
use interpolate::AxisWeight;
pub use line::{LineProbe, LineProbeError};
pub use stats::{FieldAverager, PlanarProfile, ProfileAverager, ProfileError, ScalarStatistics};

/// Cell order, optionally holding one coordinate fixed for a plane.
fn advance_index<const D: usize>(index: &mut [usize; D], shape: [usize; D], fixed: Option<usize>) {
    for axis in (0..D).rev() {
        if fixed == Some(axis) {
            continue;
        }
        index[axis] += 1;
        if index[axis] < shape[axis] {
            return;
        }
        index[axis] = 0;
    }
}

/// Why a probe could not be constructed or sampled.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum ProbeError {
    #[error("probe coordinate along axis {axis} is {value}, outside [0, {length}]")]
    OutOfDomain {
        axis: usize,
        value: f64,
        length: f64,
    },
    #[error(transparent)]
    Layout(#[from] LayoutMismatch),
}

fn check_position<const D: usize>(position: [f64; D], lengths: [f64; D]) -> Result<(), ProbeError> {
    for (axis, (value, length)) in position.into_iter().zip(lengths).enumerate() {
        if !value.is_finite() || value < 0.0 || value > length {
            return Err(ProbeError::OutOfDomain {
                axis,
                value,
                length,
            });
        }
    }
    Ok(())
}

/// Instantaneous velocity and optional scalar sampled at a [`PointProbe`].
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct ProbeSample<const D: usize> {
    pub time: f64,
    pub velocity: [f64; D],
    pub scalar: Option<f64>,
}

/// One 1D endpoint of a linear interpolation stencil: a grid index, an impermeable
/// wall-normal face (identically zero), or a tangential wall speed.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Endpoint {
    Index(usize),
    NormalZero,
    WallSpeed(f64),
}

// Layout requires normal squared inverse spacings. With at most 2^64 cells,
// even the smallest positive gap divided by the entire extent stays normal
// in units of 2^-640. The common scale cancels from inverse-distance ratios.
const WEIGHT_ONE: f64 = f64::from_bits((1023 + 640) << 52);
const WEIGHT_UNIT: f64 = f64::from_bits((1023 - 640) << 52);

fn bracket(x: f64, low: f64, high: f64) -> AxisWeight<f64> {
    interpolate::bracket(x, low, high, WEIGHT_ONE, f64::MIN_POSITIVE)
}

fn fraction(gap: f64, span: f64) -> f64 {
    interpolate::scaled_fraction(gap, span, WEIGHT_ONE, f64::MIN_POSITIVE)
}

/// The shorter distance, measured in units of `WEIGHT_UNIT`.
#[derive(Debug, Clone, Copy, PartialEq)]
struct AxisStencil {
    p0: Endpoint,
    p1: Endpoint,
    weight: AxisWeight<f64>,
}

/// Exact boundary status along one axis after domain validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AxisEndpoint {
    Lower,
    Interior,
    Upper,
}

fn cell_stencil<const D: usize>(
    layout: &Layout<D>,
    axis: usize,
    length: f64,
    x: f64,
    endpoint: AxisEndpoint,
) -> AxisStencil {
    let n = layout.cells()[axis];
    let h = layout.spacing()[axis];
    let first_center = 0.5 * h;
    let last_center = ((n - 1) as f64 + 0.5) * h;

    if layout.ends()[axis] == Ends::Periodic {
        if matches!(endpoint, AxisEndpoint::Lower | AxisEndpoint::Upper) {
            // Exact midpoint between cell `n - 1` and cell `0`, avoiding `L / h` roundoff.
            return AxisStencil {
                p0: Endpoint::Index(n - 1),
                p1: Endpoint::Index(0),
                weight: AxisWeight::FromLow(0.5 * WEIGHT_ONE),
            };
        }
        if x < first_center {
            return AxisStencil {
                p0: Endpoint::Index(n - 1),
                p1: Endpoint::Index(0),
                weight: AxisWeight::FromHigh(fraction(first_center - x, h)),
            };
        }
        if x > last_center {
            let span = (length - last_center) + first_center;
            return AxisStencil {
                p0: Endpoint::Index(n - 1),
                p1: Endpoint::Index(0),
                weight: AxisWeight::FromLow(fraction(x - last_center, span)),
            };
        }
    } else {
        if matches!(endpoint, AxisEndpoint::Lower) || x <= first_center {
            return AxisStencil {
                p0: Endpoint::Index(0),
                p1: Endpoint::Index(0),
                weight: AxisWeight::FromLow(0.0),
            };
        }
        if matches!(endpoint, AxisEndpoint::Upper) || x >= last_center {
            return AxisStencil {
                p0: Endpoint::Index(n - 1),
                p1: Endpoint::Index(n - 1),
                weight: AxisWeight::FromLow(0.0),
            };
        }
    }

    // `first_center <= x <= last_center`: bracket in physical space using the exact
    // `Layout::cell_position` coordinates so probing a stored cell center selects only that cell.
    let mut i0 = ((x / h - 0.5).floor().clamp(0.0, (n - 2) as f64)) as usize;
    let mut c0 = (i0 as f64 + 0.5) * h;
    let mut c1 = ((i0 + 1) as f64 + 0.5) * h;
    if x < c0 && i0 > 0 {
        i0 -= 1;
        c0 = (i0 as f64 + 0.5) * h;
        c1 = ((i0 + 1) as f64 + 0.5) * h;
    } else if x > c1 && i0 + 2 < n {
        i0 += 1;
        c0 = (i0 as f64 + 0.5) * h;
        c1 = ((i0 + 1) as f64 + 0.5) * h;
    }
    if x <= c0 {
        return AxisStencil {
            p0: Endpoint::Index(i0),
            p1: Endpoint::Index(i0),
            weight: AxisWeight::FromLow(0.0),
        };
    }
    if x >= c1 {
        return AxisStencil {
            p0: Endpoint::Index(i0 + 1),
            p1: Endpoint::Index(i0 + 1),
            weight: AxisWeight::FromLow(0.0),
        };
    }
    let weight = bracket(x, c0, c1);
    AxisStencil {
        p0: Endpoint::Index(i0),
        p1: Endpoint::Index(i0 + 1),
        weight,
    }
}

fn face_stencil<const D: usize>(
    layout: &Layout<D>,
    component: usize,
    axis: usize,
    length: f64,
    x: f64,
    endpoint: AxisEndpoint,
) -> AxisStencil {
    let n = layout.cells()[axis];
    let h = layout.spacing()[axis];
    if axis == component {
        // Faces of `component` sit at `i * h` for `i in 0..n` (plus upper wall at `length`).
        let periodic = layout.ends()[axis] == Ends::Periodic;
        if matches!(endpoint, AxisEndpoint::Lower | AxisEndpoint::Upper) {
            let p = if periodic {
                Endpoint::Index(0)
            } else {
                Endpoint::NormalZero
            };
            return AxisStencil {
                p0: p,
                p1: p,
                weight: AxisWeight::FromLow(0.0),
            };
        }
        let mut i0 = ((x / h).floor().clamp(0.0, (n - 1) as f64)) as usize;
        let mut f0 = i0 as f64 * h;
        let mut f1 = if i0 + 1 < n {
            (i0 + 1) as f64 * h
        } else {
            length
        };
        if x < f0 && i0 > 0 {
            i0 -= 1;
            f0 = i0 as f64 * h;
            f1 = (i0 + 1) as f64 * h;
        } else if x > f1 && i0 + 1 < n {
            i0 += 1;
            f0 = i0 as f64 * h;
            f1 = if i0 + 1 < n {
                (i0 + 1) as f64 * h
            } else {
                length
            };
        }
        let p0 = if !periodic && i0 == 0 {
            Endpoint::NormalZero
        } else {
            Endpoint::Index(i0)
        };
        let p1 = if i0 + 1 < n {
            Endpoint::Index(i0 + 1)
        } else if periodic {
            Endpoint::Index(0)
        } else {
            Endpoint::NormalZero
        };
        if x <= f0 {
            return AxisStencil {
                p0,
                p1: p0,
                weight: AxisWeight::FromLow(0.0),
            };
        }
        if x >= f1 {
            return AxisStencil {
                p0: p1,
                p1,
                weight: AxisWeight::FromLow(0.0),
            };
        }
        let weight = bracket(x, f0, f1);
        AxisStencil { p0, p1, weight }
    } else {
        // Off-axis coordinates sit at cell centers `(i + 0.5) * h`; between no-slip walls,
        // interpolate linearly to the wall velocity in the boundary half-cells. Beside a
        // free-slip wall (zero tangential gradient), clamp to the boundary face as in
        // `cell_stencil`.
        match layout.ends()[axis].boundaries() {
            None => cell_stencil(layout, axis, length, x, endpoint),
            Some([lower, upper]) => {
                let first_center = 0.5 * h;
                let last_center = ((n - 1) as f64 + 0.5) * h;
                if x < first_center {
                    match lower {
                        Boundary::NoSlip(wall) => {
                            let weight = bracket(x, 0.0, first_center);
                            AxisStencil {
                                p0: Endpoint::WallSpeed(wall[component]),
                                p1: Endpoint::Index(0),
                                weight,
                            }
                        }
                        Boundary::FreeSlip => cell_stencil(layout, axis, length, x, endpoint),
                    }
                } else if x > last_center {
                    match upper {
                        Boundary::NoSlip(wall) => {
                            let weight = bracket(x, last_center, length);
                            AxisStencil {
                                p0: Endpoint::Index(n - 1),
                                p1: Endpoint::WallSpeed(wall[component]),
                                weight,
                            }
                        }
                        Boundary::FreeSlip => cell_stencil(layout, axis, length, x, endpoint),
                    }
                } else {
                    cell_stencil(layout, axis, length, x, endpoint)
                }
            }
        }
    }
}

/// Exact walls resolve at construction. Impermeability takes precedence
/// where walls meet, followed by the mean of the tangential speeds.
fn face_eval<const D: usize>(
    layout: &Layout<D>,
    lengths: [f64; D],
    component: usize,
    position: [f64; D],
    endpoints: [AxisEndpoint; D],
) -> Stencil<D> {
    let ends = layout.ends();
    if ends[component] != Ends::Periodic
        && matches!(
            endpoints[component],
            AxisEndpoint::Lower | AxisEndpoint::Upper
        )
    {
        return Stencil::constant(0.0);
    }
    let mut prescribed = None;
    for (axis, (&end, &ep)) in ends.iter().zip(&endpoints).enumerate() {
        if axis == component {
            continue;
        }
        if let Some([lower, upper]) = end.boundaries() {
            let boundary = match ep {
                AxisEndpoint::Lower => lower,
                AxisEndpoint::Upper => upper,
                AxisEndpoint::Interior => continue,
            };
            if let Boundary::NoSlip(wall) = boundary {
                // At most two tangential walls meet in three dimensions.
                let v = wall[component];
                prescribed = Some(prescribed.map_or(v, |u| f64::midpoint(u, v)));
            }
        }
    }
    if let Some(value) = prescribed {
        return Stencil::constant(value);
    }
    Stencil::new(from_fn(|axis| {
        face_stencil(
            layout,
            component,
            axis,
            lengths[axis],
            position[axis],
            endpoints[axis],
        )
    }))
}

/// Round each affine combination once. The difference can exceed
/// binary64 even when the result lies between finite endpoints.
fn blend(base: f64, other: f64, weight: f64) -> f64 {
    if weight == 0.0 || base == other {
        return base;
    }
    if weight == WEIGHT_ONE {
        return other;
    }
    let mut sum = ExactSum::ZERO;
    sum.add(base);
    sum.add_scaled_product(weight, other, WEIGHT_UNIT);
    sum.add_scaled_product(-weight, base, WEIGHT_UNIT);
    sum.total()
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Corner<const D: usize> {
    Index([usize; D]),
    Fixed(f64),
}

/// Only field indices depend on the next sample. In particular, a mixed
/// wall corner needs its exact weighted division only once per probe.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Stencil<const D: usize> {
    weights: [AxisWeight<f64>; D],
    corners: [Corner<D>; 8],
}

impl<const D: usize> Stencil<D> {
    fn constant(value: f64) -> Self {
        Self {
            weights: [AxisWeight::FromLow(0.0); D],
            corners: [Corner::Fixed(value); 8],
        }
    }

    fn new(stencils: [AxisStencil; D]) -> Self {
        // Zero-weight and unused 2D corners must never read field values.
        let mut corners = [Corner::Fixed(0.0); 8];
        'corner: for (mask, value) in corners[..1 << D].iter_mut().enumerate() {
            let mut index = [0usize; D];
            let mut walls = [(0.0, 0.0, false); D];
            let mut count = 0;
            for (axis, stencil) in stencils.iter().enumerate() {
                let (lo, hi) = match stencil.weight {
                    AxisWeight::FromLow(t) => (WEIGHT_ONE - t, t),
                    AxisWeight::FromHigh(t) => (t, WEIGHT_ONE - t),
                };
                let (endpoint, w, distance) = if mask & (1 << axis) == 0 {
                    (stencil.p0, lo, hi)
                } else {
                    (stencil.p1, hi, lo)
                };
                if w == 0.0 {
                    continue 'corner;
                }
                match endpoint {
                    Endpoint::Index(i) => index[axis] = i,
                    Endpoint::NormalZero => {
                        walls[count] = (0.0, distance, true);
                        count += 1;
                    }
                    Endpoint::WallSpeed(v) => {
                        walls[count] = (v, distance, false);
                        count += 1;
                    }
                }
            }
            *value = match count {
                0 => Corner::Index(index),
                1 => Corner::Fixed(walls[0].0),
                _ => Corner::Fixed(blend_corner_walls(&walls[..count])),
            };
        }

        Self {
            weights: stencils.map(|s| s.weight),
            corners,
        }
    }

    /// Interpolate one axis at a time. A product of small weights can
    /// underflow even when the weighted corner value is representable.
    fn evaluate(&self, mut fetch: impl FnMut([usize; D]) -> f64) -> f64 {
        let corners = self.corners.map(|corner| match corner {
            Corner::Index(index) => fetch(index),
            Corner::Fixed(value) => value,
        });
        interpolate::tensor(
            self.weights[0],
            self.weights[1],
            self.weights.get(2).copied(),
            corners,
            blend,
        )
    }
}

fn blend_corner_walls(walls: &[(f64, f64, bool)]) -> f64 {
    // Impermeability wins at an exact corner. At most two tangential
    // walls contribute to the symmetric limit.
    let mut prescribed = None;
    for &(speed, distance, normal) in walls {
        if distance == 0.0 {
            if normal {
                return 0.0;
            }
            prescribed = Some(prescribed.map_or(speed, |v| f64::midpoint(v, speed)));
        }
    }
    if let Some(value) = prescribed {
        return value;
    }
    if walls.iter().all(|wall| wall.0 == walls[0].0) {
        return walls[0].0;
    }

    // Multiplying every inverse distance by the product of all distances
    // leaves one or two exact factors, even at a three-wall intersection.
    let mut speeds = ExactSum::ZERO;
    let mut weights = ExactSum::ZERO;
    for (i, &(speed, _, _)) in walls.iter().enumerate() {
        let a = walls[(i + 1) % walls.len()].1;
        let b = if walls.len() == 3 {
            walls[(i + 2) % 3].1
        } else {
            1.0
        };
        speeds.add_scaled_product(speed, a, b);
        weights.add_scaled_product(1.0, a, b);
    }
    super::ratio::quotient(speeds, &weights)
}

/// Physical-coordinate bilinear (2D) or trilinear (3D) probe for velocity and cell-centered
/// fields. Precomputes weights and wall values so sampling allocates nothing. Each axis uses
/// a separately rounded affine combination, in order from the first axis.
///
/// Near corners or edges where two or more walls meet (for example, an impermeable side wall
/// meeting a moving lid), boundary values at the shared stencil corner are blended smoothly
/// with inverse-distance weights `prod_{j != k} d_j` so approaching any wall away from an
/// intersection converges continuously to that wall's prescribed velocity.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PointProbe<const D: usize> {
    layout: Layout<D>,
    domain_lengths: Option<[f64; D]>,
    position: [f64; D],
    cell: Stencil<D>,
    faces: [Stencil<D>; D],
}

impl<const D: usize> PointProbe<D> {
    /// Builds a probe at physical coordinate `position` inside `layout`, validating against
    /// `layout`'s exact reconstructed extent `cells[a] * spacing[a]` along each axis.
    ///
    /// Because [`Layout`] stores only `(cells, spacing)` and not the original [`super::Domain`]
    /// lengths, use [`PointProbe::for_flow`] when probing the exact physical upper endpoint
    /// of a domain whose length does not round-trip identically through `cells * (L / cells)`
    /// (for example `L = 1.0` with 49 cells or `L = 0.9` with 7 cells).
    pub fn new(layout: &Layout<D>, position: [f64; D]) -> Result<Self, ProbeError> {
        let cells = layout.cells();
        let spacing = layout.spacing();
        let lengths = from_fn(|axis| cells[axis] as f64 * spacing[axis]);
        Self::with_lengths(layout, lengths, None, position)
    }

    /// Builds a probe at physical coordinate `position` for `flow`, validating against the
    /// exact physical lengths of `flow.domain()`. Subsequent [`PointProbe::sample_flow`]
    /// calls require both the layout and those physical domain lengths to match.
    pub fn for_flow(flow: &Flow<D>, position: [f64; D]) -> Result<Self, ProbeError> {
        let lengths = flow.domain().lengths();
        Self::with_lengths(flow.velocity().layout(), lengths, Some(lengths), position)
    }

    fn with_lengths(
        layout: &Layout<D>,
        lengths: [f64; D],
        domain_lengths: Option<[f64; D]>,
        position: [f64; D],
    ) -> Result<Self, ProbeError> {
        check_position(position, lengths)?;
        let mut normalized = position;
        let mut endpoints = [AxisEndpoint::Interior; D];
        for axis in 0..D {
            let length = lengths[axis];
            let value = position[axis];
            if value == 0.0 {
                endpoints[axis] = AxisEndpoint::Lower;
                normalized[axis] = 0.0;
            } else if value == length {
                endpoints[axis] = AxisEndpoint::Upper;
                normalized[axis] = length;
            } else {
                normalized[axis] = value;
            }
        }
        let cell = Stencil::new(from_fn(|axis| {
            cell_stencil(
                layout,
                axis,
                lengths[axis],
                normalized[axis],
                endpoints[axis],
            )
        }));
        let faces =
            from_fn(|component| face_eval(layout, lengths, component, normalized, endpoints));
        Ok(Self {
            layout: *layout,
            domain_lengths,
            position,
            cell,
            faces,
        })
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    pub fn position(&self) -> [f64; D] {
        self.position
    }

    /// Interpolates the velocity vector at this probe. Allocates nothing.
    pub fn velocity(&self, velocity: &Velocity<D>) -> Result<[f64; D], LayoutMismatch> {
        if velocity.layout() != &self.layout {
            return Err(LayoutMismatch);
        }
        Ok(self.velocity_on_layout(velocity))
    }

    fn velocity_on_layout(&self, velocity: &Velocity<D>) -> [f64; D] {
        let faces = velocity.faces();
        from_fn(|component| {
            self.faces[component].evaluate(|index| {
                faces
                    .get(component, index)
                    .expect("probe indices validated against layout")
            })
        })
    }

    /// Interpolates a cell-centered field (pressure, scalar, vorticity, Q-criterion) at
    /// this probe. Allocates nothing.
    ///
    /// Along walled axes, coordinates inside the outer half-cells `[0, h / 2)` and
    /// `(L - h / 2, L]` clamp to the nearest boundary cell center rather than extrapolating
    /// to any held wall boundary value.
    pub fn cells(&self, cells: &Cells<D>) -> Result<f64, LayoutMismatch> {
        if cells.layout() != &self.layout {
            return Err(LayoutMismatch);
        }
        Ok(self.cells_on_layout(cells))
    }

    fn cells_on_layout(&self, cells: &Cells<D>) -> f64 {
        let shape = self.layout.cells();
        let values = cells.values();
        self.cell.evaluate(|index| {
            let flat = index
                .iter()
                .zip(shape)
                .fold(0usize, |acc, (&i, n)| acc * n + i);
            values[flat]
        })
    }

    /// Samples the flow's time, velocity, and optional scalar at this probe. Allocates
    /// nothing. Refuses flows whose layout differs, or (when built via
    /// [`PointProbe::for_flow`]) whose physical domain lengths differ.
    pub fn sample_flow(&self, flow: &Flow<D>) -> Result<ProbeSample<D>, LayoutMismatch> {
        self.check_flow(flow)?;
        Ok(self.sample_on_layout(flow))
    }

    fn check_flow(&self, flow: &Flow<D>) -> Result<(), LayoutMismatch> {
        if flow.layout() != &self.layout
            || self
                .domain_lengths
                .is_some_and(|lengths| flow.domain().lengths() != lengths)
        {
            return Err(LayoutMismatch);
        }
        Ok(())
    }

    // Every field in a flow shares its velocity layout.
    fn sample_on_layout(&self, flow: &Flow<D>) -> ProbeSample<D> {
        ProbeSample {
            time: flow.time(),
            velocity: self.velocity_on_layout(flow.velocity()),
            scalar: flow.scalar().map(|s| self.cells_on_layout(s)),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::f64::consts::TAU;

    use navier_core::staggered::Faces;

    use super::*;
    use crate::flow::{Domain, Side, TimeStep, Viscosity, Wall, WallSpeed};

    #[test]
    fn point_probe_interpolates_couette_and_periodic_fields_exactly() {
        let domain = Domain::couette([2.0, 1.0], WallSpeed::new(3.0).unwrap()).unwrap();
        let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { 5.0 });
        let flow = Flow::new(
            domain,
            [8, 8],
            Viscosity::new(0.1).unwrap(),
            |axis, [_, y]| {
                if axis == 0 { 3.0 * y } else { 0.0 }
            },
        )
        .unwrap()
        .with_scalar(0.1, sides, |[_, y]| 1.0 + 4.0 * y)
        .unwrap();

        for [x, y] in [
            [0.0, 0.0],
            [0.37, 0.04],
            [1.13, 0.5],
            [1.99, 0.96],
            [2.0, 1.0],
        ] {
            let probe = PointProbe::for_flow(&flow, [x, y]).unwrap();
            let sample = probe.sample_flow(&flow).unwrap();
            assert!(
                (sample.velocity[0] - 3.0 * y).abs() < 1e-13,
                "y={y} {sample:?}"
            );
            assert!(sample.velocity[1].abs() < 1e-14, "y={y} {sample:?}");
            let expected_c = 1.0 + 4.0 * y.clamp(0.0625, 0.9375);
            assert!((sample.scalar.unwrap() - expected_c).abs() < 1e-13);
        }

        let layout = flow.velocity().layout();
        assert!(matches!(
            PointProbe::new(layout, [-1e-9, 0.5]),
            Err(ProbeError::OutOfDomain { axis: 0, .. })
        ));
        assert!(matches!(
            PointProbe::new(layout, [0.5, 1.0001]),
            Err(ProbeError::OutOfDomain { axis: 1, .. })
        ));
        assert!(matches!(
            PointProbe::new(layout, [f64::NAN, 0.5]),
            Err(ProbeError::OutOfDomain { axis: 0, .. })
        ));
    }

    #[test]
    fn point_probe_3d_trilinear_wraps_periodically() {
        let domain = Domain::periodic([2.0, 2.0, 2.0]).unwrap();
        let flow = Flow::at_rest(domain, [4, 4, 4], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                0.0,
                |_, _| Side::Insulated,
                |[x, y, z]| {
                    (TAU * x / 2.0).cos()
                        + 2.0 * (TAU * y / 2.0).sin()
                        + 3.0 * (TAU * z / 2.0).cos()
                },
            )
            .unwrap();
        let p0 = PointProbe::for_flow(&flow, [0.0, 0.3, 1.7]).unwrap();
        let p1 = PointProbe::for_flow(&flow, [2.0, 0.3, 1.7]).unwrap();
        let c0 = p0.cells(flow.scalar().unwrap()).unwrap();
        let c1 = p1.cells(flow.scalar().unwrap()).unwrap();
        assert!((c0 - c1).abs() < 1e-14);
    }

    #[test]
    fn point_probe_enforces_impermeable_side_walls_and_continuous_corner_limits() {
        let domain = Domain::cavity([1.0, 1.0], WallSpeed::new(1.0).unwrap()).unwrap();
        let flow = Flow::at_rest(domain, [8, 8], Viscosity::new(0.01).unwrap()).unwrap();
        let layout = flow.velocity().layout();
        for x in [0.0, 1.0] {
            let probe = PointProbe::new(layout, [x, 0.96875]).unwrap();
            assert_eq!(probe.velocity(flow.velocity()).unwrap()[0], 0.0);
        }
        for x in [0.0625, 0.5, 0.9375] {
            let probe = PointProbe::new(layout, [x, 1.0]).unwrap();
            assert_eq!(probe.velocity(flow.velocity()).unwrap(), [1.0, 0.0]);
        }

        let cavity3 = Domain::cavity([1.0; 3], WallSpeed::new(1.0).unwrap()).unwrap();
        let flow3 = Flow::at_rest(cavity3, [8, 8, 8], Viscosity::new(0.01).unwrap()).unwrap();
        let layout3 = flow3.velocity().layout();
        assert_eq!(
            PointProbe::new(layout3, [0.5, 0.96875, 0.0])
                .unwrap()
                .velocity(flow3.velocity())
                .unwrap()[0],
            0.0
        );
        assert_eq!(
            PointProbe::new(layout3, [0.5, 1.0, 0.0625])
                .unwrap()
                .velocity(flow3.velocity())
                .unwrap()[0],
            1.0
        );
        assert_eq!(
            PointProbe::new(layout3, [0.5, 1.0, 0.0])
                .unwrap()
                .velocity(flow3.velocity())
                .unwrap()[0],
            0.5
        );

        let near_lid = PointProbe::new(layout, [0.0625, 0.999_999_999_999]).unwrap();
        assert!((near_lid.velocity(flow.velocity()).unwrap()[0] - 1.0).abs() < 1e-9);
        let near_side = PointProbe::new(layout, [1e-12, 0.96875]).unwrap();
        assert!(near_side.velocity(flow.velocity()).unwrap()[0].abs() < 1e-9);
        let near_z_wall3 = PointProbe::new(layout3, [0.5, 0.96875, 1e-12]).unwrap();
        assert!(near_z_wall3.velocity(flow3.velocity()).unwrap()[0].abs() < 1e-9);
        let near_lid3 = PointProbe::new(layout3, [0.0625, 0.999_999_999_999, 0.03125]).unwrap();
        assert!((near_lid3.velocity(flow3.velocity()).unwrap()[0] - 1.0).abs() < 1e-9);
    }

    #[test]
    fn point_probe_exact_grid_positions_ignore_neighbor_and_wall_bleed() {
        let periodic5 = Domain::periodic([1.0, 1.0]).unwrap();
        let flow5 = Flow::at_rest(periodic5, [5, 5], Viscosity::ZERO).unwrap();
        let layout5 = flow5.velocity().layout();
        let mut cells = Cells::zeros(layout5).unwrap();
        for v in cells.values_mut() {
            *v = f64::NAN;
        }
        cells.values_mut()[5 + 3] = 42.5;
        let pos = layout5.cell_position([1, 3]);
        assert_eq!(
            PointProbe::new(layout5, pos)
                .unwrap()
                .cells(&cells)
                .unwrap(),
            42.5
        );

        let couette10 = Domain::couette([1.0, 1.0], WallSpeed::new(100.0).unwrap()).unwrap();
        let flow10 = Flow::at_rest(couette10, [5, 10], Viscosity::ZERO).unwrap();
        let layout10 = flow10.velocity().layout();
        let face_pos = layout10.face_position(0, [2, 9]);
        assert_eq!(
            PointProbe::new(layout10, face_pos)
                .unwrap()
                .velocity(flow10.velocity())
                .unwrap()[0],
            0.0
        );
    }

    #[test]
    fn point_probe_for_flow_and_new_handle_exact_and_rounded_domain_endpoints() {
        // 49 * (1.0 / 49.0) rounds 1 ULP below 1.0; `for_flow` accepts exact physical 1.0
        // and wraps periodically bit-for-bit, while rejecting 1.0.next_up().
        let domain = Domain::periodic([1.0, 1.0]).unwrap();
        let flow49 = Flow::at_rest(domain, [49, 49], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                0.0,
                |_, _| Side::Insulated,
                |[x, y]| (TAU * x).cos() + 2.0 * (TAU * y).sin(),
            )
            .unwrap();
        assert!(49.0 * flow49.velocity().layout().spacing()[0] < 1.0);
        let c0 = PointProbe::for_flow(&flow49, [0.0, 0.0])
            .unwrap()
            .cells(flow49.scalar().unwrap())
            .unwrap();
        let c1 = PointProbe::for_flow(&flow49, [1.0, 1.0])
            .unwrap()
            .cells(flow49.scalar().unwrap())
            .unwrap();
        assert_eq!(c0.to_bits(), c1.to_bits());
        assert!(matches!(
            PointProbe::for_flow(&flow49, [1.0_f64.next_up(), 0.5]),
            Err(ProbeError::OutOfDomain { axis: 0, .. })
        ));

        // 7 * (0.9 / 7.0) rounds 1 ULP above 0.9; `for_flow` classifies exact y = 0.9 as the
        // moving lid and rejects 0.9.next_up().
        let cavity7 = Domain::cavity([1.0, 0.9], WallSpeed::new(1.0).unwrap()).unwrap();
        let flow7 = Flow::at_rest(cavity7, [8, 7], Viscosity::new(0.01).unwrap()).unwrap();
        assert!(7.0 * flow7.velocity().layout().spacing()[1] > 0.9);
        assert_eq!(
            PointProbe::for_flow(&flow7, [0.0625, 0.9])
                .unwrap()
                .velocity(flow7.velocity())
                .unwrap(),
            [1.0, 0.0]
        );
        assert!(matches!(
            PointProbe::for_flow(&flow7, [0.5, 0.9_f64.next_up()]),
            Err(ProbeError::OutOfDomain { axis: 1, .. })
        ));

        // 93-cell unit domain: exact endpoint handling keeps periodic wrapping bit-exact and
        // upper wall normal velocity exact 0.0.
        let periodic93 = Flow::new(domain, [93, 4], Viscosity::ZERO, |axis, [x, y]| {
            if axis == 0 {
                (TAU * y).sin()
            } else {
                (TAU * x).cos()
            }
        })
        .unwrap();
        let u0 = PointProbe::for_flow(&periodic93, [0.0, 0.3])
            .unwrap()
            .velocity(periodic93.velocity())
            .unwrap();
        let u1 = PointProbe::for_flow(&periodic93, [1.0, 0.3])
            .unwrap()
            .velocity(periodic93.velocity())
            .unwrap();
        assert_eq!(u0.map(f64::to_bits), u1.map(f64::to_bits));

        // 3-cell and 4-cell unit cavities: `1.0.next_down()` is strictly interior on BOTH
        // `PointProbe::new` and `PointProbe::for_flow` (so probing `[1.0.next_down(), 1.0]`
        // lies on the moving lid and returns `u_x = 1.0`), while `1.0.next_up()` is refused.
        let cavity_unit = Domain::cavity([1.0, 1.0], WallSpeed::new(1.0).unwrap()).unwrap();
        for grid in [[3, 4], [4, 4]] {
            let flow = Flow::at_rest(cavity_unit, grid, Viscosity::ZERO).unwrap();
            let layout = flow.velocity().layout();
            assert_eq!(
                PointProbe::new(layout, [1.0_f64.next_down(), 1.0])
                    .unwrap()
                    .velocity(flow.velocity())
                    .unwrap()[0],
                1.0
            );
            assert_eq!(
                PointProbe::for_flow(&flow, [1.0_f64.next_down(), 1.0])
                    .unwrap()
                    .velocity(flow.velocity())
                    .unwrap()[0],
                1.0
            );
            assert!(matches!(
                PointProbe::new(layout, [1.0_f64.next_up(), 0.5]),
                Err(ProbeError::OutOfDomain { axis: 0, .. })
            ));
            assert!(matches!(
                PointProbe::for_flow(&flow, [1.0_f64.next_up(), 0.5]),
                Err(ProbeError::OutOfDomain { axis: 0, .. })
            ));
        }

        // Asymmetric affine 3D scalar field verifies trilinear axis ordering and weights.
        let box3 = Domain::cavity([2.0, 3.0, 5.0], WallSpeed::new(0.0).unwrap()).unwrap();
        let flow3 = Flow::at_rest(box3, [4, 6, 5], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                0.0,
                |_, _| Side::Insulated,
                |[x, y, z]| 1.0 + 2.0 * x + 5.0 * y + 11.0 * z,
            )
            .unwrap();
        let pt = [0.73, 1.42, 2.81];
        let got = PointProbe::for_flow(&flow3, pt)
            .unwrap()
            .cells(flow3.scalar().unwrap())
            .unwrap();
        let want = 1.0 + 2.0 * pt[0] + 5.0 * pt[1] + 11.0 * pt[2];
        assert!((got - want).abs() < 1e-12, "got={got} want={want}");
    }

    #[test]
    fn point_probe_preserves_sub_ulp_wall_corner_and_periodic_seam_weights() {
        let layout = Layout::new(
            [4, 4],
            [1.0, 1.0],
            [
                Ends::Walls {
                    lower: [0.0, 0.0],
                    upper: [0.0, 0.0],
                },
                Ends::Walls {
                    lower: [1.0, 0.0],
                    upper: [0.0, 0.0],
                },
            ],
        )
        .unwrap();
        let velocity = Faces::zeros(&layout).unwrap().close();
        let corner_probe =
            PointProbe::new(&layout, [2.0_f64.powi(-60), 2.0_f64.powi(-61)]).unwrap();
        let u = corner_probe.velocity(&velocity).unwrap();
        assert!((u[0] - 0.5).abs() < 1e-12, "expected 0.5, got {}", u[0]);

        let p_layout = Layout::new([4, 4], [1.0, 1.0], [Ends::Periodic; 2]).unwrap();
        let mut cells = Cells::zeros(&p_layout).unwrap();
        let big = 2.0_f64.powi(54);
        for j in 0..4 {
            cells.values_mut()[3 * 4 + j] = big;
        }
        let seam_probe = PointProbe::new(&p_layout, [0.125_f64.next_down(), 0.125]).unwrap();
        let sampled = seam_probe.cells(&cells).unwrap();
        assert!((sampled - 1.0).abs() < 1e-12, "expected 1.0, got {sampled}");
    }

    #[test]
    fn point_probe_rejects_mismatched_domains_and_layouts_and_tracks_time() {
        // Two cavities with equal rounded layouts ([3, 4] has 1.0.next_down() / 3 == 1.0 / 3)
        // but distinct physical widths: a probe built by `for_flow` on the narrower cavity
        // must refuse `sample_flow` on the wider cavity rather than returning stale wall data.
        let lid = WallSpeed::new(1.0).unwrap();
        let narrow = Flow::at_rest(
            Domain::cavity([1.0_f64.next_down(), 1.0], lid).unwrap(),
            [3, 4],
            Viscosity::ZERO,
        )
        .unwrap();
        let mut wide = Flow::at_rest(
            Domain::cavity([1.0, 1.0], lid).unwrap(),
            [3, 4],
            Viscosity::new(0.01).unwrap(),
        )
        .unwrap();
        assert_eq!(narrow.velocity().layout(), wide.velocity().layout());

        let narrow_probe = PointProbe::for_flow(&narrow, [1.0_f64.next_down(), 1.0]).unwrap();
        assert_eq!(narrow_probe.sample_flow(&narrow).unwrap().velocity[0], 0.0);
        assert_eq!(narrow_probe.sample_flow(&wide), Err(LayoutMismatch));

        // Sampling a velocity-only flow preserves `time` and reports `scalar: None`.
        let wide_probe = PointProbe::for_flow(&wide, [1.0_f64.next_down(), 1.0]).unwrap();
        wide.step(TimeStep::Fixed(1e-3)).unwrap();
        let sample = wide_probe.sample_flow(&wide).unwrap();
        assert_eq!(sample.time, wide.time());
        assert_eq!(sample.velocity[0], 1.0);
        assert_eq!(sample.scalar, None);

        // Layout mismatch is rejected on velocity, cells, and sample_flow.
        let other = Flow::at_rest(
            Domain::periodic([1.0, 1.0]).unwrap(),
            [4, 4],
            Viscosity::ZERO,
        )
        .unwrap();
        let other_cells = Cells::zeros(other.velocity().layout()).unwrap();
        assert_eq!(wide_probe.velocity(other.velocity()), Err(LayoutMismatch));
        assert_eq!(wide_probe.cells(&other_cells), Err(LayoutMismatch));
        assert_eq!(wide_probe.sample_flow(&other), Err(LayoutMismatch));
    }

    #[test]
    fn point_probe_extrapolates_tangential_velocity_at_free_slip_wall() {
        let half = Ends::Mixed {
            lower: Boundary::NoSlip([0.0, 0.0]),
            upper: Boundary::FreeSlip,
        };
        let domain = Domain::new([1.0, 1.0], [Ends::Periodic, half]).unwrap();
        let flow = Flow::new(domain, [4, 4], Viscosity::ZERO, |axis, [_, y]| {
            if axis == 0 { 2.0 * y } else { 0.0 }
        })
        .unwrap();
        // On the upper free-slip wall, normal velocity is impermeable (0.0) while tangential
        // velocity extrapolates with zero normal gradient from the top boundary face (y = 0.875).
        let top = PointProbe::for_flow(&flow, [0.5, 1.0]).unwrap();
        let u_top = top.velocity(flow.velocity()).unwrap();
        assert!((u_top[0] - 1.75).abs() < 1e-12, "u_top={u_top:?}");
        assert_eq!(u_top[1], 0.0);
        // On the lower no-slip wall, tangential velocity is 0.0.
        let bot = PointProbe::for_flow(&flow, [0.5, 0.0]).unwrap();
        assert_eq!(bot.velocity(flow.velocity()).unwrap(), [0.0, 0.0]);
    }

    #[test]
    fn three_wall_mixture_preserves_a_subnormal_weight_under_axis_permutation() {
        let fixed = Ends::Walls {
            lower: [0.0; 3],
            upper: [0.0; 3],
        };
        let moving = Ends::Walls {
            lower: [2.0_f64.powi(1000), 0.0, 0.0],
            upper: [0.0; 3],
        };
        let tiny = f64::from_bits(1);
        let expected = 2.0_f64.powi(-74) / 6.0;
        for (ends, point) in [
            ([fixed, fixed, moving], [tiny, tiny, 0.75]),
            ([fixed, moving, fixed], [tiny, 0.75, tiny]),
        ] {
            let layout = Layout::new([4; 3], [4.0, 8.0, 8.0], ends).unwrap();
            let velocity = Faces::zeros(&layout).unwrap().close();
            let probe = PointProbe::new(&layout, point).unwrap();
            assert_eq!(probe.velocity(&velocity).unwrap()[0], expected);
        }
    }

    #[test]
    fn wall_mixture_resolves_signed_halfway_cases_and_overflowing_speeds() {
        let tiny = f64::from_bits(1);
        for sign in [1.0_f64, -1.0] {
            for (value, expected) in [(tiny, 0.0), (3.0 * tiny, 2.0 * tiny)] {
                let result = blend_corner_walls(&[(0.0, tiny, true), (sign * value, tiny, false)]);
                assert_eq!(result.to_bits(), (sign * expected).to_bits());
            }
            let result = blend_corner_walls(&[
                (sign * f64::MAX, 0.25, false),
                (-sign * f64::MAX, 0.75, false),
            ]);
            assert_eq!(result, sign * (0.5 * f64::MAX));

            // The normal wall has twice the weight of either moving wall.
            let result = blend_corner_walls(&[
                (0.0, WEIGHT_ONE * 0.5, true),
                (sign * f64::MAX, WEIGHT_ONE, false),
                (sign * f64::MAX, WEIGHT_ONE, false),
            ]);
            assert_eq!(result, sign * (0.5 * f64::MAX));
        }
    }

    #[test]
    fn point_probe_keeps_finite_speeds_where_moving_walls_meet() {
        let side = Ends::Walls {
            lower: [f64::MAX, 0.0, 0.0],
            upper: [0.0; 3],
        };
        let layout = Layout::new([4; 3], [4.0; 3], [Ends::Periodic, side, side]).unwrap();
        let flow = Faces::zeros(&layout).unwrap().close();
        let speed = |d| {
            PointProbe::new(&layout, [1.0, d, d])
                .unwrap()
                .velocity(&flow)
                .unwrap()[0]
        };
        assert_eq!(speed(0.0), f64::MAX);
        assert_eq!(speed(0.25), 0.75 * f64::MAX);
    }

    #[test]
    fn point_probe_preserves_a_representable_corner_with_underflowing_weight() {
        let layout = Layout::new(
            [4; 2],
            [4.0; 2],
            [Ends::Walls {
                lower: [0.0; 2],
                upper: [0.0; 2],
            }; 2],
        )
        .unwrap();
        let flow = Faces::sample(&layout, |a, _| if a == 0 { 2.0f64.powi(1000) } else { 0.0 })
            .unwrap()
            .close();
        let t = 2.0f64.powi(-600);
        let probe = PointProbe::new(&layout, [t, 0.5 * t]).unwrap();
        assert_eq!(probe.velocity(&flow).unwrap()[0], 2.0f64.powi(-200));
    }

    #[test]
    fn point_probe_distinguishes_equal_positive_distances_from_a_wall_intersection() {
        let ends = [
            Ends::Walls {
                lower: [0.0; 2],
                upper: [0.0; 2],
            },
            Ends::Walls {
                lower: [1.0, 0.0],
                upper: [0.0; 2],
            },
        ];
        let layout = Layout::new([4; 2], [8.0, 16.0], ends).unwrap();
        let velocity = Faces::zeros(&layout).unwrap().close();
        let speed = |position| {
            PointProbe::new(&layout, position)
                .unwrap()
                .velocity(&velocity)
                .unwrap()[0]
        };
        let tiny = f64::from_bits(1);
        assert_eq!(speed([0.0, 0.0]), 0.0);
        assert_eq!(speed([tiny, 0.0]), 1.0);
        assert_eq!(speed([tiny, tiny]), 0.5);
        assert_eq!(speed([tiny, 2.0 * tiny]), 1.0 / 3.0);
    }

    #[test]
    fn point_probe_reuses_geometry_and_reads_live_values_at_a_tiny_offset() {
        let wall = Ends::Walls {
            lower: [0.0; 2],
            upper: [0.0; 2],
        };
        let layout = Layout::new([4; 2], [16.0; 2], [wall; 2]).unwrap();
        let probe = PointProbe::new(&layout, [f64::from_bits(1), 2.0]).unwrap();
        for sign in [1.0_f64, -1.0, 0.0] {
            let field = Faces::sample(&layout, |a, _| {
                if a == 0 {
                    sign * 2.0f64.powi(1000)
                } else {
                    0.0
                }
            })
            .unwrap()
            .close();
            assert_eq!(probe.velocity(&field).unwrap()[0], sign * 2.0f64.powi(-76));
        }
    }

    #[test]
    fn point_probe_at_a_grid_node_does_not_read_unused_nan_corners() {
        let layout = Layout::new([3; 3], [3.0; 3], [Ends::Periodic; 3]).unwrap();
        let mut cells = Cells::zeros(&layout).unwrap();
        cells.values_mut().fill(f64::NAN);
        cells.values_mut()[13] = f64::MAX;
        let probe = PointProbe::new(&layout, [1.5; 3]).unwrap();
        assert_eq!(probe.cells(&cells).unwrap(), f64::MAX);
    }

    proptest::proptest! {
        #[test]
        fn positive_physical_gaps_survive_normalization(
            exponent in 0i32..=511,
            bits in 1u64..=(1u64 << 52),
        ) {
            let gap = f64::from_bits(bits);
            let span = 2.0f64.powi(exponent);
            let w = fraction(gap, span);
            proptest::prop_assert!(w.is_normal());
            proptest::prop_assert_eq!(w, gap * 2.0f64.powi(640 - exponent));
        }

        #[test]
        fn inverse_distance_wall_speeds_round_to_the_nearest_word(
            bits in proptest::array::uniform2(proptest::num::u64::ANY),
            gaps in proptest::array::uniform3(1..=WEIGHT_ONE.to_bits()),
        ) {
            use num_bigint::BigInt;
            use num_rational::BigRational;

            let [a,b] = bits.map(f64::from_bits);
            proptest::prop_assume!(a.is_finite() && b.is_finite());
            let [x,y,z] = gaps.map(f64::from_bits);
            let walls = [(0.0, x, true), (a, y, false), (b, z, false)];
            let result = blend_corner_walls(&walls);
            let reversed = blend_corner_walls(&[walls[2], walls[1], walls[0]]);
            proptest::prop_assert_eq!(result.to_bits(), reversed.to_bits());

            let rational = |v| BigRational::from_float(v).unwrap();
            let [u,v,w] = [x,y,z].map(|d| rational(d).recip());
            let exact = (rational(a)*&v + rational(b)*&w) / (u+v+w);
            let r = rational(result);
            for neighbor in [result.next_down(), result.next_up()] {
                if let Some(other) = BigRational::from_float(neighbor) {
                    let midpoint = (&r + &other) / BigInt::from(2);
                    if exact == midpoint {
                        proptest::prop_assert_eq!(result.to_bits() & 1, 0);
                    } else {
                        proptest::prop_assert_eq!(exact < midpoint, r < other);
                    }
                }
            }
        }

        #[test]
        fn point_probe_keeps_every_finite_blend_in_the_endpoint_interval(
            a in proptest::num::u64::ANY,
            b in proptest::num::u64::ANY,
            w in 0..=1.0f64.to_bits(),
        ) {
            let (a, b, w) = (f64::from_bits(a), f64::from_bits(b), f64::from_bits(w));
            proptest::prop_assume!(a.is_finite() && b.is_finite());
            let value = blend(a, b, w * WEIGHT_ONE);
            proptest::prop_assert!(value.is_finite() && (a.min(b)..=a.max(b)).contains(&value));
        }

        #[test]
        fn point_probe_matches_integer_trilinear_weights(
            values in proptest::array::uniform8(proptest::num::i16::ANY),
            nums in proptest::array::uniform3(0u16..=1024),
        ) {
            let layout = Layout::new([3; 3], [3.0; 3], [Ends::Periodic; 3]).unwrap();
            let mut cells = Cells::zeros(&layout).unwrap();
            let mut expected = 0i64;
            for (mask, v) in values.into_iter().enumerate() {
                let mut weight = 1;
                let mut address = 0;
                for (axis, n) in nums.into_iter().enumerate() {
                    let high = (mask >> axis) & 1;
                    address = 3 * address + high;
                    weight *= i64::from(if high == 0 { 1024 - n } else { n });
                }
                cells.values_mut()[address] = f64::from(v);
                expected += i64::from(v) * weight;
            }
            let point = nums.map(|n| 0.5 + f64::from(n) / 1024.0);
            let probe = PointProbe::new(&layout, point).unwrap();
            proptest::prop_assert_eq!(probe.cells(&cells).unwrap(), expected as f64 / 2.0f64.powi(30));
        }
    }
}
