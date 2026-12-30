//! Spatial statistics and streaming time averages.

mod kernel;
mod moments;
mod volume;

use std::{collections::TryReserveError, num::NonZeroU64};

use navier_core::staggered::{Cells, ExactSum, Layout, LayoutMismatch};

use super::{advance_index, cell::face_pair};

use crate::flow::Flow;
use moments::{CellMoment, CellUnits, Fluctuation, Products, Sum, centered, merge, quotient};

pub use volume::ScalarStatistics;

/// Why a profile or averager could not be constructed or updated.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum ProfileError {
    #[error("no axis {axis}: the layout has {axes}")]
    Axis { axis: usize, axes: usize },
    #[error("profile axis is {found}, expected {expected}")]
    AxisMismatch { expected: usize, found: usize },
    #[error("output slice has length {found}, expected {expected}")]
    Length { expected: usize, found: usize },
    #[error(transparent)]
    Layout(#[from] LayoutMismatch),
    #[error("sample count exhausted")]
    SampleLimit,
    #[error("not enough memory for profile buffers")]
    Memory(#[from] TryReserveError),
}

/// Instantaneous statistics averaged over all homogeneous axes perpendicular to `axis`.
///
/// Repeated sampling allocates nothing. For finite fields, each layer keeps
/// exact face midpoints, sums and covariance numerators in fixed-point storage.
/// Dividing by the population counts rounds once. A reported square or
/// variance may overflow even when the mean and RMS are representable.
#[derive(Debug, Clone)]
pub struct PlanarProfile<const D: usize> {
    layout: Layout<D>,
    axis: usize,
    plane_count: NonZeroU64,
    positions: Vec<f64>,
    mean_velocity: Vec<[f64; D]>,
    mean_square_velocity: Vec<[f64; D]>,
    variance_velocity: Vec<[f64; D]>,
    reynolds_stress: Vec<[f64; D]>,
    has_scalar: bool,
    mean_scalar: Vec<f64>,
    variance_scalar: Vec<f64>,
    scalar_flux: Vec<f64>,
    /// Exact layer sums (`S_u`, `S_c`) and covariance numerators
    /// (`N * S_xy - S_x * S_y`), retained after sampling so downstream [`ProfileAverager`]
    /// updates avoid intermediate division before cancellation.
    sum_velocity: Vec<[Sum; D]>,
    num_variance_velocity: Vec<[Products; D]>,
    num_reynolds_stress: Vec<[Products; D]>,
    sum_scalar: Vec<Sum>,
    num_scalar_flux: Vec<Products>,
}

fn try_vec<T: Clone>(len: usize, value: T) -> Result<Vec<T>, TryReserveError> {
    let mut out = Vec::new();
    out.try_reserve_exact(len)?;
    out.resize(len, value);
    Ok(out)
}

impl<const D: usize> PlanarProfile<D> {
    /// Pre-allocates zero-initialized profile buffers along `axis` (`0..D`) for `layout`
    /// (with no scalar attached until [`PlanarProfile::sample_into`] is called).
    pub fn new(layout: &Layout<D>, axis: usize) -> Result<Self, ProfileError> {
        if axis >= D {
            return Err(ProfileError::Axis { axis, axes: D });
        }
        let shape = layout.cells();
        let n = shape[axis];
        let total_cells: usize = shape.iter().product();
        let plane_count = NonZeroU64::new((total_cells / n) as u64).expect("nonempty plane");
        let h = layout.spacing()[axis];
        let mut positions = Vec::new();
        positions.try_reserve_exact(n)?;
        for k in 0..n {
            positions.push((k as f64 + 0.5) * h);
        }
        Ok(Self {
            layout: *layout,
            axis,
            plane_count,
            positions,
            mean_velocity: try_vec(n, [0.0; D])?,
            mean_square_velocity: try_vec(n, [0.0; D])?,
            variance_velocity: try_vec(n, [0.0; D])?,
            reynolds_stress: try_vec(n, [0.0; D])?,
            has_scalar: false,
            mean_scalar: try_vec(n, 0.0)?,
            variance_scalar: try_vec(n, 0.0)?,
            scalar_flux: try_vec(n, 0.0)?,
            sum_velocity: try_vec(n, [Sum::ZERO; D])?,
            num_variance_velocity: try_vec(n, [Products::ZERO; D])?,
            num_reynolds_stress: try_vec(n, [Products::ZERO; D])?,
            sum_scalar: try_vec(n, Sum::ZERO)?,
            num_scalar_flux: try_vec(n, Products::ZERO)?,
        })
    }

    /// Allocates and computes a planar profile along `axis` for `flow`.
    pub fn from_flow(flow: &Flow<D>, axis: usize) -> Result<Self, ProfileError> {
        let mut profile = Self::new(flow.velocity().layout(), axis)?;
        profile.sample_into(flow)?;
        Ok(profile)
    }

    /// Recomputes every planar statistic from `flow` in place without heap allocation.
    pub fn sample_into(&mut self, flow: &Flow<D>) -> Result<(), LayoutMismatch> {
        let velocity = flow.velocity();
        if velocity.layout() != &self.layout {
            return Err(LayoutMismatch);
        }
        let shape = self.layout.cells();
        let scalar = flow.scalar();
        self.has_scalar = scalar.is_some();

        let n = self.plane_count;
        for k in 0..shape[self.axis] {
            // Hold only the current plane at full accumulator width.
            let mut sum = [ExactSum::ZERO; D];
            let mut squares = [ExactSum::ZERO; D];
            let mut cross = [ExactSum::ZERO; D];
            let mut dye = ExactSum::ZERO;
            let mut dye_square = ExactSum::ZERO;
            let mut flux = ExactSum::ZERO;
            let mut index = [0; D];
            index[self.axis] = k;
            for _ in 0..n.get() {
                let normal = face_pair(velocity, self.axis, index);
                for comp in 0..D {
                    let face = if comp == self.axis {
                        normal
                    } else {
                        face_pair(velocity, comp, index)
                    };
                    // Use the two half-faces even when their midpoint cannot
                    // be represented. The diagonal stress equals the variance.
                    for x in face {
                        sum[comp].add_scaled_product(0.5, x, 1.0);
                        for y in face {
                            squares[comp].add_scaled_product(0.25, x, y);
                        }
                        if comp != self.axis {
                            for y in normal {
                                cross[comp].add_scaled_product(0.25, x, y);
                            }
                        }
                    }
                }
                if let Some(cells) = scalar {
                    let c = cells.get(index).expect("cell in layout");
                    dye.add(c);
                    dye_square.add_scaled_product(1.0, c, c);
                    for y in normal {
                        flux.add_scaled_product(0.5, y, c);
                    }
                }
                advance_index(&mut index, shape, Some(self.axis));
            }

            let normal = &sum[self.axis];
            for comp in 0..D {
                let x = &sum[comp];
                self.sum_velocity[k][comp] = x.compact().expect("bounded layer sum");
                self.mean_velocity[k][comp] = quotient(x, &[n]);
                self.mean_square_velocity[k][comp] = quotient(&squares[comp], &[n]);
                let variance = centered(&squares[comp], x, x, n);
                let stress = if comp == self.axis {
                    variance
                } else {
                    centered(&cross[comp], x, normal, n)
                };
                self.variance_velocity[k][comp] = kernel::nonnegative(quotient(&variance, &[n, n]));
                self.num_variance_velocity[k][comp] = variance.compact().expect("bounded variance");
                self.reynolds_stress[k][comp] = quotient(&stress, &[n, n]);
                self.num_reynolds_stress[k][comp] = stress.compact().expect("bounded stress");
            }
            if self.has_scalar {
                self.sum_scalar[k] = dye.compact().expect("bounded scalar sum");
                self.mean_scalar[k] = quotient(&dye, &[n]);
                let variance = centered(&dye_square, &dye, &dye, n);
                self.variance_scalar[k] = kernel::nonnegative(quotient(&variance, &[n, n]));
                let covariance = centered(&flux, normal, &dye, n);
                self.num_scalar_flux[k] = covariance.compact().expect("bounded flux");
                self.scalar_flux[k] = quotient(&covariance, &[n, n]);
            }
        }
        Ok(())
    }

    pub fn layout(&self) -> &Layout<D> {
        &self.layout
    }

    pub fn axis(&self) -> usize {
        self.axis
    }

    pub fn positions(&self) -> &[f64] {
        &self.positions
    }

    pub fn mean_velocity(&self) -> &[[f64; D]] {
        &self.mean_velocity
    }

    pub fn mean_square_velocity(&self) -> &[[f64; D]] {
        &self.mean_square_velocity
    }

    pub fn variance_velocity(&self) -> &[[f64; D]] {
        &self.variance_velocity
    }

    /// `<u_i' u_axis'>` for each velocity component `i` along every layer of `axis`.
    pub fn reynolds_stress(&self) -> &[[f64; D]] {
        &self.reynolds_stress
    }

    pub fn mean_scalar(&self) -> Option<&[f64]> {
        self.has_scalar.then_some(&self.mean_scalar)
    }

    pub fn variance_scalar(&self) -> Option<&[f64]> {
        self.has_scalar.then_some(&self.variance_scalar)
    }

    /// Turbulent convective scalar flux `<u_axis' c'>` along every layer of `axis`.
    pub fn scalar_flux(&self) -> Option<&[f64]> {
        self.has_scalar.then_some(&self.scalar_flux)
    }
}

/// Streaming field mean and population fluctuations.
///
/// Each cell retains the four leading components of its running sum.
/// Updates can discard a fifth component. The mean is rounded before
/// that truncation. Subsequent updates use the retained components.
/// Squared deviations use a separate scale to preserve the RMS.
#[derive(Debug, Clone)]
pub struct FieldAverager<const D: usize> {
    samples: u64,
    mean: Cells<D>,
    moments: Vec<CellMoment>,
    units: Vec<CellUnits>,
}

fn next_count(old: u64) -> Result<NonZeroU64, ProfileError> {
    kernel::next(old)
        .and_then(NonZeroU64::new)
        .ok_or(ProfileError::SampleLimit)
}

impl<const D: usize> FieldAverager<D> {
    pub fn new(layout: &Layout<D>) -> Result<Self, TryReserveError> {
        let mean = Cells::zeros(layout)?;
        let moments = try_vec(mean.values().len(), CellMoment::default())?;
        let units = try_vec(mean.values().len(), CellUnits::default())?;
        Ok(Self {
            samples: 0,
            mean,
            moments,
            units,
        })
    }

    pub fn layout(&self) -> &Layout<D> {
        self.mean.layout()
    }

    pub fn samples(&self) -> u64 {
        self.samples
    }

    pub fn mean(&self) -> &Cells<D> {
        &self.mean
    }

    pub fn reset(&mut self) {
        self.samples = 0;
        self.mean.values_mut().fill(0.0);
        self.moments.fill(CellMoment::default());
        self.units.fill(CellUnits::default());
    }

    /// Records one field without allocation. Layout mismatch and counter
    /// exhaustion leave the previous statistics intact.
    pub fn record(&mut self, field: &Cells<D>) -> Result<(), ProfileError> {
        if field.layout() != self.mean.layout() {
            return Err(ProfileError::Layout(LayoutMismatch));
        }
        let next = next_count(self.samples)?;
        let states = self.moments.iter_mut().zip(&mut self.units);
        let samples = self.mean.values_mut().iter_mut().zip(field.values());
        for ((moment, units), (mean, &value)) in states.zip(samples) {
            *mean = moment.record(units, value, next);
        }
        self.samples = next.get();
        Ok(())
    }

    /// Writes population variance into `out` without heap allocation.
    pub fn variance_into(&self, out: &mut Cells<D>) -> Result<(), LayoutMismatch> {
        if out.layout() != self.mean.layout() {
            return Err(LayoutMismatch);
        }
        for (dst, (moment, &units)) in out
            .values_mut()
            .iter_mut()
            .zip(self.moments.iter().zip(&self.units))
        {
            *dst = moment.fluctuation(units).variance(self.samples);
        }
        Ok(())
    }

    /// Writes the population standard deviation without rounding the unscaled
    /// variance first. An empty sequence produces zero.
    pub fn rms_into(&self, out: &mut Cells<D>) -> Result<(), LayoutMismatch> {
        if out.layout() != self.mean.layout() {
            return Err(LayoutMismatch);
        }
        for (dst, (moment, &units)) in out
            .values_mut()
            .iter_mut()
            .zip(self.moments.iter().zip(&self.units))
        {
            *dst = moment.fluctuation(units).rms(self.samples);
        }
        Ok(())
    }

    /// Allocates and returns a new `Cells<D>` holding the root-mean-square fluctuation.
    pub fn rms(&self) -> Result<Cells<D>, TryReserveError> {
        let mut out = Cells::zeros(self.mean.layout())?;
        self.rms_into(&mut out)
            .expect("rms buffer matches averager layout");
        Ok(out)
    }
}

struct Observation {
    velocity: NonZeroU64,
    scalar: Option<NonZeroU64>,
}

#[derive(Debug, Clone)]
struct ProfileAccum<const D: usize> {
    plane_count: NonZeroU64,
    samples: u64,
    scalar_samples: u64,
    mean_velocity: Vec<[f64; D]>,
    sum_velocity: Vec<[Sum; D]>,
    m2_velocity: Vec<[Fluctuation; D]>,
    mean_reynolds_stress: Vec<[f64; D]>,
    sum_reynolds_stress: Vec<[Products; D]>,
    mean_variance_velocity: Vec<[f64; D]>,
    sum_variance_velocity: Vec<[Products; D]>,
    mean_scalar: Vec<f64>,
    sum_scalar: Vec<Sum>,
    m2_scalar: Vec<Fluctuation>,
    mean_scalar_flux: Vec<f64>,
    sum_scalar_flux: Vec<Products>,
}

impl<const D: usize> ProfileAccum<D> {
    fn new(n: usize, plane_count: NonZeroU64) -> Result<Self, TryReserveError> {
        Ok(Self {
            plane_count,
            samples: 0,
            scalar_samples: 0,
            mean_velocity: try_vec(n, [0.0; D])?,
            sum_velocity: try_vec(n, [Sum::ZERO; D])?,
            m2_velocity: try_vec(n, [Fluctuation::default(); D])?,
            mean_reynolds_stress: try_vec(n, [0.0; D])?,
            sum_reynolds_stress: try_vec(n, [Products::ZERO; D])?,
            mean_variance_velocity: try_vec(n, [0.0; D])?,
            sum_variance_velocity: try_vec(n, [Products::ZERO; D])?,
            mean_scalar: try_vec(n, 0.0)?,
            sum_scalar: try_vec(n, Sum::ZERO)?,
            m2_scalar: try_vec(n, Fluctuation::default())?,
            mean_scalar_flux: try_vec(n, 0.0)?,
            sum_scalar_flux: try_vec(n, Products::ZERO)?,
        })
    }

    fn reset(&mut self) {
        self.samples = 0;
        self.scalar_samples = 0;
        self.mean_velocity.fill([0.0; D]);
        self.m2_velocity.fill([Fluctuation::default(); D]);
        self.mean_reynolds_stress.fill([0.0; D]);
        self.mean_variance_velocity.fill([0.0; D]);
        self.mean_scalar.fill(0.0);
        self.m2_scalar.fill(Fluctuation::default());
        self.mean_scalar_flux.fill(0.0);
        self.sum_velocity.fill([Sum::ZERO; D]);
        self.sum_variance_velocity.fill([Products::ZERO; D]);
        self.sum_reynolds_stress.fill([Products::ZERO; D]);
        self.sum_scalar.fill(Sum::ZERO);
        self.sum_scalar_flux.fill(Products::ZERO);
    }

    fn next(&self, has_scalar: bool) -> Result<Observation, ProfileError> {
        Ok(Observation {
            velocity: next_count(self.samples)?,
            scalar: has_scalar
                .then(|| next_count(self.scalar_samples))
                .transpose()?,
        })
    }

    fn record(&mut self, profile: &PlanarProfile<D>, observation: Observation) {
        let next = observation.velocity;
        let n = self.plane_count;
        for k in 0..self.mean_velocity.len() {
            for comp in 0..D {
                self.mean_velocity[k][comp] = self.m2_velocity[k][comp].record(
                    &mut self.sum_velocity[k][comp],
                    &profile.sum_velocity[k][comp],
                    n,
                    next,
                );
                self.mean_reynolds_stress[k][comp] = merge(
                    &mut self.sum_reynolds_stress[k][comp],
                    &profile.num_reynolds_stress[k][comp],
                    n,
                    next,
                );
                self.mean_variance_velocity[k][comp] = kernel::nonnegative(merge(
                    &mut self.sum_variance_velocity[k][comp],
                    &profile.num_variance_velocity[k][comp],
                    n,
                    next,
                ));
            }
        }
        if let Some(scalar) = observation.scalar {
            for k in 0..self.mean_scalar.len() {
                self.mean_scalar[k] = self.m2_scalar[k].record(
                    &mut self.sum_scalar[k],
                    &profile.sum_scalar[k],
                    n,
                    scalar,
                );
                self.mean_scalar_flux[k] = merge(
                    &mut self.sum_scalar_flux[k],
                    &profile.num_scalar_flux[k],
                    n,
                    scalar,
                );
            }
            self.scalar_samples = scalar.get();
        }
        self.samples = next.get();
    }
}

/// Streaming mean and RMS of [`PlanarProfile`] observations.
///
/// Exact layer sums and covariance numerators are merged before division.
/// Temporal deviations use the unrounded layer sums and scaled Welford
/// updates. Only observations with a scalar enter its statistics.
#[derive(Debug, Clone)]
pub struct ProfileAverager<const D: usize> {
    scratch: PlanarProfile<D>,
    accum: ProfileAccum<D>,
}

impl<const D: usize> ProfileAverager<D> {
    pub fn new(layout: &Layout<D>, axis: usize) -> Result<Self, ProfileError> {
        let scratch = PlanarProfile::new(layout, axis)?;
        let n = scratch.positions().len();
        let plane_count = scratch.plane_count;
        Ok(Self {
            scratch,
            accum: ProfileAccum::new(n, plane_count)?,
        })
    }

    pub fn layout(&self) -> &Layout<D> {
        self.scratch.layout()
    }

    pub fn axis(&self) -> usize {
        self.scratch.axis()
    }

    pub fn positions(&self) -> &[f64] {
        self.scratch.positions()
    }

    pub fn samples(&self) -> u64 {
        self.accum.samples
    }

    pub fn reset(&mut self) {
        self.accum.reset();
    }

    /// Samples `flow` into internal scratch and incorporates the resulting planar profile
    /// into the running averages without heap allocation. A layout mismatch
    /// or an exhausted sample counter leaves the averager unchanged.
    pub fn record_flow(&mut self, flow: &Flow<D>) -> Result<(), ProfileError> {
        let next = self.accum.next(flow.scalar().is_some())?;
        self.scratch.sample_into(flow)?;
        self.accum.record(&self.scratch, next);
        Ok(())
    }

    /// Incorporates an externally computed [`PlanarProfile`] without heap allocation.
    ///
    /// Recording a newly constructed [`PlanarProfile::new`] that has not yet been sampled
    /// counts as a zero-valued velocity observation (with no scalar).
    pub fn record_profile(&mut self, profile: &PlanarProfile<D>) -> Result<(), ProfileError> {
        if profile.layout() != self.scratch.layout() {
            return Err(ProfileError::Layout(LayoutMismatch));
        }
        if profile.axis() != self.scratch.axis() {
            return Err(ProfileError::AxisMismatch {
                expected: self.scratch.axis(),
                found: profile.axis(),
            });
        }
        let next = self.accum.next(profile.has_scalar)?;
        self.accum.record(profile, next);
        Ok(())
    }

    pub fn mean_velocity(&self) -> &[[f64; D]] {
        &self.accum.mean_velocity
    }

    /// Time-averaged planar variance `<u_i'^2>` (spatial fluctuations about each snapshot's
    /// planar mean).
    pub fn mean_variance_velocity(&self) -> &[[f64; D]] {
        &self.accum.mean_variance_velocity
    }

    /// Time-averaged planar Reynolds stress `<u_i' u_axis'>`.
    pub fn mean_reynolds_stress(&self) -> &[[f64; D]] {
        &self.accum.mean_reynolds_stress
    }

    /// Writes the temporal root-mean-square fluctuation of the planar-mean velocity profile
    /// about its temporal mean (`sqrt(<(u_bar(t) - <u_bar>)^2>)`) into `out` without
    /// allocation. A constant nonzero profile yields zero.
    pub fn temporal_rms_velocity_into(&self, out: &mut [[f64; D]]) -> Result<(), ProfileError> {
        let expected = self.accum.m2_velocity.len();
        if out.len() != expected {
            return Err(ProfileError::Length {
                expected,
                found: out.len(),
            });
        }
        if self.accum.samples == 0 {
            out.fill([0.0; D]);
            return Ok(());
        }
        for (dst, m2) in out.iter_mut().zip(&self.accum.m2_velocity) {
            *dst = m2.map(|v| v.rms(self.accum.samples));
        }
        Ok(())
    }

    pub fn mean_scalar(&self) -> Option<&[f64]> {
        (self.accum.scalar_samples > 0).then_some(&self.accum.mean_scalar)
    }

    pub fn mean_scalar_flux(&self) -> Option<&[f64]> {
        (self.accum.scalar_samples > 0).then_some(&self.accum.mean_scalar_flux)
    }

    /// Writes the temporal root-mean-square fluctuation of the planar-mean scalar profile
    /// about its temporal mean (`sqrt(<(c_bar(t) - <c_bar>)^2>)`) into `out` without
    /// allocation. A constant nonzero profile yields zero.
    pub fn temporal_rms_scalar_into(&self, out: &mut [f64]) -> Result<(), ProfileError> {
        let expected = self.accum.m2_scalar.len();
        if out.len() != expected {
            return Err(ProfileError::Length {
                expected,
                found: out.len(),
            });
        }
        if self.accum.scalar_samples == 0 {
            out.fill(0.0);
            return Ok(());
        }
        for (dst, &m2) in out.iter_mut().zip(&self.accum.m2_scalar) {
            *dst = m2.rms(self.accum.scalar_samples);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::f64::consts::{PI, TAU};

    use super::*;
    use crate::flow::{Domain, Ends, Side, TimeStep, Viscosity, Wall, WallSpeed};

    #[test]
    fn planar_profile_recovers_laminar_shear_and_fluctuation_moments() {
        let domain = Domain::couette([2.0, 1.0], WallSpeed::new(2.0).unwrap()).unwrap();
        let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { -1.0 });
        let flow = Flow::new(
            domain,
            [8, 6],
            Viscosity::new(0.1).unwrap(),
            |axis, [x, y]| {
                if axis == 0 {
                    2.0 * y + 0.1 * PI * (PI * x).sin() * (PI * y).sin() * (PI * y).cos()
                } else {
                    -0.05 * PI * (PI * x).cos() * (PI * y).sin().powi(2)
                }
            },
        )
        .unwrap()
        .with_scalar(0.1, sides, |[x, y]| {
            1.0 - 2.0 * y + 0.5 * (TAU * x / 2.0).sin()
        })
        .unwrap();

        let profile = PlanarProfile::from_flow(&flow, 1).unwrap();
        assert_eq!(profile.positions().len(), 6);
        for (k, &y) in profile.positions().iter().enumerate() {
            assert!((profile.mean_velocity()[k][0] - 2.0 * y).abs() < 1e-12);
            assert!(profile.mean_velocity()[k][1].abs() < 1e-12);
            assert!(profile.variance_velocity()[k][0] > 0.0);
            assert!(profile.variance_velocity()[k][1] > 0.0);
            let expected_ms =
                profile.mean_velocity()[k][0].powi(2) + profile.variance_velocity()[k][0];
            assert!((profile.mean_square_velocity()[k][0] - expected_ms).abs() < 1e-12);
            assert!((profile.mean_scalar().unwrap()[k] - (1.0 - 2.0 * y)).abs() < 1e-12);
            assert!((profile.variance_scalar().unwrap()[k] - 0.125).abs() < 1e-12);
        }
        assert!(matches!(
            PlanarProfile::new(flow.velocity().layout(), 2),
            Err(ProfileError::Axis { axis: 2, axes: 2 })
        ));
    }

    #[test]
    fn field_and_profile_averagers_match_exact_welford_moments() {
        let domain = Domain::periodic([1.0, 1.0]).unwrap();
        let mut flow = Flow::at_rest(domain, [4, 4], Viscosity::new(0.01).unwrap())
            .unwrap()
            .with_scalar(0.01, |_, _| Side::Insulated, |_| 1.0)
            .unwrap();
        let layout = *flow.velocity().layout();
        let mut favg = FieldAverager::new(&layout).unwrap();
        let mut pavg = ProfileAverager::new(&layout, 1).unwrap();

        for val in [1.0, 3.0, 5.0, 7.0] {
            let cells = Cells::sample(&layout, |_| val).unwrap();
            favg.record(&cells).unwrap();
            flow = Flow::at_rest(domain, [4, 4], Viscosity::new(0.01).unwrap())
                .unwrap()
                .with_scalar(0.01, |_, _| Side::Insulated, |_| val)
                .unwrap();
            pavg.record_flow(&flow).unwrap();
        }
        assert_eq!(favg.samples(), 4);
        assert_eq!(pavg.samples(), 4);
        for &m in favg.mean().values() {
            assert!((m - 4.0).abs() < 1e-14);
        }
        let rms = favg.rms().unwrap();
        for &r in rms.values() {
            assert!((r - 5.0_f64.sqrt()).abs() < 1e-14);
        }
        for &m in pavg.mean_scalar().unwrap() {
            assert!((m - 4.0).abs() < 1e-14);
        }
        let mut s_rms = vec![0.0; 4];
        pavg.temporal_rms_scalar_into(&mut s_rms).unwrap();
        for &r in &s_rms {
            assert!((r - 5.0_f64.sqrt()).abs() < 1e-14);
        }
        assert!(matches!(
            pavg.temporal_rms_scalar_into(&mut [0.0; 2]),
            Err(ProfileError::Length {
                expected: 4,
                found: 2
            })
        ));
        flow.step(TimeStep::Fixed(1e-3)).unwrap();
        pavg.record_flow(&flow).unwrap();
        assert_eq!(pavg.samples(), 5);
    }

    #[test]
    fn averagers_preserve_nan_rather_than_clamping_to_zero() {
        let domain = Domain::periodic([1.0, 1.0]).unwrap();
        let flow = Flow::at_rest(domain, [4, 4], Viscosity::ZERO).unwrap();
        let layout = *flow.velocity().layout();
        let mut favg = FieldAverager::new(&layout).unwrap();
        let mut cells = Cells::zeros(&layout).unwrap();
        cells.values_mut()[3] = f64::NAN;
        favg.record(&cells).unwrap();
        assert!(favg.mean().values()[3].is_nan());
        let mut var = Cells::zeros(&layout).unwrap();
        favg.variance_into(&mut var).unwrap();
        assert!(var.values()[3].is_nan());
        assert!(favg.rms().unwrap().values()[3].is_nan());
    }

    #[test]
    fn planar_profile_recovers_correlated_reynolds_stress_scalar_flux_and_offset_stability() {
        let domain = Domain::periodic([1.0, 1.0]).unwrap();
        let offset = 1_000_000_000_000.125;
        let shifted = Flow::at_rest(domain, [64, 64], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, |_, _| Side::Insulated, |_| offset)
            .unwrap();
        let shifted_profile = PlanarProfile::from_flow(&shifted, 1).unwrap();
        for (&m, &v) in shifted_profile
            .mean_scalar()
            .unwrap()
            .iter()
            .zip(shifted_profile.variance_scalar().unwrap())
        {
            assert_eq!(m, offset);
            assert_eq!(v, 0.0);
        }

        let flow = Flow::new(domain, [16, 16], Viscosity::ZERO, |_, [x, y]| {
            (TAU * (x - y)).cos()
        })
        .unwrap()
        .with_scalar(0.0, |_, _| Side::Insulated, |[x, y]| (TAU * (x - y)).cos())
        .unwrap();
        let profile = PlanarProfile::from_flow(&flow, 1).unwrap();
        for k in 0..16 {
            assert!(profile.reynolds_stress()[k][0] > 0.4);
            assert!(profile.scalar_flux().unwrap()[k] > 0.4);
        }
        let layout = *flow.velocity().layout();
        let mut by_flow = ProfileAverager::new(&layout, 1).unwrap();
        let mut by_profile = ProfileAverager::new(&layout, 1).unwrap();
        by_flow.record_flow(&flow).unwrap();
        by_profile.record_profile(&profile).unwrap();
        assert_eq!(by_flow.mean_velocity(), by_profile.mean_velocity());
        assert_eq!(
            by_flow.mean_reynolds_stress(),
            by_profile.mean_reynolds_stress()
        );
        assert_eq!(by_flow.mean_scalar(), by_profile.mean_scalar());
        assert_eq!(by_flow.mean_scalar_flux(), by_profile.mean_scalar_flux());

        let mut mixed = ProfileAverager::new(&layout, 1).unwrap();
        let v1 = Flow::new(domain, [16, 16], Viscosity::ZERO, |axis, _| {
            if axis == 0 { 1.0 } else { 0.0 }
        })
        .unwrap();
        let v3 = Flow::new(domain, [16, 16], Viscosity::ZERO, |axis, _| {
            if axis == 0 { 3.0 } else { 0.0 }
        })
        .unwrap()
        .with_scalar(0.0, |_, _| Side::Insulated, |_| 2.0)
        .unwrap();
        mixed.record_flow(&v1).unwrap();
        assert!(mixed.mean_scalar().is_none());
        mixed.record_flow(&v3).unwrap();
        assert_eq!(mixed.samples(), 2);
        assert_eq!(mixed.mean_scalar().unwrap()[0], 2.0);
        let mut vel_rms = [[0.0; 2]; 16];
        mixed.temporal_rms_velocity_into(&mut vel_rms).unwrap();
        assert!((mixed.mean_velocity()[0][0] - 2.0).abs() < 1e-14);
        assert!((vel_rms[0][0] - 1.0).abs() < 1e-14);

        let other = Flow::at_rest(domain, [8, 8], Viscosity::ZERO).unwrap();
        assert!(matches!(
            mixed.record_flow(&other),
            Err(ProfileError::Layout(LayoutMismatch))
        ));
        assert_eq!(mixed.samples(), 2);
        assert!((mixed.mean_velocity()[0][0] - 2.0).abs() < 1e-14);

        let wrong_axis = PlanarProfile::from_flow(&v3, 0).unwrap();
        assert!(matches!(
            mixed.record_profile(&wrong_axis),
            Err(ProfileError::AxisMismatch {
                expected: 1,
                found: 0
            })
        ));

        // Distinguish steady spatial variance (nonzero mean_variance_velocity) from temporal
        // fluctuation of the planar mean (zero temporal RMS when repeating the same snapshot).
        let mut steady_wave = ProfileAverager::new(&layout, 1).unwrap();
        for _ in 0..3 {
            steady_wave.record_flow(&flow).unwrap();
        }
        let mut steady_rms = [[0.0; 2]; 16];
        steady_wave
            .temporal_rms_velocity_into(&mut steady_rms)
            .unwrap();
        for (var, &rms) in steady_wave.mean_variance_velocity().iter().zip(&steady_rms) {
            assert!(var[0] > 0.4);
            assert_eq!(rms, [0.0, 0.0]);
        }

        mixed.reset();
        assert_eq!(mixed.samples(), 0);
        assert!(mixed.mean_scalar().is_none());
    }

    #[test]
    fn expansion_covariances_and_compensated_averagers_survive_cancellation() {
        let domain = Domain::periodic([1.0, 1.0]).unwrap();
        let flow_a = Flow::at_rest(domain, [3, 3], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, |_, _| Side::Insulated, |_| 1e12)
            .unwrap();
        let flow_b = Flow::at_rest(domain, [3, 3], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, |_, _| Side::Insulated, |_| 1e12 + 1.0)
            .unwrap();
        let layout = *flow_a.velocity().layout();

        let mut favg = FieldAverager::new(&layout).unwrap();
        let mut pavg = ProfileAverager::new(&layout, 1).unwrap();
        let prof_a = PlanarProfile::from_flow(&flow_a, 1).unwrap();
        let prof_b = PlanarProfile::from_flow(&flow_b, 1).unwrap();
        for _ in 0..16_384 {
            favg.record(flow_a.scalar().unwrap()).unwrap();
            pavg.record_profile(&prof_a).unwrap();
        }
        for _ in 0..16_384 {
            favg.record(flow_b.scalar().unwrap()).unwrap();
            pavg.record_profile(&prof_b).unwrap();
        }
        assert!((favg.mean().values()[0] - (1e12 + 0.5)).abs() < 1e-9);
        let mut var = Cells::zeros(&layout).unwrap();
        favg.variance_into(&mut var).unwrap();
        assert!((var.values()[0] - 0.25).abs() < 1e-9);
        assert!((favg.rms().unwrap().values()[0] - 0.5).abs() < 1e-9);
        assert!((pavg.mean_scalar().unwrap()[0] - (1e12 + 0.5)).abs() < 1e-9);
        let mut s_rms = [0.0; 3];
        pavg.temporal_rms_scalar_into(&mut s_rms).unwrap();
        assert!((s_rms[0] - 0.5).abs() < 1e-9);

        // Alternating 1e16 and 1e16 + 2.0 has exact population variance 1.0.
        let base = 1e16_f64;
        let alt = Flow::at_rest(domain, [8, 4], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                0.0,
                |_, _| Side::Insulated,
                |[x, _]| {
                    if ((x * 8.0).floor() as usize).is_multiple_of(2) {
                        base
                    } else {
                        base + 2.0
                    }
                },
            )
            .unwrap();
        let alt_profile = PlanarProfile::from_flow(&alt, 1).unwrap();
        for &v in alt_profile.variance_scalar().unwrap() {
            assert!((v - 1.0).abs() < 1e-12, "expected variance 1.0, got {v}");
        }

        // Sub-ULP temporal fluctuations of planar means: (1e16, 1e16 - 2) vs (1e16, 1e16 + 2)
        // have exact layer means 1e16 - 1 and 1e16 + 1, so temporal RMS must be 1.0 on both
        // record_flow and record_profile.
        let snap_lo = Flow::at_rest(domain, [4, 4], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                0.0,
                |_, _| Side::Insulated,
                |[x, _]| {
                    if ((x * 4.0).floor() as usize).is_multiple_of(2) {
                        base
                    } else {
                        base - 2.0
                    }
                },
            )
            .unwrap();
        let snap_hi = Flow::at_rest(domain, [4, 4], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                0.0,
                |_, _| Side::Insulated,
                |[x, _]| {
                    if ((x * 4.0).floor() as usize).is_multiple_of(2) {
                        base
                    } else {
                        base + 2.0
                    }
                },
            )
            .unwrap();
        let l4 = *snap_lo.velocity().layout();
        let mut by_flow = ProfileAverager::new(&l4, 1).unwrap();
        let mut by_prof = ProfileAverager::new(&l4, 1).unwrap();
        by_flow.record_flow(&snap_lo).unwrap();
        by_flow.record_flow(&snap_hi).unwrap();
        by_prof
            .record_profile(&PlanarProfile::from_flow(&snap_lo, 1).unwrap())
            .unwrap();
        by_prof
            .record_profile(&PlanarProfile::from_flow(&snap_hi, 1).unwrap())
            .unwrap();
        let (mut rms_flow, mut rms_prof) = ([0.0; 4], [0.0; 4]);
        by_flow.temporal_rms_scalar_into(&mut rms_flow).unwrap();
        by_prof.temporal_rms_scalar_into(&mut rms_prof).unwrap();
        for k in 0..4 {
            assert!((rms_flow[k] - 1.0).abs() < 1e-12);
            assert!((rms_prof[k] - 1.0).abs() < 1e-12);
        }

        // Repeated identical profile with widely separated mean components
        // [2^112 + 2^60, 4, 0, 0] must keep exact zero temporal RMS across 6+ recordings.
        let wide_val = 2.0_f64.powi(112) + 2.0_f64.powi(60);
        let wide_flow = Flow::at_rest(domain, [4, 4], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                0.0,
                |_, _| Side::Insulated,
                |[x, _]| match (x * 4.0).floor() as usize {
                    0 => wide_val,
                    1 => 4.0,
                    _ => 0.0,
                },
            )
            .unwrap();
        let wide_prof = PlanarProfile::from_flow(&wide_flow, 1).unwrap();
        let mut rep_flow = ProfileAverager::new(&l4, 1).unwrap();
        let mut rep_prof = ProfileAverager::new(&l4, 1).unwrap();
        for _ in 0..6 {
            rep_flow.record_flow(&wide_flow).unwrap();
            rep_prof.record_profile(&wide_prof).unwrap();
        }
        let (mut rep_rms_flow, mut rep_rms_prof) = ([0.0; 4], [0.0; 4]);
        rep_flow
            .temporal_rms_scalar_into(&mut rep_rms_flow)
            .unwrap();
        rep_prof
            .temporal_rms_scalar_into(&mut rep_rms_prof)
            .unwrap();
        for k in 0..4 {
            assert_eq!(rep_rms_flow[k], 0.0);
            assert_eq!(rep_rms_prof[k], 0.0);
        }

        // Mixed-sign, mixed-magnitude streaming mean [2^56, 1, -2^56] -> 1/3.
        let huge = 2.0_f64.powi(56);
        let mut favg_mix = FieldAverager::new(&l4).unwrap();
        let mut pavg_mix = ProfileAverager::new(&l4, 1).unwrap();
        for val in [huge, 1.0, -huge] {
            let cells = Cells::sample(&l4, |_| val).unwrap();
            favg_mix.record(&cells).unwrap();
            let f = Flow::at_rest(domain, [4, 4], Viscosity::ZERO)
                .unwrap()
                .with_scalar(0.0, |_, _| Side::Insulated, |_| val)
                .unwrap();
            pavg_mix.record_flow(&f).unwrap();
        }
        assert!((favg_mix.mean().values()[0] - 1.0 / 3.0).abs() < 1e-14);
        assert!((pavg_mix.mean_scalar().unwrap()[0] - 1.0 / 3.0).abs() < 1e-14);

        // Divergence-free large-offset velocity with unrepresentable face midpoints 1e16 +/- 1.
        let div_free_offset = Flow::new(domain, [4, 4], Viscosity::ZERO, |axis, [x, y]| {
            if axis == 0 {
                let i = (x * 4.0).round() as usize;
                let j = (y * 4.0).floor() as usize;
                let sign = if j.is_multiple_of(2) { 1.0 } else { -1.0 };
                base + 2.0 * (i % 2) as f64 * sign
            } else {
                let i = (x * 4.0).floor() as usize;
                let j = (y * 4.0).round() as usize;
                if (i + j).is_multiple_of(2) { 1.0 } else { -1.0 }
            }
        })
        .unwrap()
        .with_scalar(
            0.0,
            |_, _| Side::Insulated,
            |[_, y]| {
                let j = (y * 4.0).floor() as usize;
                if j.is_multiple_of(2) { 1.0 } else { -1.0 }
            },
        )
        .unwrap();
        let offset_prof = PlanarProfile::from_flow(&div_free_offset, 0).unwrap();
        for k in 0..4 {
            assert!((offset_prof.variance_velocity()[k][0] - 1.0).abs() < 1e-12);
            assert!((offset_prof.scalar_flux().unwrap()[k] - 1.0).abs() < 1e-12);
        }

        // Mixed-magnitude cancellation with nonzero scalar mean 0.75 -> flux -0.25.
        let nonzero_mean = Flow::new(domain, [4, 4], Viscosity::ZERO, |axis, [x, _]| {
            if axis == 0 {
                0.0
            } else if (x * 4.0).floor() as usize == 2 {
                -3.0
            } else {
                1.0
            }
        })
        .unwrap()
        .with_scalar(
            0.0,
            |_, _| Side::Insulated,
            |[x, _]| match (x * 4.0).floor() as usize {
                0 => huge,
                1 => 2.0,
                2 => 1.0,
                _ => -huge,
            },
        )
        .unwrap();
        let nz_prof = PlanarProfile::from_flow(&nonzero_mean, 1).unwrap();
        for (&m, &flux) in nz_prof
            .mean_scalar()
            .unwrap()
            .iter()
            .zip(nz_prof.scalar_flux().unwrap())
        {
            assert!((m - 0.75).abs() < 1e-14);
            assert!((flux - (-0.25)).abs() < 1e-14);
        }

        // Three-scale sign-reversal regression: u_y = [B, B, 9, -2B], c = [B, -B, 1, 2^-54]
        // (B = 2^56) has exact covariance -0.3125 - (9/16) * 2^-54; rounding deviations to
        // two components would lose the 2^-56 scalar mean tail and report +0.1875.
        let three_scale = Flow::new(domain, [4, 4], Viscosity::ZERO, |axis, [x, _]| {
            if axis == 0 {
                0.0
            } else {
                match (x * 4.0).floor() as usize {
                    0 | 1 => huge,
                    2 => 9.0,
                    _ => -2.0 * huge,
                }
            }
        })
        .unwrap()
        .with_scalar(
            0.0,
            |_, _| Side::Insulated,
            |[x, _]| match (x * 4.0).floor() as usize {
                0 => huge,
                1 => -huge,
                2 => 1.0,
                _ => 2.0_f64.powi(-54),
            },
        )
        .unwrap();
        let three_prof = PlanarProfile::from_flow(&three_scale, 1).unwrap();
        for &flux in three_prof.scalar_flux().unwrap() {
            assert!(
                (flux - (-0.3125)).abs() < 1e-14,
                "expected scalar flux -0.3125, got {flux}"
            );
        }

        // Large offsets in BOTH centered operands (B = 2^56, both means = 1.0): exact +0.25.
        let both_large = Flow::new(domain, [8, 4], Viscosity::ZERO, |axis, [x, _]| {
            if axis == 0 {
                0.0
            } else {
                match (x * 8.0).floor() as usize {
                    0 | 1 => huge,
                    2 | 3 => -huge,
                    4 => 8.0,
                    _ => 0.0,
                }
            }
        })
        .unwrap()
        .with_scalar(
            0.0,
            |_, _| Side::Insulated,
            |[x, _]| match (x * 8.0).floor() as usize {
                0 | 2 => huge,
                1 | 3 => -huge,
                4 => 1.25,
                5 => 6.75,
                _ => 0.0,
            },
        )
        .unwrap();
        let both_prof = PlanarProfile::from_flow(&both_large, 1).unwrap();
        for k in 0..4 {
            assert!((both_prof.mean_velocity()[k][1] - 1.0).abs() < 1e-14);
            assert!((both_prof.mean_scalar().unwrap()[k] - 1.0).abs() < 1e-14);
            assert!(
                (both_prof.scalar_flux().unwrap()[k] - 0.25).abs() < 1e-14,
                "expected +0.25, got {}",
                both_prof.scalar_flux().unwrap()[k]
            );
        }

        // Four-part FieldAverager cancellation across ~106-bit intermediate sum + 53-bit
        // offset: 64 * 2^100, 2^53, 1, -2^53, 64 * -2^100 must yield exact mean 1 / 131.
        let mut favg_deep = FieldAverager::new(&l4).unwrap();
        let big100 = 2.0_f64.powi(100);
        let mid53 = 2.0_f64.powi(53);
        let c_pos100 = Cells::sample(&l4, |_| big100).unwrap();
        let c_neg100 = Cells::sample(&l4, |_| -big100).unwrap();
        let c_pos53 = Cells::sample(&l4, |_| mid53).unwrap();
        let c_neg53 = Cells::sample(&l4, |_| -mid53).unwrap();
        let c_one = Cells::sample(&l4, |_| 1.0).unwrap();
        for _ in 0..64 {
            favg_deep.record(&c_pos100).unwrap();
        }
        favg_deep.record(&c_pos53).unwrap();
        favg_deep.record(&c_one).unwrap();
        favg_deep.record(&c_neg53).unwrap();
        for _ in 0..64 {
            favg_deep.record(&c_neg100).unwrap();
        }
        assert_eq!(favg_deep.samples(), 131);
        assert!(
            (favg_deep.mean().values()[0] - 1.0 / 131.0).abs() < 1e-15,
            "expected 1/131, got {}",
            favg_deep.mean().values()[0]
        );

        // Constant 3-cell plane of 0.1 divides back cleanly via residual-corrected division.
        let const01 = Flow::at_rest(domain, [3, 3], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, |_, _| Side::Insulated, |_| 0.1)
            .unwrap();
        let prof01 = PlanarProfile::from_flow(&const01, 1).unwrap();
        for &m in prof01.mean_scalar().unwrap() {
            assert_eq!(m, 0.1);
        }

        // The fourth component survives cancellation of the larger three.
        let mut favg_four = FieldAverager::new(&l4).unwrap();
        let limbs = [2.0_f64.powi(110), 2.0_f64.powi(56), 4.0, 2.0_f64.powi(-52)];
        for &v in &limbs {
            favg_four
                .record(&Cells::sample(&l4, |_| v).unwrap())
                .unwrap();
        }
        for &v in &limbs[..3] {
            favg_four
                .record(&Cells::sample(&l4, |_| -v).unwrap())
                .unwrap();
        }
        assert!(
            (favg_four.mean().values()[0] - 2.0_f64.powi(-52) / 7.0).abs() < 1e-30,
            "4-limb exact cancellation failed: {}",
            favg_four.mean().values()[0]
        );
        // Pushing a fifth non-overlapping limb stays finite and does not corrupt variance/RMS.
        let mut favg_trunc = FieldAverager::new(&l4).unwrap();
        for &v in &limbs {
            favg_trunc
                .record(&Cells::sample(&l4, |_| v).unwrap())
                .unwrap();
        }
        let tiny_pos = Cells::sample(&l4, |_| 2.0_f64.powi(-54) + 2.0_f64.powi(-106)).unwrap();
        let tiny_neg = Cells::sample(&l4, |_| -2.0_f64.powi(-54)).unwrap();
        for _ in 0..16 {
            favg_trunc.record(&tiny_pos).unwrap();
            favg_trunc.record(&tiny_neg).unwrap();
        }
        assert!(favg_trunc.mean().values()[0].is_finite());
        assert!(favg_trunc.rms().unwrap().values()[0].is_finite());
    }

    #[test]
    fn planar_profile_and_averager_traverse_3d_middle_axis() {
        let domain = Domain::couette([2.0, 1.0, 3.0], WallSpeed::new(2.0).unwrap()).unwrap();
        let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { -1.0 });
        let flow = Flow::new(
            domain,
            [4, 5, 3],
            Viscosity::new(0.1).unwrap(),
            |axis, [_, y, _]| {
                if axis == 0 { 2.0 * y } else { 0.0 }
            },
        )
        .unwrap()
        .with_scalar(0.1, sides, |[x, y, z]| {
            1.0 - 2.0 * y + 0.5 * (TAU * x / 2.0).cos() + 0.25 * (TAU * z / 3.0).sin()
        })
        .unwrap();

        let profile = PlanarProfile::from_flow(&flow, 1).unwrap();
        assert_eq!(profile.positions().len(), 5);
        for (k, &y) in profile.positions().iter().enumerate() {
            assert!((profile.mean_velocity()[k][0] - 2.0 * y).abs() < 1e-12);
            assert!(profile.mean_velocity()[k][1].abs() < 1e-12);
            assert!(profile.mean_velocity()[k][2].abs() < 1e-12);
            assert!((profile.mean_scalar().unwrap()[k] - (1.0 - 2.0 * y)).abs() < 1e-12);
            assert!(profile.variance_scalar().unwrap()[k] > 0.1);
        }
        let mut pavg = ProfileAverager::new(flow.velocity().layout(), 1).unwrap();
        pavg.record_flow(&flow).unwrap();
        assert_eq!(pavg.mean_velocity(), profile.mean_velocity());
        assert_eq!(pavg.mean_scalar(), profile.mean_scalar());
    }

    fn speed(value: f64) -> f64 {
        value.abs().min(2.0_f64.powi(700)).copysign(value)
    }

    fn uniform_snapshot(value: f64) -> Flow<2> {
        // Keep integrated kinetic energy and scalar mass finite while
        // individual squares and unscaled plane sums overflow.
        Flow::new(
            Domain::periodic([3.0 * 2.0_f64.powi(-210); 2]).unwrap(),
            [3; 2],
            Viscosity::ZERO,
            |a, _| {
                if a == 0 { speed(value) } else { 0.0 }
            },
        )
        .unwrap()
        .with_scalar(0.0, |_, _| Side::Insulated, |_| value)
        .unwrap()
    }

    #[test]
    fn extreme_constant_planes_cancel_before_rounding() {
        for value in [f64::MAX, -f64::MAX, f64::from_bits(1)] {
            let flow = uniform_snapshot(value);
            let profile = PlanarProfile::from_flow(&flow, 1).unwrap();
            assert_eq!(profile.mean_velocity(), &[[speed(value), 0.0]; 3]);
            assert_eq!(profile.mean_scalar().unwrap(), &[value; 3]);
            assert_eq!(
                profile.mean_square_velocity()[0][0],
                speed(value) * speed(value)
            );
            assert_eq!(profile.variance_velocity(), &[[0.0; 2]; 3]);
            assert_eq!(profile.variance_scalar().unwrap(), &[0.0; 3]);
            assert_eq!(profile.scalar_flux().unwrap(), &[0.0; 3]);
            let mut average = ProfileAverager::new(profile.layout(), 1).unwrap();
            let mut field = FieldAverager::new(profile.layout()).unwrap();
            for _ in 0..5 {
                average.record_profile(&profile).unwrap();
                field.record(flow.scalar().unwrap()).unwrap();
            }
            assert_eq!(field.mean().values(), &[value; 9]);
            assert_eq!(field.rms().unwrap().values(), &[0.0; 9]);
            let mut rms = [0.0; 3];
            average.temporal_rms_scalar_into(&mut rms).unwrap();
            assert_eq!(rms, [0.0; 3]);
            assert_eq!(average.mean_scalar().unwrap(), &[value; 3]);
            assert_eq!(average.mean_variance_velocity(), &[[0.0; 2]; 3]);
        }
    }

    #[test]
    fn opposite_overflowing_fluxes_leave_the_finite_observation() {
        let h = 2.0_f64.powi(-210);
        let shear = |velocity: f64, dye: f64| {
            let profile = |y: f64| match (y / h) as usize {
                0 => 1.0,
                1 => -1.0,
                _ => 0.0,
            };
            Flow::new(
                Domain::periodic([3.0 * h; 2]).unwrap(),
                [3; 2],
                Viscosity::ZERO,
                |axis, [_, y]| {
                    if axis == 0 {
                        velocity * profile(y)
                    } else {
                        0.0
                    }
                },
            )
            .unwrap()
            .with_scalar(0.0, |_, _| Side::Insulated, |[_, y]| dye * profile(y))
            .unwrap()
        };
        let a = shear(2.0_f64.powi(700), f64::MAX);
        let b = shear(2.0_f64.powi(700), -f64::MAX);
        let c = shear(1.5, 3.0);
        let mut average = ProfileAverager::new(a.velocity().layout(), 0).unwrap();
        for (flow, flux) in [(&a, f64::INFINITY), (&c, 3.0), (&b, f64::NEG_INFINITY)] {
            let profile = PlanarProfile::from_flow(flow, 0).unwrap();
            assert_eq!(profile.scalar_flux().unwrap(), &[flux; 3]);
            average.record_profile(&profile).unwrap();
        }
        assert_eq!(average.mean_scalar_flux().unwrap(), &[1.0; 3]);
        assert_eq!(average.mean_scalar().unwrap(), &[0.0; 3]);
        assert_eq!(average.mean_velocity(), &[[0.0; 2]; 3]);
    }

    #[test]
    fn temporal_rms_survives_both_variance_range_limits() {
        for value in [
            f64::MAX,
            2.0_f64.powi(700),
            2.0_f64.powi(-700),
            f64::from_bits(1),
        ] {
            let first = uniform_snapshot(value);
            let second = uniform_snapshot(-value);
            let layout = first.velocity().layout();
            let mut average = ProfileAverager::new(layout, 1).unwrap();
            let mut field = FieldAverager::new(layout).unwrap();
            for flow in [&first, &second] {
                average.record_flow(flow).unwrap();
                field.record(flow.scalar().unwrap()).unwrap();
            }
            assert_eq!(average.mean_velocity(), &[[0.0; 2]; 3]);
            assert_eq!(field.mean().values(), &[0.0; 9]);
            let mut rms = [0.0; 3];
            average.temporal_rms_scalar_into(&mut rms).unwrap();
            assert_eq!(rms, [value; 3]);
            let mut speeds = [[0.0; 2]; 3];
            average.temporal_rms_velocity_into(&mut speeds).unwrap();
            assert_eq!(speeds, [[speed(value), 0.0]; 3]);
            assert_eq!(field.rms().unwrap().values(), &[value; 9]);
            let mut out = Cells::zeros(layout).unwrap();
            field.variance_into(&mut out).unwrap();
            assert_eq!(out.values(), &[value * value; 9]);
        }
    }

    #[test]
    fn temporal_rms_keeps_accumulated_variance_across_both_scale_changes() {
        for split in [2.0_f64.powi(-400), 2.0_f64.powi(400)] {
            let first = uniform_snapshot(-split / 4.0);
            let layout = first.velocity().layout();
            let mut field = FieldAverager::new(layout).unwrap();
            let mut profile = ProfileAverager::new(layout, 1).unwrap();
            // A nonzero sum of squares precedes a jump from split / 2 to 2 split.
            for flow in [
                first,
                uniform_snapshot(split / 4.0),
                uniform_snapshot(2.0 * split),
                uniform_snapshot(-2.0 * split),
            ] {
                field.record(flow.scalar().unwrap()).unwrap();
                profile.record_flow(&flow).unwrap();
            }
            // The two symmetric pairs have zero mean and variance 65 split² / 32.
            let expected = (65.0_f64 / 32.0).sqrt() * split;
            let mut layers = [0.0; 3];
            profile.temporal_rms_scalar_into(&mut layers).unwrap();
            let cells = field.rms().unwrap();
            for &rms in layers.iter().chain(cells.values()) {
                assert!(
                    rms.to_bits().abs_diff(expected.to_bits()) <= 2,
                    "{rms} vs {expected}"
                );
            }
        }
    }

    #[test]
    fn overflowing_partial_sum_retains_a_subnormal_tail() {
        let layout = Layout::new([3; 2], [3.0; 2], [Ends::Periodic; 2]).unwrap();
        let mut average = FieldAverager::new(&layout).unwrap();
        let tail = f64::from_bits(5);
        for x in [f64::MAX, tail, f64::MAX, -f64::MAX, -f64::MAX] {
            average
                .record(&Cells::sample(&layout, |_| x).unwrap())
                .unwrap();
        }
        assert_eq!(average.mean().values(), &[f64::from_bits(1); 9]);
    }

    #[test]
    fn full_counters_refuse_without_changing_either_population() {
        let flow = uniform_snapshot(7.0);
        let profile = PlanarProfile::from_flow(&flow, 1).unwrap();
        let mut field = FieldAverager::new(profile.layout()).unwrap();
        let mut average = ProfileAverager::new(profile.layout(), 1).unwrap();
        average.record_flow(&flow).unwrap();
        field.record(flow.scalar().unwrap()).unwrap();
        average.accum.samples = u64::MAX;
        field.samples = u64::MAX;
        let other = uniform_snapshot(9.0);
        assert!(matches!(
            field.record(other.scalar().unwrap()),
            Err(ProfileError::SampleLimit)
        ));
        assert!(matches!(
            average.record_flow(&other),
            Err(ProfileError::SampleLimit)
        ));
        assert!(matches!(
            average.record_profile(&profile),
            Err(ProfileError::SampleLimit)
        ));
        assert_eq!(field.mean().values(), &[7.0; 9]);
        assert_eq!(average.mean_scalar().unwrap(), &[7.0; 3]);
        assert_eq!(average.accum.scalar_samples, 1);
        assert_eq!(average.scratch.mean_scalar().unwrap(), &[7.0; 3]);
        assert_eq!((field.samples(), average.samples()), (u64::MAX, u64::MAX));
        field.reset();
        average.reset();
        field.record(other.scalar().unwrap()).unwrap();
        average.record_flow(&other).unwrap();
        assert_eq!(field.mean().values(), &[9.0; 9]);
        assert_eq!(average.mean_scalar().unwrap(), &[9.0; 3]);
    }

    proptest::proptest! {
        #[test]
        fn finite_samples_keep_means_and_rms_finite(
            xs in proptest::collection::vec(proptest::num::u64::ANY, 1..24),
        ) {
            let mut cell = CellMoment::default();
            let mut units = CellUnits::default();
            let mut low = f64::MAX;
            let mut high = -f64::MAX;
            for (i, bits) in xs.into_iter().enumerate() {
                let x = f64::from_bits(bits);
                proptest::prop_assume!(x.is_finite());
                let n = NonZeroU64::new(i as u64 + 1).unwrap();
                low = low.min(x);
                high = high.max(x);
                let mean = cell.record(&mut units, x, n);
                let rms = cell.fluctuation(units).rms(n.get());
                proptest::prop_assert!((low..=high).contains(&mean));
                proptest::prop_assert!(rms >= 0.0 && rms.is_finite());
                proptest::prop_assert!(cell.fluctuation(units).variance(n.get()) >= 0.0);
            }
        }
    }
}
