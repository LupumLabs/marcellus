//! A scalar that the flow carries, such as a temperature or a concentration, and the
//! buoyancy by which it drives the flow in return.
//!
//! The scalar `c` obeys `dc/dt + u . grad c = kappa lap c + s`, with optional
//! volumetric source [`Flow::scalar_source`]. It accelerates the fluid by
//! a constant vector times `c`, as in Boussinesq's approximation: `c` counts from the
//! value at which the fluid is neutral.
//!
//! ```
//! use navier::flow::{Domain, Flow, Side, TimeStep, Viscosity, Wall};
//!
//! // A layer 1 m high and 2 m long, at a Rayleigh number of 5000 and a Prandtl number
//! // of 1, warm below and cold above. A ripple starts the two rolls.
//! let nu = 1.0 / 5000.0_f64.sqrt();
//! let layer = Domain::channel([2.0, 1.0])?;
//! let plates = |_, wall| Side::Held(if wall == Wall::Lower { 0.5 } else { -0.5 });
//! let ripple = |[x, y]: [f64; 2]| {
//!     0.5 - y + 0.1 * (std::f64::consts::PI * x).cos() * (std::f64::consts::PI * y).sin()
//! };
//! let mut flow = Flow::at_rest(layer, [32, 16], Viscosity::new(nu)?)?
//!     .with_scalar(nu, plates, ripple)?
//!     .with_buoyancy([0.0, 1.0])?;
//! flow.advance_to(60.0, TimeStep::Cfl(0.9))?;
//!
//! // The rolls carry twice as much heat as conduction alone would.
//! let nusselt = flow.nusselt(1).ok_or("the plates differ")?;
//! assert!((2.0..2.3).contains(&nusselt));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use std::{array::from_fn, fmt, ops::Range};

use navier_core::staggered::{
    CellsPart, CellsSlab, ExactSum, FacesPart, FacesSum, Scalar, add_buoyancy,
    add_buoyancy_work_in, add_transport, sourced_transport, wall_flux, wall_gradient,
};
pub use navier_core::staggered::{ScalarError, Side};

use super::{
    Cells, Ends, Flow, FlowError, Layout, ONE_LAYOUT, Velocity, Wall, ratio,
    rk3::{Stage, wall_area},
    step::{
        Bound, Push, Scaled, WallVariation, bound_push, buoyancy_norm, injection, ledger_sum,
        source_injection,
    },
    threads::{share, thickness},
};

/// The integral of the scalar over the domain, before and after a step.
///
/// Only wall inflow and a volumetric source change the integral in exact arithmetic.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct ScalarLedger {
    pub before: f64,
    pub after: f64,
    /// What the walls passed into the fluid; negative if they took more.
    pub inflow: f64,
    /// What the volumetric source added, negative for a net sink.
    pub source: f64,
}

impl ScalarLedger {
    /// An empty balance with no stored quantity or exchange.
    pub const ZERO: Self = Self {
        before: 0.0,
        after: 0.0,
        inflow: 0.0,
        source: 0.0,
    };

    /// The change left unexplained by walls and sources. Finite entries
    /// are summed exactly and rounded once to nearest, with ties to even.
    pub fn residual(&self) -> f64 {
        ledger_sum([self.after, -self.before, -self.inflow, -self.source])
    }
}

/// The scalar of a flow, and all that steps it.
#[derive(Clone)]
pub(super) struct Carried<const D: usize> {
    /// Finite and not negative, in m²/s.
    diffusivity: f64,
    /// The acceleration of the fluid per unit of the scalar.
    buoyancy: [f64; D],
    source: Option<Source<D>>,
    /// The scalar after the last committed step.
    cells: Cells<D>,
    /// The integral of `cells`, which is finite.
    total: f64,
    /// Between steps `cells` with its walls; within one the stage before.
    walled: Scalar<D>,
    /// Overwritten by every step before they are read.
    stage: Cells<D>,
    rate: Cells<D>,
}

#[derive(Clone)]
struct Source<const D: usize> {
    rates: Cells<D>,
    stats: SourceStats,
}

#[derive(Clone)]
struct SourceStats {
    peak: f64,
    // Kept before volume and time scaling, including for subnormal steps.
    sum: ExactSum,
}

impl SourceStats {
    const EMPTY: Self = Self {
        peak: 0.0,
        sum: ExactSum::ZERO,
    };

    fn include(&mut self, rate: f64) -> Result<(), FlowError> {
        if !rate.is_finite() {
            return Err(FlowError::ScalarSource(rate));
        }
        self.peak = self.peak.max(rate.abs());
        self.sum.add(rate);
        Ok(())
    }

    fn check_integral(&self, volume: f64) -> Result<(), FlowError> {
        let integrated = self.sum.scaled_total(volume, 1.0);
        if !integrated.is_finite() {
            return Err(FlowError::ScalarSource(integrated));
        }
        Ok(())
    }
}

impl<const D: usize> Carried<D> {
    /// `walled` says what the walls hold, and takes its values from `cells`.
    pub(super) fn new(
        diffusivity: f64,
        mut walled: Scalar<D>,
        cells: Cells<D>,
    ) -> Result<Self, FlowError> {
        check_diffusivity(diffusivity)?;
        if let Some(value) = cells.values().iter().find(|c| !c.is_finite()) {
            return Err(FlowError::InitialScalar(*value));
        }
        let total = total(&cells);
        if !total.is_finite() {
            return Err(FlowError::InitialScalar(total));
        }
        let layout = *cells.layout();
        walled.set(&cells).expect(ONE_LAYOUT);
        Ok(Self {
            diffusivity,
            buoyancy: [0.0; D],
            source: None,
            total,
            walled,
            stage: Cells::zeros(&layout)?,
            rate: Cells::zeros(&layout)?,
            cells,
        })
    }

    pub(super) fn try_fork(&self) -> Result<Self, FlowError> {
        fn copy<const D: usize>(from: &Cells<D>) -> Result<Cells<D>, FlowError> {
            let mut cells = Cells::zeros(from.layout())?;
            cells.values_mut().copy_from_slice(from.values());
            Ok(cells)
        }
        let layout = self.layout();
        let cells = copy(&self.cells)?;
        let mut walled = Scalar::zeros(layout, |axis, wall| {
            self.side(axis, wall).expect("same walls")
        })?;
        walled.set(&cells).expect(ONE_LAYOUT);
        let source = match &self.source {
            Some(source) => Some(Source {
                rates: copy(&source.rates)?,
                stats: source.stats.clone(),
            }),
            None => None,
        };
        Ok(Self {
            diffusivity: self.diffusivity,
            buoyancy: self.buoyancy,
            total: self.total,
            source,
            cells,
            walled,
            stage: Cells::zeros(layout)?,
            rate: Cells::zeros(layout)?,
        })
    }

    pub(super) fn layout(&self) -> &Layout<D> {
        self.cells.layout()
    }

    pub(super) fn walled(&self) -> &Scalar<D> {
        &self.walled
    }

    pub(super) fn cells(&self) -> &Cells<D> {
        &self.cells
    }

    pub(super) fn diffusivity(&self) -> f64 {
        self.diffusivity
    }

    pub(super) fn buoyancy(&self) -> [f64; D] {
        self.buoyancy
    }

    fn set_source(&mut self, mut value: impl FnMut([f64; D]) -> f64) -> Result<(), FlowError> {
        let mut stats = SourceStats::EMPTY;
        let mut checked = Ok(());
        self.rate.resample(|at| {
            if checked.is_err() {
                return 0.0;
            }
            let rate = value(at);
            checked = stats.include(rate);
            rate
        });
        checked?;
        stats.check_integral(self.layout().cell_volume())?;

        // The rate scratch is overwritten before every stage. Commit by swapping
        // only after validating both the samples and their domain integral.
        let mut rates = match self.source.take() {
            Some(old) => old.rates,
            None => Cells::zeros(self.layout())?,
        };
        std::mem::swap(&mut self.rate, &mut rates);
        self.source = Some(Source { rates, stats });
        Ok(())
    }

    #[cfg(feature = "io")]
    pub(super) fn restore_source(&mut self, rates: Cells<D>) -> Result<(), FlowError> {
        let mut stats = SourceStats::EMPTY;
        for &value in rates.values() {
            stats.include(value)?;
        }
        stats.check_integral(self.layout().cell_volume())?;
        self.source = Some(Source { rates, stats });
        Ok(())
    }

    pub(super) fn side(&self, axis: usize, wall: Wall) -> Option<Side> {
        self.walled.side(axis, wall)
    }

    /// The value nearest to zero, from which the others count when they push the fluid.
    ///
    /// Of that push a uniform part can be many times the rest, as for a temperature that
    /// does not count from the neutral one. It would take the digits of the rest and of
    /// every other acceleration, while a force or the pressure between walls balances it.
    /// No other value gets larger without it.
    pub(super) fn neutral(&self) -> f64 {
        let values = self.cells.values().iter().copied();
        let lowest = values.clone().fold(f64::INFINITY, f64::min);
        0.0_f64.clamp(lowest, values.fold(f64::NEG_INFINITY, f64::max))
    }

    /// The acceleration of the fluid by `force` and a scalar that is `neutral` everywhere.
    /// Rounds only their sum, as the two can all but cancel.
    pub(super) fn uniform_push(&self, neutral: f64, force: [f64; D]) -> [f64; D] {
        from_fn(|axis| self.buoyancy[axis].mul_add(neutral, force[axis]))
    }

    /// Adds the acceleration of the fluid but for that uniform part.
    pub(super) fn push<'a>(&self, neutral: f64, rate: impl Into<FacesPart<'a, D>>) {
        add_buoyancy(&self.walled, self.buoyancy, neutral, rate).expect(ONE_LAYOUT);
    }

    /// Accumulates `weight`-weighted buoyancy power over `layers` directly from the raw
    /// scalar values and buoyancy vector via exact Kulisch summation.
    pub(super) fn add_buoyancy_work(
        &self,
        velocity: &Velocity<D>,
        neutral: f64,
        weight: f64,
        layers: Range<usize>,
        dst: &mut ExactSum,
    ) {
        add_buoyancy_work_in(
            &self.walled,
            velocity,
            self.buoyancy,
            neutral,
            weight,
            layers,
            dst,
        )
        .expect(ONE_LAYOUT);
    }

    /// Adds the whole acceleration of the fluid.
    pub(super) fn add_push(&self, sum: &mut FacesSum<D>) {
        sum.add_buoyancy(&self.walled, self.buoyancy)
            .expect(ONE_LAYOUT);
    }

    /// Returns `(highest_push_root, applied_push_accel)` in exponent-separated form so
    /// subnormal products never round away before spacing division while still bounding
    /// upward subnormal rounding in `uniform_push` (including fused `mul_add` with `force`)
    /// and `add_buoyancy`. With a spatial field, bound the single rounding of
    /// each exact face sum, including values held at diffusive walls.
    ///
    /// Fluid that moves through a scalar of up to `m` and is pushed back by it swings at
    /// `w² <= |b| m k`, with `k <= 2 sum 1 / h_a` the highest wave number of the grid:
    /// the change of the scalar is a divergence, and the projection lengthens nothing.
    pub(super) fn push_bounds(&self, force: [f64; D], spatial: bool) -> (Scaled, [Scaled; D]) {
        if self.buoyancy == [0.0; D] {
            return (Scaled::ZERO, [Scaled::ZERO; D]);
        }
        let mut cell_min = f64::INFINITY;
        let mut cell_max = f64::NEG_INFINITY;
        for &c in self.cells.values() {
            cell_min = cell_min.min(c);
            cell_max = cell_max.max(c);
        }
        let neutral = 0.0_f64.clamp(cell_min, cell_max);
        let mut c_min = cell_min;
        let mut c_max = cell_max;
        if self.diffusivity > 0.0 {
            for axis in 0..D {
                for wall in [Wall::Lower, Wall::Upper] {
                    if let Some(Side::Held(value)) = self.side(axis, wall) {
                        c_min = c_min.min(value);
                        c_max = c_max.max(value);
                    }
                }
            }
        }
        let most = c_min.abs().max(c_max.abs());
        let most_scaled = Scaled::from_f64(most);
        let ends = self.layout().ends();
        let mut buoy_accel = Scaled::ZERO;
        let mut applied_accel = [Scaled::ZERO; D];
        for (axis, (&b, &f)) in self.buoyancy.iter().zip(&force).enumerate() {
            if b == 0.0 {
                applied_accel[axis] = Scaled::from_f64(f.abs());
                continue;
            }
            // The mathematical product has no binary64 range restriction. For the
            // rounded stencil, extend each operation monotonically past overflow.
            // This preserves every finite result, even if only an interior face
            // has a finite push. The stepping kernel still rejects nonfinite data.
            let saturate = |x: f64| x.clamp(f64::MIN, f64::MAX);
            let half = 0.5 * b;
            let push = |c: f64| {
                if spatial {
                    // Keep both products until the single rounding, even when
                    // the difference overflows or half the coefficient vanishes.
                    let mut sum = ExactSum::ZERO;
                    sum.add_scaled_product(1.0, b, c);
                    sum.add_scaled_product(1.0, -b, neutral);
                    saturate(sum.total())
                } else {
                    let d = c - neutral;
                    saturate(half * saturate(d + d))
                }
            };
            let distances = |base| [c_min, c_max].map(|c| Scaled::from_abs_diff(push(c), base));
            let terms = if spatial && ends[axis] == Ends::Periodic {
                // With an exact face sum the diagonal endpoints round once.
                // Include held values even before they reach the fluid.
                let endpoints =
                    |drive| [c_min, c_max].map(|c| Scaled::from_f64(saturate(b.mul_add(c, drive))));
                Push::Periodic {
                    buoyancy: endpoints(0.0),
                    applied: endpoints(f),
                }
            } else if matches!(ends[axis], Ends::Periodic) {
                // Keep the signs until the uniform and uneven terms have combined.
                Push::Periodic {
                    buoyancy: distances(-saturate(b * neutral)),
                    applied: distances(-saturate(b.mul_add(neutral, f))),
                }
            } else {
                // Pressure cancels one constant across the axis. Use the rounded
                // push nearest scalar zero (including held walls) for both endpoints.
                let variation =
                    ((spatial || half != 0.0) && c_min != c_max).then(|| WallVariation {
                        slope: if spatial {
                            Scaled::from_f64(b)
                        } else {
                            Scaled::from_f64(half).mul(Scaled::from_f64(2.0))
                        },
                        residual: distances(push(0.0_f64.clamp(c_min, c_max))),
                    });
                Push::Walled {
                    force: Scaled::from_f64(f),
                    variation,
                }
            };
            (buoy_accel, applied_accel[axis]) =
                bound_push(buoy_accel, Scaled::from_f64(b), most_scaled, terms);
        }
        (buoy_accel.sqrt(), applied_accel)
    }

    /// Bounds the cube root of the buoyancy acceleration rate (in m^(1/3)/s)
    /// from [`Side::Flux`] walls and the source, even at zero diffusivity. Each cell
    /// touches at most one wall per axis. Summing the cube roots of the peak
    /// injections covers corners since `(x + y)^(1/3) <= x^(1/3) + y^(1/3)`.
    pub(super) fn highest_flux_push_cbrt(&self) -> Scaled {
        let b_norm = self.buoyancy.into_iter().fold(Scaled::ZERO, |acc, b| {
            buoyancy_norm(
                acc,
                Scaled::from_f64(b),
                Scaled::from_f64(0.5 * b.abs()),
                Scaled::from_f64(2.0),
            )
        });
        if b_norm.is_zero() {
            return Scaled::ZERO;
        }
        let mut r_cbrt = Scaled::ZERO;
        for (axis, h) in self.layout().spacing().into_iter().enumerate() {
            let walls = [Wall::Lower, Wall::Upper].map(|wall| self.side(axis, wall));
            let (q_max, kernel_rate) = flux_peaks(walls, h);
            if q_max > 0.0 {
                r_cbrt = injection(
                    r_cbrt,
                    Scaled::from_f64(q_max),
                    Scaled::from_f64(h),
                    kernel_rate.map(Scaled::from_f64),
                );
            }
        }
        let source = self.source.as_ref().map(|s| Scaled::from_f64(s.stats.peak));
        let r_cbrt = source_injection(r_cbrt, source);
        if r_cbrt.is_zero() {
            return Scaled::ZERO;
        }
        b_norm.cbrt().mul(r_cbrt)
    }

    /// Accumulates `weight` times the instantaneous wall inflow rate into `sum`, deferring
    /// multiplication by `dt` and division by `6` so subnormal `dt * weight` never rounds away.
    pub(super) fn add_inflow_rate(&self, weight: f64, sum: &mut ExactSum) {
        let layout = self.layout();
        let (volume, spacing) = (layout.cell_volume(), layout.spacing());
        for (axis, h) in spacing.into_iter().enumerate() {
            let faces = self.cells.values().len() / layout.cells()[axis];
            let area = wall_area(faces as f64, volume, h);
            for wall in [Wall::Lower, Wall::Upper] {
                match self.side(axis, wall) {
                    Some(Side::Held(_)) if self.diffusivity > 0.0 => {
                        if let Some(gradient) = wall_gradient(&self.walled, axis, wall) {
                            let mut term = ExactSum::ZERO;
                            term.add_scaled_product(1.0, self.diffusivity, gradient);
                            sum.add_scaled_exact(weight, &term, area);
                        }
                    }
                    Some(Side::Flux(flux)) => {
                        sum.add_scaled_product(weight, flux, area);
                    }
                    _ => {}
                }
            }
        }
    }

    /// Advances the scalar with the current stage velocity and accumulates
    /// that stage's weighted wall inflow. Returns the updated samples.
    pub(super) fn advance<H: Send>(
        &mut self,
        velocity: &Velocity<D>,
        dt: f64,
        rk: Stage,
        inflow: &mut ExactSum,
        hands: &mut [H],
    ) -> &[f64] {
        self.add_inflow_rate(f64::from(rk.weight()), inflow);
        let layers = self.layout().cells()[0];
        let thickness = thickness(layers, hands.len());
        let (walled, committed, source) = (&self.walled, self.cells.values(), &self.source);
        let beside = committed.len() / layers;
        let parts = self.stage.parts_mut(thickness);
        let parts = parts.zip(self.rate.parts_mut(thickness));
        share(hands, parts, |_, (mut stage, mut rate)| {
            transport_rate(
                velocity,
                walled,
                self.diffusivity,
                source.as_ref(),
                &mut rate,
            );
            let from = &committed[stage.layers().start * beside..];
            rk.update(dt, stage.values_mut(), from, rate.values_mut());
        });
        self.walled.set(&self.stage).expect(ONE_LAYOUT);
        self.stage.values()
    }

    /// Advances one slab of the scalar stage using a worker-local `rate_scratch` buffer.
    pub(super) fn advance_slab(
        &self,
        velocity: &Velocity<D>,
        dt: f64,
        rk: Stage,
        stage: &mut CellsSlab<D>,
        rate_scratch: &mut CellsSlab<D>,
    ) {
        let layers = stage.layers();
        let beside = self.cells.values().len() / self.layout().cells()[0];
        let mut rate = rate_scratch
            .as_part_for_mut(layers.clone())
            .expect("worker scratch covers slab thickness");
        transport_rate(
            velocity,
            &self.walled,
            self.diffusivity,
            self.source.as_ref(),
            &mut rate,
        );
        let from = &self.cells.values()[layers.start * beside..];
        rk.update(dt, stage.values_mut(), from, rate.values_mut());
    }

    pub(super) fn stage_mut(&mut self) -> &mut Cells<D> {
        &mut self.stage
    }

    pub(super) fn sync_walled_from_stage(&mut self) {
        self.walled.set(&self.stage).expect(ONE_LAYOUT);
    }

    /// The ledger of the stages taken since the last step.
    pub(super) fn ledger(&self, inflow: f64, dt: f64, after: &ExactSum) -> ScalarLedger {
        // The source is constant during all three stages. Their weights sum to one.
        let source = self.source.as_ref().map_or(0.0, |s| {
            s.stats.sum.scaled_total(dt, self.layout().cell_volume())
        });
        ScalarLedger {
            before: self.total,
            after: after.scaled_total(self.layout().cell_volume(), 1.0),
            inflow,
            source,
        }
    }

    /// Makes the last stage the state, which `ledger` describes.
    pub(super) fn commit(&mut self, ledger: ScalarLedger) {
        std::mem::swap(&mut self.cells, &mut self.stage);
        self.total = ledger.after;
    }

    /// Forgets the stages taken since the last step.
    pub(super) fn restore(&mut self) {
        self.walled.set(&self.cells).expect(ONE_LAYOUT);
    }

    /// Updates one no-slip wall's tangential velocity across all owned scalar buffers
    /// without allocating.
    pub(super) fn set_wall_velocity(&mut self, axis: usize, wall: Wall, velocity: [f64; D]) {
        self.cells
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        self.walled
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        self.stage
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        self.rate
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        if let Some(source) = &mut self.source {
            source
                .rates
                .set_wall_velocity(axis, wall, velocity)
                .expect(ONE_LAYOUT);
        }
    }
}

impl From<ScalarError> for FlowError {
    fn from(error: ScalarError) -> Self {
        match error {
            ScalarError::Memory(error) => Self::Memory(error),
            error => Self::Scalar(error),
        }
    }
}

fn transport_rate<const D: usize>(
    velocity: &Velocity<D>,
    scalar: &Scalar<D>,
    diffusivity: f64,
    source: Option<&Source<D>>,
    rate: &mut CellsPart<'_, D>,
) {
    if let Some(source) = source {
        sourced_transport(velocity, scalar, diffusivity, &source.rates, rate)
    } else {
        rate.values_mut().fill(0.0);
        add_transport(velocity, scalar, diffusivity, rate)
    }
    .expect(ONE_LAYOUT);
}

/// Scale the exact sum before rounding. The unscaled sum can overflow.
fn total<const D: usize>(cells: &Cells<D>) -> f64 {
    let mut sum = ExactSum::ZERO;
    for &value in cells.values() {
        sum.add(value);
    }
    sum.scaled_total(cells.layout().cell_volume(), 1.0)
}

/// The parameters, without the fields.
impl<const D: usize> fmt::Debug for Carried<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sides = |axis| [Wall::Lower, Wall::Upper].map(|wall| self.side(axis, wall));
        f.debug_struct("Scalar")
            .field("diffusivity", &self.diffusivity)
            .field("buoyancy", &self.buoyancy)
            .field("sides", &from_fn::<_, D, _>(sides))
            .finish()
    }
}

fn check_diffusivity(diffusivity: f64) -> Result<(), FlowError> {
    if diffusivity.is_finite() && diffusivity >= 0.0 {
        Ok(())
    } else {
        Err(FlowError::Diffusivity(diffusivity))
    }
}

impl<const D: usize> Flow<D> {
    /// Lets the flow carry a scalar with this diffusivity in m²/s, in place of any
    /// earlier one, its source and its buoyancy. `side(axis, wall)` says what it meets at each wall,
    /// and `initial(position)` is its value at the centre of each cell.
    ///
    /// Differences are centred, so the scalar can overshoot where it changes much
    /// within a few cells: when the speed times the spacing is well above the
    /// diffusivity and the grid does not resolve the front.
    pub fn with_scalar(
        mut self,
        diffusivity: f64,
        side: impl FnMut(usize, Wall) -> Side,
        initial: impl FnMut([f64; D]) -> f64,
    ) -> Result<Self, FlowError> {
        // Whatever can be refused at once, before `initial` is asked for every cell.
        check_diffusivity(diffusivity)?;
        let layout = *self.velocity.layout();
        let walled = Scalar::zeros(&layout, side)?;
        let carried = Carried::new(diffusivity, walled, Cells::sample(&layout, initial)?)?;
        if let Some(pool) = &mut self.work.pool {
            pool.ensure_scalar(&layout)?;
        }
        Ok(self.with_carried(Some(carried)))
    }

    pub(super) fn with_carried(mut self, carried: Option<Carried<D>>) -> Self {
        self.carried = carried;
        self
    }

    /// Makes the scalar accelerate the fluid by `per_unit` times its value, in m/s², in
    /// place of any earlier buoyancy. For a temperature that is minus the acceleration
    /// of gravity times the thermal expansivity. Refused without a scalar.
    pub fn with_buoyancy(mut self, per_unit: [f64; D]) -> Result<Self, FlowError> {
        self.set_buoyancy(per_unit)?;
        Ok(self)
    }

    /// Replaces the acceleration per unit of scalar between steps.
    /// A missing scalar or a nonfinite component leaves the flow unchanged.
    pub fn set_buoyancy(&mut self, per_unit: [f64; D]) -> Result<(), FlowError> {
        if let Some(axis) = per_unit.iter().position(|b| !b.is_finite()) {
            let value = per_unit[axis];
            return Err(FlowError::Buoyancy { axis, value });
        }
        let carried = self.carried.as_mut().ok_or(FlowError::NoScalar)?;
        carried.buoyancy = per_unit;
        Ok(())
    }

    /// Adds a signed volumetric source, in scalar units per second.
    /// See [`Flow::set_scalar_source`] for sampling and replacement.
    pub fn with_scalar_source(
        mut self,
        source: impl FnMut([f64; D]) -> f64,
    ) -> Result<Self, FlowError> {
        self.set_scalar_source(source)?;
        Ok(self)
    }

    /// Samples a replacement at cell centres in row order. Refuses a missing
    /// scalar, a nonfinite sample or a nonfinite integral without changing the
    /// current source. Replacing a source reuses its buffer. Attaching one
    /// when none is present allocates.
    pub fn set_scalar_source(
        &mut self,
        source: impl FnMut([f64; D]) -> f64,
    ) -> Result<(), FlowError> {
        self.carried
            .as_mut()
            .ok_or(FlowError::NoScalar)?
            .set_source(source)
    }

    /// Drops the source buffer if present, retaining the scalar.
    /// Attaching a source again allocates.
    pub fn clear_scalar_source(&mut self) {
        if let Some(carried) = &mut self.carried {
            carried.source = None;
        }
    }

    /// The signed source rate in each cell, in scalar units per second.
    pub fn scalar_source(&self) -> Option<&Cells<D>> {
        self.carried.as_ref()?.source.as_ref().map(|s| &s.rates)
    }

    /// The scalar in each cell, if the flow carries one.
    pub fn scalar(&self) -> Option<&Cells<D>> {
        self.carried.as_ref().map(Carried::cells)
    }

    /// The diffusivity of the scalar in m²/s, if the flow carries one.
    pub fn diffusivity(&self) -> Option<f64> {
        self.carried.as_ref().map(Carried::diffusivity)
    }

    /// The acceleration of the fluid per unit of the scalar, if the flow carries one.
    pub fn buoyancy(&self) -> Option<[f64; D]> {
        self.carried.as_ref().map(Carried::buoyancy)
    }

    /// The prescribed condition, distinct from the measured [`Flow::scalar_flux`].
    /// Returns `None` without a scalar or a wall there.
    pub fn scalar_side(&self, axis: usize, wall: Wall) -> Option<Side> {
        self.carried.as_ref()?.side(axis, wall)
    }

    /// Replaces a scalar wall condition between steps without allocating.
    /// The cell values, source and buoyancy are unchanged. The next step limit
    /// and wall measurements use the new condition immediately.
    pub fn set_scalar_side(
        &mut self,
        axis: usize,
        wall: Wall,
        side: Side,
    ) -> Result<(), FlowError> {
        let carried = self.carried.as_mut().ok_or(FlowError::NoScalar)?;
        carried.walled.set_side(axis, wall, side)?;
        Ok(())
    }

    /// What passes from the wall across `axis` into the fluid, per area and time, as a
    /// mean over the wall. Zero if it is insulated or a held wall has zero diffusivity;
    /// equals `q` for [`Side::Flux(q)`](Side::Flux). `None` without a scalar or a wall there.
    pub fn scalar_flux(&self, axis: usize, wall: Wall) -> Option<f64> {
        let carried = self.carried.as_ref()?;
        wall_flux(&carried.walled, carried.diffusivity, axis, wall)
    }

    /// The Nusselt number across `axis`. Averages the signed flux in at
    /// the lower wall and out at the upper wall, then divides by the
    /// conductive flux from lower to upper in still fluid without sources.
    ///
    /// At steady state the two fluxes agree if the net internal source
    /// vanishes and the other walls admit no net transfer. With heating
    /// or cooling, both walls can remove or supply heat. Use
    /// [`Flow::scalar_flux`] for the individual inward fluxes.
    ///
    /// The signed ratio rounds once, even if neither individual flux fits in
    /// binary64. A result outside the rounding range is signed infinity.
    /// `None` unless both walls hold the scalar, at different values, and it diffuses.
    pub fn nusselt(&self, axis: usize) -> Option<f64> {
        let carried = self.carried.as_ref()?;
        let walled = &carried.walled;
        let [lower, upper] = [Wall::Lower, Wall::Upper].map(|wall| {
            let Side::Held(value) = walled.side(axis, wall)? else {
                return None;
            };
            Some(value)
        });
        let (lower, upper) = (lower?, upper?);
        if lower == upper || carried.diffusivity == 0.0 {
            return None;
        }
        let cells = carried.layout().cells();
        let values = carried.cells.values();
        let n_axis = cells[axis];
        let area = values.len() / n_axis;
        let mut gap = ExactSum::ZERO;
        gap.add_terms([lower, -upper]);
        let conduction = ratio::weighted(&gap, area as u64);

        // The factors 2 and 1/2 cancel, as do diffusivity and wall separation.
        // Keep area * (lower - upper) + sum(high_cell - low_cell) exact.
        let mut net = conduction;
        let stride: usize = cells[axis + 1..].iter().product();
        let block = n_axis * stride;
        for slab in values.chunks_exact(block) {
            let low = &slab[..stride];
            let high = &slab[block - stride..];
            for (&c_low, &c_high) in low.iter().zip(high) {
                net.add_terms([c_high, -c_low]);
            }
        }
        Some(ratio::quotient(
            ratio::weighted(&net, n_axis as u64),
            &conduction,
        ))
    }
}

/// The larger wall can overflow while the opposite product rounds above
/// both exact quotients. Keep the largest finite injection independently.
fn flux_peaks(walls: [Option<Side>; 2], spacing: f64) -> (f64, Option<f64>) {
    let mut peak = 0.0_f64;
    let mut applied: Option<f64> = None;
    for side in walls {
        if let Some(Side::Flux(q)) = side {
            peak = peak.max(q.abs());
            let rate = q.abs() * (1.0 / spacing);
            if rate.is_finite() {
                applied = Some(applied.map_or(rate, |other| other.max(rate)));
            }
        }
    }
    (peak, applied)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flow::{Domain, StepError, TimeStep, Viscosity};

    #[test]
    fn overflowing_wall_keeps_the_opposite_finite_injection() {
        let h = 1.0_f64.next_down();
        let larger = f64::MAX.next_down();
        let smaller = larger.next_down();
        assert!((larger * (1.0 / h)).is_infinite());
        assert_eq!(smaller * (1.0 / h), f64::MAX);
        for pair in [[larger, -smaller], [-smaller, larger]] {
            let walls = pair.map(|q| Some(Side::Flux(q)));
            assert_eq!(flux_peaks(walls, h), (larger, Some(f64::MAX)));
        }
    }

    #[test]
    fn flux_buoyancy_bounds_step_limit_from_rest_and_under_perturbation() {
        // Inviscid, zero-diffusivity flow at rest with nonzero Side::Flux and buoyancy:
        // `step_limit()` must be finite so CFL startup works without `StepError::Unlimited`,
        // and `ScalarLedger::residual()` stays at rounding.
        let domain = Domain::channel([4.0, 3.0]).unwrap();
        let flux_sides = |_, wall| match wall {
            Wall::Lower => Side::Flux(-1.0),
            Wall::Upper => Side::Flux(1.0),
        };
        let mut from_rest = Flow::at_rest(domain, [4, 3], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, flux_sides, |_| 0.0)
            .unwrap()
            .with_buoyancy([0.0, 1.0])
            .unwrap();
        let limit = from_rest.step_limit();
        let expected_limit = (3.0_f64 / 20.0).sqrt();
        assert!(
            (limit - expected_limit).abs() < 1e-14,
            "limit={limit}, expected={expected_limit}"
        );
        let report = from_rest.step(TimeStep::Cfl(0.5)).unwrap();
        assert!(report.scalar.unwrap().residual().abs() < 1e-13);

        // One-sided flux wall verifies nonzero integral gain and exact inflow accounting.
        let one_sided = |_, wall| match wall {
            Wall::Lower => Side::Flux(1.5),
            Wall::Upper => Side::Insulated,
        };
        let mut heated = Flow::at_rest(domain, [4, 3], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, one_sided, |_| 0.0)
            .unwrap()
            .with_buoyancy([0.0, 1.0])
            .unwrap();
        let rep_one = heated.step(TimeStep::Cfl(0.5)).unwrap();
        let ledger = rep_one.scalar.unwrap();
        let expected_inflow = 4.0 * 1.5 * rep_one.dt;
        assert!(
            (ledger.inflow - expected_inflow).abs() < 1e-13,
            "inflow={} expected={expected_inflow}",
            ledger.inflow
        );
        assert!((ledger.after - ledger.before - expected_inflow).abs() < 1e-13);
        assert!(ledger.residual().abs() < 1e-13);

        // Small perturbation under stabilizing flux-driven stratification: `Fixed(100.0)`
        // must be refused as Unstable rather than slipping past stage checks, while
        // `Cfl(0.9)` remains bounded and stable.
        let mut perturbed = Flow::at_rest(domain, [4, 3], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, flux_sides, |[x, _]| {
                if (x.floor() as usize).is_multiple_of(2) {
                    1e-6
                } else {
                    -1e-6
                }
            })
            .unwrap()
            .with_buoyancy([0.0, 1.0])
            .unwrap();
        assert!(matches!(
            perturbed.step(TimeStep::Fixed(100.0)),
            Err(StepError::Unstable { .. })
        ));
        let rep = perturbed.step(TimeStep::Cfl(0.9)).unwrap();
        assert!(rep.scalar.unwrap().residual().abs() < 1e-13);
        let max_v = perturbed
            .velocity()
            .faces()
            .rows()
            .flat_map(|(_, row)| row.iter().copied())
            .fold(0.0_f64, |m, u| m.max(u.abs()));
        assert!(max_v < 1e-2, "expected bounded velocity, got {max_v}");
    }
}
