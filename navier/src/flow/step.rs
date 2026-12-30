use std::{array::from_fn, iter::successors, num::NonZeroU32};

use navier_core::staggered::{
    Boundary, EnergyRatesSum, ExactSum, Layout, add_convection, add_viscosity, velocity_squares_in,
};

use super::{
    Ends, Flow, ONE_LAYOUT, ScalarLedger, StageForcing, Velocity, largest,
    pool::Phase,
    rk3::{self, Stage},
    scalar::Carried,
    threads::{share, tabulate, thickness},
};

#[cfg(test)]
mod tests;

/// How far the stability region of the scheme reaches along the negative real
/// axis, rounded down below the decimal value `2.5127` in binary64.
const REAL_REACH: f64 = f64::from_bits(rk3::REAL_REACH_BITS);
/// The square of its reach along the imaginary axis.
const IMAGINARY_REACH_SQUARED: f64 = rk3::IMAGINARY_REACH_SQUARED as f64;

/// How much a drag or a force that changes the convecting velocity within a step counts
/// in the limit. At this weight a wave in a uniform stream gains about 1 % by that.
const CHANGE: f64 = rk3::CHANGE_WEIGHT as f64;

/// The most that the velocity a stage convects with may differ from the first, in cells
/// per step. The second stage starts from the end of the step and the third from its
/// middle, so this is an even change by one cell.
///
/// Whatever the cause, a wave in a uniform stream that starts from rest then gains at
/// most 21 % of its energy. An even change adds at most 9.1 % up to 0.7 of the limit.
/// Rough flows stay below this even at the limit unless something else stirs them.
const SHIFTS: [f64; 2] = [1.0, 0.5];

mod envelope;
mod scaled;
pub(super) use envelope::{
    Bound, DragRates, Push, WallVariation, bound_push, buoyancy_norm, drag_pull, injection,
    source_injection,
};
pub(super) use scaled::Scaled;

fn stability_region() -> envelope::Region<Scaled> {
    envelope::Region {
        real: Scaled::from_f64(REAL_REACH),
        imaginary_squared: Scaled::from_f64(IMAGINARY_REACH_SQUARED),
        change_weight: Scaled::from_f64(CHANGE),
    }
}

/// Bound both the physical accelerations and their rounded combination.
/// Keep the reduction order fixed across dimensions and thread counts.
fn driving_change<const D: usize>(
    force: [f64; D],
    buoy_root: Scaled,
    applied_accel: [Scaled; D],
    spacing: [f64; D],
) -> Scaled {
    let changes: [_; D] = from_fn(|a| {
        envelope::change_axis(
            Scaled::from_f64(force[a]),
            buoy_root,
            applied_accel[a],
            Scaled::from_f64(spacing[a]),
        )
    });
    let applied_change = changes
        .iter()
        .fold(Scaled::ZERO, |sum, term| sum.hypot(term.applied));
    changes
        .iter()
        .map(|term| term.force)
        .chain(changes.iter().map(|term| term.buoyancy))
        .fold(Scaled::ZERO, Scaled::hypot)
        .max(applied_change)
}

/// Computes the upward-directed exponent-separated advective rate `sum_a max |u_a| / h_a`
/// (counting moving walls) so extreme finite wall/fluid speeds never overflow before
/// taking the stability reciprocal.
fn advective_rate_scaled<const D: usize>(velocity: &Velocity<D>) -> Scaled {
    let layout = velocity.layout();
    let mut largest = [0.0_f64; D];
    for ends in layout.ends() {
        if let Some(bounds) = ends.boundaries() {
            for bound in bounds {
                if let Boundary::NoSlip(wall) = bound {
                    largest = from_fn(|a| largest[a].max(wall[a].abs()));
                }
            }
        }
    }
    for (a, row) in velocity.faces().rows() {
        largest[a] = row.iter().fold(largest[a], |most, u| most.max(u.abs()));
    }
    largest
        .into_iter()
        .zip(layout.spacing())
        .fold(Scaled::ZERO, |sum, (u, h)| {
            let inv_h = 1.0 / h;
            envelope::advection(
                sum,
                Scaled::from_f64(u),
                Scaled::from_f64(h),
                inv_h.is_finite().then(|| Scaled::from_f64(inv_h)),
            )
        })
}

/// Computes `4 * rate * sum_a (1 / h_a^2)` in exponent-separated form, returning
/// `Scaled::INF` if an individual directional stencil coefficient `rate * (1 / h_a)^2`
/// overflows `f64` (matching `add_viscosity` / `add_transport`).
fn viscous_rate_scaled<const D: usize>(layout: &Layout<D>, rate: f64) -> Scaled {
    if rate == 0.0 {
        return Scaled::ZERO;
    }
    let rate_scaled = Scaled::from_f64(rate);
    let mut sum_dir = Scaled::ZERO;
    for h in layout.spacing() {
        let g = 1.0 / h;
        let coeff = rate * (g * g);
        if !coeff.is_finite() {
            return Scaled::INF;
        }
        sum_dir = envelope::diffusion(
            sum_dir,
            rate_scaled,
            Scaled::from_f64(h),
            Scaled::from_f64(coeff),
        );
    }
    Scaled::from_f64(4.0).mul(sum_dir)
}

const STAGE_WEIGHT_DIVISOR: NonZeroU32 = NonZeroU32::new(Stage::DIVISOR).unwrap();

/// How far a step and the advance of the clock may differ, relative to the step:
/// by the rounding of the time, or by the excess that the last step of a run takes
/// on instead of leaving it to one more step.
///
/// After `n` equal steps from time zero the clock is off by up to `2^-54 n²` of a
/// step. That stays below this for the first 10⁵, so they leave no sliver unless
/// the step is at the limit.
const SLACK: f64 = 1e-6;

/// Exact Kulisch accumulators for all four work terms across a step, shared uniformly
/// across serial and pooled execution so all terms carry identical precision and
/// cancellation semantics without thread-count drift.
#[derive(Clone)]
pub(super) struct WorkSums {
    pub(super) force: ExactSum,
    pub(super) buoyancy: ExactSum,
    pub(super) drag: ExactSum,
    pub(super) driven: ExactSum,
}

impl WorkSums {
    pub(super) const ZERO: Self = Self {
        force: ExactSum::ZERO,
        buoyancy: ExactSum::ZERO,
        drag: ExactSum::ZERO,
        driven: ExactSum::ZERO,
    };

    fn merge(&mut self, other: &Self) {
        self.force.merge(&other.force);
        self.buoyancy.merge(&other.buoyancy);
        self.drag.merge(&other.drag);
        self.driven.merge(&other.driven);
    }
}

/// A worker can receive multiple slabs in any order. Work is weighted
/// at every stage. Scalar mass and squared speed use only the final state.
pub(super) struct StepSums {
    pub(super) work: WorkSums,
    scalar: ExactSum,
    pub(super) squares: ExactSum,
}

impl StepSums {
    pub(super) const ZERO: Self = Self {
        work: WorkSums::ZERO,
        scalar: ExactSum::ZERO,
        squares: ExactSum::ZERO,
    };

    pub(super) fn observe_scalar(&mut self, stage: Stage, cells: &[f64]) {
        if stage.completes_step() {
            for &value in cells {
                self.scalar.add(value);
            }
        }
    }

    pub(super) fn merge(&mut self, other: &Self) {
        self.work.merge(&other.work);
        self.scalar.merge(&other.scalar);
        self.squares.merge(&other.squares);
    }
}

/// What one layer of cells across the first axis adds to the sums over all of them.
/// Those are taken layer by layer, so no number of threads changes them.
#[derive(Debug, Clone, Copy)]
pub(super) struct LayerSums<const D: usize> {
    pub(super) rates: EnergyRatesSum,
    /// The largest change of each component; not a sum.
    pub(super) change: [f64; D],
}

impl<const D: usize> Default for LayerSums<D> {
    fn default() -> Self {
        Self {
            rates: EnergyRatesSum::ZERO,
            change: [0.0; D],
        }
    }
}

/// The length of a time step.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum TimeStep {
    /// In seconds. Refused above [`Flow::step_limit`], or if the velocity changes too
    /// much within it.
    Fixed(f64),
    /// A fraction in `(0, 1]` of [`Flow::step_limit`], taken anew at each step, and
    /// halved for as long as the velocity changes too much within it.
    Cfl(f64),
}

/// Why a step was refused. The flow is as it was before the step.
#[derive(Debug, Clone, Copy, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum StepError {
    #[error("a fixed time step must be finite and positive, not {0}")]
    Fixed(f64),
    #[error("a CFL fraction must lie in (0, 1], not {0}")]
    Cfl(f64),
    #[error("a time step of {dt} s exceeds the stability limit of {limit} s")]
    Unstable { dt: f64, limit: f64 },
    /// By more than [`Flow::step_limit`] allows.
    #[error("the velocity changes too much within a step of {dt} s from {time} s")]
    Abrupt { time: f64, dt: f64 },
    #[error("the stability limit is infinite, so no fraction of it is a time step")]
    Unlimited,
    #[error("the clock at {time} s cannot tell a time step of {dt} s to a part in 10⁶")]
    Unresolved { time: f64, dt: f64 },
    #[error("cannot run to {end} s from {time} s")]
    End { time: f64, end: f64 },
    #[error(
        "a step of {dt} s from {time} s gave a velocity, an energy or a scalar that is not finite"
    )]
    Nonfinite { time: f64, dt: f64 },
}

/// The energy of one step, per unit density: m⁵/s² in three dimensions, m⁴/s²
/// in two.
///
/// Each integral over the step uses the rates at the stages, weighted as the
/// scheme weighs them.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct EnergyLedger {
    /// Globally rounded [kinetic energy](Flow::kinetic_energy) before the step.
    pub before: f64,
    /// The same measurement on the final projected velocity.
    pub after: f64,
    /// Energy lost to viscosity, never negative.
    pub dissipated: f64,
    /// Work of the moving walls on the fluid; negative if they brake it.
    pub wall_work: f64,
    /// Work of the uniform and spatial body forces. A uniform component
    /// between walls enters only the pressure.
    pub force_work: f64,
    /// Work of [`Flow::with_drag`] on the fluid. Never positive if every drag is
    /// towards rest.
    pub drag_work: f64,
    /// Work of [`Flow::with_buoyancy`] on the fluid.
    pub buoyancy_work: f64,
    /// Work of the rounded acceleration applied at each face, before convection
    /// and viscosity. Individual works can retain contributions lost to this rounding.
    pub driven_work: f64,
}

impl EnergyLedger {
    /// An empty balance with no stored quantity or exchange.
    pub const ZERO: Self = Self {
        before: 0.0,
        after: 0.0,
        dissipated: 0.0,
        wall_work: 0.0,
        force_work: 0.0,
        drag_work: 0.0,
        buoyancy_work: 0.0,
        driven_work: 0.0,
    };

    /// `after - before + dissipated - driven_work - wall_work`, the change in energy that
    /// these leave unexplained. Finite entries are summed exactly and rounded
    /// once to nearest, with ties to even. Intermediate totals can exceed
    /// the range of `f64`.
    ///
    /// For smooth stage rates and a divergence-free velocity, the time error
    /// is fourth order in `dt` per step. Rounding and residual divergence also
    /// contribute.
    pub fn residual(&self) -> f64 {
        ledger_sum([
            self.after,
            -self.before,
            self.dissipated,
            -self.driven_work,
            -self.wall_work,
        ])
    }
}

/// A nonfinite entry must stay visible to the step's commit check.
pub(super) fn ledger_sum<const N: usize>(terms: [f64; N]) -> f64 {
    let mut sum = ExactSum::ZERO;
    sum.add_terms(terms);
    sum.total()
}

/// What a committed step did.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct StepReport {
    /// Steps committed so far, this one included.
    pub step: u64,
    /// The time reached, in seconds.
    pub time: f64,
    pub dt: f64,
    pub energy: EnergyLedger,
    /// If the flow carries a scalar.
    pub scalar: Option<ScalarLedger>,
}

impl TimeStep {
    /// Refuses a size that no flow admits.
    pub fn validate(self) -> Result<(), StepError> {
        match self {
            Self::Fixed(dt) if !(dt.is_finite() && dt > 0.0) => Err(StepError::Fixed(dt)),
            Self::Cfl(c) if !(c > 0.0 && c <= 1.0) => Err(StepError::Cfl(c)),
            _ => Ok(()),
        }
    }
}

impl<const D: usize> Flow<D> {
    /// A conservative step limit in seconds. Its exact bound is `1 / R` with
    ///
    /// `R² = (V / 2.5127)² + (A + sqrt(10 (G + F²)))² / 3`,
    ///
    /// where
    ///
    /// - `A = sum max|u_a| / h_a` counts the walls as well as the fluid.
    ///   Both `A` and `V` also cover the rounded stencil coefficients.
    /// - `V = 4 nu sum 1 / h_a² + K` with `K` the highest total rate of the drags at any
    ///   face, or `4 kappa sum 1 / h_a²` if the diffusivity `kappa` of the scalar makes
    ///   that more.
    /// - `G₀ = sum ((g_a + s_a) / h_a) + max(sum (f_a + g) / h_a, sum p_a / h_a)` bounds
    ///   the initial change due to drag, buoyancy and forcing. `g_a` adds up the
    ///   highest acceleration by each drag, wherever that is. `g` is the highest by buoyancy,
    ///   which pressure can turn along every axis. It counts the values that walls hold, too,
    ///   unless `kappa` is zero. `f_a` is that by the force, and zero between walls, where it
    ///   moves nothing. `p_a` bounds the rounded combination of uniform force and
    ///   buoyancy on periodic axes (`f_a` on walled axes). The component bounds include
    ///   the mathematical products and subnormal rounding of the individual stencils.
    ///   Between walls the rounded push at the scalar nearest zero, including held
    ///   values, is a constant balanced by pressure. `s_a` is the peak magnitude of
    ///   [`Flow::body_force`], measured between walls relative to the value nearest
    ///   zero in the range of that component. It enters the bound before cancellation
    ///   with other forces or the final rounding of their exact sum.
    ///   Without a spatial field, `G = G₀`. With one, `G = max(G₀, sum r_a / h_a)`
    ///   where `r_a` is the initial peak of the combined push after hydrostatic
    ///   subtraction and one rounding, saturating overflow for this bound alone.
    /// - `F = (sum_a (|b|^(1/3) R_flux / h_a^(1/3))²)^(1/2)` bounds how fast prescribed
    ///   [`Side::Flux`](super::Side::Flux) walls and [`Flow::scalar_source`] drive
    ///   buoyancy within a step, even when `kappa` is zero. Here `|b|` is the
    ///   Euclidean norm of the buoyancy vector
    ///   (incorporating upward subnormal rounding in `0.5 * b`) and `R_flux` sums the cube
    ///   root of the peak absolute source rate and the cube roots of each
    ///   axis's maximum cell injection rate. For the walls this includes the exact
    ///   quotient `|q| / h_a` and the finite rounded stencil product `|q| * (1 / h_a)`.
    ///
    /// The rates round upward, the real reach `2.5127` and the final reciprocal
    /// downward. No finite step above the exact bound is admitted. The limit is zero
    /// if a directional diffusion coefficient overflows or `1 / R` is below `2^-1074`.
    /// It may also be zero when the exact bound lies within rounding tolerance of
    /// `2^-1074`, even just above it. It is infinite when all rates vanish or the
    /// reciprocal of the rounded rate exceeds `f64::MAX`. Near this upper boundary
    /// upward rate rounding can give a finite limit even if `1 / R` is larger.
    ///
    /// With the convecting velocity frozen, every eigenvalue of the projected
    /// rate has a real part in `[-V, 0]` and an imaginary part in `[-A, A]`. The
    /// stability region of the scheme contains the half ellipse with semi-axes
    /// 2.5127 and `sqrt(3)`, and so `dt` times each of them. A scalar that drives the
    /// flow back swings with it at up to `sqrt(2 G)`, which the term in `G` covers.
    ///
    /// The velocity does change between stages. `G` foresees some of that, but not a drag
    /// that wakes within the step, or what pressure turns from a coarse axis onto a fine
    /// one. So each step measures it: the change since its start, put in place of `u` in
    /// `dt A`, may reach one by its end and one half by its middle. A step in which it
    /// exceeds that is not taken, and [`TimeStep`] says what happens instead.
    ///
    /// Energy may still grow by the error in time, which falls as `dt⁴`. Without
    /// viscosity, random flows gained up to 3e-3 of their energy in a step at the limit,
    /// and a search for the worst flow in two dimensions found 7e-3. In three, a weak wave
    /// across the plane of the flow that carries it gained up to 8 % of its own, and lost
    /// that again in the next steps.
    pub fn step_limit(&self) -> f64 {
        let layout = self.velocity.layout();
        let advective = advective_rate_scaled(&self.velocity);
        let carried = self.carried.as_ref();
        let spread = carried.map_or(Scaled::ZERO, |c| {
            viscous_rate_scaled(layout, c.diffusivity())
        });
        let viscosity = viscous_rate_scaled(layout, self.viscosity().get());
        // `sqrt(G)`, computed in exponent-separated form so extreme rates with
        // representable subnormal reciprocals never overflow before inversion.
        let (buoy_root, applied_accel) = carried.map_or((Scaled::ZERO, [Scaled::ZERO; D]), |c| {
            c.push_bounds(self.equations.drive, self.equations.body.is_some())
        });
        let force_and_buoy = driving_change(
            self.equations.drive,
            buoy_root,
            applied_accel,
            layout.spacing(),
        );
        let change = self
            .highest_drag_rates()
            .flatten()
            .fold(force_and_buoy, Scaled::hypot);
        let change = self.equations.body.as_ref().map_or(change, |body| {
            let include = |base, peaks: [Scaled; D]| {
                peaks
                    .into_iter()
                    .zip(layout.spacing())
                    .fold(base, |sum, (peak, h)| {
                        envelope::spatial_change(sum, peak, Scaled::from_f64(h))
                    })
            };
            let applied = body.applied_peaks(&self.velocity, self.equations.drive, carried);
            include(change, body.peaks()).max(include(Scaled::ZERO, applied))
        });
        let flux_change = carried.map_or(Scaled::ZERO, |carried| {
            let root = carried.highest_flux_push_cbrt();
            if root.is_zero() {
                return Scaled::ZERO;
            }
            layout.spacing().into_iter().fold(Scaled::ZERO, |sum, h| {
                envelope::flux_change(sum, root, Scaled::from_f64(h))
            })
        });
        let rates = envelope::Channels {
            advection: advective,
            viscosity,
            diffusivity: spread,
            drag: self.equations.drag_rate,
            change_root: change,
            flux: flux_change,
        };
        envelope::inverse_limit(rates, stability_region()).recip_to_f64()
    }

    /// Advances by one step of the three-stage, third-order SSP Runge-Kutta
    /// scheme, projected at every stage. Allocates nothing.
    ///
    /// On an error the velocity, the scalar, the time and the step number do not change.
    pub fn step(&mut self, size: TimeStep) -> Result<StepReport, StepError> {
        self.take(size, None)
    }

    /// Takes the next step of a run to `end`, or none if the time is `end`.
    ///
    /// Only the last step differs from those that a run without an end would take. It is
    /// what is left once `size` reaches the end, or falls short of it by at most one part
    /// in 10⁶ and the stability limit allows that. It can be longer than the half to which
    /// a run without an end would turn. If the flow refuses what is left, or its energy
    /// would overflow, the run turns to a shorter step: `size` itself if that falls short
    /// of the end, or else its halves, of which a fixed size has none.
    ///
    /// A second run from any step to the same `end` repeats the rest to the bit.
    pub fn step_until(
        &mut self,
        end: f64,
        size: TimeStep,
    ) -> Result<Option<StepReport>, StepError> {
        if !(end.is_finite() && end >= self.time) {
            let time = self.time;
            return Err(StepError::End { time, end });
        }
        size.validate()?;
        if self.time == end {
            return Ok(None);
        }
        self.take(size, Some(end)).map(Some)
    }

    /// Advances to `end` seconds exactly. On error, earlier steps stay committed.
    /// Use [`Flow::run_until`] to inspect each step.
    pub fn advance_to(&mut self, end: f64, size: TimeStep) -> Result<(), StepError> {
        self.run_until(end, size, |_, _| {})
    }

    /// Repeats [`Flow::step_until`] until the time is exactly `end`, and calls
    /// `observe` after each step. On an error the steps already committed stay.
    ///
    /// To stop early, or where an observer can fail, loop over
    /// [`Flow::step_until`] instead.
    pub fn run_until(
        &mut self,
        end: f64,
        size: TimeStep,
        mut observe: impl FnMut(&Self, &StepReport),
    ) -> Result<(), StepError> {
        while let Some(report) = self.step_until(end, size)? {
            observe(self, &report);
        }
        Ok(())
    }

    /// Takes one step, of a run to `end` if there is one: what lands there if `size` reaches
    /// it, or else the longest of `size` and, for a fraction of the limit, its halves that
    /// falls short of it and in which the velocity does not change too much.
    fn take(&mut self, size: TimeStep, end: Option<f64>) -> Result<StepReport, StepError> {
        let mut dt = self.length(size)?;
        let mut refused = None;
        if let Some(end) = end {
            for length in self.landings(size, dt, end).into_iter().flatten() {
                match self.advance(length, end) {
                    Err(why @ (StepError::Abrupt { .. } | StepError::Nonfinite { .. })) => {
                        refused = Some(why);
                    }
                    taken => return taken,
                }
            }
        }
        loop {
            // What reaches the end has been refused above, and so have its halves that do.
            if end.is_none_or(|end| dt < end - self.time) {
                let time = self.tick(dt)?;
                if end != Some(time) {
                    match self.advance(dt, time) {
                        Err(why @ StepError::Abrupt { .. }) => refused = Some(why),
                        taken => return taken,
                    }
                }
            }
            if let (TimeStep::Fixed(_), Some(why)) = (size, refused) {
                return Err(why);
            }
            // The halves end where the clock no longer tells them.
            dt = 0.5 * dt.min(f64::MAX);
        }
    }

    /// The lengths that take the flow to `end`, if a step of `dt`, the length of `size`,
    /// reaches it: one that does so as it is, then what is left.
    fn landings(&self, size: TimeStep, dt: f64, end: f64) -> [Option<f64>; 2] {
        let left = end - self.time;
        // If the step, or what is left of it after some cuts, lands on `end` as it is,
        // `left` may differ from it by rounding, and a run split here would not repeat the
        // same bits. A fixed step is never cut in half.
        let lengths = match size {
            TimeStep::Fixed(_) => 1,
            TimeStep::Cfl(_) => usize::MAX,
        };
        let halves = successors(Some(dt.min(f64::MAX)), |dt| Some(0.5 * dt));
        let mut halves = halves.take(lengths).take_while(|&dt| dt > 0.5 * left);
        let whole = halves.find(|&dt| self.tick(dt) == Ok(end));
        // As quotients, here and in `tick`: a product could underflow.
        let near = || (left - dt) / dt <= SLACK && left <= self.step_limit();
        let cut = (left <= dt || near()).then_some(left);
        [whole, cut.filter(|_| whole != cut)]
    }

    /// The step in seconds. A fraction of a tiny limit can be zero, and one of an
    /// infinite limit is infinite.
    fn length(&self, size: TimeStep) -> Result<f64, StepError> {
        size.validate()?;
        let limit = self.step_limit();
        match size {
            TimeStep::Fixed(dt) if dt <= limit => Ok(dt),
            TimeStep::Fixed(dt) => Err(StepError::Unstable { dt, limit }),
            TimeStep::Cfl(c) => Ok(c * limit),
        }
    }

    /// The time after a step of `dt`, if the clock advances by that much.
    fn tick(&self, dt: f64) -> Result<f64, StepError> {
        let (time, next) = (self.time, self.time + dt);
        if dt.is_infinite() {
            Err(StepError::Unlimited)
        } else if dt > 0.0 && (next - time - dt).abs() / dt <= SLACK {
            Ok(next)
        } else {
            Err(StepError::Unresolved { time, dt })
        }
    }

    /// Takes a step of `dt` and calls the time it reaches `time`, or changes nothing.
    fn advance(&mut self, dt: f64, time: f64) -> Result<StepReport, StepError> {
        let taken = self.attempt(dt, time);
        if let (Err(_), Some(carried)) = (&taken, &mut self.carried) {
            carried.restore();
        }
        taken
    }

    /// As [`Self::advance`], but after an error the scalar still has to be restored.
    fn attempt(&mut self, dt: f64, time: f64) -> Result<StepReport, StepError> {
        let mut energy = EnergyLedger {
            before: self.energy,
            after: 0.0,
            dissipated: 0.0,
            wall_work: 0.0,
            force_work: 0.0,
            drag_work: 0.0,
            buoyancy_work: 0.0,
            driven_work: 0.0,
        };
        let mut inflow_sum = ExactSum::ZERO;
        let mut stage_rates = [EnergyRatesSum::ZERO; 3];
        let mut totals = StepSums::ZERO;
        // The neutral value is fixed across all three stages. The spatial kernel
        // adds the scalar directly, so it needs only the uniform drive.
        let neutral = self.carried.as_ref().map_or(0.0, Carried::neutral);
        let ends = self.velocity.layout().ends();
        let walled_force = self.equations.has_walled_force();
        let drive = if self.equations.body.is_some() {
            self.equations.drive
        } else {
            let carried = self.carried.as_ref();
            let push = carried.map_or(self.equations.drive, |carried| {
                carried.uniform_push(neutral, self.equations.drive)
            });
            from_fn(|axis| match ends[axis] {
                Ends::Periodic => push[axis],
                Ends::Walls { .. } | Ends::Mixed { .. } => 0.0,
            })
        };
        let volume = self.velocity.layout().cell_volume();
        let spacing = self.velocity.layout().spacing();
        let has_drags = !self.equations.drags.is_empty();
        let has_carried = self.carried.is_some();
        let has_active_buoyancy = self
            .carried
            .as_ref()
            .is_some_and(|carried| carried.buoyancy() != [0.0; D]);

        if let Some(pool) = &mut self.work.pool {
            let mut session = pool.enter(
                &mut self.equations,
                &mut self.velocity,
                &mut self.work.stage,
                &mut self.work.pressure,
                &mut self.carried,
                &mut self.work.scratch.turned,
            );
            for (index, stage) in Stage::ORDER.into_iter().enumerate() {
                let weight = f64::from(stage.weight());
                session.with_context(|ctx| {
                    if let Some(carried) = ctx.carried.as_ref() {
                        carried.add_inflow_rate(weight, &mut inflow_sum);
                    }
                });
                if walled_force {
                    session.run(Phase::WallBounds { stage, neutral });
                }
                session.run(Phase::RateAndScalar {
                    stage,
                    drive,
                    neutral,
                    dt,
                });
                session.collect_sums(&mut self.work.sums);
                stage_rates[index] = sum_stage_rates(&self.work.sums);
                if has_carried {
                    session.assemble_scalar();
                }

                session.run(Phase::VelocityUpdate { stage, dt });
                session.assemble_stage();
                session.run(Phase::AnalysePlanes);
                session.run(Phase::GatherFirst);
                session.run(Phase::ScatterFirst);
                session.assemble_pressure();
                session.run(Phase::SubtractGradient);
                session.assemble_stage();

                if let Some(&most) = SHIFTS.get(index) {
                    session.run(Phase::TabulateChange);
                    session.collect_sums(&mut self.work.sums);
                    let changes = self.work.sums.iter().map(|sums| sums.change);
                    let shift = crossed(changes, spacing, dt);
                    if shift > most && shift.is_finite() {
                        let time = self.time;
                        return Err(StepError::Abrupt { time, dt });
                    }
                } else {
                    session.run(Phase::TabulateKinetic);
                }
            }
            session.finish(&mut totals);
        } else {
            let (work, equations) = (&mut self.work, &*self.equations);
            let parts = thickness(work.sums.len(), work.scratch.hands.len());
            for (index, stage) in Stage::ORDER.into_iter().enumerate() {
                let source = if matches!(stage, Stage::First) {
                    &*self.velocity
                } else {
                    &*work.stage
                };
                let weight = f64::from(stage.weight());
                let (hands, carried) = (&mut work.scratch.hands, self.carried.as_ref());
                debug_assert_eq!(hands.len(), 1);
                let carried = carried.map(|carried| (carried, neutral));
                let offsets = equations
                    .body
                    .as_ref()
                    .filter(|body| body.has_walls())
                    .map(|body| {
                        body.bounds(source, carried, 0..work.sums.len())
                            .map(|b| b.common_offset())
                    });
                let rates = work.rate.parts_mut(parts).zip(work.sums.chunks_mut(parts));
                for (mut rate, sums) in rates {
                    let forcing = StageForcing {
                        weight,
                        drive,
                        carried,
                        offsets: offsets.as_ref().unwrap_or(&[ExactSum::ZERO; D]),
                    };
                    equations.account(source, weight, rate.layers(), sums, &mut totals.work);
                    equations.push(source, forcing, &mut rate, &mut totals.work);
                    add_convection(source, &mut rate).expect(ONE_LAYOUT);
                    add_viscosity(source, equations.viscosity.get(), &mut rate).expect(ONE_LAYOUT);
                }
                stage_rates[index] = sum_stage_rates(&work.sums);
                if let Some(carried) = &mut self.carried {
                    let cells = carried.advance(source, dt, stage, &mut inflow_sum, hands);
                    totals.observe_scalar(stage, cells);
                }

                let (committed, rate) = (self.velocity.faces(), &work.rate);
                work.stage.update(|faces| {
                    share(hands, faces.parts_mut(parts), |_, mut faces| {
                        let layers = faces.layers();
                        let from = committed.rows_in(layers.clone()).zip(rate.rows_in(layers));
                        for ((_, u), ((_, from), (_, rate))) in faces.rows_mut().zip(from) {
                            stage.update(dt, u, from, rate);
                        }
                    });
                });
                equations.project(&mut work.stage, &mut work.pressure, &mut work.scratch);

                let (hands, reached) = (&mut work.scratch.hands, &*work.stage);
                // The last stage convects nothing any more. A shift that is not finite is left
                // to the energy, which shows it at any step size.
                if let Some(&most) = SHIFTS.get(index) {
                    tabulate(hands, &mut work.sums, |layer| LayerSums {
                        change: change(&self.velocity, reached, layer),
                        ..LayerSums::default()
                    });
                    let changes = work.sums.iter().map(|sums| sums.change);
                    let shift = crossed(changes, spacing, dt);
                    if shift > most && shift.is_finite() {
                        let time = self.time;
                        return Err(StepError::Abrupt { time, dt });
                    }
                } else {
                    totals.squares = velocity_squares_in(reached, 0..work.sums.len());
                }
            }
        }
        energy.after = totals.squares.scaled_total(0.5, volume);
        let rates = EnergyRatesSum::weighted_total(
            stage_rates,
            Stage::ORDER.map(Stage::weight),
            dt,
            STAGE_WEIGHT_DIVISOR,
        );
        energy.dissipated = rates.dissipation;
        energy.wall_work = rates.wall_power;
        let step_work = &totals.work;
        energy.force_work = step_work
            .force
            .scaled_total_div(dt, volume, STAGE_WEIGHT_DIVISOR);
        energy.buoyancy_work =
            step_work
                .buoyancy
                .scaled_total_div(dt, volume, STAGE_WEIGHT_DIVISOR);
        energy.drag_work = step_work
            .drag
            .scaled_total_div(dt, volume, STAGE_WEIGHT_DIVISOR);
        energy.driven_work = if self.equations.body.is_none() && !has_active_buoyancy && !has_drags
        {
            energy.force_work
        } else {
            step_work
                .driven
                .scaled_total_div(dt, volume, STAGE_WEIGHT_DIVISOR)
        };
        let inflow = inflow_sum.scaled_total_div(dt, 1.0, STAGE_WEIGHT_DIVISOR);
        // The energy holds the square of every face, so it shows any that is
        // not finite.
        let scalar = self
            .carried
            .as_ref()
            .map(|carried| carried.ledger(inflow, dt, &totals.scalar));
        let kept = scalar.is_none_or(|ledger| {
            ledger.inflow.is_finite() && ledger.source.is_finite() && ledger.residual().is_finite()
        });
        // What is left of works that balance can be finite where they are not.
        let works = [energy.force_work, energy.drag_work, energy.buoyancy_work];
        let works = works.into_iter().chain([energy.residual()]);
        if !(kept && works.into_iter().all(f64::is_finite)) {
            let time = self.time;
            return Err(StepError::Nonfinite { time, dt });
        }
        if let Some((carried, ledger)) = self.carried.as_mut().zip(scalar) {
            carried.commit(ledger);
        }
        std::mem::swap(&mut self.velocity, &mut self.work.stage);
        self.energy = energy.after;
        self.potential = largest(&self.work.pressure);
        self.time = time;
        self.steps += 1;
        Ok(StepReport {
            step: self.steps,
            time,
            dt,
            energy,
            scalar,
        })
    }
}

fn sum_stage_rates<const D: usize>(sums: &[LayerSums<D>]) -> EnergyRatesSum {
    let mut rates = EnergyRatesSum::ZERO;
    for sums in sums {
        rates += sums.rates;
    }
    rates
}

/// The largest difference of two velocities along each axis in one layer across the
/// first. NaN does not show here.
pub(super) fn change<const D: usize>(
    one: &Velocity<D>,
    other: &Velocity<D>,
    layer: usize,
) -> [f64; D] {
    let mut most = [0.0_f64; D];
    let [one, other] = [one, other].map(|velocity| velocity.faces().rows_in(layer..layer + 1));
    for ((a, one), (_, other)) in one.zip(other) {
        let changes = one.iter().zip(other).map(|(u, v)| (u - v).abs());
        most[a] = changes.fold(most[a], f64::max);
    }
    most
}

/// How many cells the fluid crosses in a time `dt` at the highest of these speeds along
/// each axis, counted as [`advective_rate_scaled`] counts them.
fn crossed<const D: usize>(
    speeds: impl Iterator<Item = [f64; D]>,
    spacing: [f64; D],
    dt: f64,
) -> f64 {
    let most = speeds.fold([0.0_f64; D], |most, u| from_fn(|a| most[a].max(u[a])));
    most.iter().zip(spacing).map(|(u, h)| dt * u / h).sum()
}
