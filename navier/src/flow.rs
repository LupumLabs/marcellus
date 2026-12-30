//! A fast `f64` solver for incompressible flow in two or three dimensions, on a
//! uniform staggered grid with periodic axes, moving no-slip walls, or free-slip walls.
//!
//! It measures and reports; it certifies nothing. The checked tier is
//! `navier::cartesian`, which solves the same periodic equations in space with
//! receipts, at a far higher cost per step.
//!
//! Lengths, times, speeds, forces, viscosities and scalars are meant to lie within a
//! factor of 1e40 of one, or to be zero. Beyond that products can leave the range of
//! `f64`. A step refuses an overflow; an underflow loses digits, in the reported
//! energies and pressures first, and can end at zero.
//!
//! With a spatial [`Flow::body_force`], each face sums force, buoyancy and
//! drags exactly before rounding its acceleration. Without one, a step
//! combines those terms in `f64`, so cancellation can hide a weaker push.
//!
//! Convection is centred and does no work, so energy changes only through
//! viscosity, moving walls, the body force, [`drag`] and buoyancy. Every
//! [`StepReport`] carries an [`EnergyLedger`] that measures each of them and what is
//! left over. Time steps are explicit, of third order, and projected at every stage by
//! a direct solver, so each committed velocity is free of divergence up to rounding.
//!
//! Density is one and units are SI: pressure is in m²/s². [`diagnostics`] has
//! vorticity, spectra and the friction at walls. [`drag`] puts solid bodies in the
//! flow and reports the force on them. [`scalar`] carries a temperature along, with
//! optional heating or cooling by [`Flow::scalar_source`] and feedback by buoyancy.
//!
//! Reports can gain fields and errors can gain variants. Read fields by name or
//! use `..` in patterns, and keep a fallback arm when matching errors.
//!
//! ```
//! use navier::flow::{Domain, Flow, TimeStep, Viscosity, WallSpeed};
//!
//! // A lid slides over a square cavity at a Reynolds number of 100.
//! let domain = Domain::cavity([1.0, 1.0], WallSpeed::new(1.0)?)?;
//! let mut flow = Flow::at_rest(domain, [16, 16], Viscosity::new(0.01)?)?;
//! let mut energies = Vec::new();
//! flow.run_until(0.5, TimeStep::Cfl(0.7), |flow, _| {
//!     energies.push(flow.kinetic_energy());
//! })?;
//! assert_eq!(flow.time(), 0.5);
//! // The lid drags the fluid along.
//! assert!(energies.is_sorted() && energies[0] > 0.0);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use std::{
    array::from_fn,
    collections::TryReserveError,
    fmt,
    num::NonZeroUsize,
    ops::{Deref, DerefMut, Range},
};

use navier_core::staggered::{
    CellsPart, Drag, DragError, EnergyRatesSum, ExactSum, FacesPart, FacesSum, add_convection,
    add_drag, add_viscosity, divergence, divergence_of_sum, drag_rows_in, energy_rates_in,
    kinetic_energy, subtract_gradient,
};

mod body_force;
mod case;
pub mod diagnostics;
mod domain;
pub mod drag;
mod fork;
pub mod initial;
#[cfg(feature = "io")]
pub mod io;
mod peak;
mod poisson;
mod pool;
pub mod probes;
mod ratio;
mod rk3;
mod sampling;
pub mod scalar;
mod step;
mod threads;

pub use case::{Case, CaseError};
pub use domain::{Domain, Length, Viscosity, WallSpeed};
pub use navier_core::staggered::{
    Boundary, Cells, Ends, Faces, Layout, LayoutError, LayoutMismatch, Velocity, Wall,
};
pub use probes::{
    CellVelocityError, FieldAverager, LineProbe, LineProbeError, PlanarProfile, PointProbe,
    ProbeError, ProbeSample, ProfileAverager, ProfileError, ScalarStatistics,
};
pub use sampling::{SampleTimes, Samples, SamplingError};
pub use scalar::{ScalarError, ScalarLedger, Side};
pub use step::{EnergyLedger, StepError, StepReport, TimeStep};

use body_force::BodyForce;
use poisson::{Poisson, Scratch};
use pool::Pool;
use scalar::Carried;
use step::{LayerSums, WorkSums};
use threads::{share, thickness};

/// All fields of a flow are made from one layout, so no operator refuses them.
const ONE_LAYOUT: &str = "the fields of a flow share a layout";

/// Each has memory of its own and starts anew many times in a step, so that a long box must
/// not get one for every pair of layers.
const MOST_THREADS: usize = 256;

/// Why a flow could not be set up.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum FlowError {
    #[error("viscosity must be finite and not negative, not {0}")]
    Viscosity(f64),
    #[error("a wall speed must be finite, not {0}")]
    WallSpeed(f64),
    #[error("a length must be finite and above zero, not {0}")]
    Length(f64),
    #[error(transparent)]
    Layout(#[from] LayoutError),
    #[error("the grid is too fine, coarse or elongated for the pressure solver")]
    Spacing,
    #[error("the force along axis {axis} is {value}")]
    Force { axis: usize, value: f64 },
    #[error("the initial velocity along axis {axis} is {value} at some face")]
    Initial { axis: usize, value: f64 },
    #[error(transparent)]
    Drag(DragError),
    #[error("the drags would hold more than {most} faces, the limit of this flow")]
    Held { most: usize },
    #[error("the rate of a body must be finite and above zero, not {0}")]
    BodyRate(f64),
    #[error("the distance to a body must be finite, not {0}")]
    Distance(f64),
    #[error("a diffusivity must be finite and not negative, not {0}")]
    Diffusivity(f64),
    #[error(transparent)]
    Scalar(ScalarError),
    #[error("the initial scalar is {0} in some cell or in all together")]
    InitialScalar(f64),
    #[error("the buoyancy along axis {axis} is {value} per unit of the scalar")]
    Buoyancy { axis: usize, value: f64 },
    #[error("the scalar source is {0} in some cell or integrated over the domain")]
    ScalarSource(f64),
    #[error("the flow carries no scalar")]
    NoScalar,
    #[error("the energy of the initial velocity, or a sum on the way to it, overflows")]
    Energy,
    /// The transform along each axis is not covered: the program aborts if the few
    /// values it needs per cell of that axis do not fit.
    #[error("not enough memory for the fields")]
    Memory(#[from] TryReserveError),
}

/// Inline field slot that is always occupied outside an active [`Pool`] session.
#[derive(Clone)]
struct Checked<T>(Option<T>);

impl<T> Checked<T> {
    fn new(value: T) -> Self {
        Self(Some(value))
    }

    fn take(&mut self) -> T {
        self.0.take().expect("field present outside pool session")
    }

    fn put(&mut self, value: T) {
        self.0 = Some(value);
    }
}

impl<T> Deref for Checked<T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.0.as_ref().expect("field present outside pool session")
    }
}

impl<T> DerefMut for Checked<T> {
    fn deref_mut(&mut self) -> &mut T {
        self.0.as_mut().expect("field present outside pool session")
    }
}

/// An incompressible flow that steps in time.
///
/// Its state is the velocity, the scalar if it carries one, the time and the step
/// number. Two flows equal in these and in their parameters step to the same bits on
/// the same machine.
pub struct Flow<const D: usize> {
    domain: Domain<D>,
    equations: Checked<Equations<D>>,
    velocity: Checked<Velocity<D>>,
    carried: Option<Carried<D>>,
    /// Of `velocity`, whenever that changes.
    energy: f64,
    /// The largest magnitude in m²/s of the potential whose gradient the last
    /// projection took from `velocity`. The two bound the divergence left.
    potential: f64,
    time: f64,
    steps: u64,
    work: Workspace<D>,
}

/// Copies the state and workspace and tries to reproduce the thread count
/// with a fresh pool. If the pool cannot be built, the copy uses one thread.
/// Use [`Flow::try_fork`] for fallible allocation and a single-threaded branch.
impl<const D: usize> Clone for Flow<D> {
    fn clone(&self) -> Self {
        let mut work = self.work.clone_without_pool();
        let threads = self.threads().get();
        if threads > 1 {
            work.pool = Pool::new(
                self.velocity.layout(),
                &self.equations.poisson,
                threads,
                self.carried.is_some(),
                self.equations.has_walled_force(),
            )
            .ok();
        }
        Self {
            domain: self.domain,
            equations: self.equations.clone(),
            velocity: self.velocity.clone(),
            carried: self.carried.clone(),
            energy: self.energy,
            potential: self.potential,
            time: self.time,
            steps: self.steps,
            work,
        }
    }
}

/// Everything that sets the rate of change of a velocity.
#[derive(Clone)]
struct Equations<const D: usize> {
    viscosity: Viscosity,
    force: [f64; D],
    /// The force along periodic axes, zero along the others. Between walls a
    /// uniform force is the gradient of a pressure and moves nothing.
    drive: [f64; D],
    body: Option<BodyForce<D>>,
    drags: Vec<Drag<D>>,
    /// The most faces that a further drag may bring `drags` to.
    most_held: usize,
    /// The highest total rate at any face, in 1/s. Of `drags`, whenever they change.
    drag_rate: step::Scaled,
    poisson: Poisson<D>,
}

/// Overwritten by every step before it is read.
struct Workspace<const D: usize> {
    stage: Checked<Velocity<D>>,
    rate: Faces<D>,
    pressure: Checked<Cells<D>>,
    scratch: Scratch,
    pool: Option<Pool<D>>,
    /// One entry for each layer across the first axis.
    sums: Vec<LayerSums<D>>,
}

impl<const D: usize> Workspace<D> {
    fn clone_without_pool(&self) -> Self {
        Self {
            stage: self.stage.clone(),
            rate: self.rate.clone(),
            pressure: self.pressure.clone(),
            scratch: self.scratch.clone(),
            pool: None,
            sums: self.sums.clone(),
        }
    }
}

impl<const D: usize> Flow<D> {
    /// Starts from `initial(axis, position)`, sampled at the centre of each face
    /// but those in walls, which let nothing through, and projected to be free of
    /// divergence.
    ///
    /// The divergence that remains is rounding, about `f64::EPSILON` times the
    /// largest sample times `sum 1 / h`.
    pub fn new(
        domain: Domain<D>,
        cells: [usize; D],
        viscosity: Viscosity,
        mut initial: impl FnMut(usize, [f64; D]) -> f64,
    ) -> Result<Self, FlowError> {
        let layout = domain.layout(cells)?;
        let (mut work, poisson) = Workspace::new(&layout)?;
        let mut refused = None;
        let sampled = Faces::sample(&layout, |axis, position| {
            if refused.is_some() {
                return 0.0;
            }
            let value = initial(axis, position);
            if !value.is_finite() {
                refused = Some(FlowError::Initial { axis, value });
            }
            value
        })?;
        if let Some(refused) = refused {
            return Err(refused);
        }
        let mut velocity = sampled.close();
        let equations = Equations {
            viscosity,
            force: [0.0; D],
            drive: [0.0; D],
            body: None,
            drags: Vec::new(),
            most_held: usize::MAX,
            drag_rate: step::Scaled::ZERO,
            poisson,
        };
        // The first pass leaves an error in proportion to the potential, which
        // spans the domain: hundreds of roundings of a velocity on 128² cells. The
        // second has only that error to remove and leaves one or two.
        for _ in 0..2 {
            equations.project(&mut velocity, &mut work.pressure, &mut work.scratch);
        }
        let energy = kinetic_energy(&velocity);
        if !energy.is_finite() {
            return Err(FlowError::Energy);
        }
        Ok(Self {
            domain,
            equations: Checked::new(equations),
            velocity: Checked::new(velocity),
            carried: None,
            energy,
            potential: largest(&work.pressure),
            time: 0.0,
            steps: 0,
            work,
        })
    }

    /// Starts with no motion. Only moving walls or a force can cause any.
    pub fn at_rest(
        domain: Domain<D>,
        cells: [usize; D],
        viscosity: Viscosity,
    ) -> Result<Self, FlowError> {
        Self::new(domain, cells, viscosity, |_, _| 0.0)
    }

    /// Applies a constant acceleration in m/s² to the whole fluid, in place of any
    /// earlier one. Along an axis between walls it only adds to the pressure.
    pub fn with_force(mut self, force: [f64; D]) -> Result<Self, FlowError> {
        self.set_force(force)?;
        Ok(self)
    }

    /// Updates the constant body force in m/s² at a step boundary without allocating.
    /// Along an axis between walls it only adds to the pressure. Leaves the flow unchanged
    /// if any component is not finite.
    pub fn set_force(&mut self, force: [f64; D]) -> Result<(), FlowError> {
        if let Some(axis) = force.iter().position(|f| !f.is_finite()) {
            let value = force[axis];
            return Err(FlowError::Force { axis, value });
        }
        self.equations.force = force;
        let periodic = self.domain.ends().map(|ends| ends == Ends::Periodic);
        self.equations.drive = from_fn(|b| if periodic[b] { force[b] } else { 0.0 });
        Ok(())
    }

    /// Updates the tangential velocity of one no-slip wall in m/s at a step boundary
    /// without allocating, refreshing velocity ghosts and all internal buffers and pool
    /// slabs in place.
    ///
    /// Refuses out-of-range axes, periodic axes, free-slip walls, or non-finite /
    /// non-tangential velocities, leaving the flow unchanged on error.
    pub fn set_wall_velocity(
        &mut self,
        axis: usize,
        wall: Wall,
        velocity: [f64; D],
    ) -> Result<(), FlowError> {
        let next_domain = self.domain.with_wall_velocity(axis, wall, velocity)?;
        let _ = self
            .velocity
            .layout()
            .with_wall_velocity(axis, wall, velocity)?;
        self.domain = next_domain;
        self.velocity
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        self.work
            .stage
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        self.work
            .rate
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        self.work
            .pressure
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        if let Some(body) = &mut self.equations.body {
            body.set_wall_velocity(axis, wall, velocity);
        }
        for drag in &mut self.equations.drags {
            drag.set_wall_velocity(axis, wall, velocity)
                .expect(ONE_LAYOUT);
        }
        if let Some(carried) = &mut self.carried {
            carried.set_wall_velocity(axis, wall, velocity);
        }
        if let Some(pool) = &mut self.work.pool {
            pool.set_wall_velocity(axis, wall, velocity);
        }
        Ok(())
    }

    /// Steps on this many threads from now on, in place of one. No number of them changes
    /// a bit of the result, and a checkpoint does not hold it.
    ///
    /// The threads share out pairs of layers across the first axis. More threads than there
    /// are pairs would be idle, so they are not taken, nor are any beyond 256. If one does
    /// not start, the others do its work.
    ///
    /// Worker threads are created once here, reused across steps with no per-step heap
    /// allocation, and joined when the thread count returns to one or the flow is dropped.
    /// Cloning a multi-threaded flow creates a fresh pool at the same count, or falls back
    /// to one thread if that pool cannot be allocated.
    pub fn set_threads(&mut self, threads: NonZeroUsize) -> Result<(), TryReserveError> {
        self.set_threads_with(threads, || Ok(std::thread::Builder::new()))
    }

    fn set_threads_with(
        &mut self,
        threads: NonZeroUsize,
        builder: impl FnMut() -> std::io::Result<std::thread::Builder>,
    ) -> Result<(), TryReserveError> {
        let pairs = self.velocity.layout().cells()[0].div_ceil(2);
        let threads = threads.get().min(pairs).min(MOST_THREADS);
        if threads != self.threads().get() {
            if threads == 1 {
                self.work.pool = None;
            } else {
                // Allocate replacement storage fallibly before joining old workers, then
                // join old workers before spawning replacements so thread quotas are freed.
                let prepared = Pool::prepare(
                    self.velocity.layout(),
                    &self.equations.poisson,
                    threads,
                    self.carried.is_some(),
                    self.equations.has_walled_force(),
                )?;
                self.work.pool = None;
                self.work.pool = Some(prepared.start_with(builder));
            }
        }
        Ok(())
    }

    pub fn threads(&self) -> NonZeroUsize {
        let threads = self.work.pool.as_ref().map_or(1, Pool::threads);
        NonZeroUsize::new(threads).expect("there is a thread")
    }

    /// Grid and velocity boundary conditions shared by all fields.
    pub fn layout(&self) -> &Layout<D> {
        self.velocity.layout()
    }

    /// Number of physical cells, excluding ghosts.
    pub fn cell_count(&self) -> usize {
        self.layout().cells().into_iter().product()
    }

    /// A reusable probe at a physical position, including either endpoint.
    pub fn probe(&self, position: [f64; D]) -> Result<PointProbe<D>, ProbeError> {
        PointProbe::for_flow(self, position)
    }

    /// A reusable line of `count` points, including both endpoints.
    pub fn probe_line(
        &self,
        start: [f64; D],
        end: [f64; D],
        count: usize,
    ) -> Result<LineProbe<D>, LineProbeError> {
        LineProbe::for_flow(self, start, end, count)
    }

    /// Empty statistics for planes perpendicular to `axis`. Each call of
    /// [`ProfileAverager::record_flow`] contributes one equally weighted sample.
    pub fn profile_averager(&self, axis: usize) -> Result<ProfileAverager<D>, ProfileError> {
        ProfileAverager::new(self.layout(), axis)
    }

    /// Free of divergence up to rounding, with current ghosts.
    ///
    /// After a step the rounding is that of the velocity and of the pressure
    /// `p` that the step applied, about
    /// `f64::EPSILON (max|u| sum 1 / h + 4 dt max|p| sum 1 / h²)`.
    pub fn velocity(&self) -> &Velocity<D> {
        &self.velocity
    }

    /// In seconds from the start.
    pub fn time(&self) -> f64 {
        self.time
    }

    pub fn steps(&self) -> u64 {
        self.steps
    }

    pub fn domain(&self) -> &Domain<D> {
        &self.domain
    }

    pub fn viscosity(&self) -> Viscosity {
        self.equations.viscosity
    }

    pub fn force(&self) -> [f64; D] {
        self.equations.force
    }

    /// Half the integral of squared speed. All face squares are summed
    /// exactly before scaling by half the cell volume and rounding once.
    pub fn kinetic_energy(&self) -> f64 {
        self.energy
    }

    /// The largest magnitude of the discrete divergence, in 1/s. Returns
    /// positive infinity if any cell is nonfinite. Allocates one value per cell.
    pub fn max_divergence(&self) -> Result<f64, TryReserveError> {
        let mut cells = Cells::zeros(self.velocity.layout())?;
        divergence(&self.velocity, &mut cells).expect(ONE_LAYOUT);
        Ok(largest(&cells))
    }

    /// The pressure of zero mean, in m²/s², that keeps the velocity free of
    /// divergence at this instant. Computed on demand; allocates. Not finite if
    /// the acceleration, a sum over the domain, or a force between walls times half
    /// their distance overflows.
    ///
    /// An elongated grid costs digits: the relative error grows as `f64::EPSILON`
    /// times the square of the longest side over the smallest spacing. So does a mean
    /// flow much faster than its eddies, here as in a step: both round the momentum
    /// flux of the whole velocity.
    ///
    /// Pressure combines force, buoyancy and drag with a four-part expansion
    /// per face, retaining the hydrostatic components omitted in a step.
    pub fn pressure(&self) -> Result<Cells<D>, TryReserveError> {
        let layout = self.velocity.layout();
        let mut own = Faces::zeros(layout)?;
        add_convection(&self.velocity, &mut own).expect(ONE_LAYOUT);
        // Between periodic ends alone no pressure balances any of it.
        if layout.ends() != [Ends::Periodic; D] {
            add_viscosity(&self.velocity, self.viscosity().get(), &mut own).expect(ONE_LAYOUT);
        }
        // Any of these can bury the digits of another, or all but cancel it.
        let mut sum = FacesSum::new(own)?;
        sum.add_uniform(self.force());
        if let Some(field) = self.body_force() {
            sum.add(field).expect(ONE_LAYOUT);
        }
        if let Some(carried) = &self.carried {
            carried.add_push(&mut sum);
        }
        for drag in &self.equations.drags {
            sum.add_drag(&self.velocity, drag).expect(ONE_LAYOUT);
        }
        let uniform = sum.take_uniform();
        let mut pressure = Cells::zeros(layout)?;
        let threads = self.threads().get();
        self.equations
            .balance(sum.into_parts(), &mut pressure, threads)?;
        add_hydrostatic(uniform, &mut pressure);
        Ok(pressure)
    }
}

/// The parameters and the clock, without the fields.
impl<const D: usize> fmt::Debug for Flow<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Flow")
            .field("domain", &self.domain)
            .field("cells", &self.velocity.layout().cells())
            .field("viscosity", &self.viscosity())
            .field("force", &self.force())
            .field("drags", &self.drags().len())
            .field("scalar", &self.carried)
            .field("time", &self.time)
            .field("steps", &self.steps)
            .finish_non_exhaustive()
    }
}

/// Adds the linear pressure that holds a uniform `force` along each axis between walls.
fn add_hydrostatic<const D: usize>(force: [f64; D], pressure: &mut Cells<D>) {
    let layout = *pressure.layout();
    let (cells, spacing) = (layout.cells(), layout.spacing());
    for (axis, force) in force.into_iter().enumerate() {
        if layout.ends()[axis] == Ends::Periodic {
            continue;
        }
        let (n, stride) = (cells[axis], cells[axis + 1..].iter().product::<usize>());
        for (cell, p) in pressure.values_mut().iter_mut().enumerate() {
            let steps = (cell / stride % n) as f64 + 0.5 - 0.5 * n as f64;
            *p += force * (steps * spacing[axis]);
        }
    }
}

fn largest<const D: usize>(cells: &Cells<D>) -> f64 {
    f64::from_bits(peak::magnitude(cells.values(), f64::to_bits))
}

impl<const D: usize> Workspace<D> {
    /// With the plan of the pressure solver, which has its own scratch here.
    fn new(layout: &Layout<D>) -> Result<(Self, Poisson<D>), FlowError> {
        Poisson::check(layout)?;
        Self::with_plan(layout, || Poisson::new(layout))
    }

    fn with_plan(
        layout: &Layout<D>,
        plan: impl FnOnce() -> Result<Poisson<D>, FlowError>,
    ) -> Result<(Self, Poisson<D>), FlowError> {
        // Reserve the fields before a new transform plan, whose allocator can abort.
        let (stage, rate) = (Faces::zeros(layout)?.close(), Faces::zeros(layout)?);
        let pressure = Cells::zeros(layout)?;
        let poisson = plan()?;
        let mut sums = Vec::new();
        sums.try_reserve_exact(layout.cells()[0])?;
        sums.resize(layout.cells()[0], LayerSums::default());
        let work = Self {
            stage: Checked::new(stage),
            rate,
            pressure: Checked::new(pressure),
            scratch: poisson.scratch(1)?,
            pool: None,
            sums,
        };
        Ok((work, poisson))
    }
}

struct StageForcing<'a, const D: usize> {
    weight: f64,
    drive: [f64; D],
    carried: Option<(&'a Carried<D>, f64)>,
    offsets: &'a [ExactSum; D],
}

impl<const D: usize> Equations<D> {
    fn has_walled_force(&self) -> bool {
        self.body.as_ref().is_some_and(BodyForce::has_walls)
    }

    /// Overwrites `pressure` with that of zero mean that leaves the sum of these
    /// accelerations free of divergence, solved for on this many `threads`.
    fn balance(
        &self,
        mut parts: [Faces<D>; 4],
        pressure: &mut Cells<D>,
        threads: usize,
    ) -> Result<(), TryReserveError> {
        let mut scratch = self.poisson.scratch(threads)?;
        // In units near the largest, so that its divergence stays in range. A power of two
        // rounds nothing on the way there.
        let rates = parts.iter().flat_map(Faces::rows).flat_map(|(_, row)| row);
        let most = rates.map(|r| r.abs()).fold(0.0, f64::max);
        let unit = if most.is_finite() {
            f64::from_bits(most.to_bits() & f64::INFINITY.to_bits()).max(f64::MIN_POSITIVE)
        } else {
            1.0
        };
        let rows = parts.iter_mut().flat_map(Faces::rows_mut);
        rows.flat_map(|(_, row)| row).for_each(|rate| *rate /= unit);
        // The fluid at a wall has no acceleration through it. Closing the rates
        // says so; the divergence reads no other ghost of a wall.
        let parts = parts.map(Faces::close);
        let source = |out: &mut CellsPart<'_, D>| divergence_of_sum(&parts, out).expect(ONE_LAYOUT);
        self.poisson.solve(source, pressure, &mut scratch);
        pressure.values_mut().iter_mut().for_each(|p| *p *= unit);
        Ok(())
    }

    /// Combine the pushes before convection or viscosity. The spatial path
    /// observes individual terms before rounding and the applied push after.
    fn push(
        &self,
        velocity: &Velocity<D>,
        stage: StageForcing<'_, D>,
        rate: &mut FacesPart<'_, D>,
        work: &mut WorkSums,
    ) {
        if let Some(body) = &self.body {
            body.push(velocity, stage, rate, work);
            return;
        }
        let StageForcing {
            weight,
            drive,
            carried,
            ..
        } = stage;
        let active_buoyancy = carried.filter(|(c, _)| c.buoyancy() != [0.0; D]);
        if let Some((carried, neutral)) = active_buoyancy {
            carried.add_buoyancy_work(velocity, neutral, weight, rate.layers(), &mut work.buoyancy);
            rate.rows_mut().for_each(|(_, row)| row.fill(0.0));
            carried.push(neutral, &mut *rate);
            for (axis, row) in rate.rows_mut() {
                row.iter_mut().for_each(|rate| *rate += drive[axis]);
            }
        } else {
            let rows = rate.rows_mut();
            rows.for_each(|(axis, row)| row.fill(drive[axis]));
        }
        for drag in &self.drags {
            add_drag(velocity, drag, &mut *rate).expect(ONE_LAYOUT);
        }
        // Without active buoyancy or drags the push is uniform, and `account` has its work.
        if active_buoyancy.is_some() || !self.drags.is_empty() {
            add_exact_work_rows(rate, velocity, weight, &mut work.driven);
        }
    }

    /// Record viscous and wall rates. Without a spatial field this pass
    /// also accounts for the uniform drive and individual drags.
    fn account(
        &self,
        velocity: &Velocity<D>,
        weight: f64,
        layers: Range<usize>,
        sums: &mut [LayerSums<D>],
        work: &mut WorkSums,
    ) {
        let nu = self.viscosity.get();
        let mut moving = [ExactSum::ZERO; D];
        for (layer, sums) in layers.clone().zip(&mut *sums) {
            *sums = LayerSums {
                rates: if nu == 0.0 {
                    EnergyRatesSum::ZERO
                } else {
                    energy_rates_in(velocity, nu, layer)
                },
                ..LayerSums::default()
            };
            if self.body.is_some() {
                continue;
            }
            for (axis, row) in velocity.faces().rows_in(layer..layer + 1) {
                if self.drive[axis] != 0.0 {
                    for &u in row {
                        moving[axis].add(u);
                    }
                }
            }
        }
        // The spatial push accounts for force and drag together.
        if self.body.is_some() {
            return;
        }
        for (sum, &drive) in moving.iter().zip(&self.drive) {
            if drive != 0.0 {
                work.force.add_scaled_exact(weight, sum, drive);
            }
        }
        // Use the same exact pair of products as the merged spatial push.
        let mut acceleration = ExactSum::ZERO;
        for drag in &self.drags {
            for (_, row) in drag_rows_in(velocity, drag, layers.clone()).expect(ONE_LAYOUT) {
                for (rate, target, u) in row {
                    if u.is_finite() && (rate == 0.0 || u == 0.0 || target == u) {
                        continue;
                    }
                    acceleration.clear();
                    acceleration.add_scaled_difference(rate, target, u);
                    work.drag.add_scaled_exact(weight, &acceleration, u);
                }
            }
        }
    }

    /// Removes the divergence of `velocity`. `potential` ends as the solution of
    /// `div grad potential = div velocity`.
    fn project(&self, velocity: &mut Velocity<D>, potential: &mut Cells<D>, scratch: &mut Scratch) {
        self.remove(velocity, potential, scratch);
        let hands = &mut scratch.hands;
        let thickness = thickness(velocity.layout().cells()[0], hands.len());
        velocity.update(|faces| {
            share(hands, faces.parts_mut(thickness), |_, part| {
                subtract_gradient(potential, part).expect(ONE_LAYOUT);
            });
        });
    }

    /// Finds the `potential` whose gradient has the divergence of `velocity`.
    fn remove(&self, velocity: &Velocity<D>, potential: &mut Cells<D>, scratch: &mut Scratch) {
        let source = |part: &mut CellsPart<'_, D>| divergence(velocity, part).expect(ONE_LAYOUT);
        self.poisson.solve(source, potential, scratch);
    }
}

/// Accumulates `weight`-weighted face power `weight * f * u` directly into `dst` via exact
/// Kulisch summation so all work terms share identical precision and cancellation semantics.
fn add_exact_work_rows<const D: usize>(
    force: &FacesPart<'_, D>,
    velocity: &Velocity<D>,
    weight: f64,
    dst: &mut ExactSum,
) {
    let layers = force.layers();
    for ((_, f), (_, u)) in force.rows().zip(velocity.faces().rows_in(layers)) {
        for (&f, &u) in f.iter().zip(u) {
            dst.add_scaled_product(weight, f, u);
        }
    }
}
