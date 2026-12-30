use std::num::NonZeroU32;

use max::{Circuit, Face, Limits, Node, PotentialInputs, PotentialSolution};
use navier::cartesian::{
    FaceAcceleration3, PeriodicStokes3, Stokes3Budget, Stokes3Error, Stokes3Quantity, StokesState3,
};

use crate::{
    Axis3, Error, Grid3, SolveOptions, Stokes3Cancellation, Stokes3Limits, TransverseTransfer,
    energy, filled, sha256::Sha256, transfer,
};

/// Fixed geometry, conductivity and imposed induction for a periodic Stokes–MHD model.
#[derive(Debug)]
pub struct PeriodicMhd3 {
    stokes: PeriodicStokes3,
    circuit: Circuit,
    induction: Vec<[f64; 3]>,
    default_induction: [f64; 3],
    zero_inflow: Vec<f64>,
    density: f64,
    face_mass: transfer::FaceMass,
    transfer: TransverseTransfer,
    base_fingerprint: [u8; 32],
    fingerprint: [u8; 32],
}

/// Installed velocity, pressure and time for one trajectory borrowing a [`PeriodicMhd3`].
#[derive(Debug)]
pub struct MhdState<'a> {
    model: &'a PeriodicMhd3,
    fluid: StokesState3<'a>,
    // The native Stokes frame starts at step zero on each restart.
    step: u64,
    divergence: f64,
    /// Lorentz load that the last accepted step measured at the installed velocity.
    load: Option<(LoadKey, FaceAcceleration3<'a>)>,
}

/// With the model and the installed velocity, these inputs fix an electric load bit for bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LoadKey {
    induction: [u64; 3],
    tolerance_amperes: u64,
    max_iterations: usize,
}

impl LoadKey {
    fn new(induction: [f64; 3], electric: SolveOptions) -> Self {
        Self {
            induction: induction.map(f64::to_bits),
            tolerance_amperes: electric.tolerance_amperes.to_bits(),
            max_iterations: electric.max_iterations,
        }
    }
}

/// Accuracy and iteration limits for a coupled step.
#[derive(Debug, Clone, Copy)]
#[non_exhaustive]
pub struct StepLimits {
    /// Native Stokes tolerances and workspace bound. The momentum and work
    /// balance tolerances also apply with the candidate's own Lorentz load.
    pub fluid: Stokes3Limits,
    /// Continuity tolerance and iteration bound for each potential solve.
    pub electric: SolveOptions,
    /// Maximum number of fluid trials in either coupling algorithm.
    /// Each trial uses a new electric solve at the candidate velocity. An endpoint
    /// momentum, work-balance or coupled energy refusal permits a new trial
    /// while credits remain. A refused frozen-load Stokes solve returns immediately.
    pub coupling_iterations: NonZeroU32,
    /// Absolute allowance in J for each coupled energy identity. The electromagnetic
    /// and full-step gates compare their exact discrete balances to this binary64 limit.
    pub energy_joules: f64,
}

/// Native Stokes work credits shared by trials and endpoint measurements.
/// Measuring the endpoint residuals and density-scaled work takes one credit
/// per velocity face and per divergence cell. Closing the energy balance
/// takes one more credit per cell heat, five credits per cell in total.
/// Before the initial electric phase and each trial, the step checks credits
/// for native preparation, endpoint measurement and heat. It checks endpoint
/// and heat credits again before the trial's electric phase.
/// Cancellation is polled before checking the budget and before each deposit.
/// [`StepLimits::electric`] separately bounds each electric solve.
#[derive(Debug)]
pub struct StepBudget {
    pub(crate) fluid: Stokes3Budget,
    cancellation: Option<Stokes3Cancellation>,
    #[cfg(test)]
    before_commit: Option<fn(&Stokes3Cancellation)>,
    #[cfg(test)]
    potential_solves: std::sync::atomic::AtomicU32,
}

impl StepBudget {
    /// Admit at most `fluid_operations` native Stokes operations.
    pub fn new(fluid_operations: u64) -> Self {
        Self {
            fluid: Stokes3Budget::new(fluid_operations),
            cancellation: None,
            #[cfg(test)]
            before_commit: None,
            #[cfg(test)]
            potential_solves: Default::default(),
        }
    }

    /// Use a shared cancellation token. Each electric evaluation polls after
    /// velocity reconstruction, immediately before the potential solve, and
    /// again when that solve returns, before scattering its forces. An active
    /// potential solve runs to completion. The Stokes solve, circuit energy
    /// scan and cell heat allocation also poll internally.
    pub fn with_cancellation(fluid_operations: u64, cancellation: Stokes3Cancellation) -> Self {
        Self {
            fluid: Stokes3Budget::with_cancellation(fluid_operations, cancellation.clone()),
            cancellation: Some(cancellation),
            #[cfg(test)]
            before_commit: None,
            #[cfg(test)]
            potential_solves: Default::default(),
        }
    }

    /// Credits left after every completed or refused trial.
    pub fn remaining(&self) -> u64 {
        self.fluid.remaining()
    }

    pub(crate) fn check_cancellation(&self) -> Result<(), Error> {
        if self
            .cancellation
            .as_ref()
            .is_some_and(Stokes3Cancellation::is_cancelled)
        {
            return Err(Stokes3Error::Cancelled.into());
        }
        Ok(())
    }

    pub(crate) fn require_work(&self, minimum: u64) -> Result<(), Error> {
        self.check_cancellation()?;
        if self.remaining() < minimum {
            return Err(Stokes3Error::Work.into());
        }
        Ok(())
    }
}

mod acceleration;
mod owned;
mod receipt;
use acceleration::{AndersonHistory, StepScratch};
pub use acceleration::{CouplingError, CouplingWorkspace, QuasiStaticWorkspace};
#[cfg(any(test, feature = "cert"))]
pub use owned::ReplayStepError;
pub use owned::{CheckpointError, MhdCheckpoint, OwnedMhdState, OwnedStepReceipt};
pub use receipt::StepReceipt;

fn compute_base_fingerprint(
    grid: &Grid3,
    density: f64,
    viscosity: f64,
    conductivity: &[f64],
    induction: [f64; 3],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"mhd::periodic::model::v1");
    for &n in &grid.shape() {
        h.update_usize(n);
    }
    for &l in &grid.lengths() {
        h.update_f64(l);
    }
    h.update_f64(density);
    h.update_f64(viscosity);
    h.update_usize(conductivity.len());
    for &sigma in conductivity {
        h.update_f64(sigma);
    }
    for &b in &induction {
        h.update_f64(b);
    }
    h.finalize()
}

fn finalize_fingerprint(base: [u8; 32], transfer: TransverseTransfer) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"mhd::periodic::transfer::v1");
    h.update(&base);
    h.update_u8(match transfer {
        TransverseTransfer::Midpoint => 0,
        TransverseTransfer::OrientedQuadratic => 1,
    });
    h.finalize()
}

struct ElectricEndpoint<'a> {
    acceleration: FaceAcceleration3<'a>,
    solution: PotentialSolution<'a>,
}

impl PeriodicMhd3 {
    /// Build the circuit in native face order.
    ///
    /// Supply finite positive density in kg/m³, kinematic viscosity in m²/s
    /// and conductivity in S/m. Provide one conductivity per face in [`Grid3::faces`] order.
    /// `induction` is the uniform magnetic field in T, in x/y/z order. Density
    /// times the stored cell volume must round to a positive finite binary64
    /// mass. Acceleration and native work both use the exact product of those words.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid material data, a conductivity length
    /// mismatch or a failure constructing the fluid operator or circuit.
    pub fn new(
        grid: Grid3,
        density: f64,
        viscosity: f64,
        conductivity: &[f64],
        induction: [f64; 3],
    ) -> Result<Self, Error> {
        let face_mass = transfer::FaceMass::new(density, grid.cell_volume())?;
        if !induction.into_iter().all(f64::is_finite) {
            return Err(Error::Induction);
        }
        let face_count = grid.face_count();
        if conductivity.len() != face_count {
            return Err(Error::ConductivityShape {
                expected: face_count,
                actual: conductivity.len(),
            });
        }
        let stokes = PeriodicStokes3::new(grid, viscosity)?;
        let grid = stokes.grid();
        let cells = grid.cells();
        let [dx, dy, dz] = grid.spacing();
        let mut faces = Vec::new();
        faces
            .try_reserve_exact(face_count)
            .map_err(|_| Error::Allocation)?;
        faces.extend(grid.faces().zip(conductivity).map(|(face, &conductivity)| {
            let (axis, distance, area) = match face.axis() {
                Axis3::X => (max::Axis::X, dx, dy * dz),
                Axis3::Y => (max::Axis::Y, dy, dx * dz),
                Axis3::Z => (max::Axis::Z, dz, dx * dy),
            };
            Face {
                tail: Node::Cell(face.tail()),
                head: Node::Cell(face.head()),
                axis,
                distance,
                area,
                conductivity,
            }
        }));
        let circuit = Circuit::new(
            filled(cells, grid.cell_volume())?,
            0,
            faces,
            Limits {
                cells,
                electrodes: 0,
                faces: face_count,
            },
        )?;
        let transfer = TransverseTransfer::default();
        let base_fingerprint =
            compute_base_fingerprint(grid, density, viscosity, conductivity, induction);
        let fingerprint = finalize_fingerprint(base_fingerprint, transfer);
        Ok(Self {
            stokes,
            circuit,
            induction: filled(face_count, induction)?,
            default_induction: induction,
            zero_inflow: filled(cells, 0.0)?,
            density,
            face_mass,
            transfer,
            base_fingerprint,
            fingerprint,
        })
    }

    /// Select both the transverse velocity transfer and its force transpose.
    /// The default is [`TransverseTransfer::Midpoint`].
    #[must_use]
    pub fn with_transverse_transfer(mut self, transfer: TransverseTransfer) -> Self {
        self.transfer = transfer;
        self.fingerprint = finalize_fingerprint(self.base_fingerprint, transfer);
        self
    }

    /// The fixed transfer used by all states borrowing this model.
    pub fn transverse_transfer(&self) -> TransverseTransfer {
        self.transfer
    }

    /// Default uniform magnetic induction vector `[Bx, By, Bz]` in T.
    pub const fn default_induction(&self) -> [f64; 3] {
        self.default_induction
    }

    /// Constant fluid density in kg/m³.
    pub const fn density(&self) -> f64 {
        self.density
    }

    /// Canonical SHA-256 fingerprint of this model's geometry, material properties,
    /// default induction, and transverse transfer rule.
    pub const fn fingerprint(&self) -> [u8; 32] {
        self.fingerprint
    }

    /// Source of the cell order and positively oriented face order.
    pub fn grid(&self) -> &Grid3 {
        self.stokes.grid()
    }

    /// Admit native normal velocities in m/s at `time` in s.
    ///
    /// `velocity` follows [`Grid3::faces`] order. The initial kinematic
    /// pressure is zero. `divergence_limit` is a finite nonnegative bound in 1/s.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid fields or time, an invalid divergence
    /// limit, or a velocity whose measured divergence exceeds that limit.
    pub fn state(
        &self,
        velocity: Vec<f64>,
        time: f64,
        divergence_limit: f64,
    ) -> Result<MhdState<'_>, Error> {
        if !nonnegative(divergence_limit) {
            return Err(Error::Limits);
        }
        self.admit_at(
            velocity,
            filled(self.grid().cells(), 0.0)?,
            time,
            0,
            divergence_limit,
        )
    }

    pub(crate) fn admit_at(
        &self,
        velocity: Vec<f64>,
        pressure: Vec<f64>,
        time: f64,
        step: u64,
        divergence_limit: f64,
    ) -> Result<MhdState<'_>, Error> {
        if !nonnegative(divergence_limit) {
            return Err(Error::Limits);
        }
        let fluid = self.stokes.state(velocity, pressure, time)?;
        let divergence = self
            .stokes
            .divergence(fluid.current().velocity())?
            .into_iter()
            .map(f64::abs)
            .fold(0.0, f64::max);
        check_divergence(divergence, divergence_limit)?;
        Ok(MhdState {
            model: self,
            fluid,
            step,
            divergence,
            load: None,
        })
    }

    /// Build a transient [`MhdState`] reusing a divergence already measured for `velocity`.
    pub(super) fn state_with_divergence(
        &self,
        velocity: Vec<f64>,
        time: f64,
        step: u64,
        divergence: f64,
        divergence_limit: f64,
    ) -> Result<MhdState<'_>, Error> {
        if !nonnegative(divergence_limit) {
            return Err(Error::Limits);
        }
        check_divergence(divergence, divergence_limit)?;
        let fluid = self
            .stokes
            .state(velocity, filled(self.grid().cells(), 0.0)?, time)?;
        Ok(MhdState {
            model: self,
            fluid,
            step,
            divergence,
            load: None,
        })
    }

    /// Shared zero-allocation step preflight validating limits, induction override,
    /// timestep/endpoint progression, cached source divergence, cancellation, and minimum trial work.
    pub(super) fn preflight_step(
        &self,
        source_time: f64,
        source_divergence: f64,
        timestep: f64,
        induction_override: Option<[f64; 3]>,
        limits: StepLimits,
        budget: &StepBudget,
    ) -> Result<(u64, u64), Error> {
        limits.validate()?;
        if let Some(b) = induction_override
            && !b.into_iter().all(f64::is_finite)
        {
            return Err(Error::Induction);
        }
        let endpoint_time = source_time + timestep;
        if !timestep.is_finite()
            || timestep <= 0.0
            || !(1.0 / timestep).is_finite()
            || !endpoint_time.is_finite()
            || endpoint_time <= source_time
        {
            return Err(Stokes3Error::Time.into());
        }
        check_divergence(source_divergence, limits.fluid.divergence)?;
        budget.check_cancellation()?;
        let (endpoint_work, trial_work) = self.trial_work()?;
        budget.require_work(trial_work)?;
        Ok((endpoint_work, trial_work))
    }

    /// Native work credits sufficient for the given number of complete trials.
    /// Electric iterations and numerical workspace have separate limits.
    pub fn step_work_credits(&self, trials: NonZeroU32) -> Result<u64, Stokes3Error> {
        let (_, work) = self.trial_work()?;
        work.checked_mul(u64::from(trials.get()))
            .ok_or(Stokes3Error::Work)
    }

    fn trial_work(&self) -> Result<(u64, u64), Stokes3Error> {
        let cells = u64::try_from(self.grid().cells()).map_err(|_| Stokes3Error::Work)?;
        // The endpoint measures three faces and one divergence per cell and
        // closes the balance against one deposit per cell.
        let endpoint_work = cells.checked_mul(5).ok_or(Stokes3Error::Work)?;
        let trial_work = self
            .stokes
            .prepare_work_credits()?
            .checked_add(endpoint_work)
            .ok_or(Stokes3Error::Work)?;
        Ok((endpoint_work, trial_work))
    }

    #[cfg(test)]
    fn electric(
        &self,
        native: &[f64],
        options: SolveOptions,
        budget: &StepBudget,
    ) -> Result<ElectricEndpoint<'_>, Error> {
        self.electric_with_induction(native, &self.induction, None, options, budget)
    }

    fn electric_with_induction(
        &self,
        native: &[f64],
        induction: &[[f64; 3]],
        velocity_scratch: Option<&mut [[f64; 3]]>,
        options: SolveOptions,
        budget: &StepBudget,
    ) -> Result<ElectricEndpoint<'_>, Error> {
        if let Some(velocity) = velocity_scratch {
            transfer::reconstruct_into(self.grid(), self.transfer, native, velocity)?;
            self.solve_and_scatter_with_induction(velocity, induction, budget, |inputs| {
                self.circuit.solve_potential(inputs, options)
            })
        } else {
            let velocity = transfer::reconstruct(self.grid(), self.transfer, native)?;
            self.solve_and_scatter_with_induction(&velocity, induction, budget, |inputs| {
                self.circuit.solve_potential(inputs, options)
            })
        }
    }

    #[cfg(test)]
    fn solve_and_scatter<'a>(
        &'a self,
        velocity: &[[f64; 3]],
        budget: &StepBudget,
        solve: impl FnOnce(PotentialInputs<'_>) -> Result<PotentialSolution<'a>, max::SolveError>,
    ) -> Result<ElectricEndpoint<'a>, Error> {
        self.solve_and_scatter_with_induction(velocity, &self.induction, budget, solve)
    }

    fn solve_and_scatter_with_induction<'a>(
        &'a self,
        velocity: &[[f64; 3]],
        induction: &[[f64; 3]],
        budget: &StepBudget,
        solve: impl FnOnce(PotentialInputs<'_>) -> Result<PotentialSolution<'a>, max::SolveError>,
    ) -> Result<ElectricEndpoint<'a>, Error> {
        let inputs = PotentialInputs {
            electrode_potential: &[],
            velocity,
            magnetic_induction: induction,
            boundary_inflow: &self.zero_inflow,
        };
        budget.check_cancellation()?;
        #[cfg(test)]
        budget
            .potential_solves
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let result = solve(inputs);
        budget.check_cancellation()?;
        let solution = result?;
        let acceleration =
            transfer::scatter_acceleration(self.grid(), self.transfer, &self.face_mass, |i| {
                solution.currents().faces()[i].lorentz_force()
            })?;
        Ok(ElectricEndpoint {
            acceleration: self.stokes.force(acceleration)?,
            solution,
        })
    }
}

impl<'a> MhdState<'a> {
    /// Geometry and material parameters of this trajectory.
    pub const fn model(&self) -> &'a PeriodicMhd3 {
        self.model
    }

    /// Current time in s.
    pub fn time(&self) -> f64 {
        self.fluid.current().time()
    }

    /// Number of installed steps.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// Maximum measured absolute velocity divergence of the installed state in 1/s.
    pub const fn divergence(&self) -> f64 {
        self.divergence
    }

    /// Current normal velocities in native face order, in m/s.
    pub fn velocity(&self) -> &[f64] {
        self.fluid.current().velocity().as_slice()
    }

    /// Kinematic pressure in native cell order, in m²/s², with cell zero fixed at zero.
    pub fn pressure(&self) -> &[f64] {
        self.fluid.current().pressure().as_slice()
    }

    /// Advance one backward-Euler step with a positive finite `timestep` in seconds.
    ///
    /// Picard iteration starts from the electric load at the installed velocity.
    /// A load that the previous step measured with the same induction and electric
    /// options is reused. Acceptance installs
    /// the velocity, pressure and time together, after checking the candidate
    /// with its own electric load. The divergence limit applies to the
    /// installed source before any native work is charged.
    ///
    /// The solves and energy measurements use `timestep`. Its reciprocal must
    /// be finite. The stored endpoint time is the rounded binary64 sum of the
    /// source time and `timestep` and must be finite and strictly later.
    ///
    /// # Errors
    ///
    /// An invalid input, exhausted limit, cancellation or failed diagnostic
    /// leaves the installed state unchanged. Native work already spent is
    /// charged to `budget`. Strong coupling can require a smaller timestep.
    pub fn advance(
        &mut self,
        timestep: f64,
        limits: StepLimits,
        budget: &mut StepBudget,
    ) -> Result<StepReceipt<'a>, Error> {
        self.advance_inner(timestep, None, limits, budget, None, None)
    }

    /// Advance one backward-Euler step using an explicit per-step uniform imposed
    /// magnetic induction vector `[Bx, By, Bz]` in T instead of the model's default induction.
    ///
    /// Preserves all coupled fluid, electrical, and exact discrete energy balance checks.
    pub fn advance_with_induction(
        &mut self,
        timestep: f64,
        induction: [f64; 3],
        limits: StepLimits,
        budget: &mut StepBudget,
    ) -> Result<StepReceipt<'a>, Error> {
        self.advance_inner(timestep, Some(induction), limits, budget, None, None)
    }

    /// Advance one backward-Euler step reusing `mhd`-owned scratch buffers from `workspace`.
    ///
    /// Uses Picard iteration when `workspace` was created with [`QuasiStaticWorkspace::for_model`]
    /// and restarted Anderson mixing when created with [`QuasiStaticWorkspace::with_anderson`].
    pub fn advance_with_workspace(
        &mut self,
        timestep: f64,
        limits: StepLimits,
        workspace: &mut QuasiStaticWorkspace,
        budget: &mut StepBudget,
    ) -> Result<StepReceipt<'a>, CouplingError> {
        workspace.check_size(self.velocity().len())?;
        let (scratch, history) = workspace.split_mut();
        Ok(self.advance_inner(timestep, None, limits, budget, Some(scratch), history)?)
    }

    /// Advance one backward-Euler step under an explicit per-step induction `[Bx, By, Bz]` in T,
    /// reusing `mhd`-owned scratch buffers from `workspace`.
    pub fn advance_with_induction_and_workspace(
        &mut self,
        timestep: f64,
        induction: [f64; 3],
        limits: StepLimits,
        workspace: &mut QuasiStaticWorkspace,
        budget: &mut StepBudget,
    ) -> Result<StepReceipt<'a>, CouplingError> {
        workspace.check_size(self.velocity().len())?;
        let (scratch, history) = workspace.split_mut();
        Ok(self.advance_inner(
            timestep,
            Some(induction),
            limits,
            budget,
            Some(scratch),
            history,
        )?)
    }

    /// Accelerate the coupled load equation with restarted Anderson mixing.
    ///
    /// Begin with a zero load, then use measured load differences to propose
    /// corrections. Each probe counts as a full trial. Only the original
    /// endpoint checks can install a candidate. History resets on every call.
    /// The workspace depth and trial limit bound the extra vector operations.
    /// The budget counts native work exactly as in [`Self::advance`].
    ///
    /// # Errors
    ///
    /// In addition to [`Self::advance`] errors, rejects a workspace with a
    /// different face count. Nonfinite proposals fall back to the measured load.
    pub fn advance_with_anderson(
        &mut self,
        timestep: f64,
        limits: StepLimits,
        workspace: &mut CouplingWorkspace,
        budget: &mut StepBudget,
    ) -> Result<StepReceipt<'a>, CouplingError> {
        workspace.check_size(self.velocity().len())?;
        let (scratch, history) = workspace.split_mut();
        Ok(self.advance_inner(timestep, None, limits, budget, Some(scratch), Some(history))?)
    }

    /// Accelerate a step with restarted Anderson mixing under an explicit per-step
    /// uniform imposed magnetic induction vector `[Bx, By, Bz]` in T.
    pub fn advance_with_anderson_with_induction(
        &mut self,
        timestep: f64,
        induction: [f64; 3],
        limits: StepLimits,
        workspace: &mut CouplingWorkspace,
        budget: &mut StepBudget,
    ) -> Result<StepReceipt<'a>, CouplingError> {
        workspace.check_size(self.velocity().len())?;
        let (scratch, history) = workspace.split_mut();
        Ok(self.advance_inner(
            timestep,
            Some(induction),
            limits,
            budget,
            Some(scratch),
            Some(history),
        )?)
    }

    fn advance_inner(
        &mut self,
        timestep: f64,
        induction_override: Option<[f64; 3]>,
        limits: StepLimits,
        budget: &mut StepBudget,
        scratch: Option<&mut StepScratch>,
        mut mixer: Option<&mut AndersonHistory>,
    ) -> Result<StepReceipt<'a>, Error> {
        let model = self.model;
        let source_time = self.time();
        let next_step = self.step.checked_add(1).ok_or(Stokes3Error::Time)?;
        let (endpoint_work, trial_work) = model.preflight_step(
            source_time,
            self.divergence,
            timestep,
            induction_override,
            limits,
            budget,
        )?;
        let (mut velocity_scratch, induction_scratch, mut heat_scratch) = match scratch {
            Some(s) => (
                Some(s.reconstructed_velocity.as_mut_slice()),
                Some(s.induction.as_mut_slice()),
                Some(&mut s.cell_heat),
            ),
            None => (None, None, None),
        };
        let induction_owned;
        let induction_slice: &[[f64; 3]] = match (induction_override, induction_scratch) {
            (Some(b), Some(buf)) => {
                buf.fill(b);
                buf
            }
            (Some(b), None) => {
                induction_owned = filled(model.grid().face_count(), b)?;
                &induction_owned
            }
            (None, _) => &model.induction,
        };

        let key = LoadKey::new(
            induction_override.unwrap_or(model.default_induction),
            limits.electric,
        );
        let mut acceleration = if let Some(history) = &mut mixer {
            history.reset(self.velocity(), timestep);
            model
                .stokes
                .force(filled(model.grid().face_count(), 0.0)?)?
        } else if let Some((_, load)) = self.load.take_if(|(last, _)| *last == key) {
            load
        } else {
            model
                .electric_with_induction(
                    self.velocity(),
                    induction_slice,
                    velocity_scratch.as_deref_mut(),
                    limits.electric,
                    budget,
                )?
                .acceleration
        };
        let mut iteration = 0;
        loop {
            budget.require_work(trial_work)?;
            iteration += 1;
            let trial =
                self.fluid
                    .prepare(acceleration, timestep, limits.fluid, &mut budget.fluid)?;
            budget.require_work(endpoint_work)?;
            let candidate = trial.candidate();
            let endpoint = model.electric_with_induction(
                candidate.velocity().as_slice(),
                induction_slice,
                velocity_scratch.as_deref_mut(),
                limits.electric,
                budget,
            )?;
            budget.check_cancellation()?;
            let diagnostic = model.stokes.measure_for_energy(
                trial.source().velocity(),
                candidate.velocity(),
                candidate.pressure(),
                &endpoint.acceleration,
                timestep,
                model.density,
                &mut budget.fluid,
            )?;
            budget.check_cancellation()?;

            let momentum = diagnostic.maximum_momentum;
            let approval = if momentum > limits.fluid.momentum {
                Err(Error::Coupling {
                    iterations: iteration,
                    momentum,
                })
            } else if diagnostic.native_work_defect.abs() > limits.fluid.work_balance {
                Err(Stokes3Error::Diagnostic {
                    quantity: Stokes3Quantity::WorkBalance,
                    actual: diagnostic.native_work_defect.abs(),
                    limit: limits.fluid.work_balance,
                }
                .into())
            } else if let Some(heat_buf) = heat_scratch.as_deref_mut() {
                energy::account_into(
                    model.grid(),
                    &endpoint.solution,
                    &diagnostic,
                    limits.energy_joules,
                    budget,
                    heat_buf,
                )
                .and_then(|(energy, ceiling)| {
                    let mut owned_heat = Vec::new();
                    owned_heat
                        .try_reserve_exact(heat_buf.len())
                        .map_err(|_| Error::Allocation)?;
                    owned_heat.extend_from_slice(heat_buf);
                    Ok((energy, ceiling, owned_heat))
                })
            } else {
                energy::account(
                    model.grid(),
                    &endpoint.solution,
                    &diagnostic,
                    limits.energy_joules,
                    budget,
                )
            };

            match approval {
                Ok((energy, energy_balance_ceiling, cell_ohmic_heat)) => {
                    let receipt = StepReceipt {
                        source_time,
                        endpoint_time: candidate.time(),
                        step: next_step,
                        coupling_iterations: iteration,
                        max_momentum_residual: momentum,
                        max_divergence: diagnostic.maximum_divergence,
                        electric: endpoint.solution,
                        duration: timestep,
                        energy_balance_ceiling,
                        energy,
                        cell_ohmic_heat,
                    };
                    #[cfg(test)]
                    if let (Some(hook), Some(token)) =
                        (budget.before_commit, budget.cancellation.as_ref())
                    {
                        hook(token);
                    }
                    budget.check_cancellation()?;
                    trial.commit();
                    self.step = next_step;
                    self.divergence = receipt.max_divergence;
                    self.load = Some((key, endpoint.acceleration));
                    return Ok(receipt);
                }
                Err(
                    Error::Coupling { .. }
                    | Error::Energy { .. }
                    | Error::Fluid(Stokes3Error::Diagnostic {
                        quantity: Stokes3Quantity::WorkBalance,
                        ..
                    }),
                ) if iteration < limits.coupling_iterations.get() => {
                    let proposal = if let Some(history) = &mut mixer {
                        budget.require_work(trial_work)?;
                        history.propose(
                            trial.receipt().force().as_slice(),
                            endpoint.acceleration.as_slice(),
                            budget,
                        )?
                    } else {
                        None
                    };
                    acceleration = match proposal {
                        Some(values) => model.stokes.force(values)?,
                        None => endpoint.acceleration,
                    };
                }
                Err(error) => return Err(error),
            }
        }
    }
}

impl StepLimits {
    /// Use explicit Stokes and potential solver settings. Tolerances must be
    /// finite and nonnegative. Stepping rechecks them after any edits.
    pub fn new(
        fluid: Stokes3Limits,
        electric: SolveOptions,
        coupling_iterations: NonZeroU32,
        energy_joules: f64,
    ) -> Result<Self, Error> {
        let limits = Self {
            fluid,
            electric,
            coupling_iterations,
            energy_joules,
        };
        limits.validate()?;
        Ok(limits)
    }

    pub(super) fn validate(self) -> Result<(), Error> {
        if [
            self.fluid.momentum,
            self.fluid.divergence,
            self.fluid.velocity_imaginary,
            self.fluid.pressure_imaginary,
            self.fluid.work_balance,
            self.electric.tolerance_amperes,
            self.energy_joules,
        ]
        .into_iter()
        .all(nonnegative)
        {
            Ok(())
        } else {
            Err(Error::Limits)
        }
    }
}

fn nonnegative(value: f64) -> bool {
    value.is_finite() && value >= 0.0
}

fn check_divergence(actual: f64, limit: f64) -> Result<(), Error> {
    if actual > limit {
        return Err(Error::SourceDivergence { actual, limit });
    }
    Ok(())
}

#[cfg(test)]
mod tests;
