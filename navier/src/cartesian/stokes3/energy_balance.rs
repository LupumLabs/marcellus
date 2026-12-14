use super::{
    Axis3, FaceAcceleration3, FaceVelocity3, KinematicPressure3, PeriodicStokes3, Stokes3Budget,
    Stokes3Error, Stokes3Stage, admit_timestep, maximum,
};
use crate::scaled::ExactDyadic;

/// Binary64 projections of an exact discrete energy balance and two of its terms.
#[derive(Debug, Clone, Copy)]
pub struct Stokes3EnergyBalance {
    /// Signed balance rounded once to nearest, ties to even, including signed
    /// zero on underflow and signed infinity on overflow.
    pub joules: f64,
    /// Smallest binary64 value greater than or equal to the absolute exact
    /// balance. This is positive infinity if the magnitude exceeds `f64::MAX`.
    pub magnitude_ceiling: f64,
    /// Nonnegative integrated viscous dissipation in joules, rounded once
    /// after applying timestep, cell volume and density to the stencil sum.
    pub viscous_joules: f64,
    /// Signed sum of the caller's additional energy words in joules, rounded
    /// once to nearest, ties to even. An empty slice gives zero.
    pub additional_joules: f64,
}

/// Density-scaled endpoint assessment from one native Stokes measurement.
/// The velocity, pressure and force fields share an operator. Physical work
/// and energy projections round to binary64 once, to nearest with ties to even.
/// The native per-density defect retains the ordinary Stokes diagnostic.
#[derive(Debug)]
pub struct Stokes3EnergyMeasurement {
    /// Maximum absolute native momentum residual in m/s².
    pub maximum_momentum: f64,
    /// Maximum absolute native divergence in s⁻¹.
    pub maximum_divergence: f64,
    /// The native per-density work defect, evaluated as in [`PeriodicStokes3::measure`].
    pub native_work_defect: f64,
    /// Force work in J, from the stored acceleration and endpoint velocity.
    pub force_joules: f64,
    /// Momentum residual work in J, from the measured binary64 momentum rows.
    pub residual_joules: f64,
    /// Pressure work in J, from cell pressure and measured binary64 divergence.
    pub pressure_joules: f64,
    timestep: f64,
    fluid: FluidEnergy,
}

impl Stokes3EnergyMeasurement {
    /// Timestep in seconds used in the measurement and its integrated work.
    pub fn timestep(&self) -> f64 {
        self.timestep
    }

    /// Source kinetic energy in J, rounded after applying density and volume.
    pub fn kinetic_before_joules(&self) -> f64 {
        self.fluid.before
    }

    /// Endpoint kinetic energy in J, rounded after applying density and volume.
    pub fn kinetic_after_joules(&self) -> f64 {
        self.fluid.after
    }

    /// Backward-Euler temporal loss in J, using exact differences of stored velocities.
    pub fn temporal_joules(&self) -> f64 {
        self.fluid.temporal
    }

    /// Pair this candidate's exact kinetic change, temporal loss and viscous
    /// loss with the supplied signed energy words in J. The budget pays one
    /// work credit per additional word and polls cancellation at each debit.
    ///
    /// # Errors
    ///
    /// Returns an error for nonfinite contributions, cancellation or exhausted work.
    pub fn energy_balance(
        &self,
        additional_energy: &[f64],
        budget: &mut Stokes3Budget,
    ) -> Result<Stokes3EnergyBalance, Stokes3Error> {
        self.fluid.balance(additional_energy, budget)
    }
}

#[derive(Debug)]
struct FluidEnergy {
    before: f64,
    after: f64,
    temporal: f64,
    viscous: f64,
    subtotal: ExactDyadic,
}

impl FluidEnergy {
    fn balance(
        &self,
        additional_energy: &[f64],
        budget: &mut Stokes3Budget,
    ) -> Result<Stokes3EnergyBalance, Stokes3Error> {
        let mut additions = ExactDyadic::default();
        for (index, &addition) in additional_energy.iter().enumerate() {
            budget.charge(1)?;
            if !addition.is_finite() {
                return Err(Stokes3Error::Nonfinite { index });
            }
            additions.accumulate(ExactDyadic::word(addition));
        }
        let (joules, magnitude_ceiling) = self
            .subtotal
            .clone()
            .add(additions.clone())
            .round_with_magnitude_ceiling();
        Ok(Stokes3EnergyBalance {
            joules,
            magnitude_ceiling,
            viscous_joules: self.viscous,
            additional_joules: additions.nearest_word(),
        })
    }
}

pub(super) struct VelocityEnergySums {
    before_squared: ExactDyadic,
    after_squared: ExactDyadic,
    change_squared: ExactDyadic,
    diffusion: ExactDyadic,
    rates: [ExactDyadic; 3],
}

impl VelocityEnergySums {
    fn new(rates: [f64; 3]) -> Self {
        Self {
            before_squared: ExactDyadic::default(),
            after_squared: ExactDyadic::default(),
            change_squared: ExactDyadic::default(),
            diffusion: ExactDyadic::default(),
            rates: rates.map(ExactDyadic::word),
        }
    }

    fn face(&mut self, old: f64, u: f64) {
        let old_word = ExactDyadic::word(old);
        let u_word = ExactDyadic::word(u);
        self.before_squared
            .accumulate(old_word.clone().mul(old_word.clone()));
        self.after_squared
            .accumulate(u_word.clone().mul(u_word.clone()));
        if u != old {
            let change = u_word.sub(old_word);
            self.change_squared.accumulate(change.clone().mul(change));
        }
    }

    pub(super) fn neighbor(&mut self, u: f64, next: f64, axis: Axis3) {
        if u != next {
            let difference = ExactDyadic::word(next).sub(ExactDyadic::word(u));
            self.diffusion.accumulate(
                self.rates[axis.index()]
                    .clone()
                    .mul(difference.clone())
                    .mul(difference),
            );
        }
    }

    fn in_joules(self, mass: ExactDyadic, step_mass: ExactDyadic) -> FluidEnergy {
        let half_mass = mass.shift(-1);
        let before = self.before_squared.mul(half_mass.clone());
        let after = self.after_squared.mul(half_mass.clone());
        let temporal = self.change_squared.mul(half_mass);
        let viscous = self.diffusion.mul(step_mass);
        let subtotal = after
            .clone()
            .sub(before.clone())
            .add(temporal.clone())
            .add(viscous.clone());
        FluidEnergy {
            before: before.nearest_word(),
            after: after.nearest_word(),
            temporal: temporal.nearest_word(),
            viscous: viscous.nearest_word(),
            subtotal,
        }
    }
}

pub(super) struct NativeEnergySums {
    pub(super) velocity: VelocityEnergySums,
    force: ExactDyadic,
    residual: ExactDyadic,
    pressure: ExactDyadic,
}

impl NativeEnergySums {
    pub(super) fn face(&mut self, old: f64, u: f64, force: f64, residual: f64) {
        self.velocity.face(old, u);
        let u = ExactDyadic::word(u);
        self.force
            .accumulate(u.clone().mul(ExactDyadic::word(force)));
        self.residual.accumulate(u.mul(ExactDyadic::word(residual)));
    }

    pub(super) fn cell(&mut self, pressure: f64, divergence: f64) {
        self.pressure
            .accumulate(ExactDyadic::word(pressure).mul(ExactDyadic::word(divergence)));
    }
}

fn cell_mass(density: f64, volume: f64) -> Result<ExactDyadic, Stokes3Error> {
    if !density.is_finite() || density <= 0.0 {
        return Err(Stokes3Error::Arithmetic(Stokes3Stage::Work));
    }
    Ok(ExactDyadic::word(density).mul(ExactDyadic::word(volume)))
}

impl PeriodicStokes3 {
    /// Independently measure a candidate and apply density before rounding
    /// its physical work channels. For density ρ, stored cell volume V,
    /// timestep h, old and endpoint velocity w and u, these are
    /// `ρV Σw²/2`, `ρV Σu²/2`, `ρV Σ(u−w)²/2`, and the integrated
    /// `ρVh Σ r[a](D[a]u)²` for the native forward periodic differences.
    /// Force, residual and pressure work are `ρVh Σu*f`, `ρVh Σu*R` and
    /// `ρVh Σp*d`. Here f and p are the supplied acceleration and pressure
    /// words. R and d are the binary64 momentum and divergence rows computed
    /// by [`Self::measure`] for these same fields. Integer dyadic arithmetic
    /// accumulates the products and differences of these words exactly.
    ///
    /// The native per-density defect retains the ordinary Stokes work
    /// diagnostic and its range checks. The physical balance uses the exact
    /// kinetic change plus temporal and viscous dissipation and any signed
    /// contributions supplied to [`Stokes3EnergyMeasurement::energy_balance`].
    /// Measurement visits each face and cell once, charging 4N work credits
    /// and using 4N real row slots plus a fixed number of dyadic accumulators.
    ///
    /// # Errors
    ///
    /// Returns an error for foreign fields, an inadmissible timestep or density,
    /// nonfinite native rows or an unrepresentable native defect, allocation
    /// failure, cancellation or exhausted work.
    #[allow(clippy::too_many_arguments)]
    pub fn measure_for_energy(
        &self,
        old: &FaceVelocity3<'_>,
        velocity: &FaceVelocity3<'_>,
        pressure: &KinematicPressure3<'_>,
        force: &FaceAcceleration3<'_>,
        timestep: f64,
        density: f64,
        budget: &mut Stokes3Budget,
    ) -> Result<Stokes3EnergyMeasurement, Stokes3Error> {
        let mass = cell_mass(density, self.grid.cell_volume())?;
        let mut terms = NativeEnergySums {
            velocity: VelocityEnergySums::new(self.rates),
            force: ExactDyadic::default(),
            residual: ExactDyadic::default(),
            pressure: ExactDyadic::default(),
        };
        let rows = self.measure_rows(
            old,
            velocity,
            pressure,
            force,
            timestep,
            budget,
            Some(&mut terms),
        )?;
        let step_mass = mass.clone().mul(ExactDyadic::word(timestep));
        Ok(Stokes3EnergyMeasurement {
            maximum_momentum: maximum(&rows.momentum),
            maximum_divergence: maximum(&rows.divergence),
            native_work_defect: rows.defect.round()?,
            force_joules: terms.force.mul(step_mass.clone()).nearest_word(),
            residual_joules: terms.residual.mul(step_mass.clone()).nearest_word(),
            pressure_joules: terms.pressure.mul(step_mass.clone()).nearest_word(),
            timestep,
            fluid: terms.velocity.in_joules(mass, step_mass),
        })
    }

    /// Pair the backward-Euler kinetic change and losses with signed energy
    /// contributions from a coupled system. All inputs denote their stored
    /// binary64 values, including the grid cell volume `V` and each native
    /// diffusion coefficient `r[a]` (viscosity divided by squared spacing).
    ///
    /// With source velocity `w`, endpoint velocity `u`, and `D[a]u` the
    /// forward periodic difference on each face component, the balance is
    /// `B = density * V * (Σ u*(u-w) + timestep * Σ r[a]*(D[a]u)²) + Σ additional_energy`.
    /// The first sum equals the kinetic change plus the temporal loss because
    /// `u*(u-w) = (u²-w²)/2 + (u-w)²/2`. Integer dyadic arithmetic evaluates
    /// each difference, product and sum exactly before projecting the total
    /// and the two reported components. A component that rounds to infinity
    /// can still contribute to a finite balance through exact cancellation.
    /// For a finite binary64 allowance `L >= 0`, `magnitude_ceiling <= L`
    /// holds exactly when `|B| <= L`.
    ///
    /// Each additional word is a signed energy in joules, such as one cell's
    /// allocated heat. An empty slice measures the fluid subtotal. This
    /// inspection charges one work credit per velocity face and per additional
    /// word and polls cancellation at each debit.
    ///
    /// # Errors
    ///
    /// Returns an error for foreign velocity fields, an inadmissible Stokes
    /// timestep, nonpositive or nonfinite density, a nonfinite additional
    /// word, cancellation, or exhausted work.
    pub fn energy_balance(
        &self,
        old: &FaceVelocity3<'_>,
        velocity: &FaceVelocity3<'_>,
        timestep: f64,
        density: f64,
        additional_energy: &[f64],
        budget: &mut Stokes3Budget,
    ) -> Result<Stokes3EnergyBalance, Stokes3Error> {
        self.owner(old.operator)?;
        self.owner(velocity.operator)?;
        admit_timestep(timestep)?;
        let mass = cell_mass(density, self.grid.cell_volume())?;
        let mut terms = VelocityEnergySums::new(self.rates);
        let cells = self.grid.cells();
        for (source, endpoint) in old
            .values
            .chunks_exact(cells)
            .zip(velocity.values.chunks_exact(cells))
        {
            for (cell, &u) in endpoint.iter().enumerate() {
                budget.charge(1)?;
                terms.face(source[cell], u);
                for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
                    let next = self.grid.neighbor(cell, axis, true).expect("admitted cell");
                    terms.neighbor(u, endpoint[next], axis);
                }
            }
        }
        let step_mass = mass.clone().mul(ExactDyadic::word(timestep));
        terms
            .in_joules(mass, step_mass)
            .balance(additional_energy, budget)
    }
}

#[cfg(test)]
mod tests;
