use std::{array::from_fn, fmt};

mod port;
pub use port::{ResistivePort, RlPort};

use super::{
    Antenna, Axis, Ends, FieldError, Maxwell, Setup,
    antenna::Current,
    balance, courant,
    grid::{AXES, Grid},
    kernel::Sweep,
    lattice::Quantum,
    media::Cells,
};

/// Up to there `f64` holds every number of steps. No run gets that far.
pub(super) const MOST_STEPS: u64 = 1 << 53;

/// Checkpoint growth allowance for the previous field, two flux terms and
/// half a unit of drive, including a margin for rounding.
#[cfg(feature = "field-io")]
pub(super) const MOST_GROWTH: f64 = 3.5 * (1.0 + 1e-12);

/// Why a step was refused. The fields and the clock are as they were before.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub enum StepError {
    /// The magnetic induction half a step ahead of the electric field has a component
    /// above the declared bound, see [`Setup::max_induction`].
    Induction {
        /// Of that component.
        axis: Axis,
        /// Its largest magnitude in T, half a step ahead.
        largest: f64,
    },
    /// The electric field is above the limit below which every step leaves exact
    /// fluxes, see [`Setup::max_induction`].
    Electric {
        /// Of that component.
        axis: Axis,
        /// Its largest magnitude in V/m.
        largest: f64,
        /// The most from which a step may start, in V/m.
        limit: f64,
    },
    /// The solver has taken `2^53` steps, as many as an `f64` counts one by one.
    Steps,
    /// The amplitude for an antenna is not finite.
    Amplitude,
    /// The current of an antenna is so large that the step could leave the range in
    /// which flux is exact.
    Current {
        /// Of that component.
        axis: Axis,
        /// Its largest magnitude in A/m², as `f64` rounds it: zero or infinite beyond
        /// the range of that.
        largest: f64,
        /// The most that a step takes, in A/m². Zero if it is too small for `f64`, and
        /// then no current is admitted.
        limit: f64,
    },
    /// The antenna is not from a solver of the same domain, cells and components.
    Antenna,
    /// The passive port response or its work cannot be resolved at these scales.
    PortRange,
}

impl fmt::Display for StepError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Induction { axis, largest } => write!(
                f,
                "the induction along axis {} would reach {largest} T within half a step, \
                 above the declared bound",
                axis.index()
            ),
            Self::Electric {
                axis,
                largest,
                limit,
            } => write!(
                f,
                "the electric field along axis {} reached {largest} V/m, above {limit} V/m",
                axis.index()
            ),
            Self::Steps => f.write_str("the solver has taken as many steps as it can count"),
            Self::Amplitude => f.write_str("the amplitude of a current must be finite"),
            Self::Current {
                axis, limit: 0.0, ..
            } => write!(
                f,
                "any current along axis {} is too large for a step",
                axis.index()
            ),
            Self::Current {
                axis,
                largest,
                limit,
            } => write!(
                f,
                "a current of {largest} A/m² along axis {} is above {limit} A/m²",
                axis.index()
            ),
            Self::Antenna => f.write_str("the antenna is not made for this solver"),
            Self::PortRange => f.write_str("the passive port response cannot be resolved"),
        }
    }
}

impl std::error::Error for StepError {}

/// The energy of one step in J, for a slab one metre deep in two dimensions.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct EnergyLedger {
    before: f64,
    after: f64,
    heat: f64,
    outflow: f64,
    work: f64,
}

impl EnergyLedger {
    /// [`Maxwell::energy`] before the step, plus storage in any connected inductor.
    pub const fn before(&self) -> f64 {
        self.before
    }

    /// [`Maxwell::energy`] after the step, plus storage in any connected inductor.
    pub const fn after(&self) -> f64 {
        self.after
    }

    /// What conductors and any connected resistor turned into heat, never negative.
    /// That of an edge can be lost below about `1e-300` of the energy there.
    pub const fn heat(&self) -> f64 {
        self.heat
    }

    /// What went out through openings, never negative. As for heat.
    pub const fn outflow(&self) -> f64 {
        self.outflow
    }

    /// External work. A passive port transfers energy internally and contributes zero.
    /// What an antenna put in is negative if it took energy out. It can be lost if it is
    /// less than the rounding of the energies.
    pub const fn work(&self) -> f64 {
        self.work
    }

    /// The change in energy that nothing here explains. The scheme balances all of
    /// it, so this is rounding.
    pub fn residual(&self) -> f64 {
        balance::residual(self.before, self.after, self.heat, self.outflow, self.work)
    }
}

/// What a committed step did.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct StepReport {
    step: u64,
    time: f64,
    energy: EnergyLedger,
}

impl StepReport {
    /// Steps committed so far, this one included.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// The time reached, in seconds.
    pub const fn time(&self) -> f64 {
        self.time
    }

    /// Where the energy went.
    pub const fn energy(&self) -> EnergyLedger {
        self.energy
    }
}

impl<const D: usize> Maxwell<D> {
    /// Advances the fields by one time step.
    ///
    /// # Errors
    ///
    /// [`StepError`] if a component of the magnetic induction or the electric field
    /// is too large to start from, or if the solver has taken `2^53` steps. A refused
    /// step changes nothing.
    pub fn step(&mut self) -> Result<StepReport, StepError> {
        self.check_step()?;
        Ok(self.advance(None))
    }

    /// Advances the fields by one time step while a current flows through `antenna`,
    /// `amplitude` times its density. Like the step, it is centred on half a step from
    /// [`time`](Self::time). A product of the two below about `1e-307` A/m² can be
    /// rounded, to zero in the end.
    ///
    /// # Errors
    ///
    /// [`StepError`] as for [`step`](Self::step), or if the antenna is not made for this
    /// solver or its current is not finite or too large. A refused step changes nothing.
    pub fn drive(&mut self, antenna: &Antenna<D>, amplitude: f64) -> Result<StepReport, StepError> {
        self.check_antenna(antenna)?;
        self.check_current(antenna, amplitude)?;
        self.check_step()?;
        Ok(self.advance(Some((antenna.currents(), amplitude))))
    }

    fn check_antenna(&self, antenna: &Antenna<D>) -> Result<(), StepError> {
        antenna
            .fits(&self.setup.grid, self.fields.carried_electric())
            .then_some(())
            .ok_or(StepError::Antenna)
    }

    fn check_current(&self, antenna: &Antenna<D>, amplitude: f64) -> Result<(), StepError> {
        if !amplitude.is_finite() {
            return Err(StepError::Amplitude);
        }
        for (axis, current) in antenna.currents().iter().enumerate() {
            let largest = current.peak() * amplitude.abs();
            let limit = self.scheme.max_current[axis];
            // One that is rounded to zero would do nothing, but can be far above such a limit.
            let lost = limit == 0.0 && amplitude != 0.0 && current.peak() > 0.0;
            if largest > limit || lost {
                return Err(StepError::Current {
                    axis: Axis::ALL[axis],
                    largest,
                    limit,
                });
            }
        }
        Ok(())
    }

    fn check_step(&self) -> Result<(), StepError> {
        if self.steps == MOST_STEPS {
            return Err(StepError::Steps);
        }
        self.ready
    }

    /// All refusals precede the first field write.
    fn advance(&mut self, antenna: Option<(&[Current; 3], f64)>) -> StepReport {
        let electric =
            self.fields
                .drive(&self.setup.grid, &self.scheme, self.media.as_ref(), antenna);
        let flux = self.fields.induce(
            &self.setup.grid,
            &self.scheme,
            self.media.as_ref(),
            self.scheme.dt,
        );
        let before = self.energy;
        (self.energy, self.ready) = self.scheme.judge(&electric, &flux);
        self.steps += 1;
        StepReport {
            step: self.steps,
            time: self.time(),
            energy: EnergyLedger {
                before,
                after: self.energy,
                heat: electric.iter().map(|sweep| sweep.heat).sum(),
                outflow: electric.iter().map(|sweep| sweep.outflow).sum(),
                work: electric.iter().map(|sweep| sweep.work).sum(),
            },
        }
    }
}

/// The coefficients of the scheme.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct Scheme {
    pub(super) dt: f64,
    pub(super) quantum: Quantum,
    /// By the axis of a flux and that of a spacing, `1 / (A h)`: from a difference of
    /// fluxes over permeability to a current density. For one insulator
    /// `dt c² / (A h)`: from a difference of fluxes to one of electric fields.
    pub(super) curl: [[f64; 3]; 3],
    /// From the square of an electric field, times `2 ε / dt` between varied media, to
    /// an energy in J.
    electric_weight: f64,
    /// From the sum of a [`Sweep`] over fluxes to an energy in J.
    flux_weight: [f64; 3],
    /// `dt V / 2` in s m³.
    pub(super) half_step_volume: f64,
    /// Cell volume in m³ before time scaling.
    volume: f64,
    /// From a current density to what it takes from a change of the electric field:
    /// `dt / ε` for one insulator, else one, as then `load` divides both.
    pub(super) push: f64,
    /// Up to there a current changes an impulse by at most half of the flux that the
    /// quantum resolves, in A/m².
    max_current: [f64; 3],
    area: [f64; 3],
    /// The most from which a step may start, in V/m and T.
    ///
    /// Up to there an impulse `h dt E` along an edge and every flux are at most the
    /// flux that the quantum resolves, but for rounding. A step below the stability
    /// limit then leaves impulses within 3.5 times that flux, again but for rounding, and
    /// fluxes within 15 times, with room to spare.
    /// Impulses round correctly up to 4 times and fluxes add exactly up to 16 times.
    pub(super) max_electric: [f64; 3],
    max_induction: f64,
    /// The most flux that a step leaves, in Wb.
    pub(super) left_flux: f64,
}

/// Refuses a product or quotient that has lost digits, or all of them.
fn normal(value: f64) -> Result<f64, FieldError> {
    value.is_normal().then_some(value).ok_or(FieldError::Range)
}

/// `normal` for every axis.
fn by_axis(value: impl Fn(usize) -> Result<f64, FieldError>) -> Result<[f64; 3], FieldError> {
    Ok([value(0)?, value(1)?, value(2)?])
}

impl Scheme {
    /// For a solver that carries the components `flux`. Every intermediate result is
    /// a normal number, so that each coefficient is right to a few roundings.
    pub(super) fn new<const D: usize>(
        grid: &Grid,
        setup: &Setup<D>,
        flux: [bool; 3],
        cells: &Cells,
    ) -> Result<Self, FieldError> {
        let media = cells.extremes();
        for value in media.permittivity.into_iter().chain(media.reluctivity) {
            normal(value)?;
        }
        let mut inverse_square = 0.0;
        for &h in grid.varying() {
            inverse_square = courant::add_axis(inverse_square, h, normal)?;
        }
        let (squared_speed, limit) = courant::limit(
            media.permittivity[0],
            media.reluctivity[1],
            inverse_square,
            f64::EPSILON,
            f64::sqrt,
            normal,
        )?;
        let dt = setup.step().seconds(limit)?;
        let max_induction = setup.max_induction();

        let spacing = grid.spacing;
        let area = by_axis(|a| normal(grid.area(a)))?;
        let volume = normal(area[0] * spacing[0])?;
        let max_flux = by_axis(|a| normal(max_induction * area[a]))?;
        let largest = |of: [bool; 3]| {
            let areas = AXES.into_iter().filter(|&a| of[a]);
            areas.map(|a| max_flux[a]).fold(0.0, f64::max)
        };
        let carrying = from_fn(|a| flux[a] && grid.carries_flux(a));
        // Any unit will do if no face can carry flux.
        let bound = largest(if carrying == [false; 3] {
            flux
        } else {
            carrying
        });
        let quantum = Quantum::new(bound).ok_or(FieldError::Range)?;
        // The impulse of a unit field along an edge. A half step takes half of it, as a
        // product in this order.
        let half_step = normal(0.5 * dt)?;
        let impulse = by_axis(|a| normal(half_step * spacing[a]).map(|half| 2.0 * half))?;

        // The scheme divides by `load` on each edge and multiplies by the reluctivity of
        // each face. One insulator goes into the coefficients and leaves ones there. In
        // openings both are down to a half, and to a quarter where two of them meet.
        let (mut least, mut conductivity) = ([1.0, 1.0], media.max_conductivity);
        for axis in AXES.into_iter().filter(|&a| grid.ends[a] == Ends::Open) {
            normal(media.permittivity[0] * media.reluctivity[0])?;
            let admittance = normal(media.permittivity[1] * media.reluctivity[1])?.sqrt();
            conductivity += normal(admittance / spacing[axis])?;
            least = [0.25, 0.5];
        }
        let load = [
            normal(least[0] * media.permittivity[0] / dt)?,
            normal(media.permittivity[1] / dt)? + 0.5 * conductivity,
        ];
        let push = normal(dt / media.permittivity[0])?;
        let (advance, electric, magnetic, load, reluctivity) = if cells.uniform(grid) {
            let [permittivity, _] = media.permittivity;
            let advance = normal(dt * squared_speed)?;
            let magnetic = normal(0.5 * media.reluctivity[0])?;
            (
                advance,
                normal(0.5 * permittivity)?,
                magnetic,
                [0.5; 2],
                [1.0; 2],
            )
        } else {
            // The means take a quarter of each permittivity and half of each reluctivity.
            normal(0.25 * media.permittivity[0])?;
            normal(0.5 * media.reluctivity[0])?;
            let reluctivity = [
                normal(least[1] * media.reluctivity[0])?,
                media.reluctivity[1],
            ];
            (1.0, normal(0.25 * dt)?, 0.5, load, reluctivity)
        };
        let curl = |a: usize| by_axis(|b| normal(advance / normal(area[a] * spacing[b])?));
        let curl = [curl(0)?, curl(1)?, curl(2)?];
        let electric_weight = normal(electric * volume)?;
        for load in load {
            normal(electric_weight * (2.0 * load))?;
        }
        let flux_weight =
            by_axis(|a| normal(normal(magnetic * volume)? / normal(area[a] * area[a])?))?;

        // From fields of one quantum to the largest that a step can leave.
        let (least, most) = (quantum.unit(), normal(16.0 * bound)?);
        let count = 3.0 * grid.len as f64;
        for a in AXES {
            for coefficient in curl[a] {
                let smallest = normal(normal(coefficient * least)? * reluctivity[0])?;
                let largest = normal(normal(coefficient * most)? * reluctivity[1])?;
                normal(smallest / (2.0 * load[1]))?;
                normal(largest / (2.0 * load[0]))?;
            }
            // Heat takes the squares of sums of two fields.
            let fields = [least / impulse[a], most / impulse[a]];
            for ([least, most], weight, [low, high]) in [
                ([least, most], flux_weight[a], reluctivity),
                (fields, electric_weight, load.map(|load| 2.0 * load)),
            ] {
                normal(normal(normal(least * least)? * low)? * weight)?;
                normal(normal(normal(count * most * most)? * high)? * weight)?;
            }
        }
        Ok(Self {
            dt,
            quantum,
            curl,
            electric_weight,
            flux_weight,
            half_step_volume: normal(0.5 * dt * volume)?,
            volume,
            push: if cells.uniform(grid) { push } else { 1.0 },
            // An edge in an opening has less volume and bears as much less current. Where
            // the limit has lost digits there is no saying that a current keeps to it.
            max_current: by_axis(|a| {
                let limit = normal(0.5 * bound / impulse[a])? / push;
                let holds = limit >= f64::MIN_POSITIVE;
                Ok(if holds { limit.min(f64::MAX) } else { 0.0 })
            })?,
            area,
            max_electric: by_axis(|a| normal(bound / impulse[a]))?,
            max_induction,
            left_flux: 15.0 * bound,
        })
    }

    /// The energy in J of an electric field on one edge, for `2 ε / dt` between varied
    /// media and one in one insulator. For a conductivity and the sum of the fields
    /// before and after a step it is the heat of that.
    ///
    /// The square alone could underflow where the energy does not. In this order no
    /// product is less than both the first one and the energy. The first is a normal
    /// number for every `store` and for twice every `load`, but not for every
    /// conductivity.
    pub(super) fn electric_energy(&self, weight: f64, field: f64) -> f64 {
        balance::energy(self.electric_weight, weight, field)
    }

    /// The induction in T of the magnitude of a flux, if it is above the declared bound.
    ///
    /// Compares what a solver shows. The bound times the area of a face may round to a
    /// flux whose induction is larger.
    pub(super) fn excess(&self, axis: usize, flux: f64) -> Option<f64> {
        let induction = flux / self.area[axis];
        (induction > self.max_induction).then_some(induction)
    }

    /// The energy of the swept fields, and whether a step may start from them.
    pub(super) fn judge(
        &self,
        electric: &[Sweep; 3],
        flux: &[Sweep; 3],
    ) -> (f64, Result<(), StepError>) {
        let mut energies = [0.0; 2];
        let mut ready = Ok(());
        for axis in AXES {
            energies[0] += electric[axis].sum;
            energies[1] += self.flux_weight[axis] * flux[axis].sum;
            let (largest, limit) = (electric[axis].largest, self.max_electric[axis]);
            if ready.is_ok() && largest > limit {
                ready = Err(StepError::Electric {
                    axis: Axis::ALL[axis],
                    largest,
                    limit,
                });
            }
            if ready.is_ok()
                && let Some(largest) = self.excess(axis, flux[axis].largest)
            {
                ready = Err(StepError::Induction {
                    axis: Axis::ALL[axis],
                    largest,
                });
            }
        }
        (energies[0] + energies[1], ready)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Axis;
    use crate::field::{Domain, Initial, Limits, Medium, TimeStep};

    #[test]
    fn no_step_is_taken_that_could_not_be_counted() {
        let setup = Setup::new(
            Domain::periodic([1.0, 1.0]),
            [4, 4],
            TimeStep::Cfl(0.5),
            1e-6,
            Limits::new(16),
        )
        .unwrap();
        let wave = Initial {
            electric: |_, [x, _]: [f64; 2]| x * (1.0 - x),
            potential: |_, _| 0.0,
        };
        let mut solver = Maxwell::tm(&setup, |_| Medium::VACUUM, wave).unwrap();
        solver.steps = MOST_STEPS - 1;
        assert_eq!(solver.step().unwrap().step(), MOST_STEPS);
        let before = (
            solver.energy(),
            solver.time(),
            solver.electric(Axis::Z, [1, 1]),
        );
        assert_eq!(solver.step(), Err(StepError::Steps));
        let mut port = solver.resistive_port(1.0, |_, _| 1).unwrap();
        assert_eq!(port.step(&mut solver), Err(StepError::Steps));
        assert_eq!((port.current(), port.heat()), (0.0, 0.0));
        let after = (
            solver.energy(),
            solver.time(),
            solver.electric(Axis::Z, [1, 1]),
        );
        assert_eq!(before, after);
        assert_eq!(solver.steps(), MOST_STEPS);
    }
}
