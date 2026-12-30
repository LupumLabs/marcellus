//! A separate lumped inductance in series with a closed field winding.

use std::ops::{Add, Div, Mul, Sub};

use super::{
    Axis, Connection, FieldError, Maxwell, Response, StackSum, StepError, StepReport, Transfer,
    agrees, begin_step, solve, within,
};

/// A winding terminated by a resistor and an inductor in series.
///
/// The grid accounts for its own magnetic field. The inductance here is
/// additional storage, for example in a coil outside the simulated domain.
/// Save [`current()`](Self::current) alongside a field checkpoint and use
/// it as the initial current when reconnecting the same circuit.
#[derive(Debug)]
pub struct RlPort<const D: usize> {
    connection: Connection<D>,
    inductance: f64,
    state: State,
}

#[derive(Debug)]
struct State {
    current: f64,
    energy: f64,
    midpoint: f64,
    heat: f64,
}

impl<const D: usize> Maxwell<D> {
    /// Connect a series load with resistance in ohms, inductance in H
    /// and signed initial current in A. The winding has the orientation
    /// and opening shares of [`Self::resistive_port`].
    ///
    /// # Errors
    ///
    /// As for [`Self::resistive_port`], plus [`FieldError::Inductance`]
    /// unless finite and strictly positive, [`FieldError::InitialCurrent`]
    /// for a nonfinite current or [`FieldError::Range`] if the inductance
    /// or initial storage leaves the working range of [`RlPort::step`].
    pub fn rl_port(
        &self,
        resistance: f64,
        inductance: f64,
        initial_current: f64,
        turns: impl FnMut(Axis, [usize; D]) -> i16,
    ) -> Result<RlPort<D>, FieldError> {
        if !inductance.is_finite() || inductance <= 0.0 {
            return Err(FieldError::Inductance);
        }
        if !initial_current.is_finite() {
            return Err(FieldError::InitialCurrent);
        }
        let energy = magnetic(inductance, initial_current);
        if !(0.5 * inductance).is_normal()
            || !(inductance + inductance).is_normal()
            || !resolved(energy, initial_current)
        {
            return Err(FieldError::Range);
        }
        Ok(RlPort {
            connection: self.connection(resistance, turns)?,
            inductance,
            state: State {
                current: initial_current,
                energy,
                midpoint: 0.0,
                heat: 0.0,
            },
        })
    }
}

impl<const D: usize> RlPort<D> {
    /// Current through the inductor in A at the field's electric time.
    pub const fn current(&self) -> f64 {
        self.state.current
    }

    /// Energy stored in the lumped inductor in J.
    pub const fn energy(&self) -> f64 {
        self.state.energy
    }

    /// The midpoint current injected into the grid in A on the last
    /// accepted step. Initially zero.
    pub const fn midpoint(&self) -> f64 {
        self.state.midpoint
    }

    /// Heat in J delivered to the resistor on the last accepted step.
    /// Initially zero.
    pub const fn heat(&self) -> f64 {
        self.state.heat
    }

    /// Advance the circuit and grid together, without allocating. Either
    /// can supply the other. The report includes both stored energies and
    /// counts resistor heat once. There is no external work.
    ///
    /// # Errors
    ///
    /// As for [`Maxwell::drive`]. [`StepError::PortRange`] on lost range
    /// or resolution in the midpoint, voltage law or energy transfer.
    /// Relative checks allow `2^-26` of the expected magnitude. Nonzero
    /// storage and resistor heat must be normal and below half an ulp at
    /// `f64::MAX`. Refusal leaves both states and all readings unchanged.
    pub fn step(&mut self, field: &mut Maxwell<D>) -> Result<StepReport, StepError> {
        let plan = self.plan(field);
        let currents = self.connection.winding.currents();
        let (field, state, next) = begin_step(field, &mut self.state, plan)?;
        let mut report = field.advance(Some((currents, next.midpoint)));
        let e = &mut report.energy;
        (e.before, e.after, e.heat, e.work) = combine(
            e.before,
            e.after,
            e.heat,
            state.energy,
            next.energy,
            next.heat,
        );
        *state = next;
        Ok(report)
    }

    fn plan(&mut self, field: &Maxwell<D>) -> Result<State, StepError> {
        let Response {
            emf,
            feedback,
            loss,
        } = self.connection.response(field)?;
        let old = self.current();
        let (drive, divisor, midpoint, current, heat) =
            coupled(emf, feedback, loss, self.inductance, old);
        let energy = magnetic(self.inductance, current);
        if !divisor.is_normal()
            || (drive != 0.0 && !midpoint.is_normal())
            || !agrees((old + current) * 0.5, midpoint)
            || !resolved(heat, midpoint)
            || !resolved(energy, current)
        {
            return Err(StepError::PortRange);
        }
        let next = State {
            current,
            energy,
            midpoint,
            heat,
        };
        let transfer = self.connection.transfer(field, midpoint)?;
        self.check_transfer(field, &next, &transfer)
            .ok_or(StepError::PortRange)?;
        Ok(next)
    }

    fn check_transfer(&mut self, field: &Maxwell<D>, next: &State, t: &Transfer) -> Option<()> {
        let scheme = &field.scheme;
        let mut voltage = StackSum::ZERO;
        let half = 0.5 * scheme.dt;
        if !half.is_normal() || !agrees(t.terminal, t.geometric) {
            return None;
        }
        voltage.add_scaled(&t.path, half)?;
        let terminal = voltage.total()?;
        let mut received = StackSum::ZERO;
        received.add_scaled(&voltage, next.midpoint)?;
        let work = received.total()?;
        if (next.midpoint != 0.0 && t.geometric != 0.0 && !work.is_normal()) || !t.agrees(work) {
            return None;
        }

        // The injected midpoint and the mean of the stored endpoints
        // can differ. Substituting one for the other in both drops
        // can mask a reversal of a small terminal voltage.
        let r = self.connection.resistance;
        let loss = r * scheme.dt;
        let drop = loss * next.midpoint;
        let twice = self.inductance + self.inductance;
        let mut injected = voltage.clone();
        injected.add_product(twice, self.current())?;
        injected.add_product(-twice, next.midpoint)?;
        injected.add_triple(-r, scheme.dt, next.midpoint)?;
        let pickup_error = injected.total()?.abs();

        // Remove the inductive drop before rounding the integrated
        // voltage. Even an exact zero midpoint must satisfy this law.
        voltage.add_product(self.inductance, self.current())?;
        voltage.add_product(-self.inductance, next.current)?;
        if (next.midpoint != 0.0 && !drop.is_normal()) || !agrees(voltage.total()?, drop) {
            return None;
        }

        // Check the same law at the represented endpoints. A small
        // residual relative to RI can still reverse a nearly zero final
        // current or pickup. An empty winding has zero pickup identically.
        voltage.add_triple(-r, half, self.current())?;
        voltage.add_triple(-r, half, next.current)?;
        let endpoint_error = voltage.total()?.abs();
        let error = pickup_error.max(endpoint_error);
        // The difference of the two residuals is the midpoint mismatch
        // times the series impedance. Include it even near zero current.
        voltage.add_scaled(&injected, -1.0)?;
        let mismatch = voltage.total()?.abs();
        let slope = self.inductance + 0.5 * loss;
        within(error, drop).then_some(())?;
        let disconnected = self.connection.turns.is_empty();
        self.connection
            .check_pickup(field, next.midpoint, t.uncertainty, |field_error| {
                let uncertainty = error + field_error;
                within(uncertainty.max(mismatch), slope * next.current)
                    && within(uncertainty, (slope + slope) * next.midpoint)
                    && (disconnected || within(uncertainty, terminal))
            })?;

        let mut storage = StackSum::ZERO;
        for endpoint in [self.current(), next.current] {
            storage.add_change(
                next.current,
                self.current(),
                0.5 * self.inductance,
                endpoint,
            )?;
        }
        let mut ledger = StackSum::ZERO;
        ledger.add(t.ledger)?;
        self.check_heat(next, &storage, &ledger, 1.0)?;
        self.check_heat(next, &storage, &t.edge_work, 1.0)?;
        self.check_heat(next, &storage, &received, 1.0)?;
        // The shift measures work times push. Keep that common factor
        // until after subtracting the stored energy.
        let mut shift = StackSum::ZERO;
        shift.add_scaled(&t.change, scheme.half_step_volume)?;
        self.check_heat(next, &storage, &shift, scheme.push)
    }

    // Check both the change of the endpoint squares and the difference
    // of the reported energy words. Either can obscure a small heat.
    fn check_heat(
        &self,
        next: &State,
        storage: &StackSum,
        work: &StackSum,
        scale: f64,
    ) -> Option<()> {
        let target = scale * next.heat;
        let mut squares = work.clone();
        squares.add_scaled(storage, -scale)?;
        let mut reported = work.clone();
        reported.add_product(scale, self.energy())?;
        reported.add_product(-scale, next.energy)?;
        if (next.heat != 0.0 && !target.is_normal())
            || !agrees(squares.total()?, target)
            || !agrees(reported.total()?, target)
        {
            return None;
        }
        Some(())
    }
}

// A term below half the gap at the largest finite value can be added
// to any finite field ledger without overflow, before knowing its value.
fn resolved(joules: f64, current: f64) -> bool {
    if current == 0.0 {
        joules == 0.0
    } else {
        joules.is_normal() && joules > 0.0 && joules <= f64::MAX * (f64::EPSILON / 4.0)
    }
}

fn magnetic<T>(inductance: T, current: T) -> T
where
    T: Copy + From<u8> + Div<Output = T> + Mul<Output = T>,
{
    inductance / T::from(2) * current * current
}

// The integrated voltage across L is L (i₁ - i₀) = 2 L (midpoint - i₀).
fn coupled<T>(emf: T, feedback: T, loss: T, inductance: T, old: T) -> (T, T, T, T, T)
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let twice = inductance + inductance;
    let drive = emf + twice * old;
    let (divisor, midpoint, heat) = solve(drive, feedback + twice, loss);
    let next = midpoint + midpoint - old;
    (drive, divisor, midpoint, next, heat)
}

fn combine<T>(before: T, after: T, heat: T, old: T, new: T, lost: T) -> (T, T, T, T)
where
    T: From<u8> + Add<Output = T>,
{
    (before + old, after + new, heat + lost, T::from(0))
}
