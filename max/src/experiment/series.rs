//! Series resistor, inductor and capacitor with a prescribed midpoint voltage.

use super::{CircuitEnergy, TransientError, clock::parts, meter::meter, transient::next_time};

mod kernel;

/// A closed series RLC circuit in SI units. Zero resistance gives an ideal LC tank.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SeriesRlc {
    resistance: f64,
    inductance: f64,
    capacitance: f64,
}

/// Current is positive into the capacitor plate at the positive voltage terminal.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct SeriesState {
    /// Series current in A.
    pub current: f64,
    /// Capacitor voltage in V.
    pub voltage: f64,
}

impl SeriesState {
    fn checked(self) -> Result<Self, TransientError> {
        if !self.current.is_finite() {
            return Err(TransientError::Current(self.current));
        }
        if !self.voltage.is_finite() {
            return Err(TransientError::Voltage(self.voltage));
        }
        Ok(self)
    }
}

/// One accepted interval of a [`SeriesRun`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SeriesStep {
    step: u64,
    time: f64,
    midpoint: SeriesState,
    end: SeriesState,
    energy: CircuitEnergy,
}

impl SeriesStep {
    /// Absolute step at the end of this interval.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// End time in seconds.
    pub const fn time(&self) -> f64 {
        self.time
    }

    /// Current and capacitor voltage at the midpoint.
    pub const fn midpoint(&self) -> SeriesState {
        self.midpoint
    }

    /// Current and capacitor voltage at the end.
    pub const fn end(&self) -> SeriesState {
        self.end
    }

    /// Work, heat and stored energy in J.
    pub const fn energy(&self) -> CircuitEnergy {
        self.energy
    }
}

/// An RLC trajectory on a fixed time grid. Keeps only the latest state.
#[derive(Clone, Debug)]
pub struct SeriesRun {
    circuit: SeriesRlc,
    dt: f64,
    terms: kernel::Impedances<f64>,
    steps: u64,
    state: SeriesState,
    energy: f64,
}

impl SeriesRlc {
    /// Specify a passive series circuit in ohms, henries and farads.
    /// Resistance may be zero. Both storage coefficients must be positive.
    pub const fn new(
        resistance: f64,
        inductance: f64,
        capacitance: f64,
    ) -> Result<Self, TransientError> {
        if !resistance.is_finite() || resistance < 0.0 {
            return Err(TransientError::Resistance(resistance));
        }
        if !inductance.is_finite() || inductance <= 0.0 {
            return Err(TransientError::Inductance(inductance));
        }
        if !capacitance.is_finite() || capacitance <= 0.0 {
            return Err(TransientError::Capacitance(capacitance));
        }
        Ok(Self {
            resistance,
            inductance,
            capacitance,
        })
    }

    /// Series resistance in ohms, nonnegative.
    pub const fn resistance(&self) -> f64 {
        self.resistance
    }

    /// Inductance in H, positive.
    pub const fn inductance(&self) -> f64 {
        self.inductance
    }

    /// Capacitance in F, positive.
    pub const fn capacitance(&self) -> f64 {
        self.capacitance
    }

    fn stored(self, state: SeriesState) -> Result<f64, TransientError> {
        kernel::energy(
            meter(self.inductance),
            meter(self.capacitance),
            meter(state.current),
            meter(state.voltage),
        )
        .joules()
    }

    /// Prepare an implicit midpoint run with step size `dt` in seconds.
    /// The inductive and capacitive midpoint impedances must be normal
    /// binary64 values. The total impedance and initial energy must be finite.
    /// Nonzero products and quotients in all energy meters must be normal.
    pub fn start(self, dt: f64, initial: SeriesState) -> Result<SeriesRun, TransientError> {
        let Self {
            resistance: r,
            inductance: l,
            capacitance: c,
        } = self;
        if !dt.is_finite() || dt <= 0.0 {
            return Err(TransientError::TimeStep(dt));
        }
        let state = initial.checked()?;
        let terms = kernel::impedances(r, l, c, dt);
        if !terms.inductive.is_normal() || !terms.capacitive.is_normal() || !terms.total.is_finite()
        {
            return Err(TransientError::Coefficients);
        }
        let energy = self.stored(state)?;
        Ok(SeriesRun {
            circuit: self,
            dt,
            terms,
            steps: 0,
            state,
            energy,
        })
    }
}

impl SeriesRun {
    /// Time step in seconds.
    pub fn dt(&self) -> f64 {
        self.dt
    }

    /// Number of committed intervals.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// Present current and capacitor voltage.
    pub fn state(&self) -> SeriesState {
        self.state
    }

    /// Present magnetic plus electric energy in J.
    pub fn energy(&self) -> f64 {
        self.energy
    }

    /// Test dt * source - dt * voltage + 2L * current = 0 before rounding.
    fn zero_midpoint(&self, source: f64) -> bool {
        // Each product needs at most 106 bits, their pairwise sum at most 107.
        fn reduce(value: i128, power: u64) -> (u64, i128) {
            if value == 0 {
                return (0, 0);
            }
            let shift = value.trailing_zeros();
            (power + u64::from(shift), value >> shift)
        }

        fn product(scale: f64, value: f64, power: u64) -> (u64, i128) {
            let (a, x) = parts(scale.to_bits());
            let (b, y) = parts(value.abs().to_bits());
            let n = i128::from(a) * i128::from(b);
            reduce(if value < 0.0 { -n } else { n }, x + y + power)
        }

        let mut terms = [
            product(self.dt, source, 0),
            product(self.dt, -self.state.voltage, 0),
            product(self.circuit.inductance, self.state.current, 1),
        ];
        // An unpaired lowest bit cannot cancel. Combine the two terms
        // sharing it, keeping zero terms last.
        terms.sort_unstable_by_key(|&(power, n)| (n == 0, power));
        let [(x, a), (y, b), (z, c)] = terms;
        x == y && reduce(a + b, x) == (z, -c)
    }

    /// Apply a signed source voltage in V at the interval midpoint.
    /// Positive voltage drives positive current. On refusal the state, time
    /// and energy are unchanged. The inductive history, midpoint current,
    /// half-step voltage rise and meter products must be normal or genuinely
    /// zero. A nonzero voltage imbalance within four binary64 epsilons
    /// of the inductive history magnitude is unresolved. Small changes
    /// can still round away when added to a larger value.
    pub fn step(&mut self, source: f64) -> Result<SeriesStep, TransientError> {
        let (step, time) = next_time(self.steps, self.dt)?;
        if !source.is_finite() {
            return Err(TransientError::Voltage(source));
        }
        let old = (self.state.current, self.state.voltage);
        let trial = kernel::advance(self.terms, old, source);
        let (mid_current, mid_voltage) = trial.midpoint;
        let (current, voltage) = trial.end;
        let midpoint = SeriesState {
            current: mid_current,
            voltage: mid_voltage,
        }
        .checked()?;
        let end = SeriesState { current, voltage }.checked()?;
        // Near reversal the history quotient, product and voltage difference
        // can leave a few ulps even at exact cancellation. Scaling that error
        // by a large drive would turn it into fictitious work.
        let resolved = if trial.numerator == 0.0 {
            self.zero_midpoint(source)
        } else {
            mid_current.is_normal()
                && trial.numerator.abs() > (4.0 * f64::EPSILON) * trial.history.abs()
        };
        if (self.state.current != 0.0 && !trial.history.is_normal())
            || !resolved
            || (mid_current != 0.0 && !trial.rise.is_normal())
        {
            return Err(TransientError::Resolution);
        }
        let c = self.circuit;
        let after = c.stored(end)?;
        let (work, heat) = kernel::exchange(
            meter(c.resistance),
            meter(source),
            meter(midpoint.current),
            meter(self.dt),
        );
        let energy = CircuitEnergy::checked(self.energy, after, work.joules()?, heat.joules()?)?;

        self.steps = step;
        self.state = end;
        self.energy = after;
        Ok(SeriesStep {
            step,
            time,
            midpoint,
            end,
            energy,
        })
    }
}
