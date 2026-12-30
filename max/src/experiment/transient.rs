//! Time and energy accounting for closed lumped circuits.

use std::fmt;

/// Changes during one accepted circuit step, in joules.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CircuitEnergy {
    before: f64,
    after: f64,
    work: f64,
    heat: f64,
}

impl CircuitEnergy {
    /// Energy stored before the step.
    pub const fn before(&self) -> f64 {
        self.before
    }

    /// Energy stored after the step.
    pub const fn after(&self) -> f64 {
        self.after
    }

    /// Signed work delivered to the circuit, net of any mechanical output.
    pub const fn work(&self) -> f64 {
        self.work
    }

    /// Joule heat deposited in the resistors.
    pub const fn heat(&self) -> f64 {
        self.heat
    }

    /// Energy gain plus heat less input, in J. Includes rounding.
    pub fn residual(&self) -> f64 {
        (self.after - self.before) + self.heat - self.work
    }

    pub(super) fn checked(
        before: f64,
        after: f64,
        work: f64,
        heat: f64,
    ) -> Result<Self, TransientError> {
        let energy = Self {
            before,
            after,
            work,
            heat,
        };
        if energy.residual().is_finite() {
            Ok(energy)
        } else {
            Err(TransientError::Energy)
        }
    }
}

/// Why a lumped circuit or a step could not be admitted.
#[derive(Clone, Copy, Debug, PartialEq)]
#[non_exhaustive]
pub enum TransientError {
    /// Time step in s must be finite and positive.
    TimeStep(f64),
    /// Resistance in ohms must be finite and nonnegative.
    Resistance(f64),
    /// Each resistive winding must have a finite positive resistance in ohms.
    WindingResistance(f64),
    /// The signed mutual inductance in H must give a positive definite matrix.
    Mutual(f64),
    /// Inductance in H must be finite and positive.
    Inductance(f64),
    /// Capacitance in F must be finite and positive.
    Capacitance(f64),
    /// A current in A is nonfinite.
    Current(f64),
    /// A voltage in V is nonfinite.
    Voltage(f64),
    /// A midpoint coefficient is outside the usable numeric range.
    Coefficients,
    /// A circuit term lost resolution through cancellation or underflow.
    Resolution,
    /// An energy or the balance residual overflowed.
    Energy,
    /// The next time would overflow or exceed 2^53 steps.
    Clock,
}

impl fmt::Display for TransientError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TimeStep(v) => write!(f, "expected a finite positive time step, got {v} s"),
            Self::Resistance(v) => {
                write!(f, "expected a finite nonnegative resistance, got {v} ohm")
            }
            Self::WindingResistance(v) => write!(
                f,
                "expected a finite positive winding resistance, got {v} ohm"
            ),
            Self::Mutual(v) => write!(
                f,
                "mutual inductance {v} H does not resolve a positive definite matrix"
            ),
            Self::Inductance(v) => write!(f, "expected a finite positive inductance, got {v} H"),
            Self::Capacitance(v) => write!(f, "expected a finite positive capacitance, got {v} F"),
            Self::Current(v) => write!(f, "expected a finite current, got {v} A"),
            Self::Voltage(v) => write!(f, "expected a finite voltage, got {v} V"),
            Self::Coefficients => f.write_str("midpoint coefficients are out of range"),
            Self::Resolution => f.write_str("a circuit term lost resolution"),
            Self::Energy => f.write_str("circuit energy is out of range"),
            Self::Clock => f.write_str("the next circuit time is out of range"),
        }
    }
}

impl std::error::Error for TransientError {}

pub(super) fn next_time(completed: u64, dt: f64) -> Result<(u64, f64), TransientError> {
    if completed >= 1 << 53 {
        return Err(TransientError::Clock);
    }
    let step = completed + 1;
    let time = step as f64 * dt;
    if !time.is_finite() {
        return Err(TransientError::Clock);
    }
    Ok((step, time))
}
