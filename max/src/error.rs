use std::fmt;

/// Input field named by a failed shape or value admission.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Field {
    /// Cell electric potential, in volts.
    CellPotential,
    /// Electrode electric potential, in volts.
    ElectrodePotential,
    /// Face velocity, in metres per second.
    Velocity,
    /// Face magnetic induction, in teslas.
    MagneticInduction,
}

/// Arithmetic phase that produced a nonfinite result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stage {
    /// Electric or motional voltage and current.
    Current,
    /// Lorentz force or Ohmic/electrical/mechanical power.
    ForceAndPower,
    /// Endpoint current accumulation or charge-density rate.
    Continuity,
    /// Total power accumulation.
    PowerSum,
}

/// Refusal before returning any partially evaluated state.
#[derive(Debug, Clone, PartialEq)]
pub enum Error {
    /// Empty cells or a cell, face or electrode count exceeding caller limits.
    Capacity,
    /// Nonpositive, nonfinite or unrepresentable cell volume/inverse volume.
    Volume {
        /// Cell index.
        cell: usize,
    },
    /// Bad endpoint index, repeated endpoint, or electrode-to-electrode face.
    Topology {
        /// Face index.
        face: usize,
    },
    /// Nonpositive/nonfinite geometry, conductivity, conductance or dual volume.
    Material {
        /// Face index.
        face: usize,
    },
    /// A field's length differs from the circuit's immutable ordering.
    Shape {
        /// Input field.
        field: Field,
        /// Required length.
        expected: usize,
        /// Received length.
        actual: usize,
    },
    /// Nonfinite scalar or vector component in an input field.
    Nonfinite {
        /// Input field.
        field: Field,
        /// Scalar/vector index.
        index: usize,
    },
    /// Nonfinite computed arithmetic, including accumulated sums.
    Arithmetic {
        /// Arithmetic phase.
        stage: Stage,
        /// Face, cell or electrode index; zero for a total.
        index: usize,
    },
    /// Scratch allocation failed.
    Allocation,
    /// Steady-current tolerance must be finite and nonnegative.
    Tolerance,
    /// The supplied potentials do not satisfy the requested steady tolerance.
    Continuity {
        /// Failing cell.
        cell: usize,
        /// Signed rate of cell charge accumulation, in amperes.
        amperes: f64,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "electromagnetic admission failed: {self:?}")
    }
}
impl std::error::Error for Error {}

pub(crate) fn finite(value: f64, stage: Stage, index: usize) -> Result<f64, Error> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(Error::Arithmetic { stage, index })
    }
}

pub(crate) fn zeros<T: Clone>(length: usize, value: T) -> Result<Vec<T>, Error> {
    let mut result = Vec::new();
    match result.try_reserve_exact(length) {
        Ok(()) => {
            result.resize(length, value);
            Ok(result)
        }
        Err(_) => Err(Error::Allocation),
    }
}
