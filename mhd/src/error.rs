use navier::cartesian::Stokes3Error;

/// Stage that encountered unrepresentable binary64 arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum ArithmeticStage {
    /// Staggered velocity reconstruction.
    VelocityTransfer,
    /// Lorentz force scatter or conversion to acceleration.
    ForceTransfer,
    /// Per-face energy, per-cell heat or the global energy ledger.
    Energy,
}

/// Measured energy identity checked before accepting an endpoint.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum EnergyCheck {
    /// Difference between native force work and Max's Lorentz work.
    ForceTransfer,
    /// Difference between the cell energy allocation and Max's total Ohmic energy.
    HeatTransfer,
    /// Closed-circuit Lorentz work plus Ohmic heat, integrated from stored face powers.
    Electromagnetic,
    /// Kinetic energy change plus viscous, temporal and Ohmic losses.
    Step,
}

/// Refusal to construct a model, admit a state or advance a step.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum Error {
    /// Density must be positive and finite and yield a positive finite face mass.
    #[error("density or native face mass is nonpositive or nonfinite")]
    Mass,
    /// Imposed induction must have three finite components.
    #[error("imposed magnetic induction is nonfinite")]
    Induction,
    /// Conductivity and the native grid must agree on the face count.
    #[error("expected {expected} conductivities, received {actual}")]
    ConductivityShape {
        /// Number of native faces.
        expected: usize,
        /// Number of supplied values.
        actual: usize,
    },
    /// Acceptance tolerances must be finite and nonnegative.
    #[error("acceptance tolerances must be finite and nonnegative")]
    Limits,
    /// Construction or stepping could not reserve storage.
    #[error("MHD allocation failed")]
    Allocation,
    /// The source velocity failed its incompressibility check.
    #[error("source divergence {actual} 1/s exceeds {limit} 1/s")]
    SourceDivergence {
        /// Measured maximum absolute divergence in 1/s.
        actual: f64,
        /// Allowed maximum in 1/s.
        limit: f64,
    },
    /// Navier refused a fluid state, solve or diagnostic.
    #[error("fluid: {0}")]
    Fluid(#[from] Stokes3Error),
    /// Max refused the conducting mesh or material data.
    #[error("circuit: {0}")]
    Circuit(#[from] max::Error),
    /// Max refused the closed-circuit potential solve.
    #[error("electric potential: {0}")]
    Potential(#[from] max::SolveError),
    /// Native arithmetic produced a nonfinite result.
    #[error("nonfinite MHD arithmetic during {0:?}")]
    Arithmetic(ArithmeticStage),
    /// The last allowed trial exceeded the momentum tolerance with its own Lorentz load.
    #[error(
        "coupling did not converge after {iterations} trials, endpoint momentum residual {momentum} m/s²"
    )]
    Coupling {
        /// Completed fluid trials.
        iterations: u32,
        /// Maximum residual with the final trial's own Lorentz load in m/s².
        momentum: f64,
    },
    /// An energy residual exceeded the caller's absolute allowance.
    #[error(
        "{check:?} energy residual {joules} J{rounding} exceeds ±{limit} J",
        rounding = if matches!(.check, EnergyCheck::Electromagnetic | EnergyCheck::Step) { " (rounded outward)" } else { "" }
    )]
    Energy {
        /// Identity that failed.
        check: EnergyCheck,
        /// Signed residual in J. For an electromagnetic or full-step refusal, the magnitude
        /// rounds away from zero, to infinity if it exceeds the largest finite word.
        joules: f64,
        /// Absolute allowance in J.
        limit: f64,
    },
}

pub(crate) fn finite(value: f64, stage: ArithmeticStage) -> Result<f64, Error> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(Error::Arithmetic(stage))
    }
}
