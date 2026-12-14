//! One Fourier mode of incompressible Stokes flow in a periodic domain.
//!
//! [`solve_mode`] solves steady flow with a continuum wave vector and a force
//! coefficient. [`solve_backward_euler_mode`] advances transient flow with a
//! staggered gradient symbol and an assembled momentum right-hand side. Real
//! fields require conjugate-symmetric coefficients at opposite wave vectors.
#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![deny(clippy::all, clippy::pedantic)]

pub use num_complex::Complex64;

mod backward_euler;
mod projection;

pub use backward_euler::{
    BACKWARD_EULER_EXACT_WORKSPACE_VALUES, BackwardEulerError, StaggeredMode,
    solve_backward_euler_mode, solve_backward_euler_mode_with_admission,
};

/// Velocity and pressure coefficients of a single periodic mode.
#[derive(Debug, Clone, Copy)]
pub struct StokesMode {
    /// The three Cartesian components of the velocity coefficient.
    pub velocity: [Complex64; 3],
    /// The pressure coefficient, fixed to zero at zero wave number.
    pub pressure: Complex64,
}

/// A refused steady periodic mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum StokesError {
    /// Viscosity, squared wave number, or their product is invalid.
    #[error("invalid parameter: {0}")]
    Parameter(&'static str),
    /// A wave vector, force, or mean velocity component or a computed coefficient is nonfinite.
    #[error("nonfinite numerical value")]
    Nonfinite,
    /// A nonzero mean force requires a separate balance in steady flow.
    #[error("steady periodic Stokes requires zero mean force; provide a separate balance")]
    MeanForce,
}

/// Solve `0 = -i k p - η |k|² u + f` and `k·u = 0` for a single Fourier mode.
///
/// At `k = 0`, the mean force must be zero. The result uses `mean_velocity`
/// and a pressure of zero. At nonzero `k`, `mean_velocity` has no effect on
/// the result. With `k` in rad/m, viscosity in Pa·s and force density in N/m³,
/// the velocity is in m/s and the pressure is in Pa.
/// Ordinary modes use scaled binary64 arithmetic without allocation. Extreme
/// or nearly cancelling terms use exact arithmetic and round the final coefficients.
///
/// # Errors
///
/// Refuses invalid viscosity, a nonfinite input or output coefficient, and a
/// nonzero mean force. For a nonzero wave vector, its squared norm and the
/// viscous denominator must round to positive finite binary64 values.
pub fn solve_mode(
    k: [f64; 3],
    force: [Complex64; 3],
    viscosity: f64,
    mean_velocity: [f64; 3],
) -> Result<StokesMode, StokesError> {
    positive(viscosity, "viscosity")?;
    if k.iter().chain(mean_velocity.iter()).any(|v| !v.is_finite())
        || force.iter().any(|v| !v.re.is_finite() || !v.im.is_finite())
    {
        return Err(StokesError::Nonfinite);
    }
    // Only an exactly zero wave vector uses the mean-mode gauge.
    if k.iter().all(|&component| component == 0.0) {
        if force.iter().any(|v| *v != Complex64::new(0.0, 0.0)) {
            return Err(StokesError::MeanForce);
        }
        return Ok(StokesMode {
            velocity: mean_velocity.map(|v| Complex64::new(v, 0.0)),
            pressure: Complex64::new(0.0, 0.0),
        });
    }
    projection::solve(k, force, viscosity)
}

fn positive(value: f64, parameter: &'static str) -> Result<(), StokesError> {
    if value.is_finite() && value > 0.0 {
        Ok(())
    } else {
        Err(StokesError::Parameter(parameter))
    }
}

#[cfg(test)]
mod tests;
