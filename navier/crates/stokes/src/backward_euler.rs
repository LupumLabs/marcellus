use super::{Complex64, StokesMode};

mod dyadic;

/// Full-range scratch bound for exact mode arithmetic, in binary64-sized words.
pub const BACKWARD_EULER_EXACT_WORKSPACE_VALUES: usize = dyadic::ExactPlan::Wide.workspace_values();

// Keep an entire binade between ordinary results and overflow. The accumulated
// rounding error at this magnitude is small when the dot products are not
// nearly cancelling. The exact path decides representability near the boundary.
const REGULAR_MAGNITUDE_LIMIT: f64 = f64::MAX / 2.0;
const REGULAR_QUOTIENT_MINIMUM: f64 = 2.0 * f64::MIN_POSITIVE;

// Five rounded steps per dot-product term bound its absolute summation error
// by 8u times the computed sum of magnitudes, with unit roundoff u = 2^-53.
// A retained nonzero component then has relative error at most 2^-30.
const DOT_RESOLUTION: f64 = 1_048_576.0;

// Bound the local correction error from scaling the gradient and multiplying
// it by the rounded pressure. Pressure error is checked separately below.
const PROJECTION_RESOLUTION: f64 = 16_777_216.0;

// At the rounded pressure denominator, the dot error costs at most 8u
// times its magnitude sum. The denominator has relative error below 6u,
// and the final pressure division adds at most 2u in relative error.
// Thus 32u times the magnitude sum over the rounded denominator covers
// both the pressure error and rounding of the scaled gradient used to
// propagate it. Give that error at most 1/64 of the computed residual.
const PRESSURE_ERROR_GUARD_SCALE: f64 = f64::EPSILON * 1024.0;

/// Staggered Fourier symbol data for one backward-Euler mode.
#[derive(Debug, Clone, Copy)]
pub enum StaggeredMode {
    /// The constant mode, for which both the pressure gradient and viscous rate vanish.
    Mean,
    /// A nonconstant mode whose gradient is nonzero.
    NonMean {
        /// The pressure-to-face gradient symbol, in inverse metres.
        gradient: [Complex64; 3],
        /// The nonnegative viscous decay rate, in inverse seconds.
        viscous_rate: f64,
    },
}

/// Invalid input or unrepresentable arithmetic in a backward-Euler mode solve.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum BackwardEulerError {
    /// The timestep is nonfinite or nonpositive.
    #[error("timestep must be finite and positive")]
    Timestep,
    /// A gradient component is nonfinite.
    #[error("nonfinite staggered gradient component")]
    Gradient,
    /// The viscous rate is nonfinite or negative.
    #[error("viscous rate must be finite and nonnegative")]
    ViscousRate,
    /// The timestep times the squared gradient norm does not round to a positive finite value.
    #[error("unrepresentable pressure denominator")]
    PressureDenominator,
    /// One plus the product of the timestep and the viscous rate is nonfinite.
    #[error("unrepresentable velocity denominator")]
    VelocityDenominator,
    /// A right-hand-side coefficient is nonfinite.
    #[error("nonfinite momentum right-hand-side coefficient")]
    RightHandSide,
    /// A computed velocity or pressure coefficient is nonfinite.
    #[error("nonfinite backward-Euler solution coefficient")]
    Solution,
}

/// Solve the backward-Euler momentum and incompressibility equations for one mode.
///
/// For a nonmean mode, the equations are `(1 + dt * viscous_rate) * u + dt * g * p = rhs`
/// and `-Σ conj(g[a]) * u[a] = 0`, where `g` is the supplied gradient and the
/// second equation uses its negative conjugate as the divergence symbol. The
/// caller assembles `rhs`, for example from the old velocity and `dt` times the
/// applied acceleration, and supplies `timestep` (`dt`) in seconds. With `rhs`
/// in m/s, the result has velocity in m/s and kinematic pressure in m²/s².
///
/// [`StaggeredMode::Mean`] carries the assembled right-hand side directly into
/// the velocity and fixes its pressure coefficient to zero. For a gradient
/// with only one nonzero entry, incompressibility fixes the matching velocity
/// coefficient to zero. The other ordinary calculations retain the periodic
/// solver's binary64 operation order. The solver uses fixed-size exact dyadic
/// scratch near cancellation in the pressure dot product or velocity projection
/// and near arithmetic range limits. It then rounds pressure and projected
/// velocity independently, without heap allocation.
///
/// # Errors
///
/// Refuses a nonpositive timestep, a negative viscous rate, nonfinite inputs or
/// output coefficients, and pressure or velocity denominators that do not
/// round to positive finite binary64 values.
#[inline]
pub fn solve_backward_euler_mode(
    mode: StaggeredMode,
    rhs: [Complex64; 3],
    timestep: f64,
) -> Result<StokesMode, BackwardEulerError> {
    solve_backward_euler_mode_with_admission(mode, rhs, timestep, |_| Ok(()))
}

/// Solve a mode with lazy admission for the exact arithmetic scratch.
///
/// The callback runs when the solve selects exact arithmetic. It receives the
/// workspace size of the selected accumulator in binary64-sized words, before
/// that accumulator comes into use. [`BACKWARD_EULER_EXACT_WORKSPACE_VALUES`]
/// is the size of the full-range accumulator and bounds every request.
///
/// # Errors
///
/// Returns the callback's error if it refuses scratch. Numerical errors are
/// the same as for [`solve_backward_euler_mode`] and are converted to `E`.
#[inline]
pub fn solve_backward_euler_mode_with_admission<E: From<BackwardEulerError>>(
    mode: StaggeredMode,
    rhs: [Complex64; 3],
    timestep: f64,
    admit_exact: impl FnOnce(usize) -> Result<(), E>,
) -> Result<StokesMode, E> {
    if !timestep.is_finite() || timestep <= 0.0 {
        return Err(BackwardEulerError::Timestep.into());
    }
    if rhs.iter().any(|value| !value.is_finite()) {
        return Err(BackwardEulerError::RightHandSide.into());
    }
    let StaggeredMode::NonMean {
        gradient,
        viscous_rate,
    } = mode
    else {
        return Ok(StokesMode {
            velocity: rhs,
            pressure: Complex64::new(0.0, 0.0),
        });
    };
    if gradient.iter().any(|value| !value.is_finite()) {
        return Err(BackwardEulerError::Gradient.into());
    }
    if !viscous_rate.is_finite() || viscous_rate < 0.0 {
        return Err(BackwardEulerError::ViscousRate.into());
    }
    if gradient.iter().all(|g| *g == Complex64::new(0.0, 0.0)) {
        return Err(BackwardEulerError::PressureDenominator.into());
    }

    if let Some(solution) = regular(gradient, rhs, timestep, viscous_rate) {
        return Ok(solution);
    }
    let exact = dyadic::ExactPlan::select(&gradient, &rhs, timestep, viscous_rate);
    admit_exact(exact.workspace_values())?;
    exact
        .solve(gradient, rhs, timestep, viscous_rate)
        .map_err(E::from)
}

fn regular(
    gradient: [Complex64; 3],
    rhs: [Complex64; 3],
    timestep: f64,
    viscous_rate: f64,
) -> Option<StokesMode> {
    let (squared_norm, active_axes) = gradient.iter().try_fold((0.0, 0), |(sum, axes), g| {
        let square = normal_product(g.re, g.re)? + normal_product(g.im, g.im)?;
        Some((sum + square, axes + usize::from(square > 0.0)))
    })?;
    let pressure_denominator = normal_product(timestep, squared_norm)?;
    let velocity_denominator = 1.0 + timestep * viscous_rate;
    // Each positive pressure-denominator term has at most five rounding steps.
    // A finite rounded result within this cap cannot hide exact overflow.
    if pressure_denominator > REGULAR_MAGNITUDE_LIMIT
        || velocity_denominator > REGULAR_MAGNITUDE_LIMIT
    {
        return None;
    }

    let zero = Complex64::new(0.0, 0.0);
    let mut longitudinal = zero;
    let mut magnitudes = zero;
    for (gradient, coefficient) in gradient.iter().zip(rhs) {
        let (term, magnitude) = normal_complex_product(gradient.conj(), coefficient)?;
        longitudinal += term;
        magnitudes += magnitude;
    }
    if unresolved_cancellation(longitudinal, magnitudes, DOT_RESOLUTION) {
        return None;
    }
    let pressure = normal_quotient(longitudinal, pressure_denominator)?;
    let pressure_margin = |magnitude: f64| {
        if magnitude == 0.0 {
            0.0
        } else {
            ((magnitude * PRESSURE_ERROR_GUARD_SCALE).next_up() / pressure_denominator).next_up()
        }
    };
    let pressure_margin = Complex64::new(
        pressure_margin(magnitudes.re),
        pressure_margin(magnitudes.im),
    );
    let mut velocity = rhs;
    for (coefficient, g) in velocity.iter_mut().zip(gradient) {
        // Incompressibility fixes the velocity along a one-axis gradient.
        if active_axes == 1 && g != zero {
            *coefficient = zero;
            continue;
        }
        // Keep the periodic solver's operation order on the ordinary path.
        let scaled_gradient = Complex64::new(
            normal_product(timestep, g.re)?,
            normal_product(timestep, g.im)?,
        );
        let (correction, magnitude) = normal_complex_product(scaled_gradient, pressure)?;
        let residual = *coefficient - correction;
        if unresolved_cancellation(residual, magnitude, PROJECTION_RESOLUTION)
            || unresolved_cancellation(
                residual,
                projected_pressure_margin(scaled_gradient, pressure_margin),
                1.0,
            )
        {
            return None;
        }
        *coefficient = normal_quotient(residual, velocity_denominator)?;
    }
    Some(StokesMode { velocity, pressure })
}

fn unresolved_cancellation(value: Complex64, magnitude: Complex64, resolution: f64) -> bool {
    value.re.abs() < magnitude.re / resolution || value.im.abs() < magnitude.im / resolution
}

fn projected_pressure_margin(scaled_gradient: Complex64, pressure_margin: Complex64) -> Complex64 {
    let real = scaled_gradient.re.abs();
    let imaginary = scaled_gradient.im.abs();
    // Round the error bound upward, including when a nonzero product would
    // underflow. A zero weight contributes exactly zero even for an infinite bound.
    let upper_product = |weight: f64, margin: f64| {
        if weight == 0.0 || margin == 0.0 {
            0.0
        } else {
            (weight * margin).next_up()
        }
    };
    let propagate = |first: f64, second: f64| {
        let sum = upper_product(real, first) + upper_product(imaginary, second);
        if sum == 0.0 { 0.0 } else { sum.next_up() }
    };
    Complex64::new(
        propagate(pressure_margin.re, pressure_margin.im),
        propagate(pressure_margin.im, pressure_margin.re),
    )
}

fn normal_product(left: f64, right: f64) -> Option<f64> {
    let product = left * right;
    (product.is_normal() || (product == 0.0 && (left == 0.0 || right == 0.0))).then_some(product)
}

fn normal_complex_product(left: Complex64, right: Complex64) -> Option<(Complex64, Complex64)> {
    let rr = normal_product(left.re, right.re)?;
    let ii = normal_product(left.im, right.im)?;
    let ri = normal_product(left.re, right.im)?;
    let ir = normal_product(left.im, right.re)?;
    Some((
        Complex64::new(rr - ii, ri + ir),
        Complex64::new(rr.abs() + ii.abs(), ri.abs() + ir.abs()),
    ))
}

fn normal_quotient(numerator: Complex64, denominator: f64) -> Option<Complex64> {
    let quotient = numerator / denominator;
    // A binade of headroom at either end keeps the exact coefficient in
    // the normal, finite range given the pressure and velocity error bounds.
    let normal_or_zero = |original: f64, rounded: f64| {
        (original.is_normal()
            && (REGULAR_QUOTIENT_MINIMUM..=REGULAR_MAGNITUDE_LIMIT).contains(&rounded.abs()))
            || (original == 0.0 && rounded == 0.0)
    };
    (normal_or_zero(numerator.re, quotient.re) && normal_or_zero(numerator.im, quotient.im))
        .then_some(quotient)
}
