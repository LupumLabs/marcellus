use navier_rounding::{Divisor, RangeRefusal};
use num_bigint::{BigInt, BigUint};
use num_traits::float::FloatCore;

use super::{Complex64, StokesError, StokesMode, positive};

// In this envelope each nonzero input is within [2^-64, 2^64] in magnitude.
// Normalizing by a power of two is exact. Even a nonzero difference of rounded
// projection terms followed by division stays in the normal binary64 range.
const MIN_REGULAR: f64 = f64::from_bits((1023 - 64) << 52);
const MAX_REGULAR: f64 = f64::from_bits((1023 + 64) << 52);
const EXPONENT_FIELD: u64 = 0x7ff << 52;

pub(super) fn solve(
    wave: [f64; 3],
    force: [Complex64; 3],
    viscosity: f64,
) -> Result<StokesMode, StokesError> {
    let real_force = force.map(|coefficient| coefficient.re);
    let imaginary_force = force.map(|coefficient| coefficient.im);
    let (real, imaginary) = match regular(wave, real_force, imaginary_force, viscosity) {
        Some(components) => components,
        None => exact(wave, real_force, imaginary_force, viscosity)?,
    };
    Ok(StokesMode {
        velocity: core::array::from_fn(|i| Complex64::new(real.velocity[i], imaginary.velocity[i])),
        pressure: Complex64::new(imaginary.longitudinal, -real.longitudinal),
    })
}

struct Component {
    velocity: [f64; 3],
    longitudinal: f64,
}

fn regular(
    wave: [f64; 3],
    real: [f64; 3],
    imaginary: [f64; 3],
    viscosity: f64,
) -> Option<(Component, Component)> {
    if wave
        .into_iter()
        .chain(real)
        .chain(imaginary)
        .chain([viscosity])
        .any(|word| word != 0.0 && !(MIN_REGULAR..=MAX_REGULAR).contains(&word.abs()))
    {
        return None;
    }

    let largest = wave.into_iter().map(f64::abs).fold(0.0, f64::max);
    let scale = f64::from_bits(largest.to_bits() & EXPONENT_FIELD);
    let direction = wave.map(|word| word / scale);
    let norm: f64 = direction.iter().map(|word| word * word).sum();
    let denominator = viscosity * ((scale * scale) * norm);

    let project = |force: [f64; 3]| {
        let terms = core::array::from_fn::<_, 3, _>(|i| force[i] * direction[i]);
        let dot = terms.iter().sum::<f64>();
        let total_magnitude = terms.into_iter().map(f64::abs).sum::<f64>();
        if near_cancellation(dot, total_magnitude) {
            return None;
        }
        let longitudinal = dot / norm;
        let longitudinal_magnitude = total_magnitude / norm;
        let mut velocity = [0.0; 3];
        for (i, output) in velocity.iter_mut().enumerate() {
            let residual = force[i] - longitudinal * direction[i];
            let magnitude = force[i].abs() + longitudinal_magnitude * direction[i].abs();
            if near_cancellation(residual, magnitude) {
                if direction[(i + 1) % 3] == 0.0 && direction[(i + 2) % 3] == 0.0 {
                    // This component is along a coordinate-axis wave and is exactly zero.
                    continue;
                }
                return None;
            }
            *output = residual / denominator;
        }
        Some(Component {
            velocity,
            longitudinal: longitudinal / scale,
        })
    };
    Some((project(real)?, project(imaginary)?))
}

fn near_cancellation(result: f64, term_magnitudes: f64) -> bool {
    // Limit amplification of incoming rounding errors from the few operations
    // in a projection to roughly 2^12, and preserve terms lost in a rounded zero.
    result.abs() < term_magnitudes / 4096.0
}

fn exact(
    wave: [f64; 3],
    real: [f64; 3],
    imaginary: [f64; 3],
    viscosity: f64,
) -> Result<(Component, Component), StokesError> {
    // Each input vector shares an exact power of two. Keep its products and
    // sums in the integer numerators and carry the scales into the quotients.
    let (wave, wave_exponent) = exact_words(wave);
    let norm: BigInt = wave.iter().map(|word| word * word).sum();
    let one = BigUint::from(1_u8);
    let unit = Divisor::new(&one).expect("unit divisor");
    positive(
        rounded_ratio(&norm, unit, 2 * wave_exponent),
        "squared wave number",
    )?;
    let (viscosity, viscosity_exponent, _) = FloatCore::integer_decode(viscosity);
    let denominator = &norm * viscosity;
    let denominator_exponent = viscosity_exponent + 2 * wave_exponent;
    positive(
        rounded_ratio(&denominator, unit, denominator_exponent),
        "Stokes denominator",
    )?;
    let velocity_denominator = &denominator * &norm;
    let velocity_divisor =
        Divisor::new(velocity_denominator.magnitude()).ok_or(StokesError::Nonfinite)?;
    let pressure_divisor = Divisor::new(norm.magnitude()).ok_or(StokesError::Nonfinite)?;

    let project = |force: [f64; 3]| {
        let (force, force_exponent) = exact_words(force);
        let dot: BigInt = force
            .iter()
            .zip(&wave)
            .map(|(force, wave)| force * wave)
            .sum();
        let mut velocity = [0.0; 3];
        for ((output, force), wave) in velocity.iter_mut().zip(force).zip(&wave) {
            // Combine the transverse numerator before rounding either term.
            *output = finite_coefficient(
                &(force * &norm - wave * &dot),
                velocity_divisor,
                force_exponent - denominator_exponent,
            )?;
        }
        Ok(Component {
            velocity,
            longitudinal: finite_coefficient(
                &dot,
                pressure_divisor,
                force_exponent - wave_exponent,
            )?,
        })
    };
    Ok((project(real)?, project(imaginary)?))
}

fn exact_words(words: [f64; 3]) -> ([BigInt; 3], i16) {
    let words = words.map(FloatCore::integer_decode);
    let exponent = words
        .iter()
        .filter_map(|&(mantissa, exponent, _)| (mantissa != 0).then_some(exponent))
        .min()
        .unwrap_or(0);
    let integers = words.map(|(mantissa, word_exponent, sign)| {
        if mantissa == 0 {
            return BigInt::ZERO;
        }
        let shift = (word_exponent - exponent).unsigned_abs();
        let magnitude = BigInt::from(mantissa) << usize::from(shift);
        if sign < 0 { -magnitude } else { magnitude }
    });
    (integers, exponent)
}

fn rounded_ratio(numerator: &BigInt, divisor: Divisor<'_>, exponent: i16) -> f64 {
    divisor
        .round(numerator, i64::from(exponent))
        .unwrap_or_else(RangeRefusal::ieee_word)
}

fn finite_coefficient(
    numerator: &BigInt,
    divisor: Divisor<'_>,
    exponent: i16,
) -> Result<f64, StokesError> {
    // Coefficients may underflow to signed zero, unlike the two positive scales.
    let word = rounded_ratio(numerator, divisor, exponent);
    word.is_finite()
        .then_some(word)
        .ok_or(StokesError::Nonfinite)
}
