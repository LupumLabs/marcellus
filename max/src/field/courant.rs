//! Stability of the staggered field update.

use std::ops::{Add, Div, Mul, Sub};

/// Add one varying axis to the sum of squared inverse spacings.
pub(super) fn add_axis<T, E>(sum: T, spacing: T, normal: impl Fn(T) -> Result<T, E>) -> Result<T, E>
where
    T: Copy + From<u8> + Div<Output = T> + Mul<Output = T> + Add<Output = T>,
{
    let inverse = normal(T::from(1) / normal(spacing)?)?;
    Ok(sum + normal(inverse * inverse)?)
}

/// The squared speed and the lowered time limit. Sixteen epsilons cover
/// the normal roundings from the stored spacings and material extrema.
pub(super) fn limit<T, E>(
    least_permittivity: T,
    most_reluctivity: T,
    inverse_square: T,
    epsilon: T,
    sqrt: impl FnOnce(T) -> T,
    normal: impl Fn(T) -> Result<T, E>,
) -> Result<(T, T), E>
where
    T: Copy + From<u8> + Div<Output = T> + Mul<Output = T> + Sub<Output = T>,
{
    let squared_speed = normal(most_reluctivity / least_permittivity)?;
    let frequency_square = normal(squared_speed * inverse_square)?;
    let limit = normal(T::from(1) / sqrt(frequency_square))?;
    Ok((squared_speed, limit * (T::from(1) - T::from(16) * epsilon)))
}

/// Cap only fractions below one. At and above one the refusal reports the product.
pub(super) fn fraction<T>(
    part: T,
    limit: T,
    next_down: impl FnOnce(T) -> T,
    min: impl FnOnce(T, T) -> T,
) -> T
where
    T: Copy + From<u8> + PartialOrd + Mul<Output = T>,
{
    let dt = part * limit;
    if part < T::from(1) {
        min(dt, next_down(limit))
    } else {
        dt
    }
}

pub(super) fn admits<T: From<u8> + PartialOrd>(dt: T, limit: T) -> bool {
    dt > T::from(0) && dt < limit
}
