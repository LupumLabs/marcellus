//! Keep the shorter distance. Rounding its complement before weighting
//! a large field value can erase a small, representable contribution.

use core::ops::{Div, Mul, Sub};

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum AxisWeight<T> {
    FromLow(T),
    FromHigh(T),
}

/// Clamp before division. A collapsed bracket selects its first endpoint.
#[inline]
fn fraction<T>(gap: T, span: T) -> T
where
    T: Copy + From<u8> + PartialOrd + Div<Output = T>,
{
    if gap <= T::from(0) {
        T::from(0)
    } else if gap >= span {
        T::from(1)
    } else {
        gap / span
    }
}

/// Store distances in units of 1/scale. Only a subnormal fraction
/// needs a second division with its numerator raised first.
#[inline]
pub(super) fn scaled_fraction<T>(gap: T, span: T, scale: T, normal: T) -> T
where
    T: Copy + From<u8> + PartialOrd + Mul<Output = T> + Div<Output = T>,
{
    let t = fraction(gap, span);
    if t >= normal || gap <= T::from(0) {
        t * scale
    } else {
        fraction(gap * scale, span)
    }
}

#[inline]
pub(super) fn bracket<T>(x: T, low: T, high: T, scale: T, normal: T) -> AxisWeight<T>
where
    T: Copy + From<u8> + PartialOrd + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let left = x - low;
    let right = high - x;
    let span = high - low;
    if left <= right {
        AxisWeight::FromLow(scaled_fraction(left, span, scale, normal))
    } else {
        AxisWeight::FromHigh(scaled_fraction(right, span, scale, normal))
    }
}

#[inline]
fn axis<T: Copy>(weight: AxisWeight<T>, a: T, b: T, blend: &impl Fn(T, T, T) -> T) -> T {
    match weight {
        AxisWeight::FromLow(t) => blend(a, b, t),
        AxisWeight::FromHigh(t) => blend(b, a, t),
    }
}

#[inline]
fn plane<T: Copy>(
    x: AxisWeight<T>,
    y: AxisWeight<T>,
    [a, b, c, d]: [T; 4],
    blend: &impl Fn(T, T, T) -> T,
) -> T {
    axis(y, axis(x, a, b, blend), axis(x, c, d, blend), blend)
}

/// Bit zero selects the first axis. The upper plane exists only in three dimensions.
#[inline]
pub(super) fn tensor<T: Copy>(
    x: AxisWeight<T>,
    y: AxisWeight<T>,
    z: Option<AxisWeight<T>>,
    [a, b, c, d, e, f, g, h]: [T; 8],
    blend: impl Fn(T, T, T) -> T,
) -> T {
    let low = plane(x, y, [a, b, c, d], &blend);
    match z {
        None => low,
        Some(w) => axis(w, low, plane(x, y, [e, f, g, h], &blend), &blend),
    }
}
