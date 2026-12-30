//! The diagonal of minus the discrete Laplacian and its mean-free solve.

use core::ops::{Add, Div, Mul, Neg};

/// Waves k and n - k on a periodic axis have the same eigenvalue.
#[inline]
pub(super) fn wave(n: usize, walls: bool, k: usize) -> usize {
    if walls || k <= n / 2 { k } else { n - k }
}

/// A squared sine keeps the digits that 1 - cos loses for long waves.
#[inline]
pub(super) fn symbol<T>(turn: T, inverse: T, walls: bool, frequency: T, sin: impl Fn(T) -> T) -> T
where
    T: Copy + From<u8> + Mul<Output = T> + Div<Output = T>,
{
    let step = if walls { turn / T::from(2) } else { turn };
    let s = sin(step * frequency);
    T::from(4) * (inverse * inverse) * (s * s)
}

/// Synthesis after analysis multiplies by the number of cells.
#[inline]
pub(super) fn scale<T: From<u8> + Neg<Output = T> + Div<Output = T>>(cells: T) -> T {
    -T::from(1) / cells
}

#[inline]
fn solve<T: Copy + Mul<Output = T> + Div<Output = T>>(
    rhs: T,
    scale: T,
    eigen: T,
    tiny: &impl Fn(T) -> bool,
) -> T {
    if tiny(rhs) {
        // Scaling first could erase a coefficient that division recovers.
        rhs * (scale / eigen)
    } else {
        rhs * scale / eigen
    }
}

/// Only the real channel at the origin is constant. An unpaired last
/// line reuses its positive across-axis shift for the padding channel.
#[inline]
pub(super) fn pair<T>(
    origin: bool,
    rhs: (T, T),
    along: T,
    across: (T, Option<T>),
    scale: T,
    tiny: impl Fn(T) -> bool,
) -> (T, T)
where
    T: Copy + From<u8> + Add<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let re = if origin {
        T::from(0)
    } else {
        solve(rhs.0, scale, along + across.0, &tiny)
    };
    let shift = match across.1 {
        Some(other) => other,
        None => across.0,
    };
    let im = solve(rhs.1, scale, along + shift, &tiny);
    (re, im)
}
