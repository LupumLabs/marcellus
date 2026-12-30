//! Fit the second difference of a single undamped mode to its amplitude.

use std::ops::{Add, Div, Mul, Sub};

/// Add one triple of consecutive, equally spaced samples. The quotient
/// of the two sums estimates sin²(omega dt / 2).
pub fn accumulate<T>(sums: (T, T), previous: T, now: T, next: T) -> (T, T)
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    let curvature = (now - previous) + (now - next);
    let twice = now + now;
    (sums.0 + now * curvature, sums.1 + twice * twice)
}

pub fn coefficient<T: Div<Output = T>>(sums: (T, T)) -> T {
    sums.0 / sums.1
}
