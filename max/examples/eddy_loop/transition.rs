//! The midpoint rule for L dI/dt + R I = source + motion.

use std::ops::{Add, Div, Mul, Sub};

/// Midpoint current, final current and induced voltage along the loop.
pub(crate) fn advance<T>(
    old: T,
    source: T,
    motion: T,
    resistance: T,
    inductance: T,
    dt: T,
) -> (T, T, T)
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let storage = (inductance + inductance) / dt;
    let middle = (source + motion + storage * old) / (resistance + storage);
    let next = middle + (middle - old);
    let induced = storage * (old - middle);
    (middle, next, induced)
}
