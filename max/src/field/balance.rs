//! The solver uses binary64. Capture the same operations over exact scalars in Lean.

use std::ops::{Add, Div, Mul, Neg, Sub};

/// Return the new field and its sum with the old one. In a good conductor
/// the fields nearly cancel, so find their sum directly from the equation.
/// Dividing first avoids underflow in `store * old`.
pub(super) fn loaded<T>(store: T, load: T, old: T, change: T) -> (T, T)
where
    T: Copy + From<u8> + Div<Output = T> + Mul<Output = T> + Add<Output = T> + Sub<Output = T>,
{
    let (kept, change) = (store / load, change / load);
    let twice = kept * old + change;
    let new = (kept - T::from(1)) * old + change;
    (new, twice)
}

pub(super) fn uniform<T: Copy + Add<Output = T>>(old: T, change: T) -> (T, T) {
    let new = old + change;
    (new, old + new)
}

pub(super) fn energy<T: Copy + Mul<Output = T>>(scale: T, weight: T, field: T) -> T {
    ((scale * weight) * field) * field
}

/// Fraction of the energy at twice the load assigned to a conductor or sheet.
pub(super) fn share<T>(rate: T, load: T) -> T
where
    T: From<u8> + Div<Output = T> + Mul<Output = T>,
{
    rate / (T::from(2) * load)
}

pub(super) fn work<T: Mul<Output = T> + Neg<Output = T>>(
    half_volume_dt: T,
    current: T,
    twice: T,
) -> T {
    -(half_volume_dt * current) * twice
}

pub(super) fn residual<T: Add<Output = T> + Sub<Output = T>>(
    before: T,
    after: T,
    heat: T,
    outflow: T,
    work: T,
) -> T {
    (after - before) + heat + outflow - work
}

/// Faraday sweep and the product of the two staggered fluxes.
pub(super) fn stagger<T>(old: T, change: T) -> (T, T)
where
    T: Copy + Add<Output = T> + Mul<Output = T>,
{
    let new = old + change;
    (new, old * new)
}
