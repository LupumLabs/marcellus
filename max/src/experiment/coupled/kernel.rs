//! Reciprocal two-winding circuit. Solve for rates so steady currents
//! have zero induced voltage even when a step is shorter than an ulp.

use std::ops::{Add, Div, Mul, Sub};

type Pair<T> = (T, T);

/// Diagonal entries and the single signed off-diagonal entry.
#[derive(Clone, Copy, Debug)]
pub(super) struct Symmetric<T> {
    pub first: T,
    pub second: T,
    pub mutual: T,
}

/// Unit lower triangle, diagonal pivots and transposed triangle.
#[derive(Clone, Copy, Debug)]
pub(super) struct Factors<T> {
    pub first: T,
    pub ratio: T,
    pub second: T,
}

pub(super) fn load<T>(l: Symmetric<T>, r: Pair<T>, h: T) -> Symmetric<T>
where
    T: Copy + Add<Output = T> + Mul<Output = T>,
{
    Symmetric {
        first: l.first + h * r.0,
        second: l.second + h * r.1,
        mutual: l.mutual,
    }
}

pub(super) fn factor<T>(a: Symmetric<T>) -> Factors<T>
where
    T: Copy + Div<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    let ratio = a.mutual / a.first;
    Factors {
        first: a.first,
        ratio,
        second: a.second - ratio * a.mutual,
    }
}

/// Scaled terms of the triangular solve, retained for underflow checks.
pub(super) struct Rates<T> {
    pub ohmic: Pair<T>,
    pub first_rhs: T,
    pub elimination: T,
    pub second_rhs: T,
    pub direct: T,
    pub feedback: T,
    pub first: T,
    pub second: T,
}

/// (L + h R) dI/dt = source + motion - R I_old, with h = dt/2.
pub(super) fn rates<T>(
    a: Factors<T>,
    r: Pair<T>,
    old: Pair<T>,
    source: Pair<T>,
    motion: Pair<T>,
) -> Rates<T>
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let ohmic = (r.0 * old.0, r.1 * old.1);
    let first_rhs = (source.0 + motion.0) - ohmic.0;
    let elimination = a.ratio * first_rhs;
    let second_rhs = (source.1 + motion.1) - ohmic.1 - elimination;
    let second = second_rhs / a.second;
    let direct = first_rhs / a.first;
    let feedback = a.ratio * second;
    Rates {
        ohmic,
        first_rhs,
        elimination,
        second_rhs,
        direct,
        feedback,
        first: direct - feedback,
        second,
    }
}

/// For a long step, recover the midpoint from Ohm's law. Subtracting
/// nearly equal currents can otherwise overwhelm the true Joule heat.
pub(super) fn advance<T>(
    old: T,
    h: T,
    rates: Pair<T>,
    inductance: Pair<T>,
    drive: Pair<T>,
    r: T,
    resistive: bool,
) -> (T, T, T)
where
    T: Copy + From<u8> + Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let (rate, other) = rates;
    let (l, m) = inductance;
    let half = h * rate;
    let induced = T::from(0) - (l * rate + m * other);
    let mid = if resistive {
        ((drive.0 + drive.1) + induced) / r
    } else {
        old + half
    };
    (mid, mid + half, induced)
}

/// Sum of nonnegative terms even for opposing currents.
pub(super) fn energy<T>(a: Factors<T>, i: T, j: T) -> T
where
    T: Copy + From<u8> + Add<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let x = i + a.ratio * j;
    let two = T::from(2);
    ((a.first * x) / two) * x + ((a.second * j) / two) * j
}

/// Source work, mechanical output and heat in each winding.
pub(super) fn exchange<T>(
    dt: T,
    r: Pair<T>,
    mid: Pair<T>,
    source: Pair<T>,
    motion: Pair<T>,
) -> (T, T, T, T)
where
    T: Copy + From<u8> + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    let (i, j) = mid;
    (
        dt * (source.0 * i + source.1 * j),
        dt * (T::from(0) - (motion.0 * i + motion.1 * j)),
        dt * (r.0 * i) * i,
        dt * (r.1 * j) * j,
    )
}
