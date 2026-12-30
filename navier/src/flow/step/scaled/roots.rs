//! Integer root comparisons. The library root supplies only a search hint.

const ONE: u64 = 1 << 52;
pub(super) const BIAS: u64 = 1022 * ONE;

#[derive(Clone, Copy)]
pub(super) enum Direction {
    Up,
    Down,
}

/// The endpoints straddle the cut. Try the hint and its neighbor first,
/// then bisect. No accuracy assumption about the hint is required.
#[inline]
fn first(lo: u64, hi: u64, hint: u64, enough: impl Fn(u64) -> bool) -> u64 {
    if hint <= lo || hint >= hi {
        return bisect(lo, hi, enough);
    }
    if enough(hint) {
        if enough(hint - 1) {
            bisect(lo, hint - 1, enough)
        } else {
            hint
        }
    } else if enough(hint + 1) {
        hint + 1
    } else {
        bisect(hint + 1, hi, enough)
    }
}

#[inline]
fn bisect(mut lo: u64, mut hi: u64, enough: impl Fn(u64) -> bool) -> u64 {
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if enough(mid) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}

/// `ONE² <= n < (3 * ONE)²`. For a floor, find the first strict upper
/// bound and take its predecessor so perfect squares round exactly.
#[inline]
fn square(n: u128, hint: u64, direction: Direction) -> u64 {
    let r = first(ONE - 1, 3 * ONE, hint, |x| {
        let p = u128::from(x) * u128::from(x);
        match direction {
            Direction::Up => p >= n,
            Direction::Down => p > n,
        }
    });
    match direction {
        Direction::Up => r,
        Direction::Down => r - 1,
    }
}

/// Normalize a root in [1, 3]. Only upper norms can exceed 2.
#[inline]
fn pack(m: u64) -> (u64, i32) {
    if m < 2 * ONE {
        (BIAS + m, 0)
    } else {
        (BIAS + ((m + 1) >> 1), 1)
    }
}

#[inline]
pub(super) fn sqrt(sig: u64, odd: bool, hint: u64, direction: Direction) -> (u64, i32) {
    let m = u128::from(sig - BIAS);
    let n = if odd { m << 53 } else { m << 52 };
    pack(square(n, hint, direction))
}

/// The high square is integral. Only the ceiling of the aligned low
/// square can affect the first integer root. At gap 53 that ceiling is one.
#[inline]
pub(super) fn hypot(hi: u64, lo: u64, gap: u32, hint: u64) -> (u64, i32) {
    let a = u128::from(hi - BIAS);
    let b = u128::from(lo - BIAS);
    let low = if gap >= 53 {
        1
    } else {
        ((b * b - 1) >> (2 * gap)) + 1
    };
    pack(square(a * a + low, hint, Direction::Up))
}

/// Compare the three-limb cube against an integer multiple of 2^64. The
/// bottom limb matters only at equality for a strict upper bound.
#[inline]
fn cube_enough(x: u64, target: u128, direction: Direction) -> bool {
    let x = u128::from(x);
    let square = x * x;
    let low = u128::from(square as u64) * x;
    let high = (square >> 64) * x + (low >> 64);
    match direction {
        Direction::Up => high >= target,
        Direction::Down => high > target || (high == target && low as u64 != 0),
    }
}

/// Split the exponent as 3e + remainder with remainder in 0..3.
/// Relative to an integer root, the input carries 104 more fraction bits.
#[inline]
pub(super) fn cbrt(sig: u64, remainder: u32, hint: u64, direction: Direction) -> (u64, i32) {
    let target = u128::from(sig - BIAS) << (40 + remainder);
    let r = first(ONE - 1, 2 * ONE, hint, |x| {
        cube_enough(x, target, direction)
    });
    let m = match direction {
        Direction::Up => r,
        Direction::Down => r - 1,
    };
    pack(m)
}
