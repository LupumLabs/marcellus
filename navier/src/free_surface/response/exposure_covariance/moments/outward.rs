//! Outward integer interval primitives shared by the moment kernels.
//!
//! An `Interval` `[lower, upper]` holds numerators over a power of two that
//! the caller fixes. Every operation keeps `lower <= upper` when its inputs
//! do, so no enclosure can come out reversed. Callers name, at each site, the
//! bound that keeps the operands inside `i128`.

pub(super) type Interval = [i128; 2];

pub(super) fn smaller(a: i128, b: i128) -> i128 {
    if a < b { a } else { b }
}

pub(super) fn larger(a: i128, b: i128) -> i128 {
    if a < b { b } else { a }
}

/// `floor(x / 2^s)`: an arithmetic shift is a floor; `s < 128`.
pub(super) fn floor_shift(x: i128, s: u32) -> i128 {
    x >> s
}

/// `ceil(x / 2^s)` for `x > i128::MIN` and `s < 128`.
pub(super) fn ceil_shift(x: i128, s: u32) -> i128 {
    -((-x) >> s)
}

/// Floor the lower and ceil the upper endpoint by `s` bits (Lean `outward`).
pub(super) fn outward(x: Interval, s: u32) -> Interval {
    [floor_shift(x[0], s), ceil_shift(x[1], s)]
}

/// Exact hull of the four endpoint products; each product must fit `i128`.
pub(super) fn product(a: Interval, b: Interval) -> Interval {
    let first = a[0] * b[0];
    let second = a[0] * b[1];
    let third = a[1] * b[0];
    let fourth = a[1] * b[1];
    [
        smaller(smaller(first, second), smaller(third, fourth)),
        larger(larger(first, second), larger(third, fourth)),
    ]
}

/// `outward(product(a, b), s)`: Lean `product3_words` with a unit third
/// factor. Factors on grids `p1`, `p2` land on `p1 + p2 - s`.
pub(super) fn product_words(a: Interval, b: Interval, s: u32) -> Interval {
    outward(product(a, b), s)
}

pub(super) fn sum(a: Interval, b: Interval) -> Interval {
    [a[0] + b[0], a[1] + b[1]]
}

/// `k a` for an integer `k` of either sign.
pub(super) fn scaled(a: Interval, k: i128) -> Interval {
    let lower = a[0] * k;
    let upper = a[1] * k;
    if k < 0 {
        [upper, lower]
    } else {
        [lower, upper]
    }
}

/// `floor(x / d)` for `d > 0`; Rust `/` truncates toward zero.
pub(super) fn floor_div(x: i128, d: i128) -> i128 {
    let quotient = x / d;
    if x % d < 0 { quotient - 1 } else { quotient }
}

/// `ceil(x / d)` for `d > 0`.
pub(super) fn ceil_div(x: i128, d: i128) -> i128 {
    let quotient = x / d;
    if x % d > 0 { quotient + 1 } else { quotient }
}

/// Projects both endpoints into `[-bound, bound]`, `bound >= 0`. When the
/// enclosed value is known to lie in that range this is the intersection,
/// and it can never reverse the interval.
pub(super) fn clamp(x: Interval, bound: i128) -> Interval {
    [
        smaller(larger(x[0], -bound), bound),
        larger(smaller(x[1], bound), -bound),
    ]
}
