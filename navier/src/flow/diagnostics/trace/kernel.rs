//! Ordered scans of a nonempty window of finite observations.

use core::ops::Neg;

#[inline]
fn bounds<T: Copy + PartialOrd>(first: T, rest: &[(T, T)]) -> (T, T) {
    let mut low = first;
    let mut high = first;
    for &(_, value) in rest {
        if value < low {
            low = value;
        }
        if high < value {
            high = value;
        }
    }
    (low, high)
}

/// Submit the excess range as three terms and an unrounded product.
#[inline]
pub(super) fn steady<T: Copy + PartialOrd + Neg<Output = T>>(
    first: T,
    rest: &[(T, T)],
    absolute: T,
    relative: T,
    nonpositive: impl Fn((T, T, T), (T, T)) -> bool,
) -> bool {
    let (low, high) = bounds(first, rest);
    let scale = if high < -low { -low } else { high };
    nonpositive((high, -low, -absolute), (-relative, scale))
}

/// Each interval contributes (t₁ - t₀) times the two endpoint values
/// to twice the integral. The caller keeps each product exact.
#[inline]
pub(super) fn trapezoids<T: Copy>(
    mut previous: (T, T),
    rest: &[(T, T)],
    add: &mut impl FnMut(T, T, T),
) {
    for &next in rest {
        add(previous.1, next.0, previous.0);
        add(next.1, next.0, previous.0);
        previous = next;
    }
}
