//! Population updates. A sample has unit weight, including the first one.

use core::ops::{Add, Div, Mul};

pub(super) fn next(count: u64) -> Option<u64> {
    count.checked_add(1)
}

#[inline]
pub(super) fn nonnegative<T: From<u8> + PartialOrd>(value: T) -> T {
    if value < T::from(0) {
        T::from(0)
    } else {
        value
    }
}

/// Welford's correction with a single difference. In exact arithmetic the
/// distance to the updated mean is the old distance times old / new.
#[inline]
pub(super) fn update<T>(m2: T, difference: T, old: T, new: T) -> T
where
    T: Copy + Mul<Output = T> + Add<Output = T> + Div<Output = T>,
{
    m2 + (difference * difference) * (old / new)
}

#[inline]
pub(super) fn variance<T>(m2: T, count: T) -> T
where
    T: From<u8> + PartialOrd + Div<Output = T>,
{
    if count == T::from(0) {
        T::from(0)
    } else {
        nonnegative(m2 / count)
    }
}

/// The first cell initializes the range and contributes once to the moments.
#[inline]
pub(super) fn scan_scalar<T: Copy + PartialOrd>(
    first: T,
    rest: &[T],
    record: &mut impl FnMut(T),
) -> (T, T) {
    let (mut low, mut high) = (first, first);
    record(first);
    for &value in rest {
        if value < low {
            low = value;
        }
        if high < value {
            high = value;
        }
        record(value);
    }
    (low, high)
}

#[inline]
pub(super) fn visit_row<Face: Copy>(row: &[Face], add: &mut impl FnMut(Face)) {
    for &value in row {
        add(value);
    }
}
