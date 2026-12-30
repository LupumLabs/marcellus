//! On the nonnegative half of binary64, encoding and value have the same order.

/// Greatest encoding no larger than the magnitude. Zero is always admissible.
pub(super) fn floor(mut hi: u64, at_most: impl Fn(u64) -> bool) -> u64 {
    let mut lo = 0;
    while lo < hi {
        let mid = hi - (hi - lo) / 2;
        if at_most(mid) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

/// Sign of the difference from the midpoint to the next encoding.
/// MAX has an odd significand, so an exact overflow tie rounds up too.
pub(super) fn nearest(lo: u64, side: i8) -> u64 {
    if side > 0 || (side == 0 && lo % 2 == 1) {
        lo + 1
    } else {
        lo
    }
}
