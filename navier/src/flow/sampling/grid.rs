//! A finite grid in clock order, indexed by a half-open range.

/// A step equal to the clock spacing needs an aligned origin. Otherwise
/// successive halfway cases can round to the same even target.
#[inline]
pub(super) fn resolves<T: PartialOrd>(
    interval: T,
    spacing: T,
    aligned: impl FnOnce() -> bool,
) -> bool {
    interval > spacing || (interval == spacing && aligned())
}

/// First index not yet reached, or the exclusive end. The test is true on
/// a prefix of the remaining range. No index below `start` is revisited.
pub(super) fn first_after(mut start: u32, mut end: u32, reached: impl Fn(u32) -> bool) -> u32 {
    while start < end {
        let mid = start + (end - start) / 2;
        if reached(mid) {
            start = mid + 1;
        } else {
            end = mid;
        }
    }
    start
}
