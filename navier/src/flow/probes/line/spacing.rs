//! Indexed coordinates. Keep integer weights through the final division
//! so reversing a line visits the same binary64 positions in reverse order.

pub(super) const MAX_POINTS: usize = 65_536;

pub(super) fn intervals(count: usize) -> Option<u32> {
    match count {
        2..=MAX_POINTS => Some((count - 1) as u32),
        _ => None,
    }
}

#[inline]
pub(super) fn coordinate<T>(
    start: T,
    end: T,
    index: u32,
    intervals: u32,
    mean: impl Fn((u32, T), (u32, T), u32) -> T,
) -> T {
    if index == 0 {
        start
    } else if index == intervals {
        end
    } else {
        mean((intervals - index, start), (index, end), intervals)
    }
}
