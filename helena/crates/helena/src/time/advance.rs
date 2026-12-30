//! Integer admission kernel lowered directly by the frame-advance proof lane.

pub(crate) fn bounded_end(position: u64, end: u64, count: u64) -> Option<u64> {
    if count == 0 || position > end || count > end - position {
        None
    } else {
        Some(position + count)
    }
}
