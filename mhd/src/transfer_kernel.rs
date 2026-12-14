pub(crate) fn transverse_slots(
    base: usize,
    tail: usize,
    tail_back: usize,
    head: usize,
    head_back: usize,
) -> (usize, usize, usize, usize) {
    (base + tail, base + tail_back, base + head, base + head_back)
}

/// Signed eighths at offsets -1, 0, 1 for evaluation at +1/2.
pub(crate) fn quadratic_taps(
    base: usize,
    back: usize,
    center: usize,
    forward: usize,
) -> ((usize, i32), (usize, i32), (usize, i32)) {
    ((base + back, -1), (base + center, 6), (base + forward, 3))
}
