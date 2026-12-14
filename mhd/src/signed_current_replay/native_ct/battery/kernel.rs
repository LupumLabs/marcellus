//! Scalar operations shared by the battery replay and extraction.

pub(super) fn edge_quarters(from_x: u16, from_entropy: u16, to_x: u16, to_entropy: u16) -> i64 {
    let from_x = from_x as i64;
    let from_entropy = from_entropy as i64;
    let to_x = to_x as i64;
    let to_entropy = to_entropy as i64;
    5 * (from_entropy + to_entropy) * (to_x - from_x)
        + 2 * (from_x + to_x) * (to_entropy - from_entropy)
}

pub(super) fn on_segment(
    from_x: u16,
    from_entropy: u16,
    through_x: u16,
    through_entropy: u16,
    to_x: u16,
    to_entropy: u16,
) -> bool {
    let from_x = from_x as i64;
    let from_entropy = from_entropy as i64;
    let through_x = through_x as i64;
    let through_entropy = through_entropy as i64;
    let to_x = to_x as i64;
    let to_entropy = to_entropy as i64;
    let dx = through_x - from_x;
    let ds = through_entropy - from_entropy;
    let determinant = dx * (to_entropy - from_entropy) - ds * (to_x - from_x);
    determinant == 0 && dx * (through_x - to_x) <= 0 && ds * (through_entropy - to_entropy) <= 0
}
