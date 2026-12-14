pub(super) fn pair_matches(
    left: [i32; 4],
    right: [i32; 4],
    denominator: u32,
    diagonal: bool,
) -> bool {
    let [l0, l1, l2, l3] = left;
    let [r0, r1, r2, r3] = right;
    let dot = l0 as i128 * r0 as i128
        + l1 as i128 * r1 as i128
        + l2 as i128 * r2 as i128
        + l3 as i128 * r3 as i128;
    let scale = denominator as i128;
    let expected = if diagonal { scale * scale } else { 0 };
    dot == expected
}

pub(super) fn emission_invertible(left: [i32; 2], right: [i32; 2]) -> bool {
    let [l0, l1] = left;
    let [r0, r1] = right;
    l0 as i128 * r1 as i128 - l1 as i128 * r0 as i128 != 0
}

pub(super) fn check_projector(first: u32, cross: i32, second: u32, denominator: u32) -> bool {
    let trace = first as u64 + second as u64;
    let cross = cross as i128;
    trace == denominator as u64 && first as i128 * second as i128 == cross * cross
}

pub(super) fn check_square(first: u32, denominator: u32, floor_root: u32) -> Option<bool> {
    let product = first as u128 * denominator as u128;
    let root = floor_root as u128;
    let square = root * root;
    let next = root + 1;
    // The upper guard can be exactly 2^64 even when the words are valid.
    if square <= product && product < next * next {
        Some(square == product)
    } else {
        None
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "The captured kernel receives the registered and submitted words separately"
)]
pub(super) fn read_entry(
    left: [i32; 2],
    right: [i32; 2],
    first: u32,
    cross: i32,
    second: u32,
    denominator: u32,
    cold: u16,
    hot: u16,
) -> (i128, i128, i128) {
    let [l0, l1] = left;
    let [r0, r1] = right;
    let first_pair = l0 as i128 * r0 as i128;
    let mixed_pair = l0 as i128 * r1 as i128 + l1 as i128 * r0 as i128;
    let second_pair = l1 as i128 * r1 as i128;
    let first = first as i128;
    let second = second as i128;
    let denominator = denominator as i128;
    let mixed = mixed_pair * cross as i128;
    // Four signed products of two i32 and one at-most-32-bit magnitude
    // give each Gram less than 2^96 in magnitude.
    let cold_gram =
        first_pair * (denominator - first) - mixed + second_pair * (denominator - second);
    let hot_gram = first_pair * first + mixed + second_pair * second;
    let covariance = cold as i128 * cold_gram + hot as i128 * hot_gram;
    (cold_gram, hot_gram, covariance)
}

pub(super) fn read_scales(frame: u32, projector: u32, variance: u16) -> (u128, u128) {
    let frame = frame as u128;
    let gram = frame * frame * projector as u128;
    (gram, gram * variance as u128)
}
