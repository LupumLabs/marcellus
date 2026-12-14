//! Modular replay of the signed Hall-CT energy defect.
//!
//! The caller aligns the finite dyadic inputs on a common binary grid with
//! exponent `base <= 0`. Each aligned input is the original value multiplied
//! by `2^(-base)`, then reduced modulo `2^128`. With physical cell volume
//! `V = h0 * h1 * h2`, the sum of the replay terms is the residue of
//! `4 * 2^(-11 * base) * V^3 * defect`.

pub(super) struct AxisWeights {
    pub(super) one: u128,
    pub(super) volume_squared: u128,
    pub(super) dt: u128,
    /// Aligned `one * dt * eta`.
    pub(super) ohmic_scale: u128,
    pub(super) h_a_squared: u128,
    pub(super) h_j_squared: u128,
    pub(super) h_k_squared: u128,
}

pub(super) struct AxisTerms {
    pub(super) before: u128,
    pub(super) after: u128,
    /// The four signed external curl contributions, or four zeros.
    pub(super) signed_curl: (u128, u128, u128, u128),
    /// Backward difference of the endpoint sum in direction `j`, component `k`.
    pub(super) backward_j_bk: u128,
    /// Backward difference of the endpoint sum in direction `k`, component `j`.
    pub(super) backward_k_bj: u128,
}

pub(super) fn square(x: u128) -> u128 {
    x.wrapping_mul(x)
}

pub(super) fn volume_squared(h0: u128, h1: u128, h2: u128) -> u128 {
    square(h0.wrapping_mul(h1).wrapping_mul(h2))
}

pub(super) fn ohmic_scale(one: u128, dt: u128, eta: u128) -> u128 {
    one.wrapping_mul(dt).wrapping_mul(eta)
}

pub(super) fn backward_jump(
    before_here: u128,
    after_here: u128,
    before_neighbor: u128,
    after_neighbor: u128,
) -> u128 {
    before_here
        .wrapping_add(after_here)
        .wrapping_sub(before_neighbor.wrapping_add(after_neighbor))
}

fn work_term(
    one: u128,
    volume_squared: u128,
    dt: u128,
    h_a_squared: u128,
    endpoint_sum: u128,
    endpoint_difference: u128,
    curl: u128,
) -> u128 {
    let change_with_work = one
        .wrapping_mul(endpoint_difference)
        .wrapping_add(dt.wrapping_mul(curl));
    2_u128
        .wrapping_mul(volume_squared)
        .wrapping_mul(h_a_squared)
        .wrapping_mul(endpoint_sum)
        .wrapping_mul(change_with_work)
}

fn ohmic_term(
    ohmic_scale: u128,
    h_a_squared: u128,
    h_j_squared: u128,
    h_k_squared: u128,
    backward_j_bk: u128,
    backward_k_bj: u128,
) -> u128 {
    let current = h_k_squared
        .wrapping_mul(backward_j_bk)
        .wrapping_sub(h_j_squared.wrapping_mul(backward_k_bj));
    ohmic_scale
        .wrapping_mul(h_a_squared)
        .wrapping_mul(square(current))
}

/// Replay one site and axis using cyclic directions `j = (a + 1) % 3` and
/// `k = (a + 2) % 3`.
pub(super) fn axis_residue(weights: AxisWeights, terms: AxisTerms) -> u128 {
    let (c0, c1, c2, c3) = terms.signed_curl;
    let curl = c0.wrapping_add(c1).wrapping_add(c2).wrapping_add(c3);
    let work = work_term(
        weights.one,
        weights.volume_squared,
        weights.dt,
        weights.h_a_squared,
        terms.before.wrapping_add(terms.after),
        terms.after.wrapping_sub(terms.before),
        curl,
    );
    let ohmic = ohmic_term(
        weights.ohmic_scale,
        weights.h_a_squared,
        weights.h_j_squared,
        weights.h_k_squared,
        terms.backward_j_bk,
        terms.backward_k_bj,
    );
    work.wrapping_add(ohmic)
}

pub(super) fn add_residue(sum: u128, term: u128) -> u128 {
    sum.wrapping_add(term)
}

/// Check the strict magnitude bound on the scaled signed defect.
///
/// Each supplied exponent is a strict power-of-two upper bound for its
/// respective nonnegative value: the outward defect enclosure or a spacing.
/// An exponent at most 128 therefore puts the scaled defect strictly inside
/// `(-2^128, 2^128)`. Widening the inputs before summing covers the full
/// range of the `i32` exponents.
pub(super) fn bound_fits(
    base: i32,
    enclosure_upper: i32,
    h0_upper: i32,
    h1_upper: i32,
    h2_upper: i32,
) -> bool {
    let volume_upper = h0_upper as i64 + h1_upper as i64 + h2_upper as i64;
    let scaled_upper = 2 - 11 * base as i64 + 3 * volume_upper + enclosure_upper as i64;
    base <= 0 && scaled_upper <= 128
}

pub(super) fn accept(
    residue: u128,
    base: i32,
    enclosure_upper: i32,
    h0_upper: i32,
    h1_upper: i32,
    h2_upper: i32,
) -> bool {
    residue == 0 && bound_fits(base, enclosure_upper, h0_upper, h1_upper, h2_upper)
}

#[cfg(test)]
mod tests;
