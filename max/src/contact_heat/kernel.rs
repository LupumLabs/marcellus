// Preserve the checked arithmetic branches in extraction.
#![allow(clippy::question_mark)]

use crate::work_curl::kernel::dot;

pub(super) fn equation_matches(
    left_laplacian: &[i32],
    right_laplacian: &[i32],
    left_witness: &[i64],
    right_witness: &[i64],
    left_capacitance: u16,
    right_capacitance: u16,
    required: i128,
) -> bool {
    let left = dot(left_laplacian, 0, 1, right_witness);
    let right = dot(right_laplacian, 0, 1, left_witness);
    // Each sum has at most 16 products of i32 and i64 words.
    let left = left * right_capacitance as i128;
    let right = right * left_capacitance as i128;
    left + right == required
}

pub(super) fn accumulate_heat(
    sum: i128,
    left_charge: i128,
    right_charge: i128,
    coefficient: i64,
) -> Option<i128> {
    if left_charge == 0 || right_charge == 0 || coefficient == 0 {
        return Some(sum);
    }
    let Some(product) = left_charge.checked_mul(right_charge) else {
        return None;
    };
    let Some(term) = product.checked_mul(coefficient as i128) else {
        return None;
    };
    sum.checked_add(term)
}

pub(super) fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub(super) fn reduce(numerator: u128, denominator: u128) -> (u128, u128) {
    let divisor = gcd(numerator, denominator);
    (numerator / divisor, denominator / divisor)
}

pub(super) fn heat_fraction(
    numerator: u128,
    charge_denominator: u128,
    coefficient_denominator: u64,
) -> Option<(u128, u128)> {
    // Cancel each factor before forming the denominator, whose unreduced
    // value can exceed u128 even when the heat fraction fits.
    let (numerator, first) = reduce(numerator, charge_denominator);
    let (numerator, second) = reduce(numerator, charge_denominator);
    let (numerator, third) = reduce(numerator, coefficient_denominator as u128);
    let Some(first_two) = first.checked_mul(second) else {
        return None;
    };
    let Some(denominator) = first_two.checked_mul(third) else {
        return None;
    };
    Some((numerator, denominator))
}
