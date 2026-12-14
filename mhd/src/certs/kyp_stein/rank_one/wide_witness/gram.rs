//! Exact denominator clearing for the collision Gram residual test.

#![allow(clippy::question_mark)]

use super::limbs::{Int, add, from_i128, mul, neg, positive, sub};

/// Numerators of the seven-by-seven factor with denominator 1,000,000.
pub type GramFactor = [[i128; 7]; 7];

type Matrix = [[i128; 7]; 7];

/// Reasons the exact Gram replay can reject.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GramError {
    /// An intermediate integer exceeded the fixed arithmetic capacity.
    ArithmeticLimit,
    /// An entry of the residual exceeded the inclusive tolerance in magnitude.
    Residual,
}

fn jacobian() -> Matrix {
    // Midpoint numerators over 2,000,000 in retained coordinate order.
    let x: i128 = 369_577;
    let z: i128 = 642_275;
    let w: i128 = 217_965;
    let y: i128 = -443_455;
    let a: i128 = 2_826_311;
    let b: i128 = 2_741_283;
    let frequency: i128 = 3_785_407;

    // Use the denominator 8,000,000 and pad the six-row Jacobian with zeros.
    [
        [-16 * a, 16 * frequency - 30 * z, 0, 0, -16 * x, 0, 16 * z],
        [16 * a, 0, -30 * w, 0, 16 * x, 0, 0],
        [0, -16 * frequency, 0, -16 * b - 30 * y, 0, -16 * y, -16 * z],
        [0, 0, 0, 16 * b - 30 * y, 0, 16 * y, 0],
        [
            0,
            8 * b - 15 * y,
            -8 * a,
            8 * frequency - 15 * z,
            -8 * w,
            8 * z,
            8 * y,
        ],
        [
            -8 * frequency,
            8 * a,
            -8 * b - 15 * y,
            -15 * w,
            8 * z,
            -8 * w,
            -8 * x,
        ],
        [0; 7],
    ]
}

fn half_hessian() -> Matrix {
    // Physical weight center numerators over 1,000.
    let l0: i128 = 341_602;
    let l1: i128 = 330_733;
    let l2: i128 = 186_905;
    let l3: i128 = 129_570;
    let l4: i128 = -84_681;
    let l5: i128 = -16_230;

    // The scaled half-Hessian uses the denominator 8,000.
    [
        [0, 0, 0, 0, 16 * (l0 - l1), 0, 8 * l5],
        [0, 30 * l0, 0, 15 * l4, -8 * l5, -8 * l4, -16 * (l0 - l2)],
        [0, 0, 30 * l1, 15 * l5, 8 * l4, 8 * l5, 0],
        [
            0,
            15 * l4,
            15 * l5,
            30 * (l2 + l3),
            0,
            16 * (l2 - l3),
            -8 * l4,
        ],
        [16 * (l0 - l1), -8 * l5, 8 * l4, 0, 0, 0, 0],
        [0, -8 * l4, 8 * l5, 16 * (l2 - l3), 0, 0, 0],
        [8 * l5, -16 * (l0 - l2), 0, -8 * l4, 0, 0, 64 * 8_000],
    ]
}

fn dot(matrix: Matrix, i: usize, j: usize) -> Option<Int> {
    let mut k = 0;
    let mut sum = from_i128(0);
    while k < 7 {
        let Some(product) = mul(from_i128(matrix[k][i]), from_i128(matrix[k][j])) else {
            return None;
        };
        let Some(next) = add(sum, product) else {
            return None;
        };
        sum = next;
        k += 1;
    }
    Some(sum)
}

fn residual(factor: GramFactor, jac: Matrix, hess: Matrix, i: usize, j: usize) -> Option<Int> {
    // The common residual denominator is 64,000,000,000,000.
    let Some(hessian_term) = mul(from_i128(hess[i][j]), from_i128(8_000_000_000)) else {
        return None;
    };
    let Some(jacobian_dot) = dot(jac, i, j) else {
        return None;
    };
    let Some(jacobian_term) = mul(jacobian_dot, from_i128(20)) else {
        return None;
    };
    let Some(factor_dot) = dot(factor, i, j) else {
        return None;
    };
    let Some(factor_term) = mul(factor_dot, from_i128(64)) else {
        return None;
    };
    let offset = if i == j { 272_000_000_000_000 } else { 0 };
    let Some(augmented) = add(hessian_term, jacobian_term) else {
        return None;
    };
    let Some(difference) = sub(augmented, factor_term) else {
        return None;
    };
    sub(difference, from_i128(offset))
}

fn within_residual_bound(value: Int) -> Option<bool> {
    let bound = from_i128(64_000_000_000);
    let Some(upper) = sub(value, bound) else {
        return None;
    };
    let Some(lower) = add(value, bound) else {
        return None;
    };
    Some(!(positive(upper) | positive(neg(lower))))
}

fn check_row(factor: GramFactor, jac: Matrix, hess: Matrix, i: usize) -> Result<(), GramError> {
    let mut j = 0;
    while j < 7 {
        let Some(value) = residual(factor, jac, hess, i, j) else {
            return Err(GramError::ArithmeticLimit);
        };
        let Some(within) = within_residual_bound(value) else {
            return Err(GramError::ArithmeticLimit);
        };
        if !within {
            return Err(GramError::Residual);
        }
        j += 1;
    }
    Ok(())
}

pub(crate) fn verify_factor(factor: GramFactor) -> Result<(), GramError> {
    let jac = jacobian();
    let hess = half_hessian();
    let mut i = 0;
    while i < 7 {
        if let Err(error) = check_row(factor, jac, hess, i) {
            return Err(error);
        }
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn residual_bound_includes_both_endpoints() {
        for x in [-64_000_000_000, 0, 64_000_000_000] {
            assert_eq!(within_residual_bound(from_i128(x)), Some(true));
        }
        for x in [-64_000_000_001, 64_000_000_001] {
            assert_eq!(within_residual_bound(from_i128(x)), Some(false));
        }
    }
}
