#![allow(clippy::question_mark)] // Preserve explicit branches for extraction.

use crate::ellipsoid_curl::Rational;

pub(super) fn row_allowed(radius: usize, release: usize, left: Rational, right: Rational) -> bool {
    release <= radius || (left.same(Rational::ZERO) && right.same(Rational::ZERO))
}

pub(super) fn apply_row(
    base: Rational,
    left: Rational,
    right: Rational,
    left_detail: Rational,
    right_detail: Rational,
) -> Option<Rational> {
    let Some(left_term) = left.mul(left_detail) else {
        return None;
    };
    let Some(partial) = base.add(left_term) else {
        return None;
    };
    let Some(right_term) = right.mul(right_detail) else {
        return None;
    };
    partial.add(right_term)
}

pub(super) fn slack_psd(
    diagonal_left: Rational,
    off_diagonal: Rational,
    diagonal_right: Rational,
) -> Option<bool> {
    let Some(left_nonnegative) = Rational::ZERO.at_most(diagonal_left) else {
        return None;
    };
    if !left_nonnegative {
        return Some(false);
    }
    let Some(right_nonnegative) = Rational::ZERO.at_most(diagonal_right) else {
        return None;
    };
    if !right_nonnegative {
        return Some(false);
    }
    let Some(off_diagonal_square) = off_diagonal.mul(off_diagonal) else {
        return None;
    };
    let Some(diagonal_product) = diagonal_left.mul(diagonal_right) else {
        return None;
    };
    off_diagonal_square.at_most(diagonal_product)
}
