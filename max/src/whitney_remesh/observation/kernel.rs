#![allow(clippy::question_mark)] // Preserve explicit branches for extraction.

use crate::ellipsoid_curl::Rational;

pub(super) fn budget_slack(
    remaining: Rational,
    tolerance: Rational,
    current: Rational,
    cross: Rational,
    future: Rational,
) -> Option<(Rational, Rational, Rational)> {
    let Some(current_term) = remaining.mul(current) else {
        return None;
    };
    let Some(current_slack) = tolerance.sub(current_term) else {
        return None;
    };
    let Some(cross_term) = remaining.mul(cross) else {
        return None;
    };
    let Some(cross_slack) = Rational::ZERO.sub(cross_term) else {
        return None;
    };
    let Some(future_term) = remaining.mul(future) else {
        return None;
    };
    let Some(future_slack) = tolerance.sub(future_term) else {
        return None;
    };
    Some((current_slack, cross_slack, future_slack))
}

pub(super) fn residual_pair(
    gram_entry: Rational,
    left_pair: Rational,
    right_pair: Rational,
    inverse_row_energy: Rational,
) -> Option<Rational> {
    let Some(pair_product) = left_pair.mul(right_pair) else {
        return None;
    };
    let Some(projection) = pair_product.mul(inverse_row_energy) else {
        return None;
    };
    gram_entry.sub(projection)
}
