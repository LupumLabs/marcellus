#![allow(clippy::question_mark)] // Preserve explicit branches for extraction.

use crate::ellipsoid_curl::Rational;

pub(super) fn advance_row(
    left: Rational,
    right: Rational,
    diagonal: Rational,
    flux_to_wave: Rational,
    wave_to_flux: Rational,
) -> Option<(Rational, Rational)> {
    let Some(left_diagonal) = left.mul(diagonal) else {
        return None;
    };
    let Some(wave_term) = right.mul(wave_to_flux) else {
        return None;
    };
    let Some(next_left) = left_diagonal.sub(wave_term) else {
        return None;
    };
    let Some(flux_term) = left.mul(flux_to_wave) else {
        return None;
    };
    let Some(right_diagonal) = right.mul(diagonal) else {
        return None;
    };
    let Some(next_right) = flux_term.add(right_diagonal) else {
        return None;
    };
    Some((next_left, next_right))
}

pub(super) fn add_outer(
    (first, cross, second): (Rational, Rational, Rational),
    left: Rational,
    right: Rational,
) -> Option<(Rational, Rational, Rational)> {
    let Some(left_square) = left.mul(left) else {
        return None;
    };
    let Some(next_first) = first.add(left_square) else {
        return None;
    };
    let Some(product) = left.mul(right) else {
        return None;
    };
    let Some(next_cross) = cross.add(product) else {
        return None;
    };
    let Some(right_square) = right.mul(right) else {
        return None;
    };
    let Some(next_second) = second.add(right_square) else {
        return None;
    };
    Some((next_first, next_cross, next_second))
}

pub(super) fn weighted_slack(
    wave_energy: Rational,
    flux_energy: Rational,
    remaining: Rational,
    tolerance: Rational,
    (first, cross, second): (Rational, Rational, Rational),
) -> Option<(Rational, Rational, Rational)> {
    let Some(wave_limit) = tolerance.mul(wave_energy) else {
        return None;
    };
    let Some(wave_cost) = remaining.mul(first) else {
        return None;
    };
    let Some(wave_slack) = wave_limit.sub(wave_cost) else {
        return None;
    };
    let Some(cross_cost) = remaining.mul(cross) else {
        return None;
    };
    let Some(cross_slack) = Rational::ZERO.sub(cross_cost) else {
        return None;
    };
    let Some(flux_limit) = tolerance.mul(flux_energy) else {
        return None;
    };
    let Some(flux_cost) = remaining.mul(second) else {
        return None;
    };
    let Some(flux_slack) = flux_limit.sub(flux_cost) else {
        return None;
    };
    Some((wave_slack, cross_slack, flux_slack))
}
