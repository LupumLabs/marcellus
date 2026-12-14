#![allow(
    clippy::question_mark,
    reason = "Source capture uses explicit option branches"
)]

use crate::ellipsoid_curl::Rational;

pub(super) fn dot_step(sum: Rational, left: Rational, right: Rational) -> Option<Rational> {
    let Some(term) = left.mul(right) else {
        return None;
    };
    sum.add(term)
}

pub(super) fn identity_entry(entry: Rational, diagonal: bool) -> bool {
    if diagonal {
        entry.same(Rational::from_word(1, 1))
    } else {
        entry.same(Rational::ZERO)
    }
}

pub(super) fn commutes(rate: Rational, first: Rational, cross: Rational, second: Rational) -> bool {
    rate.same(Rational::ZERO) || (cross.same(Rational::ZERO) && first.same(second))
}

fn subtract_abs(balance: Rational, entry: Rational) -> Option<Rational> {
    match Rational::ZERO.at_most(entry) {
        Some(true) => balance.sub(entry),
        Some(false) => balance.add(entry),
        None => None,
    }
}

pub(super) fn row_has_margin(
    diagonal: Rational,
    first: Rational,
    second: Rational,
) -> Option<bool> {
    let Some(balance) = subtract_abs(diagonal, first) else {
        return None;
    };
    let Some(margin) = subtract_abs(balance, second) else {
        return None;
    };
    Rational::ZERO.at_most(margin)
}
