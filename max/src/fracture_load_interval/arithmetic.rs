//! Checked rational arithmetic for load registration and bounds.

#![allow(clippy::question_mark)] // Keep the extracted option branches explicit.

use super::{ONE, Rational};

pub(super) fn word_equal(left: Rational, right: Rational) -> bool {
    (left.numerator as i128) * (right.denominator as i128)
        == (right.numerator as i128) * (left.denominator as i128)
}

pub(super) fn word_at_most(left: Rational, right: Rational) -> bool {
    (left.numerator as i128) * (right.denominator as i128)
        <= (right.numerator as i128) * (left.denominator as i128)
}

// Callers admit positive word denominators. Checked products preserve positivity.
#[derive(Clone, Copy)]
struct Fraction {
    numerator: i128,
    denominator: i128,
}

const HALF: Fraction = Fraction {
    numerator: 1,
    denominator: 2,
};

fn from_word(word: Rational) -> Fraction {
    Fraction {
        numerator: word.numerator as i128,
        denominator: word.denominator as i128,
    }
}

fn cross_products(left: Fraction, right: Fraction) -> Option<(i128, i128)> {
    let Some(a) = left.numerator.checked_mul(right.denominator) else {
        return None;
    };
    let Some(b) = right.numerator.checked_mul(left.denominator) else {
        return None;
    };
    Some((a, b))
}

fn add(left: Fraction, right: Fraction) -> Option<Fraction> {
    let Some((a, b)) = cross_products(left, right) else {
        return None;
    };
    let Some(numerator) = a.checked_add(b) else {
        return None;
    };
    let Some(denominator) = left.denominator.checked_mul(right.denominator) else {
        return None;
    };
    Some(Fraction {
        numerator,
        denominator,
    })
}

fn sub(left: Fraction, right: Fraction) -> Option<Fraction> {
    let Some((a, b)) = cross_products(left, right) else {
        return None;
    };
    let Some(numerator) = a.checked_sub(b) else {
        return None;
    };
    let Some(denominator) = left.denominator.checked_mul(right.denominator) else {
        return None;
    };
    Some(Fraction {
        numerator,
        denominator,
    })
}

fn mul(left: Fraction, right: Fraction) -> Option<Fraction> {
    let Some(numerator) = left.numerator.checked_mul(right.numerator) else {
        return None;
    };
    let Some(denominator) = left.denominator.checked_mul(right.denominator) else {
        return None;
    };
    Some(Fraction {
        numerator,
        denominator,
    })
}

fn equal(left: Fraction, right: Fraction) -> Option<bool> {
    let Some((a, b)) = cross_products(left, right) else {
        return None;
    };
    Some(a == b)
}

fn at_most(left: Fraction, right: Fraction) -> Option<bool> {
    let Some((a, b)) = cross_products(left, right) else {
        return None;
    };
    Some(a <= b)
}

pub(super) fn shift_matches(
    base: Rational,
    parameter: Rational,
    delta: Rational,
    observed: Rational,
) -> Option<bool> {
    if parameter.numerator == 0 || delta.numerator == 0 {
        return Some(word_equal(base, observed));
    }
    let parameter = if word_equal(parameter, ONE) {
        ONE
    } else {
        parameter
    };
    let Some(shift) = mul(from_word(parameter), from_word(delta)) else {
        return None;
    };
    let Some(expected) = add(from_word(base), shift) else {
        return None;
    };
    equal(expected, from_word(observed))
}

pub(super) fn elastic_le_prefix(
    stiffness: Rational,
    child: Rational,
    parent: Rational,
    previous: Rational,
    next: Rational,
) -> Option<bool> {
    if word_equal(child, parent) {
        return Some(word_at_most(previous, next));
    }
    let Some(drop) = sub(from_word(child), from_word(parent)) else {
        return None;
    };
    let Some(square) = mul(drop, drop) else {
        return None;
    };
    let Some(weighted) = mul(from_word(stiffness), square) else {
        return None;
    };
    let Some(elastic) = mul(weighted, HALF) else {
        return None;
    };
    let Some(required) = add(from_word(previous), elastic) else {
        return None;
    };
    at_most(required, from_word(next))
}

pub(super) fn lower_le_secant(
    t: Rational,
    left: Rational,
    right: Rational,
    upper: Rational,
    claim: Rational,
) -> Option<bool> {
    if t.numerator == 0 {
        return Some(word_at_most(claim, left));
    }
    if word_equal(t, ONE) {
        return Some(word_at_most(claim, right));
    }
    // Factor the parameter to keep its denominator from appearing more than twice.
    // Check claim - left <= t * (right - left - (1 - t) * upper).
    let t = from_word(t);
    let left = from_word(left);
    let Some(remaining) = sub(from_word(ONE), t) else {
        return None;
    };
    let Some(loss) = mul(remaining, from_word(upper)) else {
        return None;
    };
    let Some(change) = sub(from_word(right), left) else {
        return None;
    };
    let Some(corrected) = sub(change, loss) else {
        return None;
    };
    let Some(bound) = mul(t, corrected) else {
        return None;
    };
    let Some(claim_change) = sub(from_word(claim), left) else {
        return None;
    };
    at_most(claim_change, bound)
}
