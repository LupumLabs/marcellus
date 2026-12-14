//! Cross-multiplied identities for the exact postorder operations.

#![allow(clippy::question_mark)] // Keep branches explicit for Charon.

use super::{Polynomial, Rational};

fn product3(a: i128, b: i128, c: i128) -> Option<i128> {
    let Some(ab) = a.checked_mul(b) else {
        return None;
    };
    ab.checked_mul(c)
}

fn difference(a: i128, b: i128, c: i128, d: i128) -> Option<i128> {
    let Some(left) = a.checked_mul(b) else {
        return None;
    };
    let Some(right) = c.checked_mul(d) else {
        return None;
    };
    left.checked_sub(right)
}

fn fraction_sum_matches(p: i64, pd: u64, q: i64, qd: u64, r: i64, rd: u64) -> Option<bool> {
    let left = (p as i128) * (qd as i128);
    let right = (q as i128) * (pd as i128);
    let Some(numerator) = left.checked_add(right) else {
        return None;
    };
    let Some(actual) = numerator.checked_mul(rd as i128) else {
        return None;
    };
    let Some(claim) = product3(r as i128, pd as i128, qd as i128) else {
        return None;
    };
    Some(actual == claim)
}

pub(super) fn rat_sum_matches(p: Rational, q: Rational, r: Rational) -> Option<bool> {
    fraction_sum_matches(
        p.numerator,
        p.denominator,
        q.numerator,
        q.denominator,
        r.numerator,
        r.denominator,
    )
}

pub(super) fn sum_matches(p: Polynomial, q: Polynomial, r: Polynomial) -> Option<bool> {
    let Some(square) = fraction_sum_matches(
        p.quadratic,
        p.denominator,
        q.quadratic,
        q.denominator,
        r.quadratic,
        r.denominator,
    ) else {
        return None;
    };
    let Some(linear) = fraction_sum_matches(
        p.linear,
        p.denominator,
        q.linear,
        q.denominator,
        r.linear,
        r.denominator,
    ) else {
        return None;
    };
    let Some(constant) = fraction_sum_matches(
        p.constant,
        p.denominator,
        q.constant,
        q.denominator,
        r.constant,
        r.denominator,
    ) else {
        return None;
    };
    Some(square && linear && constant)
}

// Numerator of a branch score at n/d, on the scale p.denominator * d².
fn evaluation_numerator(p: Polynomial, n: i128, d: i128) -> Option<i128> {
    let Some(a) = product3(p.quadratic as i128, n, n) else {
        return None;
    };
    let Some(b) = product3(p.linear as i128, n, d) else {
        return None;
    };
    let Some(c) = product3(p.constant as i128, d, d) else {
        return None;
    };
    let Some(ab) = a.checked_add(b) else {
        return None;
    };
    ab.checked_add(c)
}

pub(super) fn score_difference(
    p: Polynomial,
    anchor: Option<Rational>,
    claim: Rational,
) -> Option<i128> {
    let (num, den) = match anchor {
        Some(x) => {
            let n = x.numerator as i128;
            let d = x.denominator as i128;
            let Some(num) = evaluation_numerator(p, n, d) else {
                return None;
            };
            let Some(den) = product3(p.denominator as i128, d, d) else {
                return None;
            };
            (num, den)
        }
        None => {
            if p.quadratic == 0 {
                (p.constant as i128, p.denominator as i128)
            } else {
                let a = 4 * (p.quadratic as i128);
                let b = p.linear as i128;
                let Some(num) = difference(a, p.constant as i128, b, b) else {
                    return None;
                };
                let Some(den) = a.checked_mul(p.denominator as i128) else {
                    return None;
                };
                (num, den)
            }
        }
    };
    difference(num, claim.denominator as i128, claim.numerator as i128, den)
}

pub(super) fn cap_matches(cap: Polynomial, charge: Rational, minimum: Rational) -> Option<bool> {
    if cap.quadratic != 0 || cap.linear != 0 {
        return Some(false);
    }
    rat_sum_matches(
        charge,
        minimum,
        Rational {
            numerator: cap.constant,
            denominator: cap.denominator,
        },
    )
}

pub(super) fn anchor_matches(
    anchor: Rational,
    spring: Rational,
    minimum: Rational,
    r: Polynomial,
) -> Option<bool> {
    let k = spring.numerator as i128;
    let kd = spring.denominator as i128;
    let a = r.quadratic as i128;
    let b = r.linear as i128;
    let rd = r.denominator as i128;
    let Some(square) = difference(2 * a, kd, k, rd) else {
        return None;
    };
    let Some(left) = product3(b, kd, anchor.denominator as i128) else {
        return None;
    };
    let Some(right) = product3(-k, anchor.numerator as i128, rd) else {
        return None;
    };
    let Some(at_anchor) = score_difference(r, Some(anchor), minimum) else {
        return None;
    };
    Some(square == 0 && left == right && at_anchor == 0)
}

pub(super) fn retain_matches(p: Polynomial, spring: Rational, r: Polynomial) -> Option<bool> {
    let k = spring.numerator as i128;
    let kd = spring.denominator as i128;
    let a = p.quadratic as i128;
    let b = p.linear as i128;
    let c = p.constant as i128;
    let pd = p.denominator as i128;
    let rd = r.denominator as i128;
    // With p = (ax² + bx + c)/pd, the retained coefficients are
    // ka/m, kb/m, and (2cm - b²kd)/(2pd m).
    let Some(elastic) = (2 * a).checked_mul(kd) else {
        return None;
    };
    let physical = k * pd;
    let Some(m) = elastic.checked_add(physical) else {
        return None;
    };
    let Some(qa) = difference(r.quadratic as i128, m, k * a, rd) else {
        return None;
    };
    let Some(qb) = difference(r.linear as i128, m, k * b, rd) else {
        return None;
    };
    let Some(b_square) = (b * b).checked_mul(kd) else {
        return None;
    };
    let Some(constant) = (2 * c).checked_mul(m) else {
        return None;
    };
    let Some(constant) = constant.checked_sub(b_square) else {
        return None;
    };
    let Some(actual) = constant.checked_mul(rd) else {
        return None;
    };
    let Some(claim) = product3(r.constant as i128, 2 * pd, m) else {
        return None;
    };
    Some(qa == 0 && qb == 0 && actual == claim)
}
