//! Exact comparisons on bounded words for the lower-envelope replay.

#![allow(clippy::question_mark)] // Keep branches explicit for Charon.

use super::{Polynomial, Rational};

/// A finite endpoint between adjacent real intervals.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Breakpoint {
    /// An exact rational endpoint with a positive denominator.
    Rational(Rational),
    /// A root of a quadratic with positive leading coefficient and two distinct real roots.
    Quadratic {
        /// Coefficient of the square.
        a: i64,
        /// Coefficient of the linear term.
        b: i64,
        /// Constant term.
        c: i64,
        /// Select the larger root when true and the smaller root when false.
        upper: bool,
    },
}

#[derive(Clone, Copy)]
struct IntegerPolynomial {
    quadratic: i128,
    linear: i128,
    constant: i128,
}

#[derive(Clone, Copy)]
enum Sign {
    Negative,
    Zero,
    Positive,
}

fn sign(word: i128) -> Sign {
    if word < 0 {
        Sign::Negative
    } else if word == 0 {
        Sign::Zero
    } else {
        Sign::Positive
    }
}

fn products_difference(a: i128, b: i128, c: i128, d: i128) -> Option<i128> {
    let Some(first) = a.checked_mul(b) else {
        return None;
    };
    let Some(second) = c.checked_mul(d) else {
        return None;
    };
    first.checked_sub(second)
}

fn discriminant(a: i128, b: i128, c: i128) -> Option<i128> {
    let Some(four_a) = a.checked_mul(4) else {
        return None;
    };
    products_difference(b, b, four_a, c)
}

pub(super) fn valid(endpoint: Breakpoint) -> Option<bool> {
    match endpoint {
        Breakpoint::Rational(value) => Some(value.denominator != 0),
        Breakpoint::Quadratic { a, b, c, .. } => {
            if a <= 0 {
                return Some(false);
            }
            let Some(value) = discriminant(a as i128, b as i128, c as i128) else {
                return None;
            };
            Some(value > 0)
        }
    }
}

fn radical_positive(l: i128, upper: bool) -> bool {
    if upper { l > 0 } else { l < 0 }
}

// The two terms need a magnitude comparison only when their signs differ.
fn surd_sign(z: i128, l: i128, d: i128, upper: bool) -> Option<Sign> {
    if l == 0 {
        return Some(sign(z));
    }
    let radical_positive = radical_positive(l, upper);
    let radical_sign = if radical_positive {
        Sign::Positive
    } else {
        Sign::Negative
    };
    if z == 0 || (z > 0) == radical_positive {
        return Some(radical_sign);
    }

    let Some(z_squared) = z.checked_mul(z) else {
        return None;
    };
    let Some(l_squared) = l.checked_mul(l) else {
        return None;
    };
    let Some(radical_squared) = l_squared.checked_mul(d) else {
        return None;
    };
    if z_squared == radical_squared {
        Some(Sign::Zero)
    } else if z_squared > radical_squared {
        Some(sign(z))
    } else {
        Some(radical_sign)
    }
}

fn rational_sign(p: IntegerPolynomial, value: Rational) -> Option<Sign> {
    let numerator = value.numerator as i128;
    let denominator = value.denominator as i128;
    let Some(linear) = p.linear.checked_mul(denominator) else {
        return None;
    };
    let Some(constant) = p.constant.checked_mul(denominator) else {
        return None;
    };
    let Some(square_term) = p.quadratic.checked_mul(numerator) else {
        return None;
    };
    let Some(coefficient) = square_term.checked_add(linear) else {
        return None;
    };
    let Some(term) = coefficient.checked_mul(numerator) else {
        return None;
    };
    let Some(constant_term) = constant.checked_mul(denominator) else {
        return None;
    };
    let Some(value) = term.checked_add(constant_term) else {
        return None;
    };
    Some(sign(value))
}

fn quadratic_sign(p: IntegerPolynomial, a: i128, b: i128, c: i128, upper: bool) -> Option<Sign> {
    let Some(d) = discriminant(a, b, c) else {
        return None;
    };
    let Some(twice_a) = a.checked_mul(2) else {
        return None;
    };
    // Reduce modulo the defining quadratic, then clear the positive denominator.
    let Some(l) = products_difference(a, p.linear, b, p.quadratic) else {
        return None;
    };
    let Some(m) = products_difference(a, p.constant, c, p.quadratic) else {
        return None;
    };
    let Some(z) = products_difference(twice_a, m, b, l) else {
        return None;
    };
    surd_sign(z, l, d, upper)
}

fn sign_at(p: IntegerPolynomial, endpoint: Breakpoint) -> Option<Sign> {
    if p.quadratic == 0 && p.linear == 0 {
        return Some(sign(p.constant));
    }
    match endpoint {
        Breakpoint::Rational(value) => rational_sign(p, value),
        Breakpoint::Quadratic { a, b, c, upper } => {
            quadratic_sign(p, a as i128, b as i128, c as i128, upper)
        }
    }
}

fn nonnegative_at(p: IntegerPolynomial, endpoint: Breakpoint) -> Option<bool> {
    let Some(value) = sign_at(p, endpoint) else {
        return None;
    };
    Some(!matches!(value, Sign::Negative))
}

pub(super) fn strictly_before(left: Breakpoint, right: Breakpoint) -> Option<bool> {
    match left {
        Breakpoint::Rational(value) => {
            if let Breakpoint::Rational(other) = right {
                // Every signed numerator times an unsigned denominator fits i128.
                let left = (value.numerator as i128) * (other.denominator as i128);
                let right = (other.numerator as i128) * (value.denominator as i128);
                return Some(left < right);
            }
            let linear = IntegerPolynomial {
                quadratic: 0,
                linear: value.denominator as i128,
                constant: -(value.numerator as i128),
            };
            let Some(order) = sign_at(linear, right) else {
                return None;
            };
            Some(matches!(order, Sign::Positive))
        }
        Breakpoint::Quadratic { a, b, c, upper } => {
            let Some(twice_a) = (a as i128).checked_mul(2) else {
                return None;
            };
            let derivative = IntegerPolynomial {
                quadratic: 0,
                linear: twice_a,
                constant: b as i128,
            };
            let Some(side) = sign_at(derivative, right) else {
                return None;
            };
            // Intersecting the chosen side of the vertex reduces order to one polynomial sign.
            if upper && !matches!(side, Sign::Positive) {
                return Some(false);
            }
            if !upper && !matches!(side, Sign::Negative) {
                return Some(true);
            }
            let polynomial = IntegerPolynomial {
                quadratic: a as i128,
                linear: b as i128,
                constant: c as i128,
            };
            let Some(order) = sign_at(polynomial, right) else {
                return None;
            };
            Some(if upper {
                matches!(order, Sign::Positive)
            } else {
                matches!(order, Sign::Negative)
            })
        }
    }
}

fn difference(active: Polynomial, challenger: Polynomial) -> Option<IntegerPolynomial> {
    let (scale_challenger, scale_active) = if active.denominator == challenger.denominator {
        (1, 1)
    } else {
        (active.denominator as i128, challenger.denominator as i128)
    };
    let Some(quadratic) = products_difference(
        challenger.quadratic as i128,
        scale_challenger,
        active.quadratic as i128,
        scale_active,
    ) else {
        return None;
    };
    let Some(linear) = products_difference(
        challenger.linear as i128,
        scale_challenger,
        active.linear as i128,
        scale_active,
    ) else {
        return None;
    };
    let Some(constant) = products_difference(
        challenger.constant as i128,
        scale_challenger,
        active.constant as i128,
        scale_active,
    ) else {
        return None;
    };
    Some(IntegerPolynomial {
        quadratic,
        linear,
        constant,
    })
}

fn nonnegative(
    p: IntegerPolynomial,
    lower: Option<Breakpoint>,
    upper: Option<Breakpoint>,
) -> Option<bool> {
    if p.quadratic == 0 {
        if p.linear == 0 {
            return Some(p.constant >= 0);
        }
        let bound = if p.linear > 0 { lower } else { upper };
        let Some(endpoint) = bound else {
            return Some(false);
        };
        return nonnegative_at(p, endpoint);
    }
    if p.quadratic < 0 {
        let (Some(left), Some(right)) = (lower, upper) else {
            return Some(false);
        };
        let Some(good_left) = nonnegative_at(p, left) else {
            return None;
        };
        if !good_left {
            return Some(false);
        }
        return nonnegative_at(p, right);
    }

    let Some(twice_a) = p.quadratic.checked_mul(2) else {
        return None;
    };
    let derivative = IntegerPolynomial {
        quadratic: 0,
        linear: twice_a,
        constant: p.linear,
    };
    if let Some(left) = lower {
        let Some(slope) = sign_at(derivative, left) else {
            return None;
        };
        if !matches!(slope, Sign::Negative) {
            return nonnegative_at(p, left);
        }
    }
    if let Some(right) = upper {
        let Some(slope) = sign_at(derivative, right) else {
            return None;
        };
        if !matches!(slope, Sign::Positive) {
            return nonnegative_at(p, right);
        }
    }

    // The least value is at the vertex when neither finite endpoint bounds it.
    let Some(d) = discriminant(p.quadratic, p.linear, p.constant) else {
        return None;
    };
    Some(d <= 0)
}

pub(super) fn dominates(
    active: Polynomial,
    challenger: Polynomial,
    lower: Option<Breakpoint>,
    upper: Option<Breakpoint>,
) -> Option<bool> {
    let Some(polynomial) = difference(active, challenger) else {
        return None;
    };
    nonnegative(polynomial, lower, upper)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn near_and_coincident_roots_use_exact_order() {
        let root = Breakpoint::Quadratic {
            a: 1,
            b: 0,
            c: -2,
            upper: true,
        };
        let same = Breakpoint::Quadratic {
            a: 2,
            b: 0,
            c: -4,
            upper: true,
        };
        // This convergent has p² − 2q² = 1, so it lies strictly above √2.
        let near = Breakpoint::Rational(Rational {
            numerator: 131_836_323,
            denominator: 93_222_358,
        });
        assert_eq!(strictly_before(root, same), Some(false));
        assert_eq!(strictly_before(same, root), Some(false));
        assert_eq!(strictly_before(root, near), Some(true));
        assert_eq!(strictly_before(near, root), Some(false));
    }

    #[test]
    fn distinguishes_negative_discriminant_from_arithmetic_refusal() {
        assert_eq!(
            valid(Breakpoint::Quadratic {
                a: 1,
                b: 0,
                c: 1,
                upper: false,
            }),
            Some(false)
        );
        assert_eq!(
            valid(Breakpoint::Quadratic {
                a: i64::MAX,
                b: 0,
                c: i64::MIN,
                upper: true,
            }),
            None
        );
    }
}
