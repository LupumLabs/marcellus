// Keep Option branches explicit in the Rust-to-Lean extraction.
#![allow(clippy::question_mark)]

pub(super) struct CutoffInput {
    pub(super) base_conductance: u64,
    pub(super) weaker_conductance: u64,
    pub(super) stronger_conductance: u64,
    pub(super) weaker_lower: u64,
    pub(super) stronger_upper: u64,
    pub(super) voltage: u64,
    pub(super) limit: u64,
    pub(super) numerator: u32,
    pub(super) denominator: u32,
}

// An exact nonnegative integer, significand times 2^exponent. Binary64 inputs
// are represented in units of the smallest positive subnormal.
#[derive(Clone, Copy)]
struct Dyadic {
    significand: u128,
    exponent: u32,
}

struct NormalizedInput {
    base: Dyadic,
    weaker: Dyadic,
    stronger: Dyadic,
    weaker_lower: Dyadic,
    stronger_upper: Dyadic,
    voltage: Dyadic,
    limit: Dyadic,
    numerator: Dyadic,
    denominator: Dyadic,
    remainder: Dyadic,
}

fn strip_power(value: Dyadic, amount: u32) -> Option<Dyadic> {
    if amount >= 128 {
        return None;
    }
    let significand = value.significand >> amount;
    if (significand << amount) != value.significand {
        return Some(value);
    }
    let Some(exponent) = value.exponent.checked_add(amount) else {
        return None;
    };
    Some(Dyadic {
        significand,
        exponent,
    })
}

fn normalize(significand: u128, exponent: u32) -> Option<Dyadic> {
    if significand == 0 {
        return Some(Dyadic {
            significand: 0,
            exponent: 0,
        });
    }
    // Find the largest exact right shift using the seven bits of its count.
    let value = Dyadic {
        significand,
        exponent,
    };
    let Some(value) = strip_power(value, 64) else {
        return None;
    };
    let Some(value) = strip_power(value, 32) else {
        return None;
    };
    let Some(value) = strip_power(value, 16) else {
        return None;
    };
    let Some(value) = strip_power(value, 8) else {
        return None;
    };
    let Some(value) = strip_power(value, 4) else {
        return None;
    };
    let Some(value) = strip_power(value, 2) else {
        return None;
    };
    strip_power(value, 1)
}

fn decode(bits: u64) -> Option<Dyadic> {
    if bits == 0x8000_0000_0000_0000 {
        return normalize(0, 0);
    }
    if bits >= 0x7ff0_0000_0000_0000 {
        return None;
    }
    let exponent = ((bits >> 52) & 0x7ff) as u32;
    let fraction = (bits & 0x000f_ffff_ffff_ffff) as u128;
    if exponent == 0 {
        normalize(fraction, 0)
    } else {
        normalize((1 << 52) + fraction, exponent - 1)
    }
}

fn shift_left(significand: u128, amount: u32) -> Option<u128> {
    if significand == 0 {
        return Some(0);
    }
    if amount >= 128 {
        return None;
    }
    let shifted = significand << amount;
    if (shifted >> amount) != significand {
        return None;
    }
    Some(shifted)
}

fn align(left: Dyadic, right: Dyadic) -> Option<(u128, u128, u32)> {
    if left.significand == 0 {
        return Some((0, right.significand, right.exponent));
    }
    if right.significand == 0 {
        return Some((left.significand, 0, left.exponent));
    }
    if left.exponent <= right.exponent {
        let Some(shifted) = shift_left(right.significand, right.exponent - left.exponent) else {
            return None;
        };
        Some((left.significand, shifted, left.exponent))
    } else {
        let Some(shifted) = shift_left(left.significand, left.exponent - right.exponent) else {
            return None;
        };
        Some((shifted, right.significand, right.exponent))
    }
}

fn add(left: Dyadic, right: Dyadic) -> Option<Dyadic> {
    let Some((left, right, exponent)) = align(left, right) else {
        return None;
    };
    let Some(sum) = left.checked_add(right) else {
        return None;
    };
    normalize(sum, exponent)
}

fn subtract(left: Dyadic, right: Dyadic) -> Option<Dyadic> {
    let Some((left, right, exponent)) = align(left, right) else {
        return None;
    };
    let Some(difference) = left.checked_sub(right) else {
        return None;
    };
    normalize(difference, exponent)
}

fn multiply(left: Dyadic, right: Dyadic) -> Option<Dyadic> {
    let Some(significand) = left.significand.checked_mul(right.significand) else {
        return None;
    };
    let Some(exponent) = left.exponent.checked_add(right.exponent) else {
        return None;
    };
    Some(Dyadic {
        significand,
        exponent,
    })
}

fn at_most(left: Dyadic, right: Dyadic) -> bool {
    // If alignment overflows, the shifted significand exceeds every u128.
    if left.exponent <= right.exponent {
        match shift_left(right.significand, right.exponent - left.exponent) {
            Some(shifted) => left.significand <= shifted,
            None => true,
        }
    } else {
        match shift_left(left.significand, left.exponent - right.exponent) {
            Some(shifted) => shifted <= right.significand,
            None => false,
        }
    }
}

fn normalize_input(input: CutoffInput) -> Option<NormalizedInput> {
    if input.denominator == 0 || input.numerator > input.denominator {
        return None;
    }
    let Some(base) = decode(input.base_conductance) else {
        return None;
    };
    let Some(weaker) = decode(input.weaker_conductance) else {
        return None;
    };
    let Some(stronger) = decode(input.stronger_conductance) else {
        return None;
    };
    if base.significand == 0 || at_most(weaker, base) {
        return None;
    }
    if at_most(stronger, weaker) {
        return None;
    }
    let Some(stronger_upper) = decode(input.stronger_upper) else {
        return None;
    };
    let Some(weaker_lower) = decode(input.weaker_lower) else {
        return None;
    };
    if !at_most(weaker_lower, stronger_upper) {
        return None;
    }
    let Some(voltage) = decode(input.voltage) else {
        return None;
    };
    if voltage.significand == 0 {
        return None;
    }
    let Some(limit) = decode(input.limit) else {
        return None;
    };
    let Some(numerator) = normalize(input.numerator as u128, 0) else {
        return None;
    };
    let Some(denominator) = normalize(input.denominator as u128, 0) else {
        return None;
    };
    let Some(remainder) = normalize((input.denominator - input.numerator) as u128, 0) else {
        return None;
    };
    Some(NormalizedInput {
        base,
        weaker,
        stronger,
        weaker_lower,
        stronger_upper,
        voltage,
        limit,
        numerator,
        denominator,
        remainder,
    })
}

fn check_gap(input: &NormalizedInput, weighted_limit: Dyadic) -> Option<bool> {
    let Some(power_gap) = subtract(input.stronger_upper, input.weaker_lower) else {
        return None;
    };
    if power_gap.significand == 0 {
        return Some(true);
    }
    let Some(conductance_span) = subtract(input.stronger, input.weaker) else {
        return None;
    };
    let Some(baseline_term) = multiply(input.remainder, input.base) else {
        return None;
    };
    let Some(weaker_term) = multiply(input.numerator, input.weaker) else {
        return None;
    };
    let Some(weaker_mix) = add(baseline_term, weaker_term) else {
        return None;
    };
    let Some(stronger_term) = multiply(input.numerator, input.stronger) else {
        return None;
    };
    let Some(stronger_mix) = add(baseline_term, stronger_term) else {
        return None;
    };
    let Some(lhs) = multiply(power_gap, weaker_mix) else {
        return None;
    };
    let Some(lhs) = multiply(lhs, stronger_mix) else {
        return None;
    };
    let Some(rhs) = multiply(weighted_limit, conductance_span) else {
        return None;
    };
    let Some(rhs) = multiply(rhs, input.base) else {
        return None;
    };
    Some(at_most(lhs, rhs))
}

fn check_voltage(input: &NormalizedInput, weighted_limit: Dyadic) -> Option<bool> {
    let Some(voltage) = multiply(input.voltage, input.remainder) else {
        return None;
    };
    let Some(lhs) = multiply(input.base, voltage) else {
        return None;
    };
    let Some(lhs) = multiply(lhs, voltage) else {
        return None;
    };
    // The left side contains three binary64 factors and the right side one.
    // Convert the right side to the same units before comparing.
    let Some(exponent) = weighted_limit.exponent.checked_add(2148) else {
        return None;
    };
    let rhs = Dyadic {
        significand: weighted_limit.significand,
        exponent,
    };
    Some(at_most(lhs, rhs))
}

pub(super) fn check_cutoff(input: CutoffInput) -> Option<bool> {
    let Some(input) = normalize_input(input) else {
        return None;
    };
    let Some(denominator_square) = multiply(input.denominator, input.denominator) else {
        return None;
    };
    let Some(weighted_limit) = multiply(input.limit, denominator_square) else {
        return None;
    };
    let gap = check_gap(&input, weighted_limit);
    let voltage = check_voltage(&input, weighted_limit);
    match (gap, voltage) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{CutoffInput, check_cutoff};

    fn words(
        [base, weaker, stronger]: [f64; 3],
        [lower, upper]: [f64; 2],
        voltage: f64,
        limit: f64,
        [numerator, denominator]: [u32; 2],
    ) -> CutoffInput {
        CutoffInput {
            base_conductance: base.to_bits(),
            weaker_conductance: weaker.to_bits(),
            stronger_conductance: stronger.to_bits(),
            weaker_lower: lower.to_bits(),
            stronger_upper: upper.to_bits(),
            voltage: voltage.to_bits(),
            limit: limit.to_bits(),
            numerator,
            denominator,
        }
    }

    #[test]
    fn both_bounds_include_exact_ties_across_binary64_scales() {
        for scale in [
            f64::from_bits(8),
            2.0_f64.powi(-800),
            1.0,
            2.0_f64.powi(700),
            2.0_f64.powi(1021),
        ] {
            let limit = 0.25 * scale;
            for (limit, expected) in [(limit, true), (limit.next_down(), false)] {
                assert_eq!(
                    check_cutoff(words(
                        [scale, 3.0 * scale, 7.0 * scale],
                        [0.75 * scale, 0.875 * scale],
                        1.0,
                        limit,
                        [1, 2],
                    )),
                    Some(expected)
                );
            }
        }
    }

    #[test]
    fn either_sign_of_zero_can_represent_an_endpoint_or_limit() {
        for totals in [[-0.0, 0.0], [0.0, -0.0]] {
            assert_eq!(
                check_cutoff(words([1.0, 2.0, 3.0], totals, 1.0, -0.0, [1, 1])),
                Some(true)
            );
        }
    }

    #[test]
    fn invalid_binary64_words_and_ranges_refuse() {
        for limit in [-1.0, f64::NEG_INFINITY, f64::INFINITY, f64::NAN] {
            assert_eq!(
                check_cutoff(words([1.0, 2.0, 3.0], [0.0, 1.0], 1.0, limit, [1, 2])),
                None
            );
        }
        for (conductance, totals, voltage, cutoff) in [
            ([0.0, 2.0, 3.0], [0.0, 1.0], 1.0, [1, 2]),
            ([1.0, 1.0, 3.0], [0.0, 1.0], 1.0, [1, 2]),
            ([1.0, 2.0, 2.0], [0.0, 1.0], 1.0, [1, 2]),
            ([1.0, 2.0, 3.0], [1.0, 0.0], 1.0, [1, 2]),
            ([1.0, 2.0, 3.0], [0.0, 1.0], -0.0, [1, 2]),
            ([1.0, 2.0, 3.0], [0.0, 1.0], 1.0, [0, 0]),
            ([1.0, 2.0, 3.0], [0.0, 1.0], 1.0, [2, 1]),
        ] {
            assert_eq!(
                check_cutoff(words(conductance, totals, voltage, 0.0, cutoff)),
                None
            );
        }
    }

    #[test]
    fn alignment_and_product_overflow_refuse() {
        assert_eq!(
            check_cutoff(words(
                [f64::from_bits(1), 1.0, 2.0],
                [0.0, 0.5],
                1.0,
                1.0,
                [1, 2],
            )),
            None
        );
        let dense_significand = 1.0_f64.next_up();
        assert_eq!(
            check_cutoff(words(
                [dense_significand, 1.5, 2.0],
                [0.0, 0.0],
                dense_significand,
                2.0,
                [0, 1],
            )),
            None
        );
    }

    #[test]
    fn either_completed_false_bound_takes_precedence_over_overflow() {
        let dense_significand = 1.0_f64.next_up();
        assert_eq!(
            check_cutoff(words(
                [dense_significand, 1.5, 2.0],
                [0.0, 1.0],
                dense_significand,
                1.0,
                [0, 1],
            )),
            Some(false)
        );
        assert_eq!(
            check_cutoff(words(
                [f64::from_bits(1), 1.0, 2.0],
                [0.0, 0.5],
                1.0,
                0.0,
                [1, 2],
            )),
            Some(false)
        );
    }

    #[test]
    fn refused_gap_subtractions_still_allow_voltage_rejection() {
        let shunt = 2.0_f64.powi(54);
        for (conductance, totals, rejecting_limit) in [
            ([1.0, 2.0, 2.0_f64.powi(130)], [shunt, shunt + 4.0], 0.5),
            ([1.0, 1.5, 2.0], [f64::from_bits(1), 1.0], 0.0),
        ] {
            assert_eq!(
                check_cutoff(words(conductance, totals, 1.0, rejecting_limit, [0, 1])),
                Some(false)
            );
            assert_eq!(
                check_cutoff(words(conductance, totals, 1.0, 1.0, [0, 1])),
                None
            );
        }
    }

    #[test]
    fn zero_power_gap_certifies_with_a_wide_conductance_span() {
        let shunt = 2.0_f64.powi(54);
        assert_eq!(
            check_cutoff(words(
                [1.0, 2.0, 2.0_f64.powi(130)],
                [shunt, shunt],
                1.0,
                1.0,
                [0, 1],
            )),
            Some(true)
        );
    }
}
