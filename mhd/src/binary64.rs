use num_bigint::{BigInt, BigUint, Sign};

/// Every finite binary64 word is an integer multiple of 2^-1074.
pub(crate) fn units(value: f64) -> BigInt {
    debug_assert!(value.is_finite());
    let bits = value.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    let fraction = bits & ((1_u64 << 52) - 1);
    let mantissa = if exponent == 0 {
        fraction
    } else {
        fraction | (1_u64 << 52)
    };
    let magnitude = BigInt::from(mantissa) << exponent.saturating_sub(1);
    if value.is_sign_negative() {
        -magnitude
    } else {
        magnitude
    }
}

/// Round (numerator / denominator) × 2^exponent once, to nearest, ties to even.
/// The denominator is positive. Exact cancellation yields +0; nonzero values
/// preserve their sign when rounded to zero or infinity.
pub(crate) fn nearest(numerator: BigInt, denominator: &BigUint, exponent: i64) -> f64 {
    debug_assert!(denominator.bits() > 0);
    if numerator.sign() == Sign::NoSign {
        return 0.0;
    }
    let magnitude = numerator.magnitude();
    let leading = magnitude.bits() as i64 - denominator.bits() as i64;
    let below = if leading >= 0 {
        magnitude < &(denominator << leading as usize)
    } else {
        &(magnitude << (-leading) as usize) < denominator
    };
    let top = leading - i64::from(below) + exponent;
    let magnitude_word = if top > 1023 {
        f64::INFINITY
    } else if top < -1075 {
        0.0
    } else {
        // Divide in units of the target spacing. Including the remainder in
        // the halfway test handles non-dyadic mass division and subnormal ties.
        let spacing = (-1074).max(top - 52);
        let shift = exponent - spacing;
        let (scaled, divisor) = if shift >= 0 {
            (magnitude << shift as usize, denominator.clone())
        } else {
            (magnitude.clone(), denominator << (-shift) as usize)
        };
        let quotient = &scaled / &divisor;
        let twice_remainder = (scaled - &quotient * &divisor) << 1_usize;
        let count = u64::try_from(quotient).expect("at most 53 bits");
        let increment =
            twice_remainder > divisor || (twice_remainder == divisor && !count.is_multiple_of(2));
        // The hidden normal bit is in count; an increment may carry into the exponent.
        f64::from_bits(((spacing + 1074) as u64) * (1_u64 << 52) + count + u64::from(increment))
    };
    if numerator.sign() == Sign::Minus {
        -magnitude_word
    } else {
        magnitude_word
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn nearest_handles_signed_ties_and_carry_at_the_range_limits() {
        let q = f64::from_bits(1);
        let one = BigUint::from(1_u8);
        for (coefficient, exponent, expected) in [
            (1_u64, -1075, 0.0),
            (3, -1075, 2.0 * q),
            ((1 << 53) - 1, -1075, f64::MIN_POSITIVE),
            ((1 << 53) + 1, -53, 1.0),
            ((1 << 53) + 3, -53, 1.0_f64.next_up().next_up()),
            ((1 << 55) - 3, 969, f64::MAX),
            ((1 << 54) - 1, 970, f64::INFINITY),
        ] {
            let n = BigInt::from(coefficient);
            assert_eq!(
                nearest(n.clone(), &one, exponent).to_bits(),
                expected.to_bits()
            );
            assert_eq!(nearest(-n, &one, exponent).to_bits(), (-expected).to_bits());
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]
        #[test]
        fn projection_of_a_ratio_of_binary64_words_agrees_with_division(
            numerator_bits in 1..f64::INFINITY.to_bits(),
            denominator_bits in 1..f64::INFINITY.to_bits(),
            negative in any::<bool>(),
        ) {
            let x = f64::from_bits(numerator_bits | (u64::from(negative) << 63));
            let y = f64::from_bits(denominator_bits);
            prop_assert_eq!(nearest(units(x), units(y).magnitude(), 0).to_bits(), (x/y).to_bits());
        }
    }
}
