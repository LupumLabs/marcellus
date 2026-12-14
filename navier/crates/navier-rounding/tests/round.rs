//! Range classification and independent rational comparison.
use navier_rounding::{Divisor, RangeRefusal};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::ToPrimitive;
use proptest::prelude::*;

fn round(n: i64, d: u64, exponent: i64) -> Result<f64, RangeRefusal> {
    Divisor::new(&BigUint::from(d))
        .unwrap()
        .round(&BigInt::from(n), exponent)
}

#[test]
fn exact_zero_is_distinct_from_signed_underflow() {
    assert!(Divisor::new(&BigUint::ZERO).is_none());
    assert_eq!(round(0, 1, i64::MAX).unwrap().to_bits(), 0);
    for n in [-1, 1] {
        for exponent in [i64::MIN, -1076, -1075] {
            let loss = round(n, 1, exponent).unwrap_err();
            assert_eq!(loss, RangeRefusal::RoundedZero { negative: n < 0 });
            assert_eq!(
                loss.ieee_word().to_bits(),
                (0.0_f64.copysign(n as f64)).to_bits()
            );
        }
    }
}

#[test]
fn halfway_rounds_to_even_across_binades() {
    assert_eq!(round(3, 1, -1075), Ok(f64::from_bits(2)));
    assert_eq!(round(5, 1, -1075), Ok(f64::from_bits(2)));
    assert_eq!(round((1 << 53) - 1, 1, -1075), Ok(f64::MIN_POSITIVE));
    assert_eq!(round((1 << 54) - 1, 1, -53), Ok(2.0));
    assert_eq!(round((1 << 53) + 1, 1, -53), Ok(1.0));
    assert_eq!(
        round((1 << 53) + 3, 1, -53),
        Ok(1.0_f64.next_up().next_up())
    );
}

#[test]
fn rounding_carry_reaches_infinity_before_the_next_power_of_two() {
    assert_eq!(round((1 << 54) - 2, 1, 970), Ok(f64::MAX));
    for sign in [-1, 1] {
        for (n, e) in [((1 << 54) - 1, 970), (1, 1024), (1, i64::MAX)] {
            let loss = round(n * sign, 1, e).unwrap_err();
            assert_eq!(loss, RangeRefusal::Overflow { negative: sign < 0 });
            assert_eq!(loss.ieee_word(), f64::INFINITY.copysign(sign as f64));
        }
    }
}

proptest! {
    #[test]
    fn unreduced_ratios_match_reference(
        n in any::<i128>(), d in 1_u128..=u128::MAX,
        exponent in -1150_i64..1100, common in 1_u64..=u64::MAX,
        extra in 0_u32..4096, large_numerator in any::<bool>(),
    ) {
        let numerator = BigInt::from(n) * common;
        let denominator = BigUint::from(d) * common;
        let (a, b, e) = if large_numerator {
            (numerator << extra, denominator, exponent - i64::from(extra))
        } else {
            (numerator, denominator << extra, exponent + i64::from(extra))
        };
        let actual = Divisor::new(&b).unwrap().round(&a, e)
            .unwrap_or_else(RangeRefusal::ieee_word);
        let expected = BigRational::new_raw(
            BigInt::from(n) << exponent.max(0) as u64,
            BigInt::from(d) << (-exponent).max(0) as u64,
        ).to_f64().unwrap();
        prop_assert_eq!(actual.to_bits(), expected.to_bits());
    }
}
