//! Finite nonnegative bounds computed with fixed-width integer arithmetic.

use crate::binary64::{Finite, Nonnegative};
use crate::reference::Register;
use crate::reference::encoding::{BinaryFormat, Sign};
use crate::reference::product::product;
use std::cmp::Ordering;

const MAX_FINITE_BITS: u64 = 0x7fef_ffff_ffff_ffff;
const PRODUCT_UNIT_SHIFT: usize = 2148;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BoundError {
    InvalidWord,
    ZeroDenominator,
    Overflow,
}

/// The least finite nonnegative binary64 word enclosing an exact result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct UpperBound {
    bits: u64,
}

impl UpperBound {
    pub(crate) const ZERO: Self = Self { bits: 0 };
    pub(crate) const ONE: Self = Self {
        bits: 0x3ff0_0000_0000_0000,
    };

    pub(crate) fn from_bits(bits: u64) -> Result<Self, BoundError> {
        match Nonnegative::from_bits(bits) {
            Ok(_) => Ok(Self {
                bits: bits & !(1_u64 << 63),
            }),
            Err(_) => Err(BoundError::InvalidWord),
        }
    }

    pub(crate) fn from_u64(value: u64) -> Result<Self, BoundError> {
        let mut limbs = [0; 66];
        limbs[PRODUCT_UNIT_SHIFT / 64] = value << (PRODUCT_UNIT_SHIFT % 64);
        limbs[PRODUCT_UNIT_SHIFT / 64 + 1] = value >> (64 - PRODUCT_UNIT_SHIFT % 64);
        Self::from_product_units(&Register::from_limbs(limbs))
    }

    pub(crate) fn bits(self) -> u64 {
        self.bits
    }

    pub(crate) fn min(self, other: Self) -> Self {
        if self.bits <= other.bits { self } else { other }
    }

    #[allow(clippy::should_implement_trait)] // Keep checked arithmetic concrete.
    pub(crate) fn add(self, other: Self) -> Result<Self, BoundError> {
        let mut numerator = product(self.magnitude()?, Nonnegative::ONE);
        let right = product(other.magnitude()?, Nonnegative::ONE);
        if numerator.overflowing_add(&right) {
            return Err(BoundError::Overflow);
        }
        Self::from_product_units(&numerator)
    }

    pub(crate) fn multiply(self, other: Self) -> Result<Self, BoundError> {
        Self::from_product_units(&product(self.magnitude()?, other.magnitude()?))
    }

    pub(crate) fn divide(self, positive_denominator: Self) -> Result<Self, BoundError> {
        if positive_denominator.bits == 0 {
            return Err(BoundError::ZeroDenominator);
        }
        let denominator = positive_denominator.magnitude()?;
        let numerator = product(self.magnitude()?, Nonnegative::ONE);
        let mut lower = 0;
        let mut upper = MAX_FINITE_BITS;
        let maximum = Self { bits: upper }.magnitude()?;
        if matches!(
            product(maximum, denominator).compare(&numerator),
            Ordering::Less
        ) {
            return Err(BoundError::Overflow);
        }
        // There are fewer than 2^63 finite nonnegative words.
        for _ in 0..63 {
            if lower == upper {
                break;
            }
            let middle = lower + (upper - lower) / 2;
            let candidate = Self { bits: middle }.magnitude()?;
            if matches!(
                product(candidate, denominator).compare(&numerator),
                Ordering::Less
            ) {
                lower = middle + 1;
            } else {
                upper = middle;
            }
        }
        Ok(Self { bits: upper })
    }

    pub(crate) fn sqrt(self) -> Result<Self, BoundError> {
        let numerator = product(self.magnitude()?, Nonnegative::ONE);
        let mut lower = 0;
        let mut upper = MAX_FINITE_BITS;
        let maximum = Self { bits: upper }.magnitude()?;
        if matches!(
            product(maximum, maximum).compare(&numerator),
            Ordering::Less
        ) {
            return Err(BoundError::Overflow);
        }
        for _ in 0..63 {
            if lower == upper {
                break;
            }
            let middle = lower + (upper - lower) / 2;
            let candidate = Self { bits: middle }.magnitude()?;
            if matches!(
                product(candidate, candidate).compare(&numerator),
                Ordering::Less
            ) {
                lower = middle + 1;
            } else {
                upper = middle;
            }
        }
        Ok(Self { bits: upper })
    }

    pub(crate) fn abs_difference(self, other: Self) -> Result<Self, BoundError> {
        let mut left = product(self.magnitude()?, Nonnegative::ONE);
        let mut right = product(other.magnitude()?, Nonnegative::ONE);
        match left.compare(&right) {
            Ordering::Less => {
                right.subtract(&left);
                Self::from_product_units(&right)
            }
            Ordering::Equal => Ok(Self::ZERO),
            Ordering::Greater => {
                left.subtract(&right);
                Self::from_product_units(&left)
            }
        }
    }

    /// Encloses `numerator * 2^-2148`; overflow has no finite enclosure.
    pub(crate) fn from_product_units(numerator: &Register<66>) -> Result<Self, BoundError> {
        let rounded = BinaryFormat::Binary64
            .round_product_units(Sign::Positive, numerator)
            .to_bits();
        let decoded = match Finite::from_bits(rounded) {
            Some(decoded) => decoded,
            None => return Err(BoundError::Overflow),
        };
        let represented = product(decoded.magnitude(), Nonnegative::ONE);
        if matches!(represented.compare(numerator), Ordering::Less) {
            if rounded == MAX_FINITE_BITS {
                return Err(BoundError::Overflow);
            }
            Ok(Self { bits: rounded + 1 })
        } else {
            Ok(Self { bits: rounded })
        }
    }

    fn magnitude(self) -> Result<Nonnegative, BoundError> {
        match Nonnegative::from_bits(self.bits) {
            Ok(magnitude) => Ok(magnitude),
            Err(_) => Err(BoundError::InvalidWord),
        }
    }

    /// Previous representable nonnegative bound, saturating at zero.
    pub(crate) fn predecessor(self) -> Self {
        Self {
            bits: self.bits.saturating_sub(1),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational;
    use proptest::prelude::*;

    const SIGN: u64 = 1_u64 << 63;
    const INFINITY: u64 = 0x7ff0_0000_0000_0000;
    const TWO: u64 = 0x4000_0000_0000_0000;

    // Independent IEEE-754 decoder without the runtime decoder or encoder.
    fn decoded(bits: u64) -> BigRational {
        assert_eq!(bits & SIGN, 0);
        let exponent = ((bits >> 52) & 0x7ff) as i32;
        assert_ne!(exponent, 0x7ff);
        let fraction = bits & ((1_u64 << 52) - 1);
        let (significand, exponent) = if exponent == 0 {
            (fraction, -1074)
        } else {
            ((1_u64 << 52) | fraction, exponent - 1075)
        };
        if exponent < 0 {
            BigRational::new(
                BigInt::from(significand),
                BigInt::from(1) << (-exponent) as usize,
            )
        } else {
            BigRational::from_integer(BigInt::from(significand) << exponent as usize)
        }
    }

    fn integer(numerator: &Register<66>) -> BigInt {
        let mut value = BigInt::from(0);
        for limb in numerator.limbs().iter().rev() {
            value = (value << 64_usize) + BigInt::from(*limb);
        }
        value
    }

    fn register(value: &BigInt) -> Register<66> {
        assert!(value >= &BigInt::from(0));
        let (_, bytes) = value.to_bytes_le();
        assert!(bytes.len() <= 66 * 8);
        let mut limbs = [0; 66];
        for (index, byte) in bytes.iter().enumerate() {
            limbs[index / 8] |= u64::from(*byte) << (8 * (index % 8));
        }
        Register::from_limbs(limbs)
    }

    fn units_value(numerator: &Register<66>) -> BigRational {
        BigRational::new(integer(numerator), BigInt::from(1) << 2148_usize)
    }

    fn assert_tight(actual: Result<UpperBound, BoundError>, exact: BigRational) {
        assert!(exact >= BigRational::from_integer(BigInt::from(0)));
        if exact > decoded(MAX_FINITE_BITS) {
            assert_eq!(actual, Err(BoundError::Overflow));
            return;
        }
        let upper = actual.unwrap();
        assert!(upper.bits() <= MAX_FINITE_BITS);
        assert!(
            decoded(upper.bits()) >= exact,
            "bound {:016x}",
            upper.bits()
        );
        if upper.bits() != 0 {
            assert!(
                decoded(upper.predecessor().bits()) < exact,
                "bound {:016x}",
                upper.bits()
            );
        } else {
            assert_eq!(exact, BigRational::from_integer(BigInt::from(0)));
        }
    }

    fn assert_sqrt_tight(input: UpperBound) {
        let upper = input.sqrt().unwrap();
        let value = decoded(upper.bits());
        let exact = decoded(input.bits());
        assert!(&value * &value >= exact);
        if upper.bits() != 0 {
            let predecessor = decoded(upper.predecessor().bits());
            assert!(&predecessor * &predecessor < exact);
        } else {
            assert_eq!(exact, BigRational::from_integer(BigInt::from(0)));
        }
    }

    fn upper(bits: u64) -> UpperBound {
        UpperBound::from_bits(bits).unwrap()
    }

    #[test]
    fn signed_zero_is_canonical_and_invalid_words_are_refused() {
        assert_eq!(UpperBound::from_bits(SIGN), Ok(UpperBound::ZERO));
        assert_eq!(UpperBound::from_bits(0), Ok(UpperBound::ZERO));
        assert_eq!(UpperBound::ZERO.bits(), 0);
        assert_eq!(UpperBound::ONE.bits(), 0x3ff0_0000_0000_0000);
        for bits in [
            SIGN | 1,
            SIGN | UpperBound::ONE.bits(),
            SIGN | MAX_FINITE_BITS,
            INFINITY,
            SIGN | INFINITY,
            INFINITY | 1,
            INFINITY | (1_u64 << 51),
            u64::MAX,
        ] {
            assert_eq!(UpperBound::from_bits(bits), Err(BoundError::InvalidWord));
        }
    }

    #[test]
    fn predecessor_preserves_admission_at_representational_boundaries() {
        assert_eq!(UpperBound::ZERO.predecessor(), UpperBound::ZERO);
        assert_eq!(upper(1).predecessor(), UpperBound::ZERO);
        for bits in [
            1,
            (1_u64 << 52) - 1,
            1_u64 << 52,
            UpperBound::ONE.bits(),
            TWO,
            MAX_FINITE_BITS,
        ] {
            let value = upper(bits);
            let predecessor = value.predecessor();
            assert_eq!(UpperBound::from_bits(predecessor.bits()), Ok(predecessor));
            assert!(decoded(predecessor.bits()) < decoded(value.bits()));
            assert_eq!(predecessor.bits() + 1, value.bits());
        }
    }

    #[test]
    fn zero_one_and_extreme_identity_operations_are_exact() {
        for bits in [0, 1, (1_u64 << 52) - 1, 1_u64 << 52, TWO, MAX_FINITE_BITS] {
            let value = upper(bits);
            assert_eq!(value.add(UpperBound::ZERO), Ok(value));
            assert_eq!(value.multiply(UpperBound::ONE), Ok(value));
            assert_eq!(value.multiply(UpperBound::ZERO), Ok(UpperBound::ZERO));
            assert_eq!(value.divide(UpperBound::ONE), Ok(value));
            assert_eq!(value.abs_difference(UpperBound::ZERO), Ok(value));
            assert_eq!(value.abs_difference(value), Ok(UpperBound::ZERO));
            assert_eq!(value.min(UpperBound::ZERO), UpperBound::ZERO);
        }
    }

    #[test]
    fn nearest_even_is_corrected_on_both_sides_of_a_midpoint() {
        let half_ulp = upper(0x3ca0_0000_0000_0000);
        assert_eq!(
            UpperBound::ONE.add(half_ulp),
            Ok(upper(UpperBound::ONE.bits() + 1))
        );
        assert_eq!(
            upper(UpperBound::ONE.bits() + 1).add(half_ulp),
            Ok(upper(UpperBound::ONE.bits() + 2)),
        );
        let adjacent = upper(UpperBound::ONE.bits() + 1);
        assert_eq!(
            adjacent.multiply(adjacent),
            Ok(upper(UpperBound::ONE.bits() + 3))
        );
        assert_tight(
            adjacent.multiply(adjacent),
            decoded(adjacent.bits()) * decoded(adjacent.bits()),
        );
    }

    #[test]
    fn subnormal_underflow_rounds_to_the_first_enclosing_word() {
        let smallest = upper(1);
        assert_eq!(smallest.multiply(smallest), Ok(smallest));
        assert_eq!(smallest.divide(upper(TWO)), Ok(smallest));
        assert_eq!(
            UpperBound::ONE.add(smallest),
            Ok(upper(UpperBound::ONE.bits() + 1))
        );
        let unit = register(&BigInt::from(1));
        assert_eq!(UpperBound::from_product_units(&unit), Ok(smallest));
        assert_tight(UpperBound::from_product_units(&unit), units_value(&unit));
        let half = register(&(BigInt::from(1) << 1073_usize));
        assert_eq!(UpperBound::from_product_units(&half), Ok(smallest));
        assert_tight(UpperBound::from_product_units(&half), units_value(&half));
        assert_eq!(
            upper((1_u64 << 52) - 1).add(smallest),
            Ok(upper(1_u64 << 52))
        );
    }

    #[test]
    fn integer_admission_rounds_up_past_the_exact_precision_limit() {
        for value in [
            0,
            1,
            (1_u64 << 53) - 1,
            1_u64 << 53,
            (1_u64 << 53) + 1,
            u64::MAX,
        ] {
            assert_tight(
                UpperBound::from_u64(value),
                BigRational::from_integer(BigInt::from(value)),
            );
        }
        assert_eq!(
            UpperBound::from_u64((1_u64 << 53) + 1).unwrap().bits(),
            0x4340_0000_0000_0001
        );
        assert_eq!(
            UpperBound::from_u64(u64::MAX).unwrap().bits(),
            0x43f0_0000_0000_0000
        );
    }

    #[test]
    fn overflow_refuses_exact_values_even_when_nearest_rounding_is_finite() {
        let maximum = upper(MAX_FINITE_BITS);
        assert_eq!(maximum.add(upper(1)), Err(BoundError::Overflow));
        assert_eq!(maximum.multiply(upper(TWO)), Err(BoundError::Overflow));
        assert_eq!(
            maximum.divide(upper(0x3fe0_0000_0000_0000)),
            Err(BoundError::Overflow)
        );
        assert_eq!(maximum.divide(upper(1)), Err(BoundError::Overflow));
        let scale = BigRational::from_integer(BigInt::from(1) << 2148_usize);
        let just_above =
            register(&((decoded(MAX_FINITE_BITS) * scale).to_integer() + BigInt::from(1)));
        assert_eq!(
            UpperBound::from_product_units(&just_above),
            Err(BoundError::Overflow)
        );
        let huge = Register::from_limbs([u64::MAX; 66]);
        assert_eq!(
            UpperBound::from_product_units(&huge),
            Err(BoundError::Overflow)
        );
    }

    #[test]
    fn zero_denominators_are_refused_including_zero_over_zero() {
        assert_eq!(
            UpperBound::ZERO.divide(UpperBound::ZERO),
            Err(BoundError::ZeroDenominator)
        );
        assert_eq!(
            UpperBound::ONE.divide(UpperBound::ZERO),
            Err(BoundError::ZeroDenominator)
        );
        assert_eq!(UpperBound::ZERO.divide(upper(1)), Ok(UpperBound::ZERO));
    }

    #[test]
    fn square_roots_are_tight_at_zero_subnormals_squares_and_maximum() {
        for bits in [
            0,
            1,
            (1_u64 << 52) - 1,
            1_u64 << 52,
            UpperBound::ONE.bits(),
            TWO,
            0x4010_0000_0000_0000,
            MAX_FINITE_BITS,
        ] {
            assert_sqrt_tight(upper(bits));
        }
        assert_eq!(UpperBound::ZERO.sqrt(), Ok(UpperBound::ZERO));
        assert_eq!(UpperBound::ONE.sqrt(), Ok(UpperBound::ONE));
        assert_eq!(upper(0x4010_0000_0000_0000).sqrt(), Ok(upper(TWO)));
    }

    fn finite_word() -> impl Strategy<Value = u64> {
        prop_oneof![
            3 => prop::sample::select(vec![
                0, 1, (1_u64 << 52) - 1, 1_u64 << 52,
                UpperBound::ONE.bits() - 1, UpperBound::ONE.bits(),
                UpperBound::ONE.bits() + 1, TWO, MAX_FINITE_BITS,
            ]),
            2 => 0_u64..(1_u64 << 52),
            5 => 0_u64..INFINITY,
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig {
            cases: 128,
            failure_persistence: None,
            ..ProptestConfig::default()
        })]

        #[test]
        fn admission_matches_the_unsigned_finite_word_domain(bits in any::<u64>()) {
            let magnitude = bits & !SIGN;
            let admitted = magnitude < INFINITY && (bits & SIGN == 0 || magnitude == 0);
            match UpperBound::from_bits(bits) {
                Ok(value) => {
                    prop_assert!(admitted);
                    prop_assert_eq!(value.bits(), magnitude);
                }
                Err(error) => {
                    prop_assert!(!admitted);
                    prop_assert_eq!(error, BoundError::InvalidWord);
                }
            }
        }

        #[test]
        fn integer_bounds_enclose_exact_u64_and_have_no_lower_enclosure(value in any::<u64>()) {
            assert_tight(UpperBound::from_u64(value), BigRational::from_integer(BigInt::from(value)));
        }

        #[test]
        fn arithmetic_encloses_exact_rationals_and_predecessors_fail(
            left_bits in finite_word(), right_bits in finite_word(),
        ) {
            let left = upper(left_bits);
            let right = upper(right_bits);
            let a = decoded(left_bits);
            let b = decoded(right_bits);
            assert_tight(left.add(right), &a + &b);
            assert_tight(left.multiply(right), &a * &b);
            let difference = if a < b { &b - &a } else { &a - &b };
            assert_tight(left.abs_difference(right), difference);
            if right_bits == 0 {
                prop_assert_eq!(left.divide(right), Err(BoundError::ZeroDenominator));
            } else {
                assert_tight(left.divide(right), &a / &b);
            }
            prop_assert_eq!(left.min(right).bits(), left_bits.min(right_bits));
        }

        #[test]
        fn square_roots_enclose_by_exact_squaring_and_predecessors_fail(bits in finite_word()) {
            assert_sqrt_tight(upper(bits));
        }

        #[test]
        fn product_units_on_either_side_of_representable_values_are_tight(bits in finite_word()) {
            let scale = BigRational::from_integer(BigInt::from(1) << 2148_usize);
            let center = (decoded(bits) * scale).to_integer();
            for offset in [-1, 0, 1] {
                let value = &center + BigInt::from(offset);
                if value < BigInt::from(0) {
                    continue;
                }
                let numerator = register(&value);
                let retained = numerator.clone();
                assert_tight(UpperBound::from_product_units(&numerator), units_value(&numerator));
                prop_assert_eq!(numerator, retained);
            }
        }

        #[test]
        fn full_width_product_units_are_enclosed_or_refused(
            limbs in prop::collection::vec(any::<u64>(), 66),
        ) {
            let numerator = Register::from_limbs(limbs.try_into().unwrap());
            let retained = numerator.clone();
            assert_tight(UpperBound::from_product_units(&numerator), units_value(&numerator));
            prop_assert_eq!(numerator, retained);
        }
    }
}
