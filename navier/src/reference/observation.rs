//! Exact threshold comparisons for endpoint windows.
//!
//! A comparison grants no source association or installation authority.

use super::Register;
use crate::binary64::Finite;
use std::cmp::Ordering;

pub(crate) mod probe;
pub(crate) mod upper;

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum ThresholdError {
    #[error("the observation threshold must be finite")]
    Nonfinite,
}

/// A signed finite binary64 threshold, retaining its word including signed zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Threshold {
    bits: u64,
    decoded: Finite,
}

impl Threshold {
    pub fn from_bits(bits: u64) -> Result<Self, ThresholdError> {
        match Finite::from_bits(bits) {
            Some(decoded) => Ok(Self { bits, decoded }),
            None => Err(ThresholdError::Nonfinite),
        }
    }

    pub fn to_bits(self) -> u64 {
        self.bits
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ThresholdDecision {
    /// Every value in the window is strictly below the threshold.
    Below,
    /// Every value in the window is at least the threshold, including equality.
    AtOrAbove,
    /// The window cannot decide the predicate `threshold <= value`.
    Unresolved,
}

fn scaled_magnitude(value: Finite) -> Register<132> {
    let (significand, shift) = value.magnitude().parts();
    let shift = shift + 3223;
    let first = shift / 64;
    let offset = shift % 64;
    let high = if offset == 0 {
        0
    } else {
        significand >> (64 - offset)
    };
    let mut magnitude = Register { limbs: [0; 132] };
    magnitude.limbs[first] = significand << offset;
    magnitude.limbs[first + 1] = high;
    magnitude
}

/// Compares the exact window `center +/- radius * 2^-4297` to the threshold.
///
/// The radius is borrowed unchanged. All work uses fixed 132-limb registers;
/// no floating-point arithmetic, allocation or additional work credit is used.
pub(crate) fn classify(
    center: Finite,
    radius: &Register<132>,
    threshold: Threshold,
) -> ThresholdDecision {
    let mut center_magnitude = scaled_magnitude(center);
    let mut threshold_magnitude = scaled_magnitude(threshold.decoded);
    let (ordering, distance) = if center.is_negative() != threshold.decoded.is_negative() {
        // Each scaled finite magnitude is below 2^5321, so their sum fits.
        let _ = center_magnitude.overflowing_add(&threshold_magnitude);
        let ordering = if center.is_negative() {
            Ordering::Less
        } else {
            Ordering::Greater
        };
        (ordering, center_magnitude)
    } else {
        match center_magnitude.compare(&threshold_magnitude) {
            Ordering::Less => {
                threshold_magnitude.subtract(&center_magnitude);
                let ordering = if center.is_negative() {
                    Ordering::Greater
                } else {
                    Ordering::Less
                };
                (ordering, threshold_magnitude)
            }
            Ordering::Equal => (Ordering::Equal, Register::ZERO),
            Ordering::Greater => {
                center_magnitude.subtract(&threshold_magnitude);
                let ordering = if center.is_negative() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                };
                (ordering, center_magnitude)
            }
        }
    };
    match ordering {
        Ordering::Less => match radius.compare(&distance) {
            Ordering::Less => ThresholdDecision::Below,
            Ordering::Equal | Ordering::Greater => ThresholdDecision::Unresolved,
        },
        Ordering::Equal | Ordering::Greater => match radius.compare(&distance) {
            Ordering::Less | Ordering::Equal => ThresholdDecision::AtOrAbove,
            Ordering::Greater => ThresholdDecision::Unresolved,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::{BigInt, BigUint};
    use proptest::prelude::*;

    const SIGN: u64 = 1_u64 << 63;
    const INFINITY: u64 = 0x7ff0_0000_0000_0000;
    const MAX_FINITE: u64 = INFINITY - 1;

    // Independent IEEE-754 decoder directly onto the 2^-4297 lattice.
    // It does not use Finite, its parts, or native floating-point arithmetic.
    fn decoded_integer(word: u64) -> BigInt {
        let exponent = ((word >> 52) & 0x7ff) as i32;
        assert_ne!(exponent, 0x7ff);
        let fraction = word & ((1_u64 << 52) - 1);
        let (significand, exponent) = if exponent == 0 {
            (fraction, -1074)
        } else {
            ((1_u64 << 52) | fraction, exponent - 1075)
        };
        let magnitude = BigInt::from(significand) << (exponent + 4297) as usize;
        if word & SIGN == 0 {
            magnitude
        } else {
            -magnitude
        }
    }

    fn integer(radius: &Register<132>) -> BigInt {
        let bytes: Vec<_> = radius
            .limbs()
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect();
        BigInt::from(BigUint::from_bytes_le(&bytes))
    }

    fn register(value: &BigInt) -> Register<132> {
        assert!(value >= &BigInt::from(0));
        let (_, bytes) = value.to_bytes_le();
        assert!(bytes.len() <= 132 * 8);
        let mut limbs = [0; 132];
        for (index, byte) in bytes.iter().enumerate() {
            limbs[index / 8] |= u64::from(*byte) << (8 * (index % 8));
        }
        Register::from_limbs(limbs)
    }

    fn distance(center: u64, threshold: u64) -> BigInt {
        let difference = decoded_integer(center) - decoded_integer(threshold);
        if difference < BigInt::from(0) {
            -difference
        } else {
            difference
        }
    }

    fn oracle(center: u64, radius: &Register<132>, threshold: u64) -> ThresholdDecision {
        let center = decoded_integer(center);
        let threshold = decoded_integer(threshold);
        let radius = integer(radius);
        let lower = &center - &radius;
        let upper = &center + &radius;
        if upper < threshold {
            ThresholdDecision::Below
        } else if threshold <= lower {
            ThresholdDecision::AtOrAbove
        } else {
            ThresholdDecision::Unresolved
        }
    }

    fn assert_decision(
        center: u64,
        radius: &Register<132>,
        threshold: u64,
        expected: ThresholdDecision,
    ) {
        let retained = radius.clone();
        let result = classify(
            Finite::from_bits(center).unwrap(),
            radius,
            Threshold::from_bits(threshold).unwrap(),
        );
        assert_eq!(result, expected);
        assert_eq!(result, oracle(center, radius, threshold));
        assert_eq!(radius, &retained);
    }

    #[test]
    fn lower_endpoint_equality_is_at_or_above() {
        let radius = register(&decoded_integer(1.0_f64.to_bits()));
        assert_decision(
            2.0_f64.to_bits(),
            &radius,
            1.0_f64.to_bits(),
            ThresholdDecision::AtOrAbove,
        );
    }

    #[test]
    fn upper_endpoint_equality_remains_unresolved() {
        let radius = decoded_integer(1.0_f64.to_bits());
        assert_decision(
            1.0_f64.to_bits(),
            &register(&radius),
            2.0_f64.to_bits(),
            ThresholdDecision::Unresolved,
        );
        assert_decision(
            1.0_f64.to_bits(),
            &register(&(radius - BigInt::from(1))),
            2.0_f64.to_bits(),
            ThresholdDecision::Below,
        );
    }

    #[test]
    fn exact_zero_radius_decides_both_orders_and_equality() {
        for (center, threshold, expected) in [
            (1.0_f64, 2.0_f64, ThresholdDecision::Below),
            (2.0_f64, 1.0_f64, ThresholdDecision::AtOrAbove),
            (1.0_f64, 1.0_f64, ThresholdDecision::AtOrAbove),
            (-2.0_f64, -1.0_f64, ThresholdDecision::Below),
            (-1.0_f64, -2.0_f64, ThresholdDecision::AtOrAbove),
        ] {
            assert_decision(
                center.to_bits(),
                &Register::ZERO,
                threshold.to_bits(),
                expected,
            );
        }
    }

    #[test]
    fn signed_zeros_retain_words_and_compare_as_zero() {
        let positive = Threshold::from_bits(0).unwrap();
        let negative = Threshold::from_bits(SIGN).unwrap();
        assert_eq!(positive.to_bits(), 0);
        assert_eq!(negative.to_bits(), SIGN);
        assert_ne!(positive, negative);
        let one_unit = Register::from_limbs(std::array::from_fn(|cell| u64::from(cell == 0)));
        for center in [0, SIGN] {
            for threshold in [0, SIGN] {
                assert_decision(
                    center,
                    &Register::ZERO,
                    threshold,
                    ThresholdDecision::AtOrAbove,
                );
                assert_decision(center, &one_unit, threshold, ThresholdDecision::Unresolved);
            }
        }
    }

    #[test]
    fn subnormal_windows_keep_one_lattice_unit_of_separation() {
        let separation = decoded_integer(1);
        for (radius, expected) in [
            (&separation - BigInt::from(1), ThresholdDecision::Below),
            (separation.clone(), ThresholdDecision::Unresolved),
            (&separation + BigInt::from(1), ThresholdDecision::Unresolved),
        ] {
            assert_decision(0, &register(&radius), 1, expected);
        }
        assert_decision(
            1,
            &register(&separation),
            SIGN,
            ThresholdDecision::AtOrAbove,
        );
        assert_decision(
            SIGN | 1,
            &register(&separation),
            0,
            ThresholdDecision::Unresolved,
        );
        assert_decision(SIGN | 1, &Register::ZERO, SIGN, ThresholdDecision::Below);
    }

    #[test]
    fn opposite_sign_and_extreme_finite_thresholds_remain_exact() {
        for (low, high) in [
            ((-2.0_f64).to_bits(), 1.0_f64.to_bits()),
            (SIGN | MAX_FINITE, MAX_FINITE),
            (SIGN | MAX_FINITE, SIGN | 1),
            (1, MAX_FINITE),
        ] {
            let separation = distance(low, high);
            assert_decision(
                low,
                &register(&(&separation - BigInt::from(1))),
                high,
                ThresholdDecision::Below,
            );
            assert_decision(
                low,
                &register(&separation),
                high,
                ThresholdDecision::Unresolved,
            );
            assert_decision(
                high,
                &register(&separation),
                low,
                ThresholdDecision::AtOrAbove,
            );
            assert_decision(
                high,
                &register(&(&separation + BigInt::from(1))),
                low,
                ThresholdDecision::Unresolved,
            );
        }
    }

    #[test]
    fn nonfinite_thresholds_are_rejected() {
        for magnitude in [INFINITY, INFINITY | 1, INFINITY | (1 << 51), SIGN - 1] {
            for sign in [0, SIGN] {
                assert_eq!(
                    Threshold::from_bits(sign | magnitude),
                    Err(ThresholdError::Nonfinite),
                );
            }
        }
    }

    #[test]
    fn huge_radius_covers_both_extreme_thresholds() {
        let radius = Register::from_limbs([u64::MAX; 132]);
        for center in [0, SIGN | MAX_FINITE, MAX_FINITE] {
            for threshold in [SIGN | MAX_FINITE, MAX_FINITE] {
                assert_decision(center, &radius, threshold, ThresholdDecision::Unresolved);
            }
        }
    }

    fn finite_word() -> impl Strategy<Value = u64> {
        prop_oneof![
            2 => prop::sample::select(vec![
                0, SIGN, 1, SIGN | 1, (1 << 52) - 1, SIGN | ((1 << 52) - 1),
                1 << 52, SIGN | (1 << 52), MAX_FINITE, SIGN | MAX_FINITE,
            ]),
            2 => (any::<bool>(), 0_u64..(1_u64 << 52)).prop_map(|(negative, magnitude)| {
                magnitude | if negative { SIGN } else { 0 }
            }),
            6 => (any::<bool>(), 0_u64..INFINITY).prop_map(|(negative, magnitude)| {
                magnitude | if negative { SIGN } else { 0 }
            }),
        ]
    }

    fn finite_pair() -> impl Strategy<Value = (u64, u64)> {
        prop_oneof![
            4 => (finite_word(), finite_word()),
            1 => finite_word().prop_map(|word| (word, word)),
            1 => finite_word().prop_map(|word| (word, word ^ SIGN)),
            2 => (finite_word(), any::<bool>()).prop_map(|(word, reverse)| {
                let magnitude = word & !SIGN;
                let adjacent = if magnitude == MAX_FINITE {
                    magnitude - 1
                } else {
                    magnitude + 1
                } | (word & SIGN);
                if reverse { (adjacent, word) } else { (word, adjacent) }
            }),
        ]
    }

    proptest! {
        #[test]
        fn threshold_admission_retains_every_finite_word(word in any::<u64>()) {
            let finite = ((word >> 52) & 0x7ff) != 0x7ff;
            match Threshold::from_bits(word) {
                Ok(threshold) => {
                    prop_assert!(finite);
                    prop_assert_eq!(threshold.to_bits(), word);
                }
                Err(error) => {
                    prop_assert!(!finite);
                    prop_assert_eq!(error, ThresholdError::Nonfinite);
                }
            }
        }

        #[test]
        fn radii_at_and_around_exact_distance_match_direct_interval_oracle(
            (center, threshold) in finite_pair(),
        ) {
            let separation = distance(center, threshold);
            let below = if separation == BigInt::from(0) {
                BigInt::from(0)
            } else {
                &separation - BigInt::from(1)
            };
            for radius in [below, separation.clone(), &separation + BigInt::from(1)] {
                let radius = register(&radius);
                let retained = radius.clone();
                let decision = classify(
                    Finite::from_bits(center).unwrap(),
                    &radius,
                    Threshold::from_bits(threshold).unwrap(),
                );
                prop_assert_eq!(decision, oracle(center, &radius, threshold));
                prop_assert_eq!(radius, retained);
            }
        }

        #[test]
        fn arbitrary_full_width_radii_match_direct_interval_oracle(
            (center, threshold) in finite_pair(),
            limbs in prop::collection::vec(any::<u64>(), 132),
        ) {
            let radius = Register::from_limbs(limbs.try_into().unwrap());
            let retained = radius.clone();
            let decision = classify(
                Finite::from_bits(center).unwrap(),
                &radius,
                Threshold::from_bits(threshold).unwrap(),
            );
            prop_assert_eq!(decision, oracle(center, &radius, threshold));
            prop_assert_eq!(radius, retained);
        }
    }
}
