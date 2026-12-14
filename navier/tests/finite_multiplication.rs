use navier::reference::operations::FiniteBinary64;
use proptest::prelude::*;

fn multiply(left: u64, right: u64) -> u64 {
    FiniteBinary64::from_bits(left)
        .unwrap()
        .multiply(FiniteBinary64::from_bits(right).unwrap())
}

#[test]
fn nonfinite_words_have_no_finite_operand() {
    for sign in [0, 1_u64 << 63] {
        for fraction in [0, 1, 1 << 51, (1_u64 << 52) - 1] {
            assert!(FiniteBinary64::from_bits(sign | 0x7ff0_0000_0000_0000 | fraction).is_none());
        }
    }
}

#[test]
fn zero_products_keep_the_xor_sign() {
    for left_sign in [0, 1_u64 << 63] {
        for right_sign in [0, 1_u64 << 63] {
            for right in [0, 1, 0x3ff0_0000_0000_0000, 0x7fef_ffff_ffff_ffff] {
                let expected = left_sign ^ right_sign;
                assert_eq!(multiply(left_sign, right_sign | right), expected);
                assert_eq!(multiply(right_sign | right, left_sign), expected);
            }
        }
    }
}

#[test]
fn products_cover_midpoints_subnormal_transition_and_overflow() {
    for (left, right, expected) in [
        (1, 0x3fe0_0000_0000_0000, 0),
        (3, 0x3fe0_0000_0000_0000, 2),
        (
            0x0010_0000_0000_0000,
            0x3fef_ffff_ffff_ffff,
            0x0010_0000_0000_0000,
        ),
        (
            0x0010_0000_0000_0000,
            0x3fe0_0000_0000_0000,
            0x0008_0000_0000_0000,
        ),
        (
            0x0008_0000_0000_0000,
            0x4000_0000_0000_0000,
            0x0010_0000_0000_0000,
        ),
        (
            0x3ff0_0000_0000_0001,
            0x3ff8_0000_0000_0000,
            0x3ff8_0000_0000_0002,
        ),
        (
            0x3ff0_0000_0000_0003,
            0x3ff8_0000_0000_0000,
            0x3ff8_0000_0000_0004,
        ),
        (
            0x7fef_ffff_ffff_ffff,
            0x3ff0_0000_0000_0000,
            0x7fef_ffff_ffff_ffff,
        ),
        (
            0x7fef_ffff_ffff_ffff,
            0x3ff0_0000_0000_0001,
            0x7ff0_0000_0000_0000,
        ),
        (
            0x7fef_ffff_ffff_ffff,
            0x7fef_ffff_ffff_ffff,
            0x7ff0_0000_0000_0000,
        ),
    ] {
        for left_sign in [0, 1_u64 << 63] {
            for right_sign in [0, 1_u64 << 63] {
                let word = expected | (left_sign ^ right_sign);
                assert_eq!(multiply(left | left_sign, right | right_sign), word);
                assert_eq!(multiply(right | right_sign, left | left_sign), word);
            }
        }
    }
}

#[test]
fn a_rounded_output_requires_finite_readmission_before_the_next_operation() {
    let one = FiniteBinary64::from_bits(1.0_f64.to_bits()).unwrap();
    let small = FiniteBinary64::from_bits(1).unwrap();
    assert_eq!(FiniteBinary64::from_bits(small.multiply(one)), Some(small));
    let large = FiniteBinary64::from_bits(f64::MAX.to_bits()).unwrap();
    assert_eq!(FiniteBinary64::from_bits(large.multiply(large)), None);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn finite_admission_retains_every_original_bit(word in any::<u64>()) {
        match FiniteBinary64::from_bits(word) {
            Some(value) => {
                prop_assert!(f64::from_bits(word).is_finite());
                prop_assert_eq!(value.to_bits(), word);
            }
            None => prop_assert!(!f64::from_bits(word).is_finite()),
        }
    }

    #[test]
    fn exact_products_round_to_the_native_word(
        left in any::<u64>().prop_filter("finite operand", |word| f64::from_bits(*word).is_finite()),
        right in any::<u64>().prop_filter("finite operand", |word| f64::from_bits(*word).is_finite()),
    ) {
        let actual = multiply(left, right);
        prop_assert_eq!(actual, (f64::from_bits(left) * f64::from_bits(right)).to_bits());
        prop_assert!(!f64::from_bits(actual).is_nan());
        prop_assert_eq!(actual, multiply(right, left));
    }
}
