use navier::reference::operations::FiniteBinary64;
use proptest::prelude::*;

fn operand(word: u64) -> FiniteBinary64 {
    FiniteBinary64::from_bits(word).unwrap()
}

#[test]
fn zeros_and_exact_cancellation_preserve_the_operation_rule() {
    let sign = 1_u64 << 63;
    for left in [0, sign] {
        for right in [0, sign] {
            assert_eq!(operand(left).add(operand(right)), left & right);
            assert_eq!(
                operand(left).subtract(operand(right)),
                left & (right ^ sign)
            );
        }
    }
    for magnitude in [
        1,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        1.0_f64.to_bits(),
        f64::MAX.to_bits(),
    ] {
        for negative in [0, sign] {
            let word = magnitude | negative;
            assert_eq!(operand(word).subtract(operand(word)), 0);
            assert_eq!(operand(word).add(operand(word ^ sign)), 0);
        }
    }
}

#[test]
fn midpoint_parities_exponent_gaps_and_overflow_round_once() {
    for (left, right, expected) in [
        (
            1.0_f64.to_bits(),
            (2.0_f64).powi(-53).to_bits(),
            1.0_f64.to_bits(),
        ),
        (
            0x3ff0_0000_0000_0001,
            (2.0_f64).powi(-53).to_bits(),
            0x3ff0_0000_0000_0002,
        ),
        (1.0_f64.to_bits(), 1, 1.0_f64.to_bits()),
        (0x000f_ffff_ffff_ffff, 1, 0x0010_0000_0000_0000),
        (
            0x3fef_ffff_ffff_ffff,
            (2.0_f64).powi(-54).to_bits(),
            1.0_f64.to_bits(),
        ),
        (
            f64::MAX.to_bits(),
            (2.0_f64).powi(970).to_bits(),
            f64::INFINITY.to_bits(),
        ),
        (
            f64::MAX.to_bits(),
            (2.0_f64).powi(969).to_bits(),
            f64::MAX.to_bits(),
        ),
        (
            f64::MAX.to_bits(),
            f64::MAX.to_bits(),
            f64::INFINITY.to_bits(),
        ),
    ] {
        for sign in [0, 1_u64 << 63] {
            let a = operand(left | sign);
            let b = operand(right | sign);
            assert_eq!(a.add(b), expected | sign);
            assert_eq!(b.add(a), expected | sign);
            assert_eq!(
                a.subtract(operand(right | (sign ^ (1_u64 << 63)))),
                expected | sign
            );
        }
    }
}

#[test]
fn subtraction_midpoints_use_the_difference_lattice() {
    for (right, expected) in [
        ((2.0_f64).powi(-54).to_bits(), 1.0_f64.to_bits()),
        ((3.0 * (2.0_f64).powi(-54)).to_bits(), 0x3fef_ffff_ffff_fffe),
    ] {
        for sign in [0, 1_u64 << 63] {
            let left = operand(1.0_f64.to_bits() | sign);
            let right = operand(right | sign);
            assert_eq!(left.subtract(right), expected | sign);
            assert_eq!(right.subtract(left), expected | (sign ^ (1_u64 << 63)));
        }
    }
}

#[test]
fn opposite_signs_keep_tiny_exact_differences() {
    for (larger, smaller, difference) in [
        (2, 1, 1),
        (0x0010_0000_0000_0000, 0x000f_ffff_ffff_ffff, 1),
        (
            0x3ff0_0000_0000_0001,
            1.0_f64.to_bits(),
            (2.0_f64).powi(-52).to_bits(),
        ),
        (
            f64::MAX.to_bits(),
            f64::MAX.to_bits() - 1,
            (2.0_f64).powi(971).to_bits(),
        ),
    ] {
        assert_eq!(operand(larger).subtract(operand(smaller)), difference);
        assert_eq!(
            operand(smaller).subtract(operand(larger)),
            difference | (1_u64 << 63)
        );
        assert_eq!(
            operand(larger).add(operand(smaller | (1_u64 << 63))),
            difference
        );
        assert_eq!(
            operand(smaller | (1_u64 << 63)).add(operand(larger)),
            difference
        );
    }
}

#[test]
fn rounded_overflow_is_not_a_finite_operand() {
    let maximum = operand(f64::MAX.to_bits());
    assert!(FiniteBinary64::from_bits(maximum.add(maximum)).is_none());
    assert!(FiniteBinary64::from_bits(maximum.subtract(operand((-f64::MAX).to_bits()))).is_none());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn exact_addition_and_subtraction_match_native_words(
        left in any::<u64>().prop_filter("finite operand", |word| f64::from_bits(*word).is_finite()),
        right in any::<u64>().prop_filter("finite operand", |word| f64::from_bits(*word).is_finite()),
    ) {
        let a = operand(left);
        let b = operand(right);
        let sum = a.add(b);
        let difference = a.subtract(b);
        prop_assert_eq!(sum, (f64::from_bits(left) + f64::from_bits(right)).to_bits());
        prop_assert_eq!(difference, (f64::from_bits(left) - f64::from_bits(right)).to_bits());
        prop_assert_eq!(sum, b.add(a));
        prop_assert_eq!(difference, a.add(operand(right ^ (1_u64 << 63))));
        prop_assert!(!f64::from_bits(sum).is_nan());
        prop_assert!(!f64::from_bits(difference).is_nan());
    }
}
