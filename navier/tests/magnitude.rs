use navier::reference::Register;
use navier::reference::encoding::{BinaryFormat, BinaryWord, Sign};
use num_bigint::BigUint;
use proptest::prelude::*;

fn register(value: &BigUint) -> Register<66> {
    let digits = value.to_u64_digits();
    assert!(digits.len() <= 66);
    let mut limbs = [0; 66];
    limbs[..digits.len()].copy_from_slice(&digits);
    Register::from_limbs(limbs)
}

fn magnitude(bits: u64, fraction_bits: u32, minimum_shift: usize) -> BigUint {
    let hidden = 1_u64 << fraction_bits;
    let exponent = bits >> fraction_bits;
    let fraction = bits & (hidden - 1);
    if exponent == 0 {
        BigUint::from(fraction) << minimum_shift
    } else {
        BigUint::from(hidden + fraction) << (minimum_shift + exponent as usize - 1)
    }
}

// The infinity word stands for the virtual next binade only in this distance oracle.
fn nearest_word(value: &BigUint, format: BinaryFormat, negative: bool) -> BinaryWord {
    let (fraction_bits, minimum_shift, infinity, sign_mask) = match format {
        BinaryFormat::Binary32 => (23, 1999, 0x7f80_0000, 1_u64 << 31),
        BinaryFormat::Binary64 => (52, 1074, 0x7ff0_0000_0000_0000, 1_u64 << 63),
    };
    let mut low = 0;
    let mut high = infinity;
    while high - low > 1 {
        let midpoint = low + (high - low) / 2;
        if magnitude(midpoint, fraction_bits, minimum_shift) <= *value {
            low = midpoint;
        } else {
            high = midpoint;
        }
    }
    let upper = magnitude(high, fraction_bits, minimum_shift);
    let bits = if *value >= upper {
        high
    } else {
        let lower_distance = value - magnitude(low, fraction_bits, minimum_shift);
        let upper_distance = upper - value;
        if upper_distance < lower_distance || (upper_distance == lower_distance && low & 1 != 0) {
            high
        } else {
            low
        }
    } | if negative { sign_mask } else { 0 };
    match format {
        BinaryFormat::Binary32 => BinaryWord::Binary32(bits as u32),
        BinaryFormat::Binary64 => BinaryWord::Binary64(bits),
    }
}

fn check_round(value: &BigUint, format: BinaryFormat, negative: bool) {
    let sign = if negative {
        Sign::Negative
    } else {
        Sign::Positive
    };
    assert_eq!(
        format.round_product_units(sign, &register(value)),
        nearest_word(value, format, negative)
    );
}

#[test]
fn highest_bit_handles_zero_width_zero_and_every_product_bit() {
    assert_eq!(Register::<0>::ZERO.highest_bit(), None);
    assert_eq!(Register::<66>::ZERO.highest_bit(), None);
    for bit in 0..4224 {
        let mut limbs = [0; 66];
        limbs[bit / 64] = 1 << (bit % 64);
        let position = Register::from_limbs(limbs).highest_bit().unwrap();
        assert_eq!(position.limb(), bit / 64);
        assert_eq!(position.bit(), (bit % 64) as u32);
    }
}

#[test]
fn rounding_selects_spacing_at_underflow_normal_and_overflow_thresholds() {
    for (format, minimum_shift, fraction_bits, max_scale) in [
        (BinaryFormat::Binary32, 1999_usize, 23_usize, 253_usize),
        (BinaryFormat::Binary64, 1074, 52, 2045),
    ] {
        let hidden = BigUint::from(1_u8) << fraction_bits;
        let mut points = vec![
            BigUint::from(0_u8),
            BigUint::from(1_u8),
            (BigUint::from(1_u8) << 4224_usize) - 1_u8,
        ];
        for shift in [minimum_shift, minimum_shift + 1, minimum_shift + max_scale] {
            for index in [
                BigUint::from(0_u8),
                &hidden - 1_u8,
                hidden.clone(),
                &hidden * 2_u8 - 1_u8,
            ] {
                let midpoint = (&index * 2_u8 + 1_u8) << (shift - 1);
                points.extend([&midpoint - 1_u8, midpoint.clone(), midpoint + 1_u8]);
            }
        }
        for value in points {
            for negative in [false, true] {
                check_round(&value, format, negative);
            }
        }
    }
}

#[test]
fn product_units_encode_one_and_each_maximum_finite_word() {
    let one = register(&(BigUint::from(1_u8) << 2148_usize));
    assert_eq!(
        BinaryFormat::Binary32.round_product_units(Sign::Positive, &one),
        BinaryWord::Binary32(0x3f80_0000)
    );
    assert_eq!(
        BinaryFormat::Binary64.round_product_units(Sign::Positive, &one),
        BinaryWord::Binary64(0x3ff0_0000_0000_0000)
    );
    let max32 = register(&(((BigUint::from(1_u8) << 24_usize) - 1_u8) << 2252_usize));
    let max64 = register(&(((BigUint::from(1_u8) << 53_usize) - 1_u8) << 3119_usize));
    assert_eq!(
        BinaryFormat::Binary32.round_product_units(Sign::Positive, &max32),
        BinaryWord::Binary32(0x7f7f_ffff)
    );
    assert_eq!(
        BinaryFormat::Binary64.round_product_units(Sign::Positive, &max64),
        BinaryWord::Binary64(0x7fef_ffff_ffff_ffff)
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn highest_bit_matches_independent_integer_length(limbs in any::<[u64; 4]>()) {
        let source = Register::from_limbs(limbs);
        let bytes: Vec<_> = limbs.into_iter().flat_map(u64::to_le_bytes).collect();
        let bits = BigUint::from_bytes_le(&bytes).bits();
        let position = source.highest_bit();
        match position {
            None => prop_assert_eq!(bits, 0),
            Some(position) => {
                prop_assert!(position.limb() < 4);
                prop_assert!(position.bit() < 64);
                prop_assert_eq!(64 * position.limb() as u64 + u64::from(position.bit()) + 1, bits);
            }
        }
    }

    #[test]
    fn exact_magnitudes_match_monotone_word_search(
        limbs in any::<[u64; 4]>(), shift in 0_usize..4224,
        binary64 in any::<bool>(), negative in any::<bool>(),
    ) {
        let bytes: Vec<_> = limbs.into_iter().flat_map(u64::to_le_bytes).collect();
        let value = (BigUint::from_bytes_le(&bytes) << shift)
            & ((BigUint::from(1_u8) << 4224_usize) - 1_u8);
        let format = if binary64 { BinaryFormat::Binary64 } else { BinaryFormat::Binary32 };
        check_round(&value, format, negative);
    }

    #[test]
    fn binary64_products_match_native_finite_operand_multiplication(
        left in 0_u64..0x7ff0_0000_0000_0000,
        right in 0_u64..0x7ff0_0000_0000_0000,
    ) {
        let value = magnitude(left, 52, 0) * magnitude(right, 52, 0);
        let actual = BinaryFormat::Binary64.round_product_units(Sign::Positive, &register(&value));
        prop_assert_eq!(actual, BinaryWord::Binary64((f64::from_bits(left) * f64::from_bits(right)).to_bits()));
    }

    #[test]
    fn binary32_products_match_native_finite_operand_multiplication(
        left in 0_u32..0x7f80_0000,
        right in 0_u32..0x7f80_0000,
    ) {
        let value = magnitude(u64::from(left), 23, 925) * magnitude(u64::from(right), 23, 925);
        let actual = BinaryFormat::Binary32.round_product_units(Sign::Positive, &register(&value));
        prop_assert_eq!(actual, BinaryWord::Binary32((f32::from_bits(left) * f32::from_bits(right)).to_bits()));
    }
}
