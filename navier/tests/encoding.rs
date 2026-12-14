use navier::reference::encoding::{BinaryFormat, BinaryLattice, BinaryWord, EncodingError, Sign};
use navier::reference::{NonZeroRegister, Register};
use num_bigint::BigUint;
use proptest::prelude::*;

fn parameters(format: BinaryFormat) -> (u32, u32, u16) {
    match format {
        BinaryFormat::Binary32 => (23, 8, 253),
        BinaryFormat::Binary64 => (52, 11, 2045),
    }
}

fn check_point(format: BinaryFormat, scale: u16, significand: u64, negative: bool) {
    let (fraction_bits, exponent_bits, max_scale) = parameters(format);
    let lattice = BinaryLattice::new(format, scale).unwrap();
    let hidden = 1_u64 << fraction_bits;
    let point = lattice.point(significand);
    if significand > 2 * hidden {
        assert_eq!(point, Err(EncodingError::Significand));
        return;
    }
    if scale != 0 && significand < hidden {
        assert_eq!(point, Err(EncodingError::Unnormalized));
        return;
    }
    let word = point.unwrap().encode(if negative {
        Sign::Negative
    } else {
        Sign::Positive
    });
    let bits = match (format, word) {
        (BinaryFormat::Binary32, BinaryWord::Binary32(bits)) => u64::from(bits),
        (BinaryFormat::Binary64, BinaryWord::Binary64(bits)) => bits,
        _ => panic!("format changed while encoding"),
    };
    assert_eq!(bits >> (fraction_bits + exponent_bits), u64::from(negative));
    let exponent = (bits >> fraction_bits) & ((1_u64 << exponent_bits) - 1);
    let fraction = bits & (hidden - 1);
    if exponent == (1_u64 << exponent_bits) - 1 {
        assert_eq!(fraction, 0);
        assert_eq!(scale, max_scale);
        assert_eq!(significand, 2 * hidden);
    } else {
        let decoded = if exponent == 0 {
            BigUint::from(fraction)
        } else {
            BigUint::from(hidden + fraction) << (exponent - 1) as usize
        };
        assert_eq!(decoded, BigUint::from(significand) << scale as usize);
    }
}

#[test]
fn both_formats_retain_zeros_subnormals_and_binade_carries() {
    for format in [BinaryFormat::Binary32, BinaryFormat::Binary64] {
        let (fraction_bits, _, max_scale) = parameters(format);
        let hidden = 1_u64 << fraction_bits;
        for scale in [0, 1, 2, max_scale - 1, max_scale] {
            for significand in [
                0,
                1,
                hidden - 1,
                hidden,
                hidden + 1,
                2 * hidden - 1,
                2 * hidden,
            ] {
                for negative in [false, true] {
                    check_point(format, scale, significand, negative);
                }
            }
        }
        assert_eq!(
            BinaryLattice::new(format, max_scale + 1),
            Err(EncodingError::Scale)
        );
        assert_eq!(
            BinaryLattice::new(format, u16::MAX),
            Err(EncodingError::Scale)
        );
        check_point(format, 0, 2 * hidden + 1, false);
        check_point(format, 0, u64::MAX, true);
    }
}

fn round(format: BinaryFormat, scale: u16, n: u64, d: u64, sign: Sign) -> BinaryWord {
    BinaryLattice::new(format, scale)
        .unwrap()
        .round(
            sign,
            &Register::from_limbs([n]),
            &NonZeroRegister::new(Register::from_limbs([d])).unwrap(),
        )
        .unwrap()
}

#[test]
fn midpoint_rounding_crosses_underflow_normal_and_overflow_boundaries() {
    for (format, negative_zero, smallest_normal, infinity) in [
        (
            BinaryFormat::Binary32,
            BinaryWord::Binary32(1 << 31),
            BinaryWord::Binary32(1 << 23),
            BinaryWord::Binary32(0x7f80_0000),
        ),
        (
            BinaryFormat::Binary64,
            BinaryWord::Binary64(1 << 63),
            BinaryWord::Binary64(1 << 52),
            BinaryWord::Binary64(0x7ff0_0000_0000_0000),
        ),
    ] {
        let (fraction_bits, _, max_scale) = parameters(format);
        let hidden = 1_u64 << fraction_bits;
        assert_eq!(round(format, 0, 1, 2, Sign::Negative), negative_zero);
        assert_eq!(
            round(format, 0, 2 * hidden - 1, 2, Sign::Positive),
            smallest_normal
        );
        assert_eq!(
            round(format, max_scale, 4 * hidden - 1, 2, Sign::Positive),
            infinity
        );
        let negative_infinity = match infinity {
            BinaryWord::Binary32(bits) => BinaryWord::Binary32(bits | (1 << 31)),
            BinaryWord::Binary64(bits) => BinaryWord::Binary64(bits | (1 << 63)),
        };
        assert_eq!(
            round(format, max_scale, 4 * hidden - 1, 2, Sign::Negative),
            negative_infinity
        );
        let next_binade = match format {
            BinaryFormat::Binary32 => BinaryWord::Binary32(3 << 23),
            BinaryFormat::Binary64 => BinaryWord::Binary64(3 << 52),
        };
        assert_eq!(
            round(format, 1, 4 * hidden - 1, 2, Sign::Positive),
            next_binade
        );
        let below_overflow = round(format, max_scale, 8 * hidden - 3, 4, Sign::Positive);
        let expected = BinaryLattice::new(format, max_scale)
            .unwrap()
            .point(2 * hidden - 1)
            .unwrap()
            .encode(Sign::Positive);
        assert_eq!(below_overflow, expected);
    }
}

#[test]
fn wide_quotients_are_rejected_before_narrowing() {
    let lattice = BinaryLattice::new(BinaryFormat::Binary64, 0).unwrap();
    let divisor = NonZeroRegister::new(Register::from_limbs([1, 0])).unwrap();
    assert_eq!(
        lattice.round(Sign::Positive, &Register::from_limbs([0, 1]), &divisor),
        Err(EncodingError::Significand)
    );
    let lattice = BinaryLattice::new(BinaryFormat::Binary64, 1).unwrap();
    assert_eq!(
        lattice.round(Sign::Positive, &Register::from_limbs([1, 0]), &divisor),
        Err(EncodingError::Unnormalized)
    );
}

proptest! {
    #[test]
    fn wide_rationals_round_once_before_packing(
        binary64 in any::<bool>(), scale in any::<u16>(),
        quotient in any::<u64>(), denominator in 1_u64..=u64::MAX,
        remainder in any::<u64>(), negative in any::<bool>(),
    ) {
        let format = if binary64 { BinaryFormat::Binary64 } else { BinaryFormat::Binary32 };
        let (fraction_bits, _, max_scale) = parameters(format);
        let quotient = quotient % ((1_u64 << (fraction_bits + 1)) + 2);
        let remainder = remainder % denominator;
        let numerator = u128::from(quotient) * u128::from(denominator) + u128::from(remainder);
        let lower_distance = u128::from(remainder);
        let upper_distance = u128::from(denominator) - lower_distance;
        let nearest = quotient + u64::from(lower_distance > upper_distance
            || (lower_distance == upper_distance && quotient % 2 == 1));
        let lattice = BinaryLattice::new(format, scale % (max_scale + 1)).unwrap();
        let sign = if negative { Sign::Negative } else { Sign::Positive };
        let actual = lattice.round(
            sign,
            &Register::from_limbs([numerator as u64, (numerator >> 64) as u64]),
            &NonZeroRegister::new(Register::from_limbs([denominator, 0])).unwrap(),
        );
        prop_assert_eq!(actual, lattice.point(nearest).map(|point| point.encode(sign)));
    }

    #[test]
    fn packed_words_preserve_exact_lattice_values(
        binary64 in any::<bool>(), scale in any::<u16>(),
        significand in 0_u64..=(1_u64 << 54), negative in any::<bool>(),
    ) {
        let format = if binary64 { BinaryFormat::Binary64 } else { BinaryFormat::Binary32 };
        let (fraction_bits, _, max_scale) = parameters(format);
        let significand = significand % ((1_u64 << (fraction_bits + 1)) + 2);
        check_point(format, scale % (max_scale + 1), significand, negative);
    }
}
