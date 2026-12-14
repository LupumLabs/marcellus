use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;

fn integer<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, digit| (n << 64_usize) + digit)
}

fn dyadic(bits: u64) -> BigRational {
    let exponent = ((bits >> 52) & 2047) as i32;
    assert!(exponent < 2047);
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        ((1_u64 << 52) | fraction, exponent - 1075)
    };
    if power < 0 {
        BigRational::new(BigInt::from(mantissa), BigInt::from(1) << (-power) as usize)
    } else {
        BigRational::from_integer(BigInt::from(mantissa) << power as usize)
    }
}

#[test]
fn duration_decoder_covers_positive_binary64_extremes_and_refuses_invalid_words() {
    for bits in [
        1,
        (1_u64 << 52) - 1,
        f64::MIN_POSITIVE.to_bits(),
        0.1_f64.to_bits(),
        0.25_f64.to_bits(),
        1.0_f64.to_bits(),
        2.0_f64.to_bits(),
        f64::MAX.to_bits(),
    ] {
        let (numerator, denominator) = duration_ratio(bits).unwrap();
        assert_eq!(
            BigRational::new(integer(&numerator), integer(&denominator)),
            dyadic(bits)
        );
    }
    for value in [0.0, -0.0, -1.0, f64::INFINITY, f64::NAN] {
        assert!(duration_ratio(value.to_bits()).is_err());
    }
    assert!(shifted_duration_word(1, 64 * DURATION_LIMBS).is_err());
    assert!(shifted_duration_word(2, 64 * DURATION_LIMBS - 1).is_err());
}

#[test]
fn checked_capacity_refusal_preserves_charge_representation_and_owner() {
    let op = Operator::new(Parameters::new([1.0; 6]).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.5, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let pending = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut Budget::new(100_000_000),
        )
        .unwrap();
    // Private representation fixtures exercise limb extrema, without claiming
    // that the source producer reaches these extrema. Both are nonnegative
    // exact-charge representations with a checked positive denominator.
    for overflow_numerator in [false, true] {
        let maximum = Register::from_limbs([u64::MAX; 160]);
        let numerator = if overflow_numerator {
            maximum.clone()
        } else {
            Register::ZERO
        };
        let denominator = if overflow_numerator {
            arithmetic::natural(1).unwrap()
        } else {
            maximum
        };
        let charge = SquaredResidualCharge {
            receipt: pending.receipt(),
            components: [numerator.clone(), Register::ZERO, Register::ZERO],
            denominator: NonZeroRegister::new(denominator).unwrap(),
            total: numerator,
            chart: pending.receipt().residual_assessment().state.chart,
        };
        let before = format!("{charge:?}");
        let mut work = Budget::new(EVOLUTION_WORK_BOUND);
        assert!(matches!(
            charge.evolution_energy_bound(&mut work),
            Err(EvolutionEnergyRefusal::Capacity)
        ));
        assert_eq!(work.remaining(), 0);
        assert_eq!(format!("{charge:?}"), before);
        assert!(std::ptr::eq(charge.receipt(), pending.receipt()));
        assert_eq!(charge.poloidal().numerator(), &charge.total);
    }
    let receipt = pending.commit();
    assert_eq!(receipt.duration(), 0.5);
    assert_eq!(state.steps(), 1);
}

#[test]
fn live_value_account_is_separate_from_work_and_existing_residual_storage() {
    assert_eq!(
        EVOLUTION_WORKSPACE_BYTES,
        std::mem::size_of::<EvolutionEnergyBound<'_, '_, '_>>() + 32 * 1024
    );
    const {
        assert!(EVOLUTION_WORK_BOUND >= 3 * 160 * 17 * 64 + 16 * 320 + 1074);
        assert!(EVOLUTION_WORKSPACE_BYTES <= 40 * 1024);
    }
    eprintln!(
        "evolution_values={} evolution_work={} existing_residual_values={}",
        EVOLUTION_WORKSPACE_BYTES, EVOLUTION_WORK_BOUND, RESIDUAL_WORKSPACE_BYTES
    );
}
