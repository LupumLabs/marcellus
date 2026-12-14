use super::*;
use num_bigint::{BigInt, BigUint};
use proptest::prelude::*;

const MAX: u64 = 0x7fef_ffff_ffff_ffff;

// IEEE words decoded independently onto the integer 2^-1074 lattice.
fn word(bits: u64) -> BigInt {
    let exponent = (bits >> 52) & 0x7ff;
    assert!(exponent != 0x7ff);
    let fraction = bits & ((1_u64 << 52) - 1);
    let magnitude = if exponent == 0 {
        BigInt::from(fraction)
    } else {
        BigInt::from((1_u64 << 52) | fraction) << (exponent - 1) as usize
    };
    if bits >> 63 == 0 {
        magnitude
    } else {
        -magnitude
    }
}

fn integer<const N: usize>(register: &Register<N>) -> BigInt {
    BigInt::from(BigUint::from_bytes_le(
        &register
            .limbs()
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect::<Vec<_>>(),
    ))
}

fn timing_case(stock: u64, rates: [u64; 2], displacement: &Register<34>) {
    let amount = AmountRadius::release_timing(
        Nonnegative::from_bits(stock).unwrap(),
        rates.map(|bits| Nonnegative::from_bits(bits).unwrap()),
        displacement,
    )
    .unwrap();
    let rate_sum = word(rates[0]) + word(rates[1]);
    let linear = (rate_sum * word(stock) * integer(displacement)) << 1076_usize;
    let cap = word(stock) << 3224_usize;
    assert_eq!(integer(amount.numerator()), linear.min(cap));
}

#[test]
fn timing_charge_handles_zero_subnormals_extremes_and_the_mass_cap() {
    let zero = Register::ZERO;
    let mut least = [0; 34];
    least[0] = 1;
    let least = Register::from_limbs(least);
    let extreme = Register::from_limbs([u64::MAX; 34]);
    for stock in [0, 1_u64 << 63, 1, 1.0_f64.to_bits(), MAX] {
        for rates in [
            [0, 0],
            [1, 1],
            [1.0_f64.to_bits(), 2.0_f64.to_bits()],
            [MAX, MAX],
        ] {
            for displacement in [&zero, &least, &extreme] {
                timing_case(stock, rates, displacement);
            }
        }
    }
}

#[test]
fn displacement_and_closure_use_exact_elapsed_quantities() {
    let time = |bits| {
        ElapsedTime::ZERO
            .after_delay(Duration::from_bits(bits).unwrap())
            .unwrap()
    };
    let lower = time(0);
    let upper = time(1.0_f64.to_bits());
    let nominal = time(0.25_f64.to_bits());
    assert_eq!(
        integer(&maximum_displacement(&lower, &nominal, &upper).unwrap()),
        word(0.75_f64.to_bits())
    );
    assert!(maximum_displacement(&nominal, &lower, &upper).is_none());
    assert!(maximum_displacement(&lower, &upper, &nominal).is_none());
    assert!(at_or_after(&upper, &upper));
    assert!(!at_or_after(&nominal, &upper));
    let nominal = nominal
        .after_delay(Duration::from_bits(1).unwrap())
        .unwrap();
    assert_eq!(
        integer(&maximum_displacement(&lower, &nominal, &upper).unwrap()),
        word(0.75_f64.to_bits()) - 1
    );
}

#[test]
fn timing_charge_addition_refuses_without_replacing_the_nominal_radius() {
    let prior = AmountRadius(Register::from_limbs([u64::MAX; 132]));
    let retained = prior.clone();
    let displacement = ElapsedTime::ZERO
        .after_delay(Duration::from_bits(1.0_f64.to_bits()).unwrap())
        .unwrap();
    let charge = AmountRadius::release_timing(
        Nonnegative::ONE,
        [Nonnegative::ONE; 2],
        displacement.numerator(),
    )
    .unwrap();
    assert!(matches!(
        prior.after_delay(charge.numerator()),
        Err(HistoryError::Capacity {
            quantity: HistoryQuantity::FieldAmount
        })
    ));
    assert_eq!(prior, retained);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn timing_charge_matches_independent_exact_products(
        stock in 0_u64..=MAX, right in 0_u64..=MAX, left in 0_u64..=MAX, time in 0_u64..=MAX,
    ) {
        let elapsed = ElapsedTime::ZERO.after_delay(Duration::from_bits(time).unwrap()).unwrap();
        timing_case(stock, [right, left], elapsed.numerator());
    }

    #[test]
    fn admitted_window_retains_words_and_has_exact_order(lower in any::<u64>(), upper in any::<u64>()) {
        let admitted = |bits: u64| {
            let exponent = (bits >> 52) & 0x7ff;
            exponent != 0x7ff && (bits >> 63 == 0 || (bits & 0x7fff_ffff_ffff_ffff) == 0)
        };
        let expected = admitted(lower) && admitted(upper) && word(lower) <= word(upper);
        let result = ReleaseTimeWindow::from_bits(lower, upper);
        prop_assert_eq!(result.is_ok(), expected);
        if let Ok(window) = result {
            prop_assert_eq!(window.lower().to_bits(), lower);
            prop_assert_eq!(window.upper().to_bits(), upper);
        }
    }
}
