use super::*;
use crate::free_surface::{Chart, InitialCore, PACKET_BYTES, Producer, Q44Phase, UpdateBudget};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational as Rat;
use proptest::prelude::*;

fn integer(value: i64) -> Rat {
    Rat::from_integer(BigInt::from(value))
}

fn natural_value(value: &Natural) -> BigUint {
    let bytes: Vec<u8> = value
        .limbs()
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    BigUint::from_bytes_le(&bytes)
}

fn signed_value(value: &Signed) -> BigInt {
    let magnitude = BigInt::from(natural_value(value.magnitude()));
    if value.is_negative() {
        -magnitude
    } else {
        magnitude
    }
}

fn rational_value(value: &NonnegativeRational) -> Rat {
    Rat::new(
        BigInt::from(natural_value(value.numerator())),
        BigInt::from(natural_value(value.denominator().register())),
    )
}

fn phase(x: i64, y: i64) -> Q44Phase {
    Q44Phase::from_words([x as u64, y as u64])
}

fn packet(f0: Q44Phase, f1: Q44Phase) -> [u8; PACKET_BYTES] {
    let mut bytes = [0; PACKET_BYTES];
    bytes[..8].copy_from_slice(b"RQ103P01");
    bytes[10] = 1;
    for (index, word) in f0.words().into_iter().chain(f1.words()).enumerate() {
        bytes[12 + 8 * index..20 + 8 * index].copy_from_slice(&word.to_le_bytes());
    }
    bytes
}

fn receipt(chart: Chart, stationary: bool, ratios: [[u32; 2]; 5]) -> (CellReceipt, Producer) {
    let eta = if stationary {
        phase(1, 0)
    } else {
        Q44Phase::ZERO
    };
    let force = if stationary {
        phase(2, 0)
    } else {
        Q44Phase::ZERO
    };
    let end = if stationary { force } else { phase(1, -1) };
    let initial = InitialCore::new(chart, eta, force);
    let mut producer = Producer::new(Parameters24::new(ratios).unwrap(), initial).unwrap();
    let receipt = producer
        .advance(&packet(force, end), &mut UpdateBudget::new(1))
        .unwrap();
    (receipt, producer)
}

// This test oracle uses rational coefficients and direct primitives. It does not
// use the production common denominators, moment LCM, or integer assembly.
type Poly = Vec<Rat>;

fn plus(a: &Poly, b: &Poly) -> Poly {
    let mut result = vec![integer(0); a.len().max(b.len())];
    for (index, value) in a.iter().enumerate() {
        result[index] += value;
    }
    for (index, value) in b.iter().enumerate() {
        result[index] += value;
    }
    result
}

fn scale(a: &Poly, b: &Rat) -> Poly {
    a.iter().map(|value| value * b).collect()
}

fn minus(a: &Poly, b: &Poly) -> Poly {
    plus(a, &scale(b, &integer(-1)))
}

fn forward(a: &Poly) -> Poly {
    std::iter::once(integer(0))
        .chain(
            a.iter()
                .enumerate()
                .map(|(index, value)| value / integer(index as i64 + 1)),
        )
        .collect()
}

fn backward(a: &Poly) -> Poly {
    let mut result = scale(&forward(a), &integer(-1));
    result[0] = a
        .iter()
        .enumerate()
        .map(|(index, value)| value / integer(index as i64 + 1))
        .sum();
    result
}

fn k_operator(q2: &Rat, a: &Poly) -> Poly {
    let b = plus(a, &scale(&forward(&forward(a)), q2));
    plus(
        &plus(&b, &scale(&backward(&backward(&b)), q2)),
        &scale(&backward(&forward(a)), &(integer(4) * q2)),
    )
}

fn pair(a: &Poly, b: &Poly) -> Rat {
    let mut result = integer(0);
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            result += x * y / integer((i + j + 1) as i64);
        }
    }
    result
}

fn temporal_pair(a0: &Poly, a1: &Poly, b0: &Poly, b1: &Poly) -> Rat {
    (pair(a0, b0) + (pair(a0, b1) + pair(a1, b0)) / integer(2) + pair(a1, b1) / integer(3))
        / integer(32)
}

struct Oracle {
    center: Rat,
    lower: Rat,
    upper: Rat,
    kinematic: Rat,
    density0: [Poly; 2],
    density1: [Poly; 2],
    defect0: [Poly; 2],
    defect1: [Poly; 2],
}

fn oracle(receipt: &CellReceipt, mode: [i32; 2], auxiliary: &AuxiliaryQ48) -> Oracle {
    let r = receipt.reconstruction();
    let ratios: Vec<Rat> = r
        .parameters()
        .ratios()
        .iter()
        .map(|words| Rat::new(words[0].into(), words[1].into()))
        .collect();
    let m = integer(i64::from(mode[0])) * integer(i64::from(mode[0]))
        + integer(i64::from(mode[1])) * integer(i64::from(mode[1]));
    let q2 = &m * &ratios[0] * &ratios[0];
    let alpha = &ratios[2] / (&m * &ratios[0] * &ratios[0] * &ratios[0]);
    let k1 = &ratios[1] * &ratios[3] + &ratios[4];
    let kk = &ratios[1] * &ratios[3] + &ratios[4] * &m;
    let words = r.chart().coefficients_q48();
    let chart: Poly = words
        .iter()
        .enumerate()
        .map(|(index, word)| {
            integer(*word) * integer(((index + 2) * (index + 1)) as i64) / integer(Q48 as i64)
        })
        .collect();
    let beta: Rat = words
        .iter()
        .map(|word| integer(*word) / integer(Q48 as i64))
        .sum();
    let kc = k_operator(&q2, &chart);
    let mass = plus(
        &scale(
            &backward(&backward(&forward(&forward(&chart)))),
            &(&ratios[1] * &ratios[0]),
        ),
        &scale(
            &backward(&forward(&chart)),
            &(&ratios[1] / (&m * &ratios[0])),
        ),
    );
    let mut center = integer(0);
    let mut defect_square = integer(0);
    let mut kinematic = integer(0);
    let mut density0 = [vec![], vec![]];
    let mut density1 = [vec![], vec![]];
    let mut defect0 = [vec![], vec![]];
    let mut defect1 = [vec![], vec![]];
    for phase in 0..2 {
        let decode = |v: Q44Phase| integer(v.words()[phase] as i64) / integer(Q44 as i64);
        let eta0 = decode(r.eta_start());
        let eta1 = decode(r.eta_end());
        let force0 = decode(r.force_start());
        let force1 = decode(r.force_end());
        let a0 = &force0 - &k1 * &eta0;
        let a_end = &force1 - &k1 * &eta1;
        let rate = integer(32) * (&a_end - &a0);
        let endpoint = |f: &Rat, eta: &Rat, a: &Rat| {
            minus(
                &minus(
                    &scale(&vec![integer(1), integer(-1)], &(f - &kk * eta)),
                    &scale(&kc, &(&alpha * a)),
                ),
                &scale(&mass, &rate),
            )
        };
        let g0 = endpoint(&force0, &eta0, &a0);
        let g1 = minus(&endpoint(&force1, &eta1, &a_end), &g0);
        let y0: Poly = auxiliary.coefficients()[0][phase]
            .iter()
            .map(|word| integer(*word) / integer(Q48 as i64))
            .collect();
        let y1: Poly = auxiliary.coefficients()[1][phase]
            .iter()
            .map(|word| integer(*word) / integer(Q48 as i64))
            .collect();
        let ay0 = scale(&k_operator(&q2, &y0), &alpha);
        let ay1 = scale(&k_operator(&q2, &y1), &alpha);
        center +=
            integer(2) * temporal_pair(&g0, &g1, &y0, &y1) - temporal_pair(&ay0, &ay1, &y0, &y1);
        let d0 = minus(&g0, &ay0);
        let d1 = minus(&g1, &ay1);
        defect_square += temporal_pair(&d0, &d1, &d0, &d1);
        let z0 = integer(32) * (&eta1 - &eta0) - &beta * &a0;
        let z1 = -&beta * (&a_end - &a0);
        kinematic += (&z0 * &z0 + &z0 * &z1 + &z1 * &z1 / integer(3)) / integer(32);
        density0[phase] = g0;
        density1[phase] = g1;
        defect0[phase] = d0;
        defect1[phase] = d1;
    }
    let upper = &center + defect_square / (alpha * Rat::new(118.into(), 125.into()));
    Oracle {
        lower: center.clone().max(integer(0)),
        center,
        upper,
        kinematic,
        density0,
        density1,
        defect0,
        defect1,
    }
}

fn agrees(receipt: &CellReceipt, mode: [i32; 2], auxiliary: &AuxiliaryQ48) -> Oracle {
    let before = format!("{receipt:?}");
    let witness = auxiliary.clone();
    let actual = check_completion(receipt, mode, auxiliary).unwrap();
    let expected = oracle(receipt, mode, auxiliary);
    assert_eq!(rational_value(actual.momentum_lower()), expected.lower);
    assert_eq!(rational_value(actual.momentum_upper()), expected.upper);
    assert_eq!(
        rational_value(actual.kinematic_square()),
        expected.kinematic
    );
    assert!(std::ptr::eq(actual.receipt(), receipt));
    assert_eq!(actual.mode(), mode);
    assert_eq!(actual.auxiliary(), auxiliary);
    assert_eq!(*auxiliary, witness);
    assert_eq!(format!("{receipt:?}"), before);
    assert!(expected.lower <= expected.upper);
    expected
}

#[test]
fn actual_stationary_unit_vs_five_zero_poor_and_improved_witnesses() {
    let (receipt, producer) = receipt(Chart::Cubic, true, [[1, 1]; 5]);
    let producer_before = format!("{producer:?}");
    let unit = agrees(&receipt, [1, 0], &AuxiliaryQ48::ZERO);
    assert_eq!(unit.upper, integer(0));
    assert_eq!(unit.kinematic, integer(0));
    let baseline = agrees(&receipt, [5, 0], &AuxiliaryQ48::ZERO);
    assert!(baseline.upper > integer(0));
    let mut coefficients = [[[0; 8]; 2]; 2];
    coefficients[0][0][0] = -6;
    let improved = agrees(&receipt, [5, 0], &AuxiliaryQ48::new(coefficients));
    assert!(improved.lower > integer(0));
    assert!(improved.upper < baseline.upper);
    coefficients[0][0][0] = Q48 as i64;
    let poor = agrees(&receipt, [1, 0], &AuxiliaryQ48::new(coefficients));
    assert_eq!(poor.center, -Rat::new(163.into(), (60 * 32).into()));
    assert_eq!(poor.lower, integer(0));
    assert!(poor.upper > integer(0));
    assert_eq!(format!("{producer:?}"), producer_before);
}

#[test]
fn actual_quintic_two_phase_ramp_retains_degree_seven_eleven_and_twenty_two() {
    let (receipt, _) = receipt(Chart::Quintic, false, [[1, 1]; 5]);
    assert_eq!(receipt.reconstruction().eta_end(), Q44Phase::ZERO);
    let mut coefficients = [[[0; 8]; 2]; 2];
    coefficients[0][0][7] = 3;
    coefficients[0][1][7] = -5;
    coefficients[1][0][7] = -7;
    coefficients[1][1][7] = 11;
    let expected = agrees(&receipt, [5, 0], &AuxiliaryQ48::new(coefficients));
    let top = Rat::new(
        BigInt::from(25) * BigInt::from(2_863_337_990_938_i64),
        BigInt::from(42) << 92,
    );
    assert_eq!(expected.density1[0][7], top);
    assert_eq!(expected.density1[1][7], -top);
    assert!(
        expected.density0[0]
            .iter()
            .any(|value| *value != integer(0))
    );
    for phase in 0..2 {
        assert_ne!(expected.defect0[phase][11], integer(0));
        assert_ne!(expected.defect1[phase][11], integer(0));
    }
    let mut high = Polynomial::zero();
    high.coefficients[11] = Signed::from_word(1);
    assert_eq!(
        signed_value(&moment_pair(&high, &high).unwrap()),
        BigInt::from(MOMENT_LCM / 23)
    );
    assert!(expected.kinematic > integer(0));
}

#[test]
fn ratio_boundaries_large_denominators_and_source_cancellation_match_exact_oracle() {
    let max = (1 << 24) - 1;
    for ratios in [[[max, max - 1]; 5], [[199, 200]; 5], [[201, 200]; 5]] {
        let (receipt, _) = receipt(Chart::Quintic, false, ratios);
        let mut coefficients = [[[0; 8]; 2]; 2];
        coefficients[0][0] = [1, -2, 3, -4, 5, -6, 7, -8];
        coefficients[1][1] = [-8, 7, -6, 5, -4, 3, -2, 1];
        agrees(&receipt, [3, -4], &AuxiliaryQ48::new(coefficients));
    }
    let (receipt, _) = receipt(Chart::Cubic, true, [[1, 1]; 5]);
    let zero = check_completion(&receipt, [1, 0], &AuxiliaryQ48::ZERO).unwrap();
    assert!(zero.momentum_upper().numerator().is_zero());
    assert_eq!(
        natural_value(zero.momentum_upper().denominator().register()),
        BigUint::from(1_u8)
    );
}

#[test]
fn all_nonzero_i32_modes_and_minimum_signed_witness_words_are_eligible() {
    assert_eq!(mode_square([i32::MIN, i32::MIN]), Ok(1_u64 << 63));
    assert_eq!(
        signed_value(&Signed::from_word(i64::MIN as u64)),
        BigInt::from(i64::MIN)
    );
    let (receipt, _) = receipt(Chart::Quintic, false, [[1, 1]; 5]);
    let mut coefficients = [[[0; 8]; 2]; 2];
    coefficients[0][0][7] = i64::MIN;
    coefficients[1][1][0] = i64::MIN;
    agrees(
        &receipt,
        [i32::MIN, i32::MIN],
        &AuxiliaryQ48::new(coefficients),
    );
    agrees(&receipt, [0, i32::MIN], &AuxiliaryQ48::ZERO);
    let max = (1 << 24) - 1;
    let (receipt, _) = self::receipt(Chart::Quintic, false, [[max, max - 1]; 5]);
    let mut coefficients = [[[i64::MIN; 8]; 2]; 2];
    coefficients[0][1] = [i64::MAX; 8];
    coefficients[1][0] = [i64::MAX; 8];
    agrees(
        &receipt,
        [i32::MIN, i32::MIN],
        &AuxiliaryQ48::new(coefficients),
    );
}

#[test]
fn actual_nonzero_height_update_and_both_time_coefficients_match_oracle() {
    let ratios = [[199, 200], [201, 200], [199, 200], [201, 200], [199, 200]];
    let force0 = phase(1 << 26, -(1 << 25));
    let force1 = phase((1 << 26) + 32, -(1 << 25) + 17);
    let eta = phase(1 << 16, -(1 << 15));
    let mut producer = Producer::new(
        Parameters24::new(ratios).unwrap(),
        InitialCore::new(Chart::Quintic, eta, force0),
    )
    .unwrap();
    let receipt = producer
        .advance(&packet(force0, force1), &mut UpdateBudget::new(1))
        .unwrap();
    assert_ne!(
        receipt.reconstruction().eta_start(),
        receipt.reconstruction().eta_end()
    );
    let mut coefficients = [[[0; 8]; 2]; 2];
    coefficients[0][0] = [11, -13, 17, -19, 23, -29, 31, -37];
    coefficients[0][1] = [-41, 43, -47, 53, -59, 61, -67, 71];
    coefficients[1][0] = [73, -79, 83, -89, 97, -101, 103, -107];
    coefficients[1][1] = [-109, 113, -127, 131, -137, 139, -149, 151];
    let expected = agrees(&receipt, [-7, 11], &AuxiliaryQ48::new(coefficients));
    assert!(expected.kinematic > integer(0));
}

#[test]
fn zero_mode_admission_and_capacity_refusals_preserve_inputs() {
    let (receipt, _) = receipt(Chart::Cubic, true, [[1, 1]; 5]);
    let before = format!("{receipt:?}");
    assert!(matches!(
        check_completion(&receipt, [0, 0], &AuxiliaryQ48::ZERO),
        Err(Refusal::ZeroMode)
    ));
    assert_eq!(format!("{receipt:?}"), before);
    // Forgery is possible only inside this descendant test module. The public
    // checker independently revalidates ratios and their cached native spring.
    for corrupt_cache in [false, true] {
        let mut reconstruction = *receipt.reconstruction();
        if corrupt_cache {
            reconstruction.parameters.kappa_numerator += 1;
        } else {
            reconstruction.parameters.ratios[0] = [0, 1];
        }
        let forged = CellReceipt {
            reconstruction,
            charge: receipt.charge(),
            totals: receipt.totals(),
        };
        let before = format!("{forged:?}");
        assert!(matches!(
            check_completion(&forged, [1, 0], &AuxiliaryQ48::ZERO),
            Err(Refusal::ParameterAdmission)
        ));
        assert_eq!(format!("{forged:?}"), before);
    }
    let maximum = Natural::from_limbs([u64::MAX; 64]);
    assert_eq!(
        checked(
            arithmetic::add(&maximum, &arithmetic::natural(1)),
            Stage::Momentum
        ),
        Err(Refusal::ArithmeticCapacity(Stage::Momentum))
    );
    assert_eq!(
        checked(arithmetic::multiply(&maximum, &maximum), Stage::Moment),
        Err(Refusal::ArithmeticCapacity(Stage::Moment))
    );
    assert_eq!(
        arithmetic::multiply(&maximum, &Natural::ZERO).unwrap(),
        Natural::ZERO
    );
    assert_eq!(
        arithmetic::multiply(&maximum, &arithmetic::natural(1)).unwrap(),
        maximum
    );
    assert_eq!(
        arithmetic::multiply(&maximum, &arithmetic::natural(2)),
        Err(arithmetic::Capacity)
    );
    assert_eq!(
        arithmetic::compare(&maximum, &Natural::from_limbs([u64::MAX; 64])),
        std::cmp::Ordering::Equal
    );
}

#[test]
fn exact_signed_cancellation_and_refusal_never_create_negative_zero() {
    let value = Signed::from_word(i64::MIN as u64);
    let zero = value.add(&value.negate()).unwrap();
    assert!(zero.magnitude().is_zero());
    assert!(!zero.is_negative());
    assert!(!zero.negate().is_negative());
    let zero = NonnegativeRational::new(&zero, arithmetic::natural(999), Stage::Momentum).unwrap();
    assert_eq!(
        natural_value(zero.denominator().register()),
        BigUint::from(1_u8)
    );
    assert!(matches!(
        NonnegativeRational::new(&Signed::ZERO, Natural::ZERO, Stage::Momentum),
        Err(Refusal::ArithmeticInvariant(Stage::Momentum))
    ));
    let mut top = Polynomial::zero();
    top.coefficients[11] = Signed::from_word(1);
    assert!(matches!(
        top.primitive(false),
        Err(Refusal::ArithmeticCapacity(Stage::Primitive))
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn checked_limb_products_and_signed_sums_match_big_integer(
        left in prop::array::uniform32(any::<u64>()),
        right in prop::array::uniform32(any::<u64>()),
        a in any::<i64>(), b in any::<i64>(),
    ) {
        let mut left_limbs = [0; 64];
        let mut right_limbs = [0; 64];
        left_limbs[..32].copy_from_slice(&left);
        right_limbs[..32].copy_from_slice(&right);
        let x = Natural::from_limbs(left_limbs);
        let y = Natural::from_limbs(right_limbs);
        let actual = arithmetic::multiply(&x, &y).unwrap();
        prop_assert_eq!(natural_value(&actual), natural_value(&x) * natural_value(&y));
        let actual = Signed::from_word(a as u64).add(&Signed::from_word(b as u64)).unwrap();
        prop_assert_eq!(signed_value(&actual), BigInt::from(a) + BigInt::from(b));
    }
}
