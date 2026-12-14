use super::*;
use kernel::{Inputs, Jets};
use num_bigint::BigInt;
use num_rational::BigRational as Q;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn natural<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, digit| (n << 64) + digit)
}

fn signed(value: &Integer<160>, denominator: &NonZeroRegister<160>) -> Q {
    let n = natural(&value.magnitude);
    Q::new(
        if value.negative { -n } else { n },
        natural(denominator.register()),
    )
}

fn decoded(bits: u64) -> Q {
    let e = ((bits >> 52) & 2047) as i32;
    assert!(e < 2047);
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, exponent) = if e == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), e - 1075)
    };
    let n = BigInt::from(mantissa) * if bits >> 63 == 0 { 1 } else { -1 };
    if exponent < 0 {
        Q::new(n, BigInt::from(1) << (-exponent) as usize)
    } else {
        Q::from_integer(n << exponent as usize)
    }
}

fn row(order: usize, start: f64) -> RowWords {
    RowWords {
        parameters: [2.0_f64, 3.0, 5.0, 7.0, 11.0, 0.5].map(f64::to_bits),
        integer_wave: [1, 0],
        order: [order, 1],
        temporal: Method::BackwardEuler.descriptor(),
        equation: Equation::Kinematic,
        phase: 0,
        stage: 0,
        start: start.to_bits(),
        duration: 1.0_f64.to_bits(),
        stage_times: [(start + 1.0).to_bits(), 0],
        source_poloidal: [0; MAX_VERTICAL],
        source_transverse: [0; MAX_VERTICAL],
        source_height: 0,
        stage_poloidal: [[0; MAX_VERTICAL]; 2],
        stage_transverse: [[0; MAX_VERTICAL]; 2],
        stage_height: [0; 2],
        original_load: [[[0; 2]; 3]; 2],
    }
}

fn fixture() -> DetailPressureWords {
    let mut previous = row(3, 0.0);
    previous.source_poloidal[2] = (13.0_f64 / 8.0).to_bits();
    previous.stage_poloidal[0][2] = (7.0_f64 / 8.0).to_bits();
    let mut successor = row(2, 1.0);
    successor.stage_poloidal[0][0] = (1.0_f64 / 8.0).to_bits();
    let mut discarded = [0; MAX_VERTICAL];
    discarded[2] = previous.stage_poloidal[0][2];
    DetailPressureWords {
        transfer: DetailTransferWords {
            previous,
            source_order: [3, 1],
            target_order: [2, 1],
            source_surviving: [3, 1],
            target_surviving: [2, 1],
            endpoint_time: successor.start,
            steps: 1,
            retained_poloidal: [0; MAX_VERTICAL],
            discarded_poloidal: discarded,
            retained_transverse: [0; MAX_VERTICAL],
            discarded_transverse: [0; MAX_VERTICAL],
            retained_height: 0,
        },
        successor,
        mode: 0,
        phase: 0,
        depth: DetailDepth::new(0.25).unwrap(),
    }
}

#[test]
fn nonunit_low_order_switch_has_exact_useful_component_radii() {
    let result = kernel::evaluate(&fixture()).unwrap();
    let d = &result.denominator;
    assert_eq!(signed(&result.discarded_pressure, d), q(-3249, 512));
    assert_eq!(signed(&result.discarded_normal_stress, d), q(3459, 512));
    assert_eq!(signed(&result.signed_rate_jump, d), q(3, 8));
    assert_eq!(signed(&result.pressure_jump, d), q(3057, 512));
    assert_eq!(signed(&result.normal_stress_jump, d), q(-3267, 512));
    assert_eq!(
        Q::new(natural(&result.pressure_jump_radius), natural(d.register())),
        q(3441, 512)
    );
    assert_eq!(
        Q::new(
            natural(&result.normal_stress_jump_radius),
            natural(d.register())
        ),
        q(3651, 512)
    );
}

#[test]
fn isolated_state_rate_and_zero_depth_jets_remain_distinct() {
    let mut state_only = fixture();
    state_only.transfer.previous.source_poloidal[2] = state_only.transfer.discarded_poloidal[2];
    state_only.successor.stage_poloidal[0][0] = 0;
    let state_result = kernel::evaluate(&state_only).unwrap();
    assert_eq!(
        signed(&state_result.discarded_pressure, &state_result.denominator),
        q(-3465, 512)
    );
    assert_eq!(
        signed(
            &state_result.discarded_normal_stress,
            &state_result.denominator
        ),
        q(3675, 512)
    );
    assert!(state_result.signed_rate_jump.magnitude.is_zero());

    let mut rate_only = fixture();
    rate_only.transfer.previous.source_poloidal[2] = 0.75_f64.to_bits();
    rate_only.transfer.previous.stage_poloidal[0][2] = 0;
    rate_only.transfer.discarded_poloidal[2] = 0;
    rate_only.successor.stage_poloidal[0][0] = 0;
    let rate_result = kernel::evaluate(&rate_only).unwrap();
    assert_eq!(
        signed(&rate_result.discarded_pressure, &rate_result.denominator),
        q(27, 64)
    );
    assert_eq!(
        signed(
            &rate_result.discarded_normal_stress,
            &rate_result.denominator
        ),
        q(-27, 64)
    );
    assert!(rate_result.signed_rate_jump.magnitude.is_zero());

    let mut zero_jet = fixture();
    zero_jet.depth = DetailDepth::new(0.5).unwrap();
    zero_jet.successor.stage_poloidal[0][0] = 0;
    assert_ne!(zero_jet.transfer.discarded_poloidal[2], 0);
    let zero_result = kernel::evaluate(&zero_jet).unwrap();
    for quantity in [
        &zero_result.discarded_pressure,
        &zero_result.discarded_normal_stress,
        &zero_result.signed_rate_jump,
    ] {
        assert!(quantity.magnitude.is_zero());
        assert!(!quantity.negative);
    }
}

#[test]
fn irrelevant_captured_height_transverse_loads_and_clocks_do_not_define_pressure() {
    let baseline = kernel::evaluate(&fixture()).unwrap();
    let mut changed = fixture();
    changed.transfer.previous.start = 1_000_000.0_f64.to_bits();
    changed.transfer.previous.stage_times = [f64::MAX.to_bits(), 0];
    changed.transfer.previous.source_height = 12.5_f64.to_bits();
    changed.transfer.previous.stage_height[0] = 6.25_f64.to_bits();
    changed.transfer.retained_height = changed.transfer.previous.stage_height[0];
    changed.successor.source_height = changed.transfer.retained_height;
    changed.transfer.previous.source_transverse[0] = 20.0_f64.to_bits();
    changed.transfer.previous.original_load[1][0][0] = (-1.0e200_f64).to_bits();
    changed.successor.original_load[0][1][1] = 1.0e200_f64.to_bits();
    for parameter in [3, 4] {
        changed.transfer.previous.parameters[parameter] = 1.0e200_f64.to_bits();
        changed.successor.parameters[parameter] = 1.0e200_f64.to_bits();
    }
    let result = kernel::evaluate(&changed).unwrap();
    for (actual, expected) in [
        (&result.discarded_pressure, &baseline.discarded_pressure),
        (
            &result.discarded_normal_stress,
            &baseline.discarded_normal_stress,
        ),
        (&result.signed_rate_jump, &baseline.signed_rate_jump),
    ] {
        assert_eq!(
            signed(actual, &result.denominator),
            signed(expected, &baseline.denominator)
        );
    }
}

fn choose(n: usize, k: usize) -> i64 {
    let mut result = 1;
    for i in 0..k {
        result = result * (n - i) as i64 / (i + 1) as i64;
    }
    result
}

// Independent binomial formula for the integrated shifted Legendre basis.
fn derivative(index: usize, depth: &Q, derivative: usize) -> Q {
    let mut result = q(0, 1);
    for power in derivative..=index + 2 {
        let coefficient = if index == 0 {
            if power == 2 { q(1, 1) } else { q(0, 1) }
        } else if index == 1 {
            match power {
                2 => q(-1, 1),
                3 => q(1, 1),
                _ => q(0, 1),
            }
        } else if power >= 2 {
            let j = power - 2;
            let sign = if (index - j).is_multiple_of(2) { 1 } else { -1 };
            q(
                sign * choose(index, j) * choose(index + j, j),
                (power * (power - 1)) as i64,
            )
        } else {
            q(0, 1)
        };
        let factor: i64 = (0..derivative).map(|j| (power - j) as i64).product();
        result += coefficient * q(factor, 1) * depth.pow((power - derivative) as i32);
    }
    result
}

fn rate(row: &RowWords, index: usize, right: bool) -> Q {
    let old = decoded(row.source_poloidal[index]);
    let first = decoded(row.stage_poloidal[0][index]);
    let value = if row.temporal.stages == 1 {
        first - old
    } else {
        let last = decoded(row.stage_poloidal[1][index]);
        if right {
            q(2, 1) * old - q(9, 2) * first + q(5, 2) * last
        } else {
            q(-4, 1) * old + q(9, 2) * first - q(1, 2) * last
        }
    };
    value / decoded(row.duration)
}

fn reference(words: &DetailPressureWords) -> [Q; 3] {
    let p = words.transfer.previous.parameters.map(decoded);
    let [h, rho, mu, _, _, k0] = &p;
    let m = [1, 4, 5][words.mode];
    let square = k0 * k0 * q(m, 1);
    let r = decoded(words.depth.bits());
    let mut slope = q(0, 1);
    let mut third = q(0, 1);
    let mut old_rate = q(0, 1);
    let mut retained_rate = q(0, 1);
    let mut next_rate = q(0, 1);
    for i in 0..MAX_VERTICAL {
        let d1 = derivative(i, &r, 1);
        let d3 = derivative(i, &r, 3);
        slope += decoded(words.transfer.discarded_poloidal[i]) * &d1;
        third += decoded(words.transfer.discarded_poloidal[i]) * d3;
        if i < words.transfer.source_surviving[0] {
            if i < words.transfer.target_surviving[0] {
                retained_rate += rate(&words.transfer.previous, i, true) * &d1;
            } else {
                old_rate += rate(&words.transfer.previous, i, true) * &d1;
            }
        }
        if i < words.successor.order[0] {
            next_rate += rate(&words.successor, i, false) * d1;
        }
    }
    let pressure = mu / h * (third / (&square * h * h) - &slope) - rho * old_rate / (&square * h);
    let stress = q(2, 1) * mu * slope / h - &pressure;
    let correction = rho * (next_rate - retained_rate) / (square * h);
    [pressure, stress, correction]
}

#[test]
fn exact_kernel_matches_independent_rationals_across_basis_rates_modes_and_depths() {
    for old_method in [Method::BackwardEuler, Method::RadauIIA] {
        for next_method in [Method::BackwardEuler, Method::RadauIIA] {
            for (mode, &wave) in WAVES.iter().enumerate() {
                for depth in [0.0, 0.25, 0.5, 1.0] {
                    let mut words = fixture();
                    words.mode = mode;
                    words.depth = DetailDepth::new(depth).unwrap();
                    words.transfer.previous.integer_wave = wave;
                    words.successor.integer_wave = wave;
                    words.transfer.previous.temporal = old_method.descriptor();
                    words.successor.temporal = next_method.descriptor();
                    words.transfer.previous.duration = 0.125_f64.to_bits();
                    words.successor.duration = 0.375_f64.to_bits();
                    words.transfer.previous.order[0] = 8;
                    words.transfer.source_order[0] = 8;
                    words.transfer.source_surviving[0] = 8;
                    words.transfer.target_surviving[0] = 2;
                    for i in 0..MAX_VERTICAL {
                        let seed = (i + 1) as f64 / 128.0;
                        words.transfer.previous.source_poloidal[i] = (-seed).to_bits();
                        words.transfer.previous.stage_poloidal[0][i] = (seed * 3.0).to_bits();
                        words.transfer.previous.stage_poloidal[1][i] = (seed * 2.0).to_bits();
                        let endpoint =
                            words.transfer.previous.stage_poloidal[old_method.stages() - 1][i];
                        words.transfer.discarded_poloidal[i] =
                            if (2..8).contains(&i) { endpoint } else { 0 };
                        words.transfer.retained_poloidal[i] = if i < 2 { endpoint } else { 0 };
                        words.successor.source_poloidal[i] = words.transfer.retained_poloidal[i];
                        words.successor.stage_poloidal[0][i] =
                            if i < 2 { (seed * -5.0).to_bits() } else { 0 };
                        words.successor.stage_poloidal[1][i] =
                            if i < 2 { (seed * 7.0).to_bits() } else { 0 };
                    }
                    let actual = kernel::evaluate(&words).unwrap();
                    let expected = reference(&words);
                    for (value, exact) in [
                        &actual.discarded_pressure,
                        &actual.discarded_normal_stress,
                        &actual.signed_rate_jump,
                    ]
                    .into_iter()
                    .zip(&expected)
                    {
                        assert_eq!(&signed(value, &actual.denominator), exact);
                        assert_eq!(value.magnitude.is_zero(), exact == &q(0, 1));
                    }
                    assert_eq!(
                        signed(&actual.pressure_jump, &actual.denominator),
                        -&expected[0] - &expected[2]
                    );
                    assert_eq!(
                        signed(&actual.normal_stress_jump, &actual.denominator),
                        -&expected[1] + &expected[2]
                    );
                }
            }
        }
    }
}

#[test]
fn depth_input_and_arithmetic_capacity_refuse_in_the_assessment_domain() {
    assert_eq!(
        DetailDepth::from_bits((-0.0_f64).to_bits()).unwrap().bits(),
        (-0.0_f64).to_bits()
    );
    for depth in [f64::NAN, f64::INFINITY, -0.25, 1.25] {
        assert_eq!(DetailDepth::new(depth), Err(DetailPressureRefusal::Depth));
    }
    let mut words = fixture();
    words.transfer.previous.source_poloidal[0] = 1;
    assert!(matches!(
        kernel::evaluate(&words),
        Err(DetailPressureRefusal::InputCapacity {
            fractional_bits: 1074,
            ..
        })
    ));
    let mut words = fixture();
    words.successor.duration = 0;
    assert!(matches!(
        kernel::evaluate(&words),
        Err(DetailPressureRefusal::Nonpositive { .. })
    ));
    let mut words = fixture();
    words.successor.source_poloidal[0] = 1.0_f64.to_bits();
    assert!(matches!(
        kernel::evaluate(&words),
        Err(DetailPressureRefusal::Context)
    ));
    let inputs = Inputs {
        values: [const { Register::from_limbs([u64::MAX; 4]) }; 8],
        fractional_bits: 0,
    };
    let jets = Jets {
        discarded_slope: Integer::signed(Register::from_limbs([u64::MAX; 160]), false),
        discarded_third: Integer::ZERO,
        discarded_rate: Integer::ZERO,
        retained_rate: Integer::ZERO,
        successor_rate: Integer::ZERO,
    };
    assert!(kernel::assemble(&inputs, 1, &jets).is_err());
}
