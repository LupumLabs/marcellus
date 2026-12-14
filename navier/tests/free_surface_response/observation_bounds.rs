use super::*;
use navier::reference::Register;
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

fn ratio(value: DetailPressureRatio<'_>) -> Q {
    Q::new(
        natural(value.numerator()),
        natural(value.denominator().register()),
    )
}

fn signed(value: DetailSignedPressureRatio<'_>) -> Q {
    let magnitude = ratio(value.magnitude());
    if value.is_negative() {
        -magnitude
    } else {
        magnitude
    }
}

fn abs(value: &Q) -> Q {
    if value < &q(0, 1) {
        -value
    } else {
        value.clone()
    }
}

// Independent word decoder and binomial basis construction. No rounded matrix,
// native derivative or response readout is used to validate the exact evidence.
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

fn choose(n: usize, k: usize) -> i64 {
    let mut result = 1;
    for i in 0..k {
        result = result * (n - i) as i64 / (i + 1) as i64;
    }
    result
}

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
    let source = decoded(row.source_poloidal[index]);
    let first = decoded(row.stage_poloidal[0][index]);
    let numerator = if row.temporal.stages == 1 {
        first - source
    } else {
        let last = decoded(row.stage_poloidal[1][index]);
        if right {
            q(2, 1) * source - q(9, 2) * first + q(5, 2) * last
        } else {
            q(-4, 1) * source + q(9, 2) * first - q(1, 2) * last
        }
    };
    numerator / decoded(row.duration)
}

pub(super) fn check_reference(bounds: &DetailPressureBounds<'_, '_, '_, '_, '_>) {
    let words = bounds.words();
    let p = words.transfer.previous.parameters.map(decoded);
    let [h, rho, mu, _, _, k0] = &p;
    let square = k0 * k0 * q([1, 4, 5][words.mode], 1);
    let r = decoded(words.depth.bits());
    let mut slope = q(0, 1);
    let mut third = q(0, 1);
    let mut lost_rate = q(0, 1);
    let mut kept_rate = q(0, 1);
    let mut next_rate = q(0, 1);
    for i in 0..MAX_VERTICAL {
        let d1 = derivative(i, &r, 1);
        let d3 = derivative(i, &r, 3);
        slope += decoded(words.transfer.discarded_poloidal[i]) * &d1;
        third += decoded(words.transfer.discarded_poloidal[i]) * d3;
        if i < words.transfer.source_surviving[0] {
            if i < words.transfer.target_surviving[0] {
                kept_rate += rate(&words.transfer.previous, i, true) * &d1;
            } else {
                lost_rate += rate(&words.transfer.previous, i, true) * &d1;
            }
        }
        if i < words.successor.order[0] {
            next_rate += rate(&words.successor, i, false) * d1;
        }
    }
    let pressure = mu / h * (third / (&square * h * h) - &slope) - rho * lost_rate / (&square * h);
    let stress = q(2, 1) * mu * slope / h - &pressure;
    let correction = rho * (next_rate - kept_rate) / (square * h);
    assert_eq!(signed(bounds.discarded_pressure()), pressure);
    assert_eq!(signed(bounds.discarded_normal_stress()), stress);
    assert_eq!(signed(bounds.signed_rate_jump()), correction);
    assert_eq!(ratio(bounds.discarded_pressure_radius()), abs(&pressure));
    assert_eq!(ratio(bounds.discarded_normal_stress_radius()), abs(&stress));
    assert_eq!(ratio(bounds.rate_jump_radius()), abs(&correction));
    assert_eq!(signed(bounds.pressure_jump()), -&pressure - &correction);
    assert_eq!(signed(bounds.normal_stress_jump()), -&stress + &correction);
    assert_eq!(
        ratio(bounds.pressure_jump_radius()),
        abs(&pressure) + abs(&correction)
    );
    assert_eq!(
        ratio(bounds.normal_stress_jump_radius()),
        abs(&stress) + abs(&correction)
    );
}

fn op(poloidal: usize, transverse: usize) -> Operator {
    Operator::new(
        Parameters::new([2.0, 3.0, 5.0, 7.0, 11.0, 0.5]).unwrap(),
        VerticalOrder::new(poloidal, transverse).unwrap(),
    )
    .unwrap()
}

fn initial(order: VerticalOrder) -> Coefficients {
    std::array::from_fn(|m| {
        let mut v = ModeCoefficients::ZERO;
        v.height = [1.0 / 1024.0, -1.0 / 2048.0];
        for (i, out) in v.poloidal.iter_mut().enumerate().take(order.poloidal()) {
            *out = [(i + m + 1) as f64 / 4096.0, -((i + 2) as f64) / 8192.0];
        }
        for out in v.transverse.iter_mut().take(order.transverse()) {
            *out = [1.0 / 512.0, -1.0 / 1024.0];
        }
        v
    })
}

fn advance<'o>(state: &mut State<'o>, duration: f64, method: Method, loads: Loads) -> Receipt<'o> {
    let cell = state
        .operator()
        .traction_cell(state.time(), duration, loads, loads)
        .unwrap();
    state
        .prepare(&cell, method, Limits::default(), &mut budget())
        .unwrap()
        .commit()
}

fn allowance() -> Budget {
    Budget::new(DETAIL_PRESSURE_WORK_BOUND)
}

#[test]
fn actual_captured_switches_produce_exact_radii_and_keep_load_context() {
    let high = op(6, 4);
    let low = op(2, 1);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = high.state(initial(high.order()), 0.0).unwrap();
        let previous = advance(&mut state, 0.125, method, [Traction::ZERO; MODES]);
        let (mut state, transfer) = state.transfer(&low, &previous).unwrap();
        let mut loads = [Traction::ZERO; MODES];
        loads[0].normal = [1.0 / 64.0, -1.0 / 128.0];
        loads[2].shear = [[1.0 / 128.0, 0.0], [0.0, -1.0 / 256.0]];
        let cell = low.traction_cell(state.time(), 0.25, loads, loads).unwrap();
        let prepared = state
            .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
            .unwrap();
        for mode in 0..MODES {
            for phase in 0..2 {
                for depth in [0.0, 0.25, 0.5, 1.0] {
                    let bounds = transfer
                        .pressure_bounds(
                            prepared.receipt(),
                            mode,
                            phase,
                            DetailDepth::new(depth).unwrap(),
                            &mut allowance(),
                        )
                        .unwrap();
                    assert!(bounds.load_words_changed());
                    assert!(std::ptr::eq(bounds.transfer(), &transfer));
                    assert!(std::ptr::eq(bounds.successor(), prepared.receipt()));
                    assert_eq!(
                        bounds.words().transfer,
                        transfer.capture(mode, phase).unwrap()
                    );
                    assert_eq!(
                        bounds.words().successor,
                        prepared
                            .receipt()
                            .capture(mode, phase, 0, Equation::Kinematic)
                            .unwrap()
                    );
                    check_reference(&bounds);
                }
            }
        }
    }
}

#[test]
fn identity_and_transverse_only_switches_preserve_exact_zero_cases() {
    let high = op(6, 4);
    let low = op(2, 1);
    for transverse in [false, true] {
        let mut values = [ModeCoefficients::ZERO; MODES];
        let mut loads = [Traction::ZERO; MODES];
        if transverse {
            for (m, value) in values.iter_mut().enumerate() {
                for out in value.transverse.iter_mut().take(4) {
                    *out = [1.0 / 256.0, -1.0 / 512.0];
                }
                loads[m].shear = [
                    [-f64::from(WAVES[m][1]) / 128.0, 0.0],
                    [f64::from(WAVES[m][0]) / 128.0, 0.0],
                ];
            }
        }
        let mut state = high.state(values, 0.0).unwrap();
        let previous = advance(&mut state, 0.125, Method::RadauIIA, loads);
        let target = if transverse { &low } else { &high };
        let (mut state, transfer) = state.transfer(target, &previous).unwrap();
        let successor = advance(&mut state, 0.125, Method::RadauIIA, loads);
        for mode in 0..MODES {
            for phase in 0..2 {
                let bounds = transfer
                    .pressure_bounds(
                        &successor,
                        mode,
                        phase,
                        DetailDepth::new(0.25).unwrap(),
                        &mut allowance(),
                    )
                    .unwrap();
                for value in [
                    bounds.discarded_pressure(),
                    bounds.discarded_normal_stress(),
                    bounds.signed_rate_jump(),
                    bounds.pressure_jump(),
                    bounds.normal_stress_jump(),
                ] {
                    assert!(value.magnitude().numerator().is_zero());
                    assert!(!value.is_negative());
                }
                assert!(bounds.pressure_jump_radius().numerator().is_zero());
                assert!(bounds.normal_stress_jump_radius().numerator().is_zero());
                check_reference(&bounds);
            }
        }
    }
}

#[test]
fn same_endpoint_with_changed_successor_rates_has_opposite_pressure_stress_corrections() {
    let operator = op(3, 1);
    let zero = [Traction::ZERO; MODES];
    let mut state = operator.rest(0.0).unwrap();
    let previous = advance(&mut state, 0.125, Method::BackwardEuler, zero);
    let (mut state, transfer) = state.transfer(&operator, &previous).unwrap();
    let source = *state.values();
    let mut observed = Vec::new();
    for normal in [0.0, 0.25] {
        let mut loads = zero;
        loads[0].normal[0] = normal;
        let cell = operator
            .traction_cell(state.time(), 0.125, loads, loads)
            .unwrap();
        let prepared = state
            .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
            .unwrap();
        assert_eq!(prepared.receipt().source(), &source);
        let bounds = transfer
            .pressure_bounds(
                prepared.receipt(),
                0,
                0,
                DetailDepth::new(0.25).unwrap(),
                &mut allowance(),
            )
            .unwrap();
        assert!(bounds.discarded_pressure_radius().numerator().is_zero());
        assert!(
            bounds
                .discarded_normal_stress_radius()
                .numerator()
                .is_zero()
        );
        let correction = signed(bounds.signed_rate_jump());
        assert_eq!(signed(bounds.pressure_jump()), -&correction);
        assert_eq!(signed(bounds.normal_stress_jump()), correction);
        assert_eq!(bounds.load_words_changed(), normal != 0.0);
        observed.push(correction);
        check_reference(&bounds);
    }
    assert_eq!(observed[0], q(0, 1));
    assert_ne!(observed[1], q(0, 1));
    assert_eq!(state.values(), &source);
}

#[test]
fn original_duration_and_immediate_coarsen_refine_chain_remain_authoritative() {
    let high = op(6, 4);
    let low = op(2, 1);
    let middle = op(4, 3);
    let mut state = high.state(initial(high.order()), 2.0_f64.powi(40)).unwrap();
    let previous = advance(&mut state, 0.1, Method::RadauIIA, [Traction::ZERO; MODES]);
    let original = previous.capture(0, 0, 0, Equation::Kinematic).unwrap();
    assert_ne!(
        (f64::from_bits(original.stage_times[1]) - f64::from_bits(original.start)).to_bits(),
        original.duration
    );
    let (state, first) = state.transfer(&low, &previous).unwrap();
    assert!(
        first
            .capture(0, 0)
            .unwrap()
            .discarded_poloidal
            .iter()
            .any(|word| *word != 0)
    );
    let (state, up) = state.transfer(&high, &previous).unwrap();
    assert_eq!(up.target_surviving(), low.order());
    let (mut state, back) = state.transfer(&middle, &previous).unwrap();
    let successor = advance(
        &mut state,
        0.2,
        Method::BackwardEuler,
        [Traction::ZERO; MODES],
    );
    for phase in 0..2 {
        let bounds = back
            .pressure_bounds(
                &successor,
                0,
                phase,
                DetailDepth::new(0.25).unwrap(),
                &mut allowance(),
            )
            .unwrap();
        assert_eq!(bounds.words().transfer.source_surviving, [2, 1]);
        assert_eq!(bounds.words().transfer.target_surviving, [2, 1]);
        assert_eq!(bounds.words().transfer.previous.duration, 0.1_f64.to_bits());
        assert!(bounds.discarded_pressure_radius().numerator().is_zero());
        assert!(
            bounds
                .discarded_normal_stress_radius()
                .numerator()
                .is_zero()
        );
        check_reference(&bounds);
    }
}

#[test]
fn mismatches_and_resource_refusals_preserve_owners_and_budget_contract() {
    let high = op(4, 2);
    let low = op(2, 1);
    let impostor = op(2, 1);
    let mut state = high.state(initial(high.order()), 0.0).unwrap();
    let previous = advance(&mut state, 0.125, Method::RadauIIA, [Traction::ZERO; MODES]);
    let (mut state, transfer) = state.transfer(&low, &previous).unwrap();
    let successor = advance(&mut state, 0.125, Method::RadauIIA, [Traction::ZERO; MODES]);
    let snapshot = transfer.capture(0, 0).unwrap();
    let next_snapshot = successor.capture(0, 0, 0, Equation::Kinematic).unwrap();
    let depth = DetailDepth::new(0.25).unwrap();
    let mut untouched = allowance();
    assert!(matches!(
        transfer.pressure_bounds(&successor, MODES, 0, depth, &mut untouched),
        Err(DetailPressureRefusal::Mode)
    ));
    assert!(matches!(
        transfer.pressure_bounds(&successor, 0, 2, depth, &mut untouched),
        Err(DetailPressureRefusal::Phase)
    ));
    assert_eq!(untouched.remaining(), DETAIL_PRESSURE_WORK_BOUND);
    for wrong in [&low, &impostor] {
        let mut other = wrong.rest(transfer.time()).unwrap();
        let wrong_receipt = advance(&mut other, 0.125, Method::RadauIIA, [Traction::ZERO; MODES]);
        assert!(matches!(
            transfer.pressure_bounds(&wrong_receipt, 0, 0, depth, &mut untouched),
            Err(DetailPressureRefusal::Successor)
        ));
    }
    assert_eq!(untouched.remaining(), DETAIL_PRESSURE_WORK_BOUND);
    let mut short = Budget::new(DETAIL_PRESSURE_WORK_BOUND - 1);
    assert!(matches!(
        transfer.pressure_bounds(&successor, 0, 0, depth, &mut short),
        Err(DetailPressureRefusal::Budget)
    ));
    assert_eq!(short.remaining(), DETAIL_PRESSURE_WORK_BOUND - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(DETAIL_PRESSURE_WORK_BOUND, cancellation);
    assert!(matches!(
        transfer.pressure_bounds(&successor, 0, 0, depth, &mut cancelled),
        Err(DetailPressureRefusal::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
    let mut capacity = allowance();
    assert!(matches!(
        transfer.pressure_bounds(
            &successor,
            0,
            0,
            DetailDepth::from_bits(1).unwrap(),
            &mut capacity
        ),
        Err(DetailPressureRefusal::InputCapacity {
            fractional_bits: 1074,
            ..
        })
    ));
    assert_eq!(capacity.remaining(), 0);
    assert_eq!(transfer.capture(0, 0).unwrap(), snapshot);
    assert_eq!(
        successor.capture(0, 0, 0, Equation::Kinematic).unwrap(),
        next_snapshot
    );
    let mut exact = allowance();
    check_reference(
        &transfer
            .pressure_bounds(&successor, 0, 0, depth, &mut exact)
            .unwrap(),
    );
    assert_eq!(exact.remaining(), 0);
}
