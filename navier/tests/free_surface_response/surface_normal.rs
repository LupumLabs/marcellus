use super::*;
use navier::free_surface::phase::TurnCoordinate;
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

fn signed(value: SurfaceNormalCoefficient<'_>) -> Q {
    let result = Q::new(
        natural(value.numerator()),
        natural(value.denominator().register()),
    );
    if value.is_negative() { -result } else { result }
}

// Independent binary64 decoder, with no use of native canonical-word helpers.
fn decoded(bits: u64) -> Q {
    let exponent = ((bits >> 52) & 2047) as i32;
    assert!(exponent < 2047);
    let mantissa = bits & ((1_u64 << 52) - 1);
    let (mantissa, exponent) = if exponent == 0 {
        (mantissa, -1074)
    } else {
        (mantissa | (1_u64 << 52), exponent - 1075)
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

// Independently expand the integrated shifted-Legendre polynomial and
// differentiate it at r=1. No top-weight table or native basis call is reused.
fn derivative(index: usize, order: usize) -> Q {
    let mut result = q(0, 1);
    for power in order..=index.max(1) + 2 {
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
        let factor = (0..order).map(|j| (power - j) as i64).product();
        result += coefficient * q(factor, 1);
    }
    result
}

// Differentiate exact Lagrange products at the declared endpoint. This avoids
// validating the native hard-coded BE/Radau rate numerator with the same formula.
fn lagrange_rate(row: &RowWords, index: usize, end: bool, duration: Q) -> Q {
    let nodes = if row.temporal.stages == 1 {
        vec![q(0, 1), q(1, 1)]
    } else {
        vec![q(0, 1), q(1, 3), q(1, 1)]
    };
    let values = [
        row.source_poloidal[index],
        row.stage_poloidal[0][index],
        row.stage_poloidal[1][index],
    ];
    let target = q(i64::from(end), 1);
    let mut result = q(0, 1);
    for i in 0..nodes.len() {
        for j in 0..nodes.len() {
            if i == j {
                continue;
            }
            let mut weight = q(1, 1) / (&nodes[i] - &nodes[j]);
            for k in 0..nodes.len() {
                if k != i && k != j {
                    weight *= (&target - &nodes[k]) / (&nodes[i] - &nodes[k]);
                }
            }
            result += decoded(values[i]) * weight;
        }
    }
    result / duration
}

fn oracle(terms: &SurfaceNormalTerms<'_, '_>) -> [Q; 5] {
    let words = terms.words();
    let row = &words.row;
    let end = words.side == SurfaceNormalSide::EndLeft;
    let [h, rho, mu, g, gamma, k0] = row.parameters.map(decoded);
    let square = &k0 * &k0 * q([1, 4, 5][words.mode], 1);
    let height = decoded(if end {
        row.stage_height[row.temporal.stages - 1]
    } else {
        row.source_height
    });
    let normal = decoded(row.original_load[usize::from(end)][0][words.phase]);
    let restoring = (rho.clone() * g + gamma * &square) * height;
    let mut slope = q(0, 1);
    let mut third = q(0, 1);
    let mut rate_slope = q(0, 1);
    for i in 0..row.order[0] {
        let value = decoded(if end {
            row.stage_poloidal[row.temporal.stages - 1][i]
        } else {
            row.source_poloidal[i]
        });
        slope += &value * derivative(i, 1);
        third += value * derivative(i, 3);
        rate_slope += lagrange_rate(row, i, end, decoded(row.duration)) * derivative(i, 1);
    }
    let pressure =
        &mu / &h * (third / (&square * &h * &h) - &slope) - &rho * &rate_slope / (&square * &h);
    let stress = q(2, 1) * mu * slope / h - pressure;
    let center = &normal - &restoring;
    let defect = &center - &stress;
    [normal, restoring, stress, center, defect]
}

fn check(terms: &SurfaceNormalTerms<'_, '_>) {
    let coefficients = [
        terms.applied_normal_coefficient(),
        terms.restoring_normal_coefficient(),
        terms.reference_stress_coefficient(),
        terms.balance_center_coefficient(),
        terms.normal_defect_coefficient(),
    ];
    assert_eq!(coefficients.map(signed), oracle(terms));
    assert!(!coefficients[0].denominator().register().is_zero());
    for coefficient in coefficients {
        assert!(std::ptr::eq(
            coefficient.denominator(),
            coefficients[0].denominator()
        ));
        if coefficient.numerator().is_zero() {
            assert!(!coefficient.is_negative());
        }
    }
}

fn initial(order: VerticalOrder) -> Coefficients {
    std::array::from_fn(|m| {
        let mut value = ModeCoefficients::ZERO;
        value.height = [(m + 1) as f64 / 64.0, -1.0 / 128.0];
        for (i, coefficient) in value.poloidal.iter_mut().enumerate().take(order.poloidal()) {
            *coefficient = [(m + i + 1) as f64 / 256.0, -(i as f64 + 2.0) / 512.0];
        }
        value
    })
}

fn loads(sign: f64) -> Loads {
    std::array::from_fn(|m| Traction {
        normal: [sign * (m + 1) as f64 / 8.0, -sign * (m + 2) as f64 / 16.0],
        shear: [[sign / 16.0, -sign / 32.0], [sign / 64.0, sign / 128.0]],
    })
}

fn allowance() -> Budget {
    Budget::new(SURFACE_NORMAL_WORK_BOUND)
}
fn point() -> [TurnCoordinate; 2] {
    [TurnCoordinate::from_word(0); 2]
}

#[test]
fn exact_original_word_oracle_covers_both_methods_signs_phases_sides_and_all_shapes() {
    let op = operator(MAX_VERTICAL);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        for sign in [-1.0, 1.0] {
            let mut state = op.state(initial(op.order()), 0.0).unwrap();
            let cell = op
                .traction_cell(0.0, 0.125, loads(sign), loads(-2.0 * sign))
                .unwrap();
            let prepared = state
                .prepare(&cell, method, Limits::default(), &mut budget())
                .unwrap();
            for mode in 0..MODES {
                for phase in 0..2 {
                    for side in [SurfaceNormalSide::StartRight, SurfaceNormalSide::EndLeft] {
                        let mut work = allowance();
                        let terms = prepared
                            .receipt()
                            .surface_normal_terms(mode, phase, side, &mut work)
                            .unwrap();
                        assert_eq!(work.remaining(), 0);
                        assert!(std::ptr::eq(terms.receipt(), prepared.receipt()));
                        assert_eq!(
                            terms.words().row,
                            prepared
                                .capture(mode, phase, 0, Equation::Kinematic)
                                .unwrap()
                        );
                        check(&terms);
                        assert_ne!(signed(terms.normal_defect_coefficient()), q(0, 1));
                        let endpoint = usize::from(side == SurfaceNormalSide::EndLeft);
                        assert_eq!(
                            signed(terms.applied_normal_coefficient()),
                            decoded(terms.words().row.original_load[endpoint][0][phase])
                        );
                    }
                }
            }
            prepared.cancel();
            assert_eq!(state.steps(), 0);
        }
    }
}

#[test]
fn physical_duration_not_rounded_recorded_clock_difference_defines_endpoint_rate() {
    let op = operator(4);
    let start = 2.0_f64.powi(52);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = op.state(initial(op.order()), start).unwrap();
        let cell = op
            .traction_cell(start, 4.5, loads(1.0), loads(-1.0))
            .unwrap();
        let receipt = state
            .prepare(&cell, method, Limits::default(), &mut budget())
            .unwrap()
            .commit();
        let rounded_duration = state.time() - start;
        assert_ne!(rounded_duration, receipt.duration());
        for side in [SurfaceNormalSide::StartRight, SurfaceNormalSide::EndLeft] {
            let terms = receipt
                .surface_normal_terms(0, 1, side, &mut allowance())
                .unwrap();
            check(&terms);
            let row = &terms.words().row;
            let end = side == SurfaceNormalSide::EndLeft;
            assert_ne!(
                lagrange_rate(row, 0, end, decoded(row.duration)),
                lagrange_rate(row, 0, end, decoded(rounded_duration.to_bits()))
            );
        }
    }
}

#[test]
fn static_balance_retains_both_signed_loads_and_zero_has_canonical_sign() {
    let op = Operator::new(Parameters::new([1.0; 6]).unwrap(), VerticalOrder::STARTING).unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut values = [ModeCoefficients::ZERO; MODES];
        let mut applied = [Traction::ZERO; MODES];
        for m in 0..MODES {
            values[m].height = [0.125, -0.25];
            applied[m].normal = values[m].height.map(|height| [2.0, 5.0, 6.0][m] * height);
        }
        let mut state = op.state(values, 0.0).unwrap();
        let cell = op.traction_cell(0.0, 0.125, applied, applied).unwrap();
        let prepared = state
            .prepare(&cell, method, Limits::default(), &mut budget())
            .unwrap();
        for m in 0..MODES {
            for p in 0..2 {
                let terms = prepared
                    .receipt()
                    .surface_normal_terms(m, p, SurfaceNormalSide::StartRight, &mut allowance())
                    .unwrap();
                check(&terms);
                assert_eq!(signed(terms.balance_center_coefficient()), q(0, 1));
                assert_eq!(
                    signed(terms.normal_defect_coefficient()),
                    -signed(terms.reference_stress_coefficient())
                );
            }
        }
        prepared.cancel();
        let mut rest = op.rest(0.0).unwrap();
        let cell = op
            .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
            .unwrap();
        let receipt = rest
            .prepare(&cell, method, Limits::default(), &mut budget())
            .unwrap()
            .commit();
        for side in [SurfaceNormalSide::StartRight, SurfaceNormalSide::EndLeft] {
            let terms = receipt
                .surface_normal_terms(0, 0, side, &mut allowance())
                .unwrap();
            check(&terms);
            assert_eq!(signed(terms.normal_defect_coefficient()), q(0, 1));
        }
    }
}

#[test]
fn selection_budget_capacity_and_cancellation_leave_candidate_and_source_intact() {
    let op = operator(2);
    let mut values = [ModeCoefficients::ZERO; MODES];
    values[0].height[0] = 2.0_f64.powi(-300);
    let mut state = op.state(values, 0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.125, loads(1.0), loads(2.0))
        .unwrap();
    let prepared = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    let query = |m, p, b: &mut Budget| {
        prepared
            .receipt()
            .surface_normal_terms(m, p, SurfaceNormalSide::StartRight, b)
    };
    let mut none = Budget::new(0);
    assert!(matches!(
        query(MODES, 0, &mut none),
        Err(SurfaceNormalRefusal::Mode)
    ));
    assert!(matches!(
        query(0, 2, &mut none),
        Err(SurfaceNormalRefusal::Phase)
    ));
    assert_eq!(none.remaining(), 0);
    let mut short = Budget::new(SURFACE_NORMAL_WORK_BOUND - 1);
    assert!(matches!(
        query(0, 0, &mut short),
        Err(SurfaceNormalRefusal::Budget)
    ));
    assert_eq!(short.remaining(), SURFACE_NORMAL_WORK_BOUND - 1);
    let mut enough = allowance();
    assert!(matches!(
        query(0, 0, &mut enough),
        Err(SurfaceNormalRefusal::InputCapacity { .. })
    ));
    assert_eq!(enough.remaining(), 0);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(SURFACE_NORMAL_WORK_BOUND, cancellation);
    assert!(matches!(
        query(0, 0, &mut cancelled),
        Err(SurfaceNormalRefusal::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
    assert_eq!(prepared.receipt().source(), &values);
    prepared.cancel();
    assert_eq!(state.values(), &values);
    assert_eq!(state.steps(), 0);
    assert_eq!(state.time(), 0.0);
}

#[test]
fn probe_authenticates_surface_site_actual_cell_and_history_before_work() {
    let op = operator(4);
    let foreign = operator(4);
    let mut state = op.state(initial(op.order()), 0.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(), DetailDepth::new(1.0).unwrap());
    let mut bottom = ResponseProbe::bind(&state, point(), DetailDepth::new(0.0).unwrap());
    let stale = ResponseProbe::bind(&state, point(), DetailDepth::new(1.0).unwrap());
    let foreign_state = foreign.rest(0.0).unwrap();
    let foreign_probe =
        ResponseProbe::bind(&foreign_state, point(), DetailDepth::new(1.0).unwrap());
    let cell = op
        .traction_cell(0.0, 0.125, loads(1.0), loads(-1.0))
        .unwrap();
    let prepared = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    let committed = probe.commit(prepared, &mut budget()).unwrap();
    bottom.follow_commit(&committed, &mut budget()).unwrap();
    let mut none = Budget::new(0);
    for wrong in [&stale, &foreign_probe] {
        assert!(matches!(
            wrong.surface_normal_terms(&committed, 0, 0, SurfaceNormalSide::StartRight, &mut none),
            Err(ProbeSurfaceNormalRefusal::History)
        ));
    }
    assert!(matches!(
        bottom.surface_normal_terms(&committed, 0, 0, SurfaceNormalSide::StartRight, &mut none),
        Err(ProbeSurfaceNormalRefusal::Depth)
    ));
    assert_eq!(none.remaining(), 0);
    let before = (
        probe.steps(),
        probe.time_bits(),
        state.steps(),
        state.time().to_bits(),
        *state.values(),
    );
    for side in [SurfaceNormalSide::StartRight, SurfaceNormalSide::EndLeft] {
        let mut work = Budget::new(PROBE_SURFACE_NORMAL_WORK);
        let terms = probe
            .surface_normal_terms(&committed, 2, 1, side, &mut work)
            .unwrap();
        assert!(std::ptr::eq(terms.cell(), &committed));
        assert!(std::ptr::eq(terms.terms().receipt(), committed.receipt()));
        assert_eq!(terms.location(), probe.location());
        assert_eq!(terms.instant().side(), side.probe_side());
        assert_eq!(terms.instant().theta_bits(), side.theta_bits());
        assert_eq!(terms.instant().duration_bits(), 0.125_f64.to_bits());
        assert_eq!(work.remaining(), 0);
        check(terms.terms());
    }
    assert_eq!(
        (
            probe.steps(),
            probe.time_bits(),
            state.steps(),
            state.time().to_bits(),
            *state.values()
        ),
        before
    );
    let mut short = Budget::new(PROBE_SURFACE_NORMAL_WORK - 1);
    assert!(matches!(
        probe.surface_normal_terms(&committed, 0, 0, SurfaceNormalSide::EndLeft, &mut short),
        Err(ProbeSurfaceNormalRefusal::Budget)
    ));
    assert_eq!(short.remaining(), PROBE_SURFACE_NORMAL_WORK - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(PROBE_SURFACE_NORMAL_WORK, cancellation);
    assert!(matches!(
        probe.surface_normal_terms(&committed, 0, 0, SurfaceNormalSide::EndLeft, &mut cancelled),
        Err(ProbeSurfaceNormalRefusal::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
}
