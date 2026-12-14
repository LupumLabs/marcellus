use super::*;
use navier::reference::Register;
use num_bigint::BigInt;
use num_rational::BigRational as Q;

fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}
fn dyadic(bits: u64) -> Q {
    let exponent = ((bits >> 52) & 2047) as i32;
    assert_ne!(exponent, 2047);
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        ((1_u64 << 52) | fraction, exponent - 1075)
    };
    let mut value = if power < 0 {
        Q::new(BigInt::from(mantissa), BigInt::from(1) << (-power) as usize)
    } else {
        Q::from_integer(BigInt::from(mantissa) << power as usize)
    };
    if bits >> 63 != 0 {
        value = -value;
    }
    value
}
fn integer<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, d| (n << 64_usize) + BigInt::from(*d))
}
fn ratio(value: SquaredRatio<'_>) -> Q {
    Q::new(
        integer(value.numerator()),
        integer(value.denominator().register()),
    )
}
fn assessed<'r, 'o>(receipt: &'r Receipt<'o>) -> SquaredResidualCharge<'r, 'o> {
    let mut assessment = receipt.residual_assessment();
    let mut work = Budget::new(RESIDUAL_WORK_BOUND);
    assessment.advance(usize::MAX, &mut work).unwrap();
    assert_eq!(work.remaining(), 0);
    match assessment.finish() {
        ResidualOutcome::Complete(charge) => charge,
        other => panic!("{other:?}"),
    }
}

type Polynomial = [[Q; 12]; 3];
fn zero() -> Polynomial {
    std::array::from_fn(|_| std::array::from_fn(|_| q(0)))
}
fn add(a: &Polynomial, b: &Polynomial) -> Polynomial {
    std::array::from_fn(|t| std::array::from_fn(|r| &a[t][r] + &b[t][r]))
}
fn scale(a: &Polynomial, s: &Q) -> Polynomial {
    std::array::from_fn(|t| std::array::from_fn(|r| &a[t][r] * s))
}
fn derivative(a: &Polynomial) -> Polynomial {
    std::array::from_fn(|t| {
        std::array::from_fn(|r| {
            if r < 11 {
                &a[t][r + 1] * q((r + 1) as i64)
            } else {
                q(0)
            }
        })
    })
}
fn rate(a: &Polynomial, dt: &Q) -> Polynomial {
    std::array::from_fn(|t| {
        std::array::from_fn(|r| {
            if t < 2 {
                &a[t + 1][r] * q((t + 1) as i64) / dt
            } else {
                q(0)
            }
        })
    })
}
fn j(a: &Polynomial) -> Polynomial {
    let mut value = zero();
    for t in 0..3 {
        assert!(a[t][11].eq(&q(0)));
        for r in 0..11 {
            let coefficient = &a[t][r] / q((r + 1) as i64);
            value[t][0] += &coefficient;
            value[t][r + 1] -= coefficient;
        }
    }
    value
}
fn moment(a: &Polynomial) -> Q {
    let mut result = q(0);
    for t in 0..3 {
        for u in 0..3 {
            for r in 0..12 {
                for s in 0..12 {
                    if !a[t][r].eq(&q(0)) && !a[u][s].eq(&q(0)) {
                        result += &a[t][r] * &a[u][s] / q(((t + u + 1) * (r + s + 1)) as i64);
                    }
                }
            }
        }
    }
    assert!(result >= q(0));
    result
}
fn time(method: Method, s: Q, f: Q, l: Q) -> [Q; 3] {
    match method {
        Method::BackwardEuler => [s.clone(), f - s, q(0)],
        Method::RadauIIA => [
            s.clone(),
            -q(4) * &s + q(9) * &f / q(2) - &l / q(2),
            q(3) * s - q(9) * f / q(2) + q(3) * l / q(2),
        ],
    }
}
fn legendre(index: usize) -> Vec<Q> {
    let mut before = vec![q(1)];
    if index == 0 {
        return before;
    }
    let mut current = vec![q(-1), q(2)];
    for n in 1..index {
        let mut next = vec![q(0); current.len() + 1];
        for (i, c) in current.iter().enumerate() {
            next[i] -= c * q((2 * n + 1) as i64);
            next[i + 1] += c * q((4 * n + 2) as i64);
        }
        for (i, c) in before.iter().enumerate() {
            next[i] -= c * q(n as i64);
        }
        for c in &mut next {
            *c /= q((n + 1) as i64);
        }
        before = current;
        current = next;
    }
    current
}
fn shape(index: usize, transverse: bool) -> Vec<Q> {
    if !transverse && index == 0 {
        return vec![q(0), q(0), q(1)];
    }
    if !transverse && index == 1 {
        return vec![q(0), q(0), q(-1), q(1)];
    }
    if transverse && index == 0 {
        return vec![q(0), q(1)];
    }
    let p = legendre(index);
    let shift = if transverse { 1 } else { 2 };
    let mut result = vec![q(0); p.len() + shift];
    for (i, c) in p.into_iter().enumerate() {
        result[i + shift] = if transverse {
            c / q((i + 1) as i64)
        } else {
            c / q(((i + 1) * (i + 2)) as i64)
        };
    }
    result
}
fn reconstructed(receipt: &Receipt<'_>, mode: usize, phase: usize, transverse: bool) -> Polynomial {
    let count = if transverse {
        receipt.operator().order().transverse()
    } else {
        receipt.operator().order().poloidal()
    };
    let mut result = zero();
    for i in 0..count {
        let get = |value: &ModeCoefficients| {
            dyadic(
                if transverse {
                    value.transverse[i][phase]
                } else {
                    value.poloidal[i][phase]
                }
                .to_bits(),
            )
        };
        let c = time(
            receipt.method(),
            get(&receipt.source()[mode]),
            get(&receipt.stages()[0][mode]),
            get(&receipt.endpoint()[mode]),
        );
        for (r, p) in shape(i, transverse).iter().enumerate() {
            for t in 0..3 {
                result[t][r] += &c[t] * p;
            }
        }
    }
    result
}
fn height(receipt: &Receipt<'_>, mode: usize, phase: usize) -> Polynomial {
    let mut result = zero();
    let get = |v: &ModeCoefficients| dyadic(v.height[phase].to_bits());
    let c = time(
        receipt.method(),
        get(&receipt.source()[mode]),
        get(&receipt.stages()[0][mode]),
        get(&receipt.endpoint()[mode]),
    );
    for t in 0..3 {
        result[t][0] = c[t].clone();
    }
    result
}
fn exterior(receipt: &Receipt<'_>, mode: usize, phase: usize, component: usize) -> Polynomial {
    let get = |v: &Traction| {
        dyadic(
            if component == 0 {
                v.normal[phase]
            } else {
                v.shear[component - 1][phase]
            }
            .to_bits(),
        )
    };
    let first = get(&receipt.start_load()[mode]);
    let last = get(&receipt.end_load()[mode]);
    let mut p = zero();
    p[0][0] = first.clone();
    p[1][0] = last - first;
    p
}
fn oracle(receipt: &Receipt<'_>) -> [Q; 3] {
    let [h, rho, mu, g, gamma, k0] = receipt.operator().parameters().bits().map(dyadic);
    let dt = dyadic(receipt.duration().to_bits());
    let mut totals = [q(0), q(0), q(0)];
    for (mode, n) in WAVES.iter().enumerate() {
        let wave = [&k0 * q(i64::from(n[0])), &k0 * q(i64::from(n[1]))];
        let lambda = &wave[0] * &wave[0] + &wave[1] * &wave[1];
        let a = &lambda * &h * &h;
        let restoring = &rho * &g + &gamma * &lambda;
        let cp = q(2) * &lambda * &h * &h * &h / &mu + &lambda * &lambda * h.pow(5) / (q(2) * &mu);
        let ct = &h / (&mu * &lambda);
        for phase in 0..2 {
            let w = reconstructed(receipt, mode, phase, false);
            let x = reconstructed(receipt, mode, phase, true);
            let eta = height(receipt, mode, phase);
            let u = add(&derivative(&derivative(&w)), &scale(&w, &a));
            let mut fp = scale(&j(&j(&rate(&w, &dt))), &(&rho * &h));
            fp = add(
                &fp,
                &scale(&j(&derivative(&rate(&w, &dt))), &(&rho / (&lambda * &h))),
            );
            fp = add(&fp, &scale(&j(&derivative(&w)), &(q(4) * &mu / &h)));
            fp = add(
                &fp,
                &scale(
                    &add(&u, &scale(&j(&j(&u)), &a)),
                    &(&mu / (&lambda * h.pow(3))),
                ),
            );
            let normal = add(
                &scale(&eta, &restoring),
                &scale(&exterior(receipt, mode, phase, 0), &q(-1)),
            );
            for t in 0..3 {
                fp[t][0] += &normal[t][0];
                fp[t][1] -= &normal[t][0];
            }
            let mut long = add(
                &scale(&exterior(receipt, mode, 1 - phase, 1), &wave[0]),
                &scale(&exterior(receipt, mode, 1 - phase, 2), &wave[1]),
            );
            if phase == 1 {
                long = scale(&long, &q(-1));
            }
            fp = add(&fp, &scale(&long, &(q(1) / (&lambda * &h))));
            let shear = add(
                &scale(&exterior(receipt, mode, phase, 1), &(-&wave[1])),
                &scale(&exterior(receipt, mode, phase, 2), &wave[0]),
            );
            let mut ft = scale(&j(&rate(&x, &dt)), &(&rho * &h * &lambda));
            ft = add(&ft, &scale(&derivative(&x), &(&mu * &lambda / &h)));
            ft = add(&ft, &scale(&j(&x), &(&mu * &h * &lambda * &lambda)));
            ft = add(&ft, &scale(&shear, &q(-1)));
            let mut kappa = rate(&eta, &dt);
            for t in 0..3 {
                for value in &w[t] {
                    kappa[t][0] -= value;
                }
            }
            totals[0] += &dt * &cp * moment(&fp);
            totals[1] += &dt * &ct * moment(&ft);
            totals[2] += &dt * &restoring * moment(&kappa);
        }
    }
    totals
}

fn original_rows(receipt: &Receipt<'_>) -> Vec<RowWords> {
    let mut rows = Vec::new();
    for mode in 0..MODES {
        for phase in 0..2 {
            for stage in 0..receipt.method().stages() {
                for index in 0..receipt.operator().order().poloidal() {
                    rows.push(
                        receipt
                            .capture(mode, phase, stage, Equation::Poloidal(index))
                            .unwrap(),
                    );
                }
                for index in 0..receipt.operator().order().transverse() {
                    rows.push(
                        receipt
                            .capture(mode, phase, stage, Equation::Transverse(index))
                            .unwrap(),
                    );
                }
                rows.push(
                    receipt
                        .capture(mode, phase, stage, Equation::Kinematic)
                        .unwrap(),
                );
            }
        }
    }
    rows
}

#[test]
fn exact_residual_components_match_independent_rational_polynomials() {
    let away = Parameters::new([1.5, 2.0, 0.25, 1.25, 0.5, 0.5]).unwrap();
    for (order, method, parameters) in [
        (6, Method::BackwardEuler, parameters()),
        (6, Method::RadauIIA, parameters()),
        (8, Method::RadauIIA, away),
    ] {
        let op = Operator::new(parameters, VerticalOrder::new(order, order).unwrap()).unwrap();
        let mut source = [ModeCoefficients::ZERO; MODES];
        for (mode, values) in source.iter_mut().enumerate() {
            values.height = [(mode + 1) as f64 / 128.0, -(mode as f64 + 2.0) / 256.0];
            for (index, phases) in values.poloidal[..order].iter_mut().enumerate() {
                let value = (1 + mode * order + index) as f64 / 4096.0;
                *phases = [value, -value - 1.0 / 8192.0];
            }
            for (index, phases) in values.transverse[..order].iter_mut().enumerate() {
                let value = (1 + mode * order + index) as f64 / 2048.0;
                *phases = [-value, value + 1.0 / 4096.0];
            }
        }
        source[0].transverse[0][0] = -0.0;
        let mut state = op.state(source, 0.0).unwrap();
        let mut first = [Traction::ZERO; MODES];
        let mut last = first;
        for m in 0..MODES {
            first[m].normal = [0.01 * (m + 1) as f64, -0.02];
            last[m].normal = [-0.03, 0.04];
            first[m].shear = [[0.05, -0.06], [0.07, -0.08]];
            last[m].shear = [[-0.02, 0.01], [-0.04, 0.03]];
        }
        let cell = op.traction_cell(0.0, 0.03125, first, last).unwrap();
        let pending = state
            .prepare(&cell, method, Limits::default(), &mut budget())
            .unwrap();
        let before = original_rows(pending.receipt());
        let expected = oracle(pending.receipt());
        let completed = assessed(pending.receipt());
        assert_eq!(ratio(completed.poloidal()), expected[0]);
        assert_eq!(ratio(completed.transverse()), expected[1]);
        assert_eq!(ratio(completed.kinematic()), expected[2]);
        assert_eq!(ratio(completed.total()), expected.into_iter().sum::<Q>());
        assert!(std::ptr::eq(completed.receipt(), pending.receipt()));
        assert_eq!(original_rows(completed.receipt()), before);
    }
    eprintln!(
        "residual_workspace={} work_bound={}",
        RESIDUAL_WORKSPACE_BYTES, RESIDUAL_WORK_BOUND
    );
}

#[test]
fn budgets_cancellation_and_finish_preserve_the_actual_producer() {
    let op = operator(2);
    let mut state = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.25, [Traction::ZERO; 3], [Traction::ZERO; 3])
        .unwrap();
    let pending = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    let mut a = pending.residual_assessment();
    let initial = a.progress();
    a.advance(0, &mut Budget::new(0)).unwrap();
    assert_eq!(a.progress(), initial);
    assert_eq!(
        a.advance(1, &mut Budget::new(0)),
        Err(ResidualRefusal::Budget)
    );
    assert_eq!(a.progress(), initial);
    let cancel = Cancellation::default();
    cancel.cancel();
    let mut work = Budget::with_cancellation(5, cancel);
    a.advance(0, &mut work).unwrap();
    assert_eq!(work.remaining(), 5);
    assert_eq!(a.progress(), initial);
    assert_eq!(a.advance(1, &mut work), Err(ResidualRefusal::Cancelled));
    assert_eq!(work.remaining(), 4);
    assert_eq!(a.progress(), initial);
    a.advance(17, &mut Budget::new(17)).unwrap();
    let progress = a.progress();
    assert_eq!(progress.completed_batches, 17);
    let mut a = match a.finish() {
        ResidualOutcome::Pending(a) => a,
        other => panic!("{other:?}"),
    };
    assert_eq!(a.progress(), progress);
    a.advance(usize::MAX, &mut Budget::new(RESIDUAL_WORK_BOUND - 17))
        .unwrap();
    let complete = a.progress();
    let cancel = Cancellation::default();
    cancel.cancel();
    let mut exhausted = Budget::with_cancellation(0, cancel);
    a.advance(usize::MAX, &mut exhausted).unwrap();
    assert_eq!(a.progress(), complete);
    assert_eq!(exhausted.remaining(), 0);
    let charge = match a.finish() {
        ResidualOutcome::Complete(c) => c,
        other => panic!("{other:?}"),
    };
    assert!(ratio(charge.total()).eq(&q(0)));
    drop(pending);
    assert_eq!(*state.values(), [ModeCoefficients::ZERO; 3]);
    assert_eq!(state.steps(), 0);
}

#[test]
fn assessment_capacity_is_distinct_from_positive_parameter_admission() {
    let op = operator(2);
    let mut state = op.rest(0.0).unwrap();
    let mut loads = [Traction::ZERO; 3];
    loads[0].normal = [1e-100, 0.0];
    let cell = op.traction_cell(0.0, 0.25, loads, loads).unwrap();
    let pending = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let mut a = pending.residual_assessment();
    let mut work = Budget::new(RESIDUAL_WORK_BOUND);
    let error = a.advance(usize::MAX, &mut work).unwrap_err();
    assert!(matches!(
        error,
        ResidualRefusal::Terminal(ResidualTerminal::InputCapacity { .. })
    ));
    let p = a.progress();
    let spent = work.remaining();
    assert_eq!(a.advance(10, &mut work), Err(error));
    assert_eq!(a.progress(), p);
    assert_eq!(work.remaining(), spent);
    assert!(matches!(
        a.finish(),
        ResidualOutcome::Refused {
            reason: ResidualTerminal::InputCapacity { .. },
            ..
        }
    ));
}

#[test]
fn zero_retained_transverse_row_still_has_an_omitted_direction_defect() {
    let op = Operator::new(Parameters::new([1.0; 6]).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut values = [ModeCoefficients::ZERO; 3];
    values[0].transverse[0][0] = 3.0;
    let mut state = op.state(values, 0.0).unwrap();
    let mut force = [Traction::ZERO; 3];
    force[0].shear[1][0] = 4.0;
    let dt = 2.0_f64.powi(-20);
    let cell = op.traction_cell(0.0, dt, force, force).unwrap();
    let pending = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    // χ=3r is stationary. The full primitive defect is (1-3r²)/2;
    // its retained g=1 moment is exactly zero, its omitted g=r² moment is not.
    assert_eq!(pending.receipt().endpoint()[0].transverse[0][0], 3.0);
    assert_eq!(q(1) / q(2) - q(3) / (q(2) * q(3)), q(0));
    assert_eq!(q(1) / (q(2) * q(3)) - q(3) / (q(2) * q(5)), -q(2) / q(15));
    let charge = assessed(pending.receipt());
    assert!(ratio(charge.poloidal()).eq(&q(0)));
    assert!(ratio(charge.kinematic()).eq(&q(0)));
    assert_eq!(ratio(charge.transverse()), dyadic(dt.to_bits()) / q(5));
    assert_eq!(ratio(charge.total()), ratio(charge.transverse()));
}

#[test]
fn canonical_scale_ignores_signed_zero_and_trailing_binary_powers() {
    let op = Operator::new(Parameters::new([1.0; 6]).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut values = [ModeCoefficients::ZERO; 3];
    for v in &mut values {
        for p in &mut v.poloidal {
            *p = [-0.0; 2];
        }
        for p in &mut v.transverse {
            *p = [-0.0; 2];
        }
        v.height = [-0.0; 2];
    }
    let mut state = op.state(values, 0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.25, [Traction::ZERO; 3], [Traction::ZERO; 3])
        .unwrap();
    let pending = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let charge = assessed(pending.receipt());
    // The minimal S is4, rather than the unnormalized mantissa scale2^54.
    let s = BigInt::from(4);
    let l = BigInt::from(5_040);
    let p = BigInt::from(27_720);
    let expected = BigInt::from(2)
        * l.pow(2)
        * BigInt::from(20)
        * &s
        * s.pow(2)
        * s.pow(3)
        * s.pow(19)
        * p.pow(4)
        * BigInt::from(321_253_732_800_u64);
    assert_eq!(integer(charge.total().denominator().register()), expected);
    assert!(ratio(charge.total()).eq(&q(0)));
}

#[test]
fn exact_duration_charge_is_separate_from_recorded_clock_rounding() {
    let op = operator(2);
    let mut charges = Vec::new();
    let mut first = [Traction::ZERO; 3];
    let mut last = first;
    first[0].normal = [0.125, -0.25];
    last[0].shear[0] = [0.25, -0.125];
    for start in [0.0, 1e12] {
        let mut state = op.rest(start).unwrap();
        let cell = op.traction_cell(start, 0.1, first, last).unwrap();
        let pending = state
            .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
            .unwrap();
        let charge = assessed(pending.receipt());
        assert_eq!(charge.chart().start_bits, start.to_bits());
        assert_eq!(charge.chart().duration_bits, 0.1_f64.to_bits());
        assert!(charge.chart().clock_defect_nonzero.iter().any(|v| *v));
        assert_eq!(charge.chart().strict_recorded_order, [true; 2]);
        charges.push(ratio(charge.total()));
    }
    assert_eq!(charges[0], charges[1]);
    let state = op.rest(1e20).unwrap();
    assert!(matches!(
        op.traction_cell(1e20, 1.0, first, last),
        Err(Error::Time)
    ));
    assert_eq!(state.time(), 1e20);
    assert_eq!(state.steps(), 0);
}

// The same fixed1/32-second affine exterior history as refinement.rs.
fn benchmark_pulse(t: f64, mode: usize) -> Traction {
    if t == 0.0 || t == 2.0 {
        return Traction::ZERO;
    }
    let envelope = (0.5 * std::f64::consts::PI * t).sin().powi(2) / (mode + 1) as f64;
    let n = WAVES[mode];
    let scale = f64::from(n[0] * n[0] + n[1] * n[1]).sqrt();
    let mut value = Traction {
        normal: [0.02 * envelope, -0.01 * envelope],
        shear: [[0.0; 2]; 2],
    };
    for p in 0..2 {
        let longitudinal = [0.003, 0.004][p] * envelope;
        let transverse = [-0.004, 0.002][p] * envelope;
        value.shear[0][p] = (f64::from(n[0]) * longitudinal - f64::from(n[1]) * transverse) / scale;
        value.shear[1][p] = (f64::from(n[1]) * longitudinal + f64::from(n[0]) * transverse) / scale;
    }
    value
}
fn benchmark_loads(t: f64) -> Loads {
    let cell = (t * 32.0).floor().min(63.0);
    let fraction = t * 32.0 - cell;
    std::array::from_fn(|m| {
        let a = benchmark_pulse(cell / 32.0, m);
        let b = benchmark_pulse((cell + 1.0) / 32.0, m);
        let mut value = Traction::ZERO;
        for p in 0..2 {
            value.normal[p] = (1.0 - fraction) * a.normal[p] + fraction * b.normal[p];
            for j in 0..2 {
                value.shear[j][p] = (1.0 - fraction) * a.shear[j][p] + fraction * b.shear[j][p];
            }
        }
        value
    })
}
// Numerical log observation only: the production result remains an exact ratio.
fn approximate(value: &Q) -> f64 {
    let ns = value.numer().bits().saturating_sub(53);
    let ds = value.denom().bits().saturating_sub(53);
    let n = u64::try_from(value.numer() >> ns as usize).unwrap();
    let d = u64::try_from(value.denom() >> ds as usize).unwrap();
    n as f64 / d as f64 * 2.0_f64.powi(ns as i32 - ds as i32)
}

#[test]
fn fixed_regime_single_cell_assessment_comparison() {
    // Existing first regime, horizon0.5s, final cell only. Comparing Q/dt
    // separates cell duration from this modal-metric residual observation.
    for per_second in [128, 256] {
        let dt = 1.0 / per_second as f64;
        let mut endpoints = Vec::new();
        for order in [2, 4, 6, 8] {
            let profile = if order == 2 {
                VerticalOrder::STARTING
            } else {
                VerticalOrder::new(order, order).unwrap()
            };
            let op = Operator::new(parameters(), profile).unwrap();
            let mut state = op.rest(0.0).unwrap();
            for step in 0..per_second / 2 {
                let t = step as f64 / per_second as f64;
                let cell = op
                    .traction_cell(t, dt, benchmark_loads(t), benchmark_loads(t + dt))
                    .unwrap();
                let pending = state
                    .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
                    .unwrap();
                if step + 1 == per_second / 2 {
                    let charge = assessed(pending.receipt());
                    let total = ratio(charge.total());
                    let d = dyadic(dt.to_bits());
                    let components = [
                        ratio(charge.poloidal()) / &d,
                        ratio(charge.transverse()) / &d,
                        ratio(charge.kinematic()) / &d,
                    ];
                    eprintln!(
                        "residual_first_regime T=.5 order={order} dt={dt} Q={:.9e} rates=[{:.9e},{:.9e},{:.9e}]",
                        approximate(&total),
                        approximate(&components[0]),
                        approximate(&components[1]),
                        approximate(&components[2])
                    );
                    assert_eq!(total, components.iter().cloned().sum::<Q>() * &d);
                    endpoints.push(components.into_iter().sum::<Q>());
                }
                pending.commit();
            }
        }
        assert!(
            endpoints[3] < endpoints[0],
            "named first-regime full-modal charge did not improve under enrichment"
        );
    }
}
