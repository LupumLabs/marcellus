use super::*;
use navier::free_surface::phase::TurnCoordinate;

const ZERO: Loads = [Traction::ZERO; MODES];

fn point(word: u64) -> [TurnCoordinate; 2] {
    [
        TurnCoordinate::from_word(word),
        TurnCoordinate::from_word(word / 2),
    ]
}

fn initial(order: VerticalOrder) -> Coefficients {
    std::array::from_fn(|m| {
        let mut value = ModeCoefficients::ZERO;
        value.height = [(m + 1) as f64 / 1024.0, -1.0 / 2048.0];
        for (i, coefficient) in value.poloidal.iter_mut().enumerate().take(order.poloidal()) {
            *coefficient = [(i + m + 1) as f64 / 4096.0, -1.0 / 8192.0];
        }
        for coefficient in value.transverse.iter_mut().take(order.transverse()) {
            *coefficient = [1.0 / 512.0, -1.0 / 1024.0];
        }
        value
    })
}

fn loads(scale: f64) -> Loads {
    std::array::from_fn(|m| Traction {
        normal: [scale * (m + 1) as f64 / 128.0, -scale / 256.0],
        shear: [[scale / 1024.0, -scale / 512.0], [scale / 2048.0, 0.0]],
    })
}

fn advance<'o>(
    probe: &mut ResponseProbe<'o>,
    state: &mut State<'o>,
    duration: f64,
    method: Method,
    start: Loads,
    end: Loads,
) -> ProbedCell<'o> {
    let cell = state
        .operator()
        .traction_cell(state.time(), duration, start, end)
        .unwrap();
    let prepared = state
        .prepare(&cell, method, Limits::default(), &mut budget())
        .unwrap();
    probe.commit(prepared, &mut budget()).unwrap()
}

fn ordinary<'o>(state: &mut State<'o>, duration: f64, method: Method) -> Receipt<'o> {
    let cell = state
        .operator()
        .traction_cell(state.time(), duration, ZERO, ZERO)
        .unwrap();
    state
        .prepare(&cell, method, Limits::default(), &mut budget())
        .unwrap()
        .commit()
}

fn state_words(state: &State<'_>) -> (u64, u64, Vec<u64>) {
    (
        state.time().to_bits(),
        state.steps(),
        state
            .values()
            .iter()
            .flat_map(|v| v.poloidal.iter().chain(&v.transverse).chain([&v.height]))
            .flatten()
            .map(|v| v.to_bits())
            .collect(),
    )
}

fn readout_words(value: &BulkReadout) -> Vec<u64> {
    [value.spatial.height]
        .into_iter()
        .chain(value.spatial.gradient)
        .chain(value.spatial.graph_normal)
        .chain(value.spatial.velocity)
        .chain(value.spatial.tangential_viscous_stress)
        .chain([
            value.spatial.normal_viscous_stress,
            value.dynamic_pressure,
            value.normal_traction,
        ])
        .chain(value.momentum_residual)
        .map(f64::to_bits)
        .collect()
}

fn check_phases(sample: &ProbeTransferSample<'_, '_, '_, '_>) {
    for m in 0..MODES {
        for p in 0..2 {
            super::observation_bounds::check_reference(sample.phase_bounds(m, p).unwrap());
        }
    }
    assert!(sample.phase_bounds(MODES, 0).is_none());
    assert!(sample.phase_bounds(0, 2).is_none());
}

#[test]
fn two_sites_follow_one_actual_commit_history_and_keep_temporal_provenance() {
    let op = operator(4);
    let mut state = op.state(initial(op.order()), 0.0).unwrap();
    let mut first = ResponseProbe::bind(&state, point(1 << 61), DetailDepth::new(0.25).unwrap());
    let mut second = ResponseProbe::bind(&state, point(1 << 62), DetailDepth::new(0.75).unwrap());
    let sites = [first.location(), second.location()];
    let mut previous = None;
    for step in 1..=4 {
        let cell = advance(
            &mut first,
            &mut state,
            0.125,
            Method::RadauIIA,
            loads((step - 1) as f64),
            loads(step as f64),
        );
        assert!(matches!(
            second.sample(&cell, 0.5, &mut budget()),
            Err(ProbeError::History)
        ));
        second.follow_commit(&cell, &mut budget()).unwrap();
        for probe in [&first, &second] {
            for (theta, side) in [
                (0.0, ProbeSide::StartRight),
                (0.375, ProbeSide::Interior),
                (1.0, ProbeSide::EndLeft),
            ] {
                let sample = probe.sample(&cell, theta, &mut budget()).unwrap();
                let location = sample.location();
                let direct = cell
                    .receipt()
                    .bulk_readout(
                        theta,
                        location.point(),
                        f64::from_bits(location.depth().bits()),
                    )
                    .unwrap();
                assert_eq!(readout_words(sample.numerical()), readout_words(&direct));
                assert_eq!(sample.instant().side(), side);
                assert_eq!(sample.instant().duration_bits(), 0.125_f64.to_bits());
                assert_eq!(sample.instant().theta_bits(), theta.to_bits());
                assert_eq!(sample.instant().temporal(), Method::RadauIIA.descriptor());
                assert_eq!(location.parameters(), parameters());
                assert_eq!(sample.cell().steps(), step);
                assert_eq!(
                    sample.applied_traction(),
                    cell.receipt()
                        .applied_traction(theta, location.point())
                        .unwrap()
                );
            }
        }
        assert_eq!([first.location(), second.location()], sites);
        assert_eq!(first.steps(), state.steps());
        assert_eq!(second.time_bits(), state.time().to_bits());
        if let Some(old) = previous {
            assert!(matches!(
                first.sample(&old, 1.0, &mut budget()),
                Err(ProbeError::History)
            ));
        }
        previous = Some(cell);
    }
}

#[test]
fn previews_do_not_install_and_commit_refusals_return_prepared_authority() {
    let op = operator(3);
    let mut state = op.rest(0.0).unwrap();
    let original = state_words(&state);
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(0.5).unwrap());
    let cell = op.traction_cell(0.0, 0.125, ZERO, loads(1.0)).unwrap();
    let prepared = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    let preview = probe.preview(&prepared, 0.0, &mut budget()).unwrap();
    assert_eq!(preview.instant().side(), ProbeSide::StartRight);
    assert_eq!(probe.steps(), 0);
    assert_eq!(probe.time_bits(), original.0);
    assert_eq!(preview.receipt().duration().to_bits(), 0.125_f64.to_bits());
    let mut short = Budget::new(PROBE_COMMIT_WORK - 1);
    let refusal = probe.commit(prepared, &mut short).unwrap_err();
    assert_eq!(refusal.error(), &ProbeError::Budget);
    assert_eq!(short.remaining(), PROBE_COMMIT_WORK - 1);
    assert_eq!(probe.steps(), 0);
    let (_, prepared) = refusal.into_parts();
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(PROBE_COMMIT_WORK, cancellation);
    let refusal = probe.commit(prepared, &mut cancelled).unwrap_err();
    assert_eq!(refusal.error(), &ProbeError::Cancelled);
    assert_eq!(cancelled.remaining(), 0);
    let (_, prepared) = refusal.into_parts();
    prepared.cancel();
    assert_eq!(state_words(&state), original);
    let committed = advance(
        &mut probe,
        &mut state,
        0.125,
        Method::RadauIIA,
        ZERO,
        loads(1.0),
    );
    assert_eq!(committed.steps(), 1);
    assert!(probe.sample(&committed, 0.0, &mut budget()).is_ok());
}

#[test]
fn foreign_operators_and_full_prior_history_mismatch_refuse_before_installation() {
    let op = operator(4);
    let impostor = operator(4);
    let mut real = op.rest(2.0_f64.powi(40)).unwrap();
    let mut foreign = impostor.rest(real.time()).unwrap();
    let mut probe = ResponseProbe::bind(&real, point(0), DetailDepth::new(0.5).unwrap());
    let cell = impostor
        .traction_cell(foreign.time(), 0.1, ZERO, ZERO)
        .unwrap();
    let prepared = foreign
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    let mut untouched = Budget::new(PROBE_COMMIT_WORK);
    let refusal = probe.commit(prepared, &mut untouched).unwrap_err();
    assert_eq!(refusal.error(), &ProbeError::Owner);
    assert_eq!(untouched.remaining(), PROBE_COMMIT_WORK);
    refusal.into_parts().1.cancel();
    assert_eq!(foreign.steps(), 0);

    let first = advance(&mut probe, &mut real, 0.1, Method::RadauIIA, ZERO, ZERO);
    for (duration, method) in [
        (0.1, Method::BackwardEuler),
        (f64::from_bits(0.1_f64.to_bits() + 1), Method::RadauIIA),
    ] {
        let mut alternative = op.rest(2.0_f64.powi(40)).unwrap();
        let old = ordinary(&mut alternative, duration, method);
        assert_eq!(alternative.time().to_bits(), real.time().to_bits());
        assert_eq!(alternative.steps(), real.steps());
        assert_eq!(alternative.values(), real.values());
        if matches!(method, Method::RadauIIA) {
            // This collision differs only in original duration, not endpoint words.
            assert_eq!(state_words(&alternative), state_words(&real));
        }
        assert_ne!(
            old.capture(0, 0, 0, Equation::Kinematic),
            first.receipt().capture(0, 0, 0, Equation::Kinematic)
        );
        let baseline = state_words(&alternative);
        let cell = op
            .traction_cell(alternative.time(), 0.125, ZERO, ZERO)
            .unwrap();
        let prepared = alternative
            .prepare(
                &cell,
                Method::BackwardEuler,
                Limits::default(),
                &mut budget(),
            )
            .unwrap();
        let refusal = probe.commit(prepared, &mut untouched).unwrap_err();
        assert_eq!(refusal.error(), &ProbeError::History);
        refusal.into_parts().1.cancel();
        assert_eq!(state_words(&alternative), baseline);
        assert_eq!(probe.steps(), 1);
    }
}

#[test]
fn exact_handoff_ancestry_survives_commit_even_when_retained_states_are_identical() {
    let high = operator(4);
    let low = operator(2);
    let start = 2.0_f64.powi(40);
    let mut state = high.rest(start).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(0.25).unwrap());
    let previous = advance(
        &mut probe,
        &mut state,
        0.125,
        Method::BackwardEuler,
        ZERO,
        ZERO,
    );
    let (mut state, actual) = state.transfer(&high, previous.receipt()).unwrap();
    probe
        .follow_transfer(&state, &actual, &mut budget())
        .unwrap();

    let mut other = high.rest(start).unwrap();
    let other_previous = ordinary(
        &mut other,
        f64::from_bits(0.125_f64.to_bits() + 1),
        Method::BackwardEuler,
    );
    let (_other, other_duration) = other.transfer(&high, &other_previous).unwrap();
    let mut masked = high.rest(start).unwrap();
    let masked_previous = ordinary(&mut masked, 0.125, Method::BackwardEuler);
    let (masked, _) = masked.transfer(&low, &masked_previous).unwrap();
    let (masked, _) = masked.transfer(&high, &masked_previous).unwrap();
    let (_masked, other_survivors) = masked.transfer(&high, &masked_previous).unwrap();

    let successor = advance(
        &mut probe,
        &mut state,
        0.125,
        Method::BackwardEuler,
        ZERO,
        ZERO,
    );
    let actual_sample = probe
        .transfer_sample(&successor, &actual, &mut budget())
        .unwrap();
    check_phases(&actual_sample);
    for alternate in [&other_duration, &other_survivors] {
        // The old API intentionally only requires matching target/source/time.
        // Persistent attribution must additionally identify the followed handoff.
        assert!(
            alternate
                .pressure_bounds(
                    successor.receipt(),
                    0,
                    0,
                    probe.location().depth(),
                    &mut budget()
                )
                .is_ok()
        );
        let mut untouched = Budget::new(PROBE_TRANSFER_WORK);
        assert!(matches!(
            probe.transfer_sample(&successor, alternate, &mut untouched),
            Err(ProbeError::Transfer)
        ));
        assert_eq!(untouched.remaining(), PROBE_TRANSFER_WORK);
    }
    let rebound = ResponseProbe::bind(&state, point(0), DetailDepth::new(0.25).unwrap());
    assert!(matches!(
        rebound.sample(&successor, 0.0, &mut budget()),
        Err(ProbeError::History)
    ));
    assert!(matches!(
        rebound.transfer_sample(&successor, &actual, &mut budget()),
        Err(ProbeError::History)
    ));
}

#[test]
fn fixed_sites_and_original_duration_survive_coarsen_refine_without_resurrection() {
    let high = Operator::new(parameters(), VerticalOrder::new(6, 4).unwrap()).unwrap();
    let low = Operator::new(parameters(), VerticalOrder::new(2, 1).unwrap()).unwrap();
    let middle = Operator::new(parameters(), VerticalOrder::new(4, 3).unwrap()).unwrap();
    let mut state = high.state(initial(high.order()), 2.0_f64.powi(40)).unwrap();
    let mut first = ResponseProbe::bind(&state, point(1 << 61), DetailDepth::new(0.25).unwrap());
    let mut second = ResponseProbe::bind(&state, point(1 << 62), DetailDepth::new(0.75).unwrap());
    let sites = [first.location(), second.location()];
    let previous = advance(&mut first, &mut state, 0.1, Method::RadauIIA, ZERO, ZERO);
    second.follow_commit(&previous, &mut budget()).unwrap();
    let sample = first.sample(&previous, 1.0, &mut budget()).unwrap();
    assert_eq!(sample.instant().duration_bits(), 0.1_f64.to_bits());
    assert_ne!(
        state.time() - previous.receipt().start(),
        previous.receipt().duration()
    );
    let (state, down) = state.transfer(&low, previous.receipt()).unwrap();
    for probe in [&mut first, &mut second] {
        probe.follow_transfer(&state, &down, &mut budget()).unwrap();
    }
    let (state, up) = state.transfer(&high, previous.receipt()).unwrap();
    for probe in [&mut first, &mut second] {
        probe.follow_transfer(&state, &up, &mut budget()).unwrap();
    }
    assert_eq!(up.target_surviving(), low.order());
    for value in state.values() {
        assert!(value.poloidal[2..].iter().flatten().all(|v| *v == 0.0));
        assert!(value.transverse[1..].iter().flatten().all(|v| *v == 0.0));
    }
    let (mut state, back) = state.transfer(&middle, previous.receipt()).unwrap();
    for probe in [&mut first, &mut second] {
        probe.follow_transfer(&state, &back, &mut budget()).unwrap();
    }
    let successor = advance(
        &mut first,
        &mut state,
        0.2,
        Method::BackwardEuler,
        ZERO,
        ZERO,
    );
    second.follow_commit(&successor, &mut budget()).unwrap();
    for (probe, site) in [(&first, sites[0]), (&second, sites[1])] {
        assert_eq!(probe.location(), site);
        let group = probe
            .transfer_sample(&successor, &back, &mut budget())
            .unwrap();
        let direct = back
            .observe(
                successor.receipt(),
                site.point(),
                f64::from_bits(site.depth().bits()),
            )
            .unwrap();
        assert_eq!(
            readout_words(&group.numerical().successor_right),
            readout_words(&direct.successor_right)
        );
        for m in 0..MODES {
            for p in 0..2 {
                let exact = group.phase_bounds(m, p).unwrap();
                assert_eq!(exact.words().transfer.previous.duration, 0.1_f64.to_bits());
                assert_eq!(exact.words().transfer.source_surviving, [2, 1]);
                assert_eq!(exact.words().transfer.target_surviving, [2, 1]);
                assert!(exact.discarded_pressure_radius().numerator().is_zero());
                let direct = back
                    .pressure_bounds(successor.receipt(), m, p, site.depth(), &mut budget())
                    .unwrap();
                assert_eq!(exact.words(), direct.words());
                assert_eq!(
                    exact.pressure_jump().magnitude().numerator().limbs(),
                    direct.pressure_jump().magnitude().numerator().limbs()
                );
            }
        }
        check_phases(&group);
    }
}

#[test]
fn equal_start_states_keep_rate_and_load_change_attribution_separate() {
    let op = operator(3);
    let mut state = op.rest(0.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(0.25).unwrap());
    let previous = advance(
        &mut probe,
        &mut state,
        0.125,
        Method::BackwardEuler,
        ZERO,
        ZERO,
    );
    let (mut state, transfer) = state.transfer(&op, previous.receipt()).unwrap();
    let original_target = state_words(&state);
    let mut short_transfer = Budget::new(PROBE_COMMIT_WORK - 1);
    assert_eq!(
        probe.follow_transfer(&state, &transfer, &mut short_transfer),
        Err(ProbeError::Budget)
    );
    assert_eq!(short_transfer.remaining(), PROBE_COMMIT_WORK - 1);
    assert_eq!(state_words(&state), original_target);
    probe
        .follow_transfer(&state, &transfer, &mut budget())
        .unwrap();
    let mut pressure = Vec::new();
    for load in [ZERO, loads(1.0)] {
        let cell = op.traction_cell(state.time(), 0.125, load, load).unwrap();
        let prepared = state
            .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
            .unwrap();
        let preview = probe.preview(&prepared, 0.0, &mut budget()).unwrap();
        assert_eq!(preview.numerical().spatial.height, 0.0);
        assert_eq!(preview.numerical().spatial.velocity, [0.0; 3]);
        pressure.push(preview.numerical().dynamic_pressure);
        prepared.cancel();
    }
    assert_eq!(pressure[0], 0.0);
    assert!(pressure[1].abs() > 1e-8);
    assert_eq!(probe.steps(), 1);
    let next = advance(
        &mut probe,
        &mut state,
        0.125,
        Method::RadauIIA,
        loads(1.0),
        loads(1.0),
    );
    let group = probe
        .transfer_sample(&next, &transfer, &mut budget())
        .unwrap();
    assert!(group.numerical().load_words_changed);
    check_phases(&group);
    let exact = group.phase_bounds(0, 0).unwrap();
    assert!(exact.discarded_pressure_radius().numerator().is_zero());
    assert!(!exact.rate_jump_radius().numerator().is_zero());
    assert_ne!(
        exact.pressure_jump().is_negative(),
        exact.signed_rate_jump().is_negative()
    );
    assert_eq!(
        exact.normal_stress_jump().is_negative(),
        exact.signed_rate_jump().is_negative()
    );
}

#[test]
fn group_resource_refusals_return_no_partial_evidence_and_preserve_lifecycle() {
    let op = operator(3);
    let mut state = op.rest(0.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(0.25).unwrap());
    let mut tiny = ResponseProbe::bind(&state, point(0), DetailDepth::from_bits(1).unwrap());
    let previous = advance(
        &mut probe,
        &mut state,
        0.125,
        Method::BackwardEuler,
        ZERO,
        ZERO,
    );
    tiny.follow_commit(&previous, &mut budget()).unwrap();
    let (mut state, transfer) = state.transfer(&op, previous.receipt()).unwrap();
    probe
        .follow_transfer(&state, &transfer, &mut budget())
        .unwrap();
    tiny.follow_transfer(&state, &transfer, &mut budget())
        .unwrap();
    let next = advance(
        &mut probe,
        &mut state,
        0.125,
        Method::BackwardEuler,
        ZERO,
        ZERO,
    );
    tiny.follow_commit(&next, &mut budget()).unwrap();
    let original = state_words(&state);
    let before = transfer.capture(0, 0).unwrap();
    let mut short = Budget::new(PROBE_TRANSFER_WORK - 1);
    assert!(matches!(
        probe.transfer_sample(&next, &transfer, &mut short),
        Err(ProbeError::Budget)
    ));
    assert_eq!(short.remaining(), PROBE_TRANSFER_WORK - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(PROBE_TRANSFER_WORK, cancellation);
    assert!(matches!(
        probe.transfer_sample(&next, &transfer, &mut cancelled),
        Err(ProbeError::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
    let mut capacity = Budget::new(PROBE_TRANSFER_WORK);
    assert!(matches!(
        tiny.transfer_sample(&next, &transfer, &mut capacity),
        Err(ProbeError::Pressure(
            DetailPressureRefusal::InputCapacity { .. }
        ))
    ));
    assert_eq!(capacity.remaining(), 0);
    assert_eq!(state_words(&state), original);
    assert_eq!(transfer.capture(0, 0).unwrap(), before);
    assert_eq!(probe.steps(), next.steps());
    assert!(
        probe
            .transfer_sample(&next, &transfer, &mut budget())
            .is_ok()
    );
}

mod point_bounds {
    use super::*;
    use navier::free_surface::phase::{self, Q48Interval};
    use navier::reference::Register;
    use num_bigint::BigInt;
    use num_rational::BigRational as Q;

    fn natural<const N: usize>(value: &Register<N>) -> BigInt {
        value
            .limbs()
            .iter()
            .rev()
            .fold(BigInt::from(0), |n, digit| (n << 64) + digit)
    }

    fn signed(value: DetailSignedPressureRatio<'_>) -> Q {
        let magnitude = value.magnitude();
        let numerator = natural(magnitude.numerator());
        Q::new(
            if value.is_negative() {
                -numerator
            } else {
                numerator
            },
            natural(magnitude.denominator().register()),
        )
    }

    fn endpoint(value: ProbePointEndpoint<'_>) -> Q {
        assert_eq!(value.fractional_bits(), 64);
        let numerator = natural(value.numerator());
        if numerator == BigInt::from(0) {
            assert!(!value.is_negative());
        }
        Q::new(
            if value.is_negative() {
                -numerator
            } else {
                numerator
            },
            BigInt::from(1) << 64,
        )
    }

    fn product(coefficient: Q, phase: Q48Interval) -> (Q, Q) {
        let denominator = BigInt::from(1) << 48_usize;
        let a = &coefficient * Q::new(phase.lower_q48().into(), denominator.clone());
        let b = coefficient * Q::new(phase.upper_q48().into(), denominator);
        if a <= b { (a, b) } else { (b, a) }
    }

    // Arbitrary-precision rational interval oracle. It uses the independently
    // checked modal quotients, not the native integer rounding/division helpers.
    fn check_reference(bounds: &ProbePointTransferBounds<'_, '_, '_, '_, '_>) {
        let mut expected: [(Q, Q); 5] =
            std::array::from_fn(|_| (Q::from_integer(0.into()), Q::from_integer(0.into())));
        let sample = bounds.sample();
        for m in 0..MODES {
            let phase = bounds.phase_enclosure(m).unwrap();
            assert_eq!(
                phase,
                phase::evaluate(
                    sample
                        .phase_bounds(m, 0)
                        .unwrap()
                        .words()
                        .successor
                        .integer_wave,
                    sample.location().point()
                )
            );
            for (p, enclosure) in [phase.cosine(), phase.sine()].into_iter().enumerate() {
                let account = sample.phase_bounds(m, p).unwrap();
                super::super::observation_bounds::check_reference(account);
                let coefficients = [
                    account.discarded_pressure(),
                    account.discarded_normal_stress(),
                    account.signed_rate_jump(),
                    account.pressure_jump(),
                    account.normal_stress_jump(),
                ];
                for ((lower, upper), coefficient) in expected.iter_mut().zip(coefficients) {
                    let (lo, hi) = product(signed(coefficient), enclosure);
                    *lower += lo;
                    *upper += hi;
                }
            }
        }
        assert!(bounds.phase_enclosure(MODES).is_none());
        let intervals = [
            bounds.discarded_pressure(),
            bounds.discarded_normal_stress(),
            bounds.signed_rate_jump(),
            bounds.pressure_jump(),
            bounds.normal_stress_jump(),
        ];
        let rounding = Q::new(6.into(), BigInt::from(1) << 64);
        for (interval, (lo, hi)) in intervals.into_iter().zip(expected) {
            let lower = endpoint(interval.lower());
            let upper = endpoint(interval.upper());
            assert!(lower <= lo && lo <= hi && hi <= upper);
            assert!(&lo - lower <= rounding);
            assert!(upper - hi <= rounding);
        }
        assert_eq!(
            bounds.load_words_changed(),
            sample.numerical().load_words_changed
        );
    }

    #[test]
    fn signed_spatial_intervals_match_rational_oracle_at_oblique_site() {
        let high = operator(4);
        let low = operator(2);
        let mut state = high.state(initial(high.order()), 0.0).unwrap();
        let mut probe = ResponseProbe::bind(
            &state,
            [
                TurnCoordinate::from_word(0xc123_4567_89ab_cdef),
                TurnCoordinate::from_word(0x3456_789a_bcde_f012),
            ],
            DetailDepth::new(0.375).unwrap(),
        );
        let previous = advance(
            &mut probe,
            &mut state,
            0.125,
            Method::RadauIIA,
            ZERO,
            loads(1.0),
        );
        let (mut state, transfer) = state.transfer(&low, previous.receipt()).unwrap();
        probe
            .follow_transfer(&state, &transfer, &mut budget())
            .unwrap();
        let next = advance(
            &mut probe,
            &mut state,
            0.25,
            Method::BackwardEuler,
            loads(-0.5),
            loads(2.0),
        );
        let sample = probe
            .transfer_sample(&next, &transfer, &mut budget())
            .unwrap();
        let original = state_words(&state);
        let before = transfer.capture(0, 0).unwrap();
        let mut work = Budget::new(PROBE_POINT_WORK);
        let started = std::time::Instant::now();
        let bounds = sample.point_bounds(&mut work).unwrap();
        eprintln!("representative point_bounds: {:?}", started.elapsed());
        assert_eq!(work.remaining(), 0);
        assert!(std::ptr::eq(bounds.sample(), &sample));
        check_reference(&bounds);
        assert_eq!(state_words(&state), original);
        assert_eq!(transfer.capture(0, 0).unwrap(), before);
        // Dyadic charts are selected per phase, not one global denominator.
        assert!((0..MODES).any(|m| {
            sample
                .phase_bounds(m, 0)
                .unwrap()
                .pressure_jump()
                .magnitude()
                .denominator()
                != sample
                    .phase_bounds(m, 1)
                    .unwrap()
                    .pressure_jump()
                    .magnitude()
                    .denominator()
        }));
        // Direct totals retain modal cancellation before phase uncertainty.
        // They are narrower here than subtracting independently widened pieces.
        let width =
            |interval: &ProbePointInterval| endpoint(interval.upper()) - endpoint(interval.lower());
        assert!(
            width(bounds.pressure_jump())
                < width(bounds.discarded_pressure()) + width(bounds.signed_rate_jump())
        );
        // State stress includes viscous terms; the total is not generally just
        // the negative pressure interval, unlike a pure-rate correction.
        assert_ne!(
            endpoint(bounds.pressure_jump().upper()),
            -endpoint(bounds.normal_stress_jump().lower())
        );
    }

    #[test]
    fn pure_rate_signs_and_normalized_phases_hold_across_quadrants_and_seam() {
        let op = operator(3);
        let mut state = op.rest(0.0).unwrap();
        let sites = [0, 1 << 61, 1 << 62, 1 << 63, u64::MAX];
        let mut probes = sites.map(|word| {
            ResponseProbe::bind(
                &state,
                [
                    TurnCoordinate::from_word(word),
                    TurnCoordinate::from_word(0),
                ],
                DetailDepth::new(0.25).unwrap(),
            )
        });
        let previous = advance(
            &mut probes[0],
            &mut state,
            0.125,
            Method::BackwardEuler,
            ZERO,
            ZERO,
        );
        for probe in &mut probes[1..] {
            probe.follow_commit(&previous, &mut budget()).unwrap();
        }
        let (mut state, transfer) = state.transfer(&op, previous.receipt()).unwrap();
        for probe in &mut probes {
            probe
                .follow_transfer(&state, &transfer, &mut budget())
                .unwrap();
        }
        let mut load = ZERO;
        load[0].normal = [0.125, -0.0625];
        let next = advance(
            &mut probes[0],
            &mut state,
            0.125,
            Method::RadauIIA,
            load,
            load,
        );
        for probe in &mut probes[1..] {
            probe.follow_commit(&next, &mut budget()).unwrap();
        }
        for probe in &probes {
            let sample = probe
                .transfer_sample(&next, &transfer, &mut budget())
                .unwrap();
            let bounds = sample.point_bounds(&mut budget()).unwrap();
            check_reference(&bounds);
            assert!(bounds.load_words_changed());
            for interval in [
                bounds.discarded_pressure(),
                bounds.discarded_normal_stress(),
            ] {
                assert_eq!(endpoint(interval.lower()), Q::from_integer(0.into()));
                assert_eq!(endpoint(interval.upper()), Q::from_integer(0.into()));
            }
            assert_eq!(
                endpoint(bounds.pressure_jump().lower()),
                -endpoint(bounds.normal_stress_jump().upper())
            );
            assert_eq!(
                endpoint(bounds.pressure_jump().upper()),
                -endpoint(bounds.normal_stress_jump().lower())
            );
            assert_eq!(
                endpoint(bounds.signed_rate_jump().lower()),
                endpoint(bounds.normal_stress_jump().lower())
            );
            assert_eq!(
                endpoint(bounds.signed_rate_jump().upper()),
                endpoint(bounds.normal_stress_jump().upper())
            );
            if probe.location().point()[0].word() == 0 {
                let cosine = bounds.phase_enclosure(0).unwrap().cosine();
                // At zero turns the returned cosine encloses sqrt(2), not1.
                assert!(cosine.lower_q48() > 1_i64 << 48);
                assert!(cosine.upper_q48() < 3_i64 << 47);
            }
        }
    }

    #[test]
    fn zero_and_query_refusals_preserve_authenticated_context_and_owners() {
        let op = operator(2);
        let mut state = op.rest(2.0_f64.powi(40)).unwrap();
        let mut probe =
            ResponseProbe::bind(&state, point(u64::MAX), DetailDepth::new(1.0).unwrap());
        let previous = advance(&mut probe, &mut state, 0.1, Method::RadauIIA, ZERO, ZERO);
        let (mut state, transfer) = state.transfer(&op, previous.receipt()).unwrap();
        probe
            .follow_transfer(&state, &transfer, &mut budget())
            .unwrap();
        let next = advance(&mut probe, &mut state, 0.1, Method::RadauIIA, ZERO, ZERO);
        let sample = probe
            .transfer_sample(&next, &transfer, &mut budget())
            .unwrap();
        let original = state_words(&state);
        let before = transfer.capture(0, 0).unwrap();
        let site = probe.location();
        let mut short = Budget::new(PROBE_POINT_WORK - 1);
        assert!(matches!(
            sample.point_bounds(&mut short),
            Err(ProbePointRefusal::Budget)
        ));
        assert_eq!(short.remaining(), PROBE_POINT_WORK - 1);
        let cancellation = Cancellation::default();
        cancellation.cancel();
        let mut cancelled = Budget::with_cancellation(PROBE_POINT_WORK, cancellation);
        assert!(matches!(
            sample.point_bounds(&mut cancelled),
            Err(ProbePointRefusal::Cancelled)
        ));
        assert_eq!(cancelled.remaining(), 0);
        let bounds = sample.point_bounds(&mut budget()).unwrap();
        check_reference(&bounds);
        for interval in [
            bounds.discarded_pressure(),
            bounds.discarded_normal_stress(),
            bounds.signed_rate_jump(),
            bounds.pressure_jump(),
            bounds.normal_stress_jump(),
        ] {
            assert_eq!(endpoint(interval.lower()), Q::from_integer(0.into()));
            assert_eq!(endpoint(interval.upper()), Q::from_integer(0.into()));
        }
        assert_eq!(bounds.sample().cell().steps(), next.steps());
        assert_eq!(bounds.sample().location(), site);
        assert_eq!(
            bounds.sample().cell().receipt().duration().to_bits(),
            0.1_f64.to_bits()
        );
        assert_eq!(state_words(&state), original);
        assert_eq!(transfer.capture(0, 0).unwrap(), before);
        assert_eq!(probe.steps(), next.steps());
    }
}
