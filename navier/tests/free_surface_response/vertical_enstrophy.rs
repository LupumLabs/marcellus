use super::*;
use navier::free_surface::{
    camera::{AffineBranch, ClosedQ32, Q32_ONE, TimeWindow, admit},
    phase::TurnCoordinate,
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;

const ZERO_LOAD: Loads = [Traction::ZERO; MODES];
const DURATION: f64 = 1.0 / 16.0;
const PRESSURE_POINT: [TurnCoordinate; 2] = [
    TurnCoordinate::from_word(1 << 61),
    TurnCoordinate::from_word(3 << 61),
];

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn exact(value: f64) -> Q {
    Q::from_float(value).unwrap()
}

fn ratio(value: VerticalEnstrophyRatio<'_>) -> Q {
    let numerator = value
        .numerator()
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::ZERO, |value, limb| (value << 64) + limb);
    let denominator = BigInt::from(value.odd_denominator());
    let exponent = value.binary_exponent();
    if exponent >= 0 {
        Q::new(numerator << exponent as usize, denominator)
    } else {
        Q::new(numerator, denominator << exponent.unsigned_abs() as usize)
    }
}

fn signed_ratio(value: SignedVerticalEnstrophyRatio<'_>) -> Q {
    let magnitude = ratio(value.magnitude());
    if value.is_negative() {
        assert_ne!(magnitude, q(0, 1));
        -magnitude
    } else {
        magnitude
    }
}

fn preview_modes(preview: &VerticalEnstrophyTransfer<'_, '_, '_>) -> [Q; MODES] {
    let modes = std::array::from_fn(|m| signed_ratio(preview.mode(m).unwrap()));
    assert!(preview.mode(MODES).is_none());
    assert_eq!(signed_ratio(preview.total()), modes.iter().sum());
    modes
}

fn transverse_load() -> Loads {
    let mut loads = ZERO_LOAD;
    loads[2].shear = [[-0.02, 0.04], [0.01, -0.02]];
    loads
}

fn append_cell<'s, 'o>(
    state: &'s mut State<'o>,
    method: Method,
    duration: f64,
    [start, end]: [Loads; 2],
    work: &mut Budget,
) -> Prepared<'s, 'o> {
    let load = state
        .operator()
        .traction_cell(state.time(), duration, start, end)
        .unwrap();
    state
        .prepare(&load, method, Limits::default(), work)
        .unwrap()
}

fn probes<'o>(state: &State<'o>) -> [ResponseProbe<'o>; 2] {
    [
        ResponseProbe::bind(state, PRESSURE_POINT, DetailDepth::new(0.5).unwrap()),
        ResponseProbe::bind(
            state,
            [TurnCoordinate::from_word(0); 2],
            DetailDepth::new(1.0).unwrap(),
        ),
    ]
}

fn commit<'o>(
    [pressure, surface]: &mut [ResponseProbe<'o>; 2],
    prepared: Prepared<'_, 'o>,
    work: &mut Budget,
) -> ProbedCell<'o> {
    let cell = pressure.commit(prepared, work).unwrap();
    surface.follow_commit(&cell, work).unwrap();
    cell
}

// Evaluate integrated shifted Legendre shapes using the recurrence and
// antiderivative identity, independently of the stored monomial descriptors.
fn shapes(r: Q) -> [Q; 4] {
    let x = q(2, 1) * &r - q(1, 1);
    let mut legendre = [q(1, 1), x.clone(), q(0, 1), q(0, 1), q(0, 1)];
    for n in 1..4 {
        let degree = n as i64;
        legendre[n + 1] = (q(2 * degree + 1, 1) * &x * &legendre[n]
            - q(degree, 1) * &legendre[n - 1])
            / q(degree + 1, 1);
    }
    [
        r,
        (&legendre[2] - &legendre[0]) / q(6, 1),
        (&legendre[3] - &legendre[1]) / q(10, 1),
        (&legendre[4] - &legendre[2]) / q(14, 1),
    ]
}

fn profile_enstrophy(operator: &Operator, mode: usize, amplitudes: &[[Q; 2]; 4]) -> Q {
    let order = operator.order().transverse();
    assert!(order <= amplitudes.len());
    let [h, _, _, _, _, k0] = operator.parameters().values().map(exact);
    let [kx, ky] = WAVES[mode].map(|axis| &k0 * q(axis.into(), 1));
    // Closed nine-point Newton–Cotes integrates the square of each depth
    // polynomial exactly (degree at most eight).
    const QUADRATURE: [i64; 9] = [989, 5888, -928, 10496, -4540, 10496, -928, 5888, 989];
    let mean_square: Q = QUADRATURE
        .into_iter()
        .enumerate()
        .map(|(node, weight)| {
            let profile = shapes(q(node as i64, 8));
            let [cos, sin]: [Q; 2] = std::array::from_fn(|phase| {
                (0..order)
                    .map(|i| &amplitudes[i][phase] * &profile[i])
                    .sum()
            });
            let ux = [-&ky * &cos, -&ky * &sin];
            let uy = [&kx * &cos, &kx * &sin];
            // In the normalized real basis, differentiation along k
            // takes (cos, sin) amplitudes to (sin, -cos) times k_j.
            let curl_cos = &kx * &uy[1] - &ky * &ux[1];
            let curl_sin = &ky * &ux[0] - &kx * &uy[0];
            q(weight, 28350) * (curl_cos.pow(2) + curl_sin.pow(2))
        })
        .sum();
    h * mean_square / q(2, 1)
}

fn oracle(receipt: &Receipt<'_>, theta: &Q) -> [Q; MODES] {
    let nodes = match receipt.method() {
        Method::BackwardEuler => vec![q(0, 1), q(1, 1)],
        Method::RadauIIA => vec![q(0, 1), q(1, 3), q(1, 1)],
    };
    let values: Vec<_> = std::iter::once(receipt.source())
        .chain(receipt.stages())
        .collect();
    let weights: Vec<Q> = (0..nodes.len())
        .map(|i| {
            (0..nodes.len())
                .filter(|&j| j != i)
                .map(|j| (theta - &nodes[j]) / (&nodes[i] - &nodes[j]))
                .product()
        })
        .collect();
    let operator = receipt.operator();
    std::array::from_fn(|m| {
        let amplitudes: [[Q; 2]; 4] = std::array::from_fn(|i| {
            std::array::from_fn(|p| {
                values
                    .iter()
                    .zip(&weights)
                    .map(|(coefficients, weight)| exact(coefficients[m].transverse[i][p]) * weight)
                    .sum()
            })
        });
        profile_enstrophy(operator, m, &amplitudes)
    })
}

fn endpoint_enstrophy(operator: &Operator, values: &Coefficients) -> [Q; MODES] {
    std::array::from_fn(|m| {
        let amplitudes = std::array::from_fn(|i| values[m].transverse[i].map(exact));
        profile_enstrophy(operator, m, &amplitudes)
    })
}

fn observe(receipt: &Receipt<'_>, theta: f64, work: &mut Budget) -> [Q; MODES] {
    let time = CellLocalTime::new(theta).unwrap();
    let actual = receipt.vertical_enstrophy(time, work).unwrap();
    assert!(std::ptr::eq(receipt, actual.receipt()));
    assert_eq!(actual.time(), time);
    assert_eq!(actual.words().time, time);
    assert!(actual.mode(MODES).is_none());
    let modes = std::array::from_fn(|m| {
        for p in 0..2 {
            let row = receipt.capture(m, p, 0, Equation::Kinematic).unwrap();
            assert_eq!(actual.words().rows[m][p], row);
        }
        ratio(actual.mode(m).unwrap())
    });
    assert_eq!(ratio(actual.total()), modes.iter().sum());
    assert_eq!(modes, oracle(receipt, &exact(theta)));
    modes
}

fn camera_signature(
    surface: &ResponseProbe<'_>,
    cell: &ProbedCell<'_>,
    theta: f64,
    offset: u64,
    mask: u8,
    work: &mut Budget,
) {
    let observation = surface
        .catalogue_observation(
            cell,
            CellLocalTime::new(theta).unwrap(),
            HorizontalObservationMask::from_bits(mask).unwrap(),
            work,
        )
        .unwrap();
    for interval in [observation.full_mean_nz(), observation.retained_mean_nz()] {
        assert_eq!(interval.lower_q64(), 1_u128 << 64);
        assert_eq!(interval.upper_q64(), 1_u128 << 64);
    }
    for (scale, translate) in [(Q32_ONE, 0), (Q32_ONE / 2, Q32_ONE / 4)] {
        let words = [scale, 0, 0, scale, translate, translate];
        let coefficients = words.map(|word| ClosedQ32::new(word, word).unwrap());
        let branch = AffineBranch::new(coefficients, offset, 1, 1);
        let camera = admit(TimeWindow::new(offset, offset).unwrap(), &[branch]).unwrap();
        let result = observation.camera_mean_nz_omission(&camera, 0).unwrap();
        assert_eq!(result.decision(), CameraMeanNzOmissionDecision::Certified);
        assert!(result.omitted_slope_energy().numerator().is_zero());
    }
}

fn point_signatures<'o>(
    probes: &[ResponseProbe<'o>; 2],
    cell: &ProbedCell<'o>,
    driven: bool,
    work: &mut Budget,
) -> Vec<(ProbeInstant, [u64; 5])> {
    let mut readings = Vec::new();
    for theta in [0.0, 1.0 / 3.0, 0.5, 1.0] {
        for probe in probes {
            let sample = probe.sample(cell, theta, work).unwrap();
            let readout = sample.numerical();
            let [x, y, z] = readout.spatial.graph_normal;
            assert_eq!([x, y, z], [0.0, 0.0, 1.0]);
            assert_eq!(readout.dynamic_pressure, 0.0);
            assert_eq!(readout.normal_traction, 0.0);
            if driven && theta == 0.5 {
                assert_ne!(readout.spatial.velocity, [0.0; 3]);
                assert_ne!(sample.applied_traction(), [0.0; 3]);
            }
            readings.push((
                sample.instant(),
                [x, y, z, readout.dynamic_pressure, readout.normal_traction].map(f64::to_bits),
            ));
        }
    }
    readings
}

fn history(
    source: &Operator,
    target: &Operator,
    loads: Loads,
) -> (Vec<(ProbeInstant, [u64; 5])>, Q, Q) {
    let driven = loads[2].shear[0][0] != 0.0;
    let mut state = source.rest(0.0).unwrap();
    let mut probes = probes(&state);
    let mut work = budget();
    let method = Method::RadauIIA;
    let first = append_cell(&mut state, method, DURATION, [loads; 2], &mut work);
    let before = observe(first.receipt(), 1.0, &mut work);
    assert_eq!(before[2] > q(0, 1), driven);
    assert!(before[..2].iter().all(|value| value == &q(0, 1)));
    assert!(
        observe(first.receipt(), 0.0, &mut work)
            .iter()
            .all(|value| value == &q(0, 1))
    );
    assert_eq!(
        observe(first.receipt(), 1.0 / 3.0, &mut work)[2] > q(0, 1),
        driven
    );
    let first = commit(&mut probes, first, &mut work);
    assert_eq!(
        first.receipt().diagnostics().stage_work.transverse > 0.0,
        driven
    );
    let mut readings = point_signatures(&probes, &first, driven, &mut work);
    camera_signature(&probes[1], &first, 1.0, (Q32_ONE / 16) as u64, 7, &mut work);

    let predicted = state
        .preview_vertical_enstrophy_transfer(target, first.receipt(), &mut work)
        .unwrap();
    let (mut state, transfer) = state.transfer(target, first.receipt()).unwrap();
    let hold = source.order() == target.order();
    let dropped = transfer.capture(2, 0).unwrap().discarded_transverse;
    assert_eq!(
        dropped.into_iter().any(|word| f64::from_bits(word) != 0.0),
        driven && !hold
    );
    for probe in &mut probes {
        probe.follow_transfer(&state, &transfer, &mut work).unwrap();
    }
    assert_eq!(state.time(), DURATION);
    assert_eq!(state.steps(), 1);

    let successor = append_cell(&mut state, method, DURATION, [loads, ZERO_LOAD], &mut work);
    let prepared_start = observe(successor.receipt(), 0.0, &mut work);
    let successor = commit(&mut probes, successor, &mut work);
    let join = probes[0]
        .transfer_sample(&successor, &transfer, &mut work)
        .unwrap();
    let pressure = join.point_bounds(&mut work).unwrap();
    assert!(!pressure.load_words_changed());
    let jump = pressure.pressure_jump();
    assert!(jump.lower().numerator().is_zero());
    assert!(jump.upper().numerator().is_zero());

    let matched = join.phase_bounds(2, 0).unwrap();
    let old = matched.transfer().previous();
    let new = matched.successor();
    assert_eq!(
        old.stage_times()[old.method().stages() - 1].to_bits(),
        new.start().to_bits()
    );
    assert_eq!(observe(old, 1.0, &mut work), before);
    let after = observe(new, 0.0, &mut work);
    assert_eq!(after, prepared_start);
    assert_eq!(
        preview_modes(&predicted),
        std::array::from_fn(|m| &after[m] - &before[m])
    );
    assert_eq!(after[2] > q(0, 1), driven);
    camera_signature(&probes[1], &successor, 0.0, 0, 1, &mut work);
    readings.extend(point_signatures(&probes, &successor, false, &mut work));

    let decay = append_cell(&mut state, method, DURATION, [ZERO_LOAD; 2], &mut work);
    let decay = commit(&mut probes, decay, &mut work);
    assert_eq!(
        observe(decay.receipt(), 1.0, &mut work)[2] > q(0, 1),
        driven
    );
    readings.extend(point_signatures(&probes, &decay, false, &mut work));
    assert_eq!(state.time(), 3.0 * DURATION);
    assert_eq!(state.steps(), 3);
    (readings, before.into_iter().sum(), after.into_iter().sum())
}

#[test]
fn transverse_wind_and_rest_have_equal_camera_and_pressure_signatures_across_the_join() {
    let full = operator(4);
    let coarse = Operator::new(parameters(), VerticalOrder::new(4, 2).unwrap()).unwrap();
    for target in [&full, &coarse] {
        let (forced, before, after) = history(&full, target, transverse_load());
        let (rest, rest_before, rest_after) = history(&full, target, ZERO_LOAD);
        assert_eq!(forced, rest);
        assert_eq!(rest_before, q(0, 1));
        assert_eq!(rest_after, q(0, 1));
        let change = &after - &before;
        if target.order() == full.order() {
            assert_eq!(change, q(0, 1));
        } else {
            assert!(change > q(0, 1));
            let femtounits = |value: &Q| (value * q(10_i64.pow(15), 1) + q(1, 2)).to_integer();
            println!(
                "4/4 to 4/2, pressure jump Q64 [0,0], Z in 10^-15 m/s^2: end-left {}, start-right {}, change +{}",
                femtounits(&before),
                femtounits(&after),
                femtounits(&change),
            );
        }
    }
}

fn transverse_words(values: &Coefficients) -> [[[u64; MAX_VERTICAL]; 2]; MODES] {
    values.map(|mode| std::array::from_fn(|p| mode.transverse.map(|value| value[p].to_bits())))
}

fn preview_and_transfer<'r, 'o>(
    state: State<'o>,
    target: &'o Operator,
    previous: &'r Receipt<'o>,
    work: &mut Budget,
) -> (State<'o>, DetailTransfer<'r, 'o, 'o, 'o>, [Q; MODES]) {
    let source = state.operator();
    let before = endpoint_enstrophy(source, state.values());
    let source_words = transverse_words(state.values());
    let preview = state
        .preview_vertical_enstrophy_transfer(target, previous, work)
        .unwrap();
    let (state, transfer) = state.transfer(target, previous).unwrap();
    let after = endpoint_enstrophy(target, state.values());
    let change = preview_modes(&preview);
    assert_eq!(change, std::array::from_fn(|m| &after[m] - &before[m]));

    let words = preview.words();
    let actual = transfer.capture(0, 0).unwrap();
    assert!(std::ptr::eq(preview.previous(), previous));
    assert!(std::ptr::eq(preview.target(), target));
    assert_eq!(words.parameters, source.parameters().bits());
    assert_eq!(words.endpoint_time, actual.endpoint_time);
    assert_eq!(words.steps, actual.steps);
    assert_eq!(words.source_order, actual.source_order);
    assert_eq!(words.target_order, actual.target_order);
    assert_eq!(words.source_surviving, actual.source_surviving);
    assert_eq!(words.target_surviving, actual.target_surviving);
    assert_eq!(words.source_transverse, source_words);
    assert_eq!(words.target_transverse, transverse_words(state.values()));
    (state, transfer, change)
}

fn first_pair_change(operator: &Operator, values: &Coefficients) -> [Q; MODES] {
    let [h, _, _, _, _, k0] = operator.parameters().values().map(exact);
    std::array::from_fn(|m| {
        let k_squared = WAVES[m]
            .into_iter()
            .map(|axis| i64::from(axis).pow(2))
            .sum::<i64>();
        // For chi_0 = r and chi_1 = r^2 - r, G_01 = -1/12 and
        // G_11 = 1/30. Dropping b from a*chi_0 + b*chi_1 adds b(5a-b)/30.
        let phases: Q = values[m].transverse[0]
            .into_iter()
            .zip(values[m].transverse[1])
            .map(|(a, b)| {
                let b = exact(b);
                &b * (q(5, 1) * exact(a) - &b)
            })
            .sum();
        &h * k0.pow(4) * q(k_squared.pow(2), 60) * phases
    })
}

#[test]
fn chained_previews_measure_local_changes_and_ignore_future_loads() {
    let params = Parameters::new([1.5, 1.5, 0.125, 1.0, 0.25, 0.5]).unwrap();
    let full = Operator::new(params, VerticalOrder::new(4, 4).unwrap()).unwrap();
    let middle = Operator::new(params, VerticalOrder::new(3, 2).unwrap()).unwrap();
    let coarse = Operator::new(params, VerticalOrder::STARTING).unwrap();
    let mut initial = [ModeCoefficients::ZERO; MODES];
    initial[0].transverse[..4].copy_from_slice(&[
        [1.0, -0.5],
        [0.75, 0.25],
        [0.125, -0.25],
        [0.5, -0.375],
    ]);
    initial[1].transverse[..4].copy_from_slice(&[
        [0.0, 0.0],
        [1.0, -0.75],
        [-0.25, 0.125],
        [0.1875, 0.0625],
    ]);
    let mut state = full.state(initial, 0.0).unwrap();
    let mut work = budget();
    let method = Method::BackwardEuler;
    let previous = append_cell(&mut state, method, DURATION, [ZERO_LOAD; 2], &mut work).commit();
    let original = observe(&previous, 1.0, &mut work);
    assert_eq!(original, endpoint_enstrophy(&full, state.values()));

    let zero = std::array::from_fn(|_| q(0, 1));
    let (state, _, initial_shrink) = preview_and_transfer(state, &middle, &previous, &mut work);
    assert_ne!(initial_shrink, zero);
    let (state, _, expansion) = preview_and_transfer(state, &full, &previous, &mut work);
    let (state, _, hold) = preview_and_transfer(state, &full, &previous, &mut work);
    assert_eq!(expansion, zero);
    assert_eq!(hold, zero);
    assert!(
        previous.endpoint()[0].transverse[2..4]
            .iter()
            .flatten()
            .any(|v| *v != 0.0)
    );
    assert!(
        state.values()[0].transverse[2..4]
            .iter()
            .flatten()
            .all(|v| v.to_bits() == 0)
    );

    let (mut state, last, final_shrink) =
        preview_and_transfer(state, &coarse, &previous, &mut work);
    assert_eq!(last.source_surviving(), middle.order());
    assert_eq!(last.target_surviving(), coarse.order());
    assert_eq!(final_shrink, first_pair_change(&full, last.source_values()));
    let total: Q = final_shrink.iter().sum();
    assert!(final_shrink[0] > zero[0] && final_shrink[1] < zero[1] && total < zero[0]);
    assert_eq!(final_shrink[2], zero[2]);
    for value in [&final_shrink[0], &final_shrink[1], &total] {
        let denominator = value.denom().magnitude();
        assert!(denominator.trailing_zeros().unwrap() + 1 < denominator.bits());
    }
    println!(
        "The final 4/4 to 2/1 transfer gives exact changes {}, {}, and 0 by mode. The total is {total} m/s^2.",
        final_shrink[0], final_shrink[1],
    );

    let calm = append_cell(&mut state, method, DURATION, [ZERO_LOAD; 2], &mut work);
    let matched = last.observe(calm.receipt(), PRESSURE_POINT, 0.5).unwrap();
    assert!(!matched.load_words_changed);
    let start = observe(calm.receipt(), 0.0, &mut work);
    let calm_end = observe(calm.receipt(), 1.0, &mut work);
    calm.cancel();
    let driven = append_cell(
        &mut state,
        method,
        DURATION,
        [transverse_load(); 2],
        &mut work,
    )
    .commit();
    let matched = last.observe(&driven, PRESSURE_POINT, 0.5).unwrap();
    assert!(matched.load_words_changed);
    assert_eq!(start, observe(&driven, 0.0, &mut work));
    let driven_end = observe(&driven, 1.0, &mut work);
    assert_eq!(calm_end[2], zero[2]);
    assert!(driven_end[2] > zero[2]);

    let cumulative: [Q; MODES] = std::array::from_fn(|m| &start[m] - &original[m]);
    assert_ne!(cumulative, final_shrink);
    assert_eq!(
        cumulative,
        std::array::from_fn(|m| &initial_shrink[m] + &final_shrink[m])
    );
}

#[test]
fn preview_refuses_unmatched_history_target_words_and_unavailable_work() {
    let source = operator(2);
    let target = Operator::new(parameters(), VerticalOrder::STARTING).unwrap();
    let mut work = budget();
    let mut state = source.rest(0.0).unwrap();
    let mut other = source.rest(0.0).unwrap();
    let method = Method::BackwardEuler;
    let previous = append_cell(&mut state, method, DURATION, [ZERO_LOAD; 2], &mut work).commit();
    let mut changed_load = ZERO_LOAD;
    changed_load[2].shear[1][1] = 0.25;
    let different = append_cell(
        &mut other,
        method,
        DURATION,
        [changed_load, ZERO_LOAD],
        &mut work,
    )
    .commit();
    assert_eq!(previous.endpoint(), different.endpoint());
    assert_eq!(state.time().to_bits(), other.time().to_bits());

    let mut changed = parameters().values();
    changed[2] = changed[2].next_up();
    let wrong = Operator::new(Parameters::new(changed).unwrap(), target.order()).unwrap();
    assert!(matches!(
        state.preview_vertical_enstrophy_transfer(&wrong, &previous, &mut work),
        Err(VerticalEnstrophyTransferRefusal::Detail(
            Error::DetailParameters
        )),
    ));
    assert!(matches!(
        state.preview_vertical_enstrophy_transfer(&target, &different, &mut work),
        Err(VerticalEnstrophyTransferRefusal::Detail(
            Error::DetailHistory
        )),
    ));
    let detached = source.state(*previous.endpoint(), state.time()).unwrap();
    assert!(matches!(
        detached.preview_vertical_enstrophy_transfer(&target, &previous, &mut work),
        Err(VerticalEnstrophyTransferRefusal::Detail(
            Error::DetailHistory
        )),
    ));

    let allowance = VERTICAL_ENSTROPHY_TRANSFER_WORK_BOUND;
    let mut short = Budget::new(allowance - 1);
    assert!(matches!(
        state.preview_vertical_enstrophy_transfer(&target, &previous, &mut short),
        Err(VerticalEnstrophyTransferRefusal::Budget),
    ));
    assert_eq!(short.remaining(), allowance - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(allowance, cancellation);
    assert!(matches!(
        state.preview_vertical_enstrophy_transfer(&target, &previous, &mut cancelled),
        Err(VerticalEnstrophyTransferRefusal::Cancelled),
    ));
    assert_eq!(cancelled.remaining(), 0);
    let mut exact_budget = Budget::new(allowance);
    let preview = state
        .preview_vertical_enstrophy_transfer(&target, &previous, &mut exact_budget)
        .unwrap();
    assert_eq!(exact_budget.remaining(), 0);
    assert_eq!(preview_modes(&preview), std::array::from_fn(|_| q(0, 1)));
    let (state, _) = state.transfer(&target, &previous).unwrap();
    assert_eq!(state.steps(), 1);
    assert_eq!(state.time(), DURATION);
}

#[test]
fn equal_native_kinetic_energy_conceals_different_exact_vertical_enstrophy() {
    let params = Parameters::new([1.25, 1.5, 0.125, 1.0, 0.25, 0.5]).unwrap();
    let op = Operator::new(params, VerticalOrder::STARTING).unwrap();
    let mut a = [ModeCoefficients::ZERO; MODES];
    a[0].transverse[0][0] = 2.0;
    a[1].transverse[0][1] = 2.0;
    let mut b = a;
    b[0].transverse[0][0] = 4.0;
    b[1].transverse[0][1] = 1.0;
    let mut work = budget();
    for (coefficients, expected) in [
        (a, [q(5, 96), q(5, 6), q(0, 1)]),
        (b, [q(5, 24), q(5, 24), q(0, 1)]),
    ] {
        // chi_0(r)=r has squared integral 1/3. The kinetic weights
        // are 1 and 4, whereas the vertical curl weights squared are 1 and 16.
        close(
            op.energy(&coefficients).unwrap().kinetic,
            25.0 / 16.0,
            1e-13,
        );
        let mut state = op.state(coefficients, 0.0).unwrap();
        let cell = append_cell(
            &mut state,
            Method::BackwardEuler,
            DURATION,
            [ZERO_LOAD; 2],
            &mut work,
        );
        assert_eq!(observe(cell.receipt(), -0.0, &mut work), expected);
        observe(cell.receipt(), 0.5, &mut work);
    }
}

#[test]
fn tiny_active_words_survive_energy_underflow_and_inactive_signed_zero() {
    let op = Operator::new(parameters(), VerticalOrder::STARTING).unwrap();
    let mut initial = [ModeCoefficients::ZERO; MODES];
    initial[2].transverse[0][1] = 2.0_f64.powi(-600);
    initial[2].transverse[MAX_VERTICAL - 1][1] = -0.0;
    assert_eq!(op.energy(&initial).unwrap().kinetic, 0.0);
    let mut state = op.state(initial, 0.0).unwrap();
    let mut work = budget();
    let cell = append_cell(
        &mut state,
        Method::BackwardEuler,
        DURATION,
        [ZERO_LOAD; 2],
        &mut work,
    );
    let row = cell.capture(2, 1, 0, Equation::Kinematic).unwrap();
    assert_eq!(
        row.source_transverse[MAX_VERTICAL - 1],
        (-0.0_f64).to_bits()
    );
    let start = observe(cell.receipt(), 0.0, &mut work);
    assert!(start[2] > q(0, 1));
    assert!(observe(cell.receipt(), f64::from_bits(1), &mut work)[2] > q(0, 1));
}

#[test]
fn transfer_preview_resolves_signed_changes_below_floating_energy_range() {
    let fine = operator(2);
    let coarse = Operator::new(parameters(), VerticalOrder::STARTING).unwrap();
    let mut initial = [ModeCoefficients::ZERO; MODES];
    let tiny = 2.0_f64.powi(-600);
    initial[0].transverse[0][0] = tiny;
    initial[0].transverse[1][0] = tiny;
    initial[1].transverse[1][1] = f64::MIN_POSITIVE / 4.0;
    let mut state = fine.state(initial, 0.0).unwrap();
    let mut work = budget();
    let previous = append_cell(
        &mut state,
        Method::BackwardEuler,
        DURATION,
        [ZERO_LOAD; 2],
        &mut work,
    )
    .commit();
    assert!(previous.endpoint()[1].transverse[1][1].is_subnormal());
    assert_eq!(fine.energy(state.values()).unwrap().kinetic, 0.0);

    let (state, transfer, change) = preview_and_transfer(state, &coarse, &previous, &mut work);
    assert_eq!(coarse.energy(state.values()).unwrap().kinetic, 0.0);
    assert_eq!(change, first_pair_change(&fine, transfer.source_values()));
    assert!(change[0] > q(0, 1) && change[1] < q(0, 1));
    assert_eq!(change[2], q(0, 1));
}

#[test]
fn original_binary64_local_time_is_independent_of_the_rounded_stage_clock() {
    let op = operator(4);
    let start = 2.0_f64.powi(53);
    let mut state = op.rest(start).unwrap();
    let mut work = budget();
    let prepared = append_cell(
        &mut state,
        Method::RadauIIA,
        4.5,
        [transverse_load(); 2],
        &mut work,
    );
    let receipt = prepared.receipt();
    let theta = 1.0 / 3.0;
    let observed = observe(receipt, theta, &mut work);
    assert!(observed[2] > q(0, 1));
    assert_ne!(observed[2], oracle(receipt, &q(1, 3))[2]);
    assert_ne!(
        exact(receipt.duration()) * exact(theta),
        exact(receipt.stage_times()[0]) - exact(receipt.start())
    );
    assert_eq!(receipt.duration(), 4.5);
    prepared.cancel();
    assert_eq!(state.time().to_bits(), start.to_bits());
    assert_eq!(state.steps(), 0);
}

#[test]
fn longitudinal_pressure_changes_while_vertical_enstrophy_stays_zero() {
    let op = operator(4);
    let mut state = op.rest(0.0).unwrap();
    let mut loads = ZERO_LOAD;
    loads[0].shear[0] = [0.01, 0.02];
    let mut work = budget();
    let prepared = append_cell(
        &mut state,
        Method::RadauIIA,
        DURATION,
        [loads; 2],
        &mut work,
    );
    for theta in [0.0, 0.5, 1.0] {
        let bulk = prepared
            .receipt()
            .bulk_readout(theta, PRESSURE_POINT, 0.5)
            .unwrap();
        assert!(bulk.dynamic_pressure.abs() > 1e-8);
        assert_eq!(
            observe(prepared.receipt(), theta, &mut work),
            [q(0, 1), q(0, 1), q(0, 1)]
        );
    }
}
