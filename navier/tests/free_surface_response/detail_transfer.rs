use super::*;
use navier::free_surface::phase::TurnCoordinate;

fn op(p: usize, t: usize) -> Operator {
    Operator::new(parameters(), VerticalOrder::new(p, t).unwrap()).unwrap()
}

fn advance<'o>(
    state: &mut State<'o>,
    duration: f64,
    method: Method,
    start: Loads,
    end: Loads,
) -> Receipt<'o> {
    let cell = state
        .operator()
        .traction_cell(state.time(), duration, start, end)
        .unwrap();
    state
        .prepare(&cell, method, Limits::default(), &mut budget())
        .unwrap()
        .commit()
}

fn words(values: &Coefficients) -> Vec<u64> {
    values
        .iter()
        .flat_map(|v| v.poloidal.iter().chain(&v.transverse).chain([&v.height]))
        .flatten()
        .map(|x| x.to_bits())
        .collect()
}

fn filled(order: VerticalOrder) -> Coefficients {
    std::array::from_fn(|m| {
        let mut v = ModeCoefficients::ZERO;
        v.height = [0.005 / (m + 1) as f64, -0.002];
        for (i, coefficient) in v.poloidal.iter_mut().enumerate().take(order.poloidal()) {
            *coefficient = [0.001 / (i + m + 1) as f64, -0.0002];
        }
        for (i, coefficient) in v.transverse.iter_mut().enumerate().take(order.transverse()) {
            *coefficient = [0.0001, -0.0003 / (i + m + 1) as f64];
        }
        v
    })
}

#[test]
fn immediate_roundtrips_identity_and_mixed_sector_changes_keep_cumulative_losses() {
    let high = op(6, 4);
    let low = op(2, 1);
    let mixed = op(4, 6);
    for begin_high in [false, true] {
        let origin = if begin_high { &high } else { &low };
        let mut state = origin.state(filled(origin.order()), 0.0).unwrap();
        let previous = advance(
            &mut state,
            0.125,
            Method::RadauIIA,
            [Traction::ZERO; MODES],
            [Traction::ZERO; MODES],
        );
        let original = words(state.values());
        let time = state.time().to_bits();
        let steps = state.steps();
        let middle = if begin_high { &low } else { &high };
        let (state, first) = state.transfer(middle, &previous).unwrap();
        let (state, identity) = state.transfer(middle, &previous).unwrap();
        assert_eq!(
            words(identity.discarded_values()),
            words(&[ModeCoefficients::ZERO; MODES])
        );
        let (mut state, back) = state.transfer(origin, &previous).unwrap();
        assert_eq!(state.time().to_bits(), time);
        assert_eq!(state.steps(), steps);
        assert_eq!(back.source_surviving(), low.order());
        assert_eq!(back.target_surviving(), low.order());
        for m in 0..MODES {
            for p in 0..2 {
                let captured = back.capture(m, p).unwrap();
                for i in 0..MAX_VERTICAL {
                    assert_eq!(
                        captured.retained_poloidal[i],
                        state.values()[m].poloidal[i][p].to_bits()
                    );
                    assert_eq!(
                        captured.retained_transverse[i],
                        state.values()[m].transverse[i][p].to_bits()
                    );
                    assert_eq!(captured.discarded_poloidal[i], 0);
                    assert_eq!(captured.discarded_transverse[i], 0);
                }
                assert_eq!(
                    captured.retained_height,
                    state.values()[m].height[p].to_bits()
                );
            }
        }
        if begin_high {
            assert_ne!(words(state.values()), original);
            assert!(
                first
                    .discarded_values()
                    .iter()
                    .any(|v| v.poloidal[2] != [0.0; 2])
            );
        } else {
            assert_eq!(words(state.values()), original);
        }
        for v in state.values() {
            assert!(v.poloidal[2..].iter().flatten().all(|x| x.to_bits() == 0));
            assert!(v.transverse[1..].iter().flatten().all(|x| x.to_bits() == 0));
        }
        let successor = advance(
            &mut state,
            0.125,
            Method::RadauIIA,
            [Traction::ZERO; MODES],
            [Traction::ZERO; MODES],
        );
        let (state, _) = state.transfer(&mixed, &successor).unwrap();
        let (state, reverse) = state.transfer(&high, &successor).unwrap();
        assert_eq!(state.operator().order(), high.order());
        assert_eq!(
            reverse.target_surviving().poloidal(),
            origin.order().poloidal().min(4)
        );
        assert_eq!(
            reverse.target_surviving().transverse(),
            origin.order().transverse()
        );
        assert_eq!(
            first.capture(0, 0).unwrap().previous,
            previous.capture(0, 0, 0, Equation::Kinematic).unwrap()
        );
    }
}

#[test]
fn equal_endpoint_backward_euler_history_collision_and_stale_receipts_refuse() {
    let source = op(2, 1);
    let target = op(4, 3);
    let zero = [Traction::ZERO; MODES];
    let mut distinct_start = zero;
    distinct_start[2].shear[1][1] = 0.25;
    let mut state = source.rest(0.0).unwrap();
    let mut other = source.rest(0.0).unwrap();
    let a = advance(&mut state, 0.125, Method::BackwardEuler, zero, zero);
    let b = advance(
        &mut other,
        0.125,
        Method::BackwardEuler,
        distinct_start,
        zero,
    );
    assert_eq!(words(a.endpoint()), words(b.endpoint()));
    assert_eq!(state.time().to_bits(), other.time().to_bits());
    let refusal = state.transfer(&target, &b).unwrap_err();
    assert_eq!(refusal.error(), &Error::DetailHistory);
    let (_, state) = refusal.into_parts();
    let (mut state, _) = state.transfer(&target, &a).unwrap();
    let next = advance(&mut state, 0.125, Method::BackwardEuler, zero, zero);
    let refusal = state.transfer(&source, &a).unwrap_err();
    assert_eq!(refusal.error(), &Error::DetailHistory);
    let (_, state) = refusal.into_parts();
    state.transfer(&source, &next).unwrap();
    let unrelated = source.state(*a.endpoint(), a.stage_times()[0]).unwrap();
    assert_eq!(
        unrelated.transfer(&target, &a).unwrap_err().error(),
        &Error::DetailHistory
    );
}

#[test]
fn cancellation_refusal_and_uncommitted_successor_preserve_last_commit_payload() {
    let source = op(4, 3);
    let target = op(2, 4);
    let zero = [Traction::ZERO; MODES];
    let mut state = source.state(filled(source.order()), 0.0).unwrap();
    let previous = advance(&mut state, 0.125, Method::RadauIIA, zero, zero);
    let before = words(state.values());
    let mut changed = parameters().values();
    changed[2] *= 2.0;
    let wrong = Operator::new(Parameters::new(changed).unwrap(), target.order()).unwrap();
    let refusal = state.transfer(&wrong, &previous).unwrap_err();
    assert_eq!(refusal.error(), &Error::DetailParameters);
    assert_eq!(words(refusal.source().values()), before);
    let (_, state) = refusal.into_parts();
    let (mut state, transfer) = state.transfer(&target, &previous).unwrap();
    let before = words(state.values());
    let time = state.time().to_bits();
    let cell = target
        .traction_cell(state.time(), 0.125, zero, zero)
        .unwrap();
    let wrong_cell = source
        .traction_cell(state.time(), 0.125, zero, zero)
        .unwrap();
    assert!(matches!(
        state.prepare(
            &wrong_cell,
            Method::RadauIIA,
            Limits::default(),
            &mut budget()
        ),
        Err(Error::Owner)
    ));
    assert!(matches!(
        state.prepare(
            &cell,
            Method::RadauIIA,
            Limits::default(),
            &mut Budget::new(0)
        ),
        Err(Error::Work)
    ));
    let cancelled = Cancellation::default();
    cancelled.cancel();
    assert!(matches!(
        state.prepare(
            &cell,
            Method::RadauIIA,
            Limits::default(),
            &mut Budget::with_cancellation(100, cancelled)
        ),
        Err(Error::Cancelled)
    ));
    let bad_limits = Limits {
        relative_stage_residual: -1.0,
        ..Limits::default()
    };
    assert!(matches!(
        state.prepare(&cell, Method::RadauIIA, bad_limits, &mut budget()),
        Err(Error::Limits)
    ));
    let storage = Limits {
        workspace_values: 4095,
        ..Limits::default()
    };
    assert!(matches!(
        state.prepare(&cell, Method::RadauIIA, storage, &mut budget()),
        Err(Error::Storage { .. })
    ));
    let strict = Limits {
        relative_stage_residual: 0.0,
        relative_work_balance: 0.0,
        ..Limits::default()
    };
    assert!(matches!(
        state.prepare(&cell, Method::RadauIIA, strict, &mut budget()),
        Err(Error::Diagnostic { .. })
    ));
    let prepared = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    transfer
        .observe(prepared.receipt(), [TurnCoordinate::from_word(0); 2], 0.5)
        .unwrap();
    prepared.cancel();
    drop(
        state
            .prepare(
                &cell,
                Method::BackwardEuler,
                Limits::default(),
                &mut budget(),
            )
            .unwrap(),
    );
    assert_eq!(words(state.values()), before);
    assert_eq!(state.time().to_bits(), time);
    assert_eq!(state.steps(), 1);
    // Preparation/cancellation did not install its receipt history.
    let (state, _) = state.transfer(&source, &previous).unwrap();
    assert_eq!(state.steps(), 1);
}

#[test]
fn target_state_outlives_source_operator_and_new_commit_replaces_old_provenance() {
    let target = op(4, 3);
    let zero = [Traction::ZERO; MODES];
    let mut carried = {
        let source = op(2, 1);
        let mut state = source.state(filled(source.order()), 0.0).unwrap();
        let previous = advance(&mut state, 0.125, Method::RadauIIA, zero, zero);
        let (state, _transfer) = state.transfer(&target, &previous).unwrap();
        state
    };
    // State owns its bounded physical payload; it borrows only the target.
    let next = advance(&mut carried, 0.125, Method::RadauIIA, zero, zero);
    let (carried, transfer) = carried.transfer(&target, &next).unwrap();
    assert_eq!(carried.steps(), 2);
    assert_eq!(transfer.source_surviving(), target.order());
    assert_eq!(transfer.target_surviving(), target.order());
    assert!(std::mem::size_of_val(&carried) < 4096);
    assert!(std::mem::size_of_val(&transfer) < 6144);
}

#[test]
fn original_duration_load_jumps_and_successor_derivative_stay_separate() {
    let source = op(2, 1);
    let target = op(8, 8);
    let start = 2.0_f64.powi(52);
    let duration = 4.5;
    let zero = [Traction::ZERO; MODES];
    let loads = std::array::from_fn(|m| Traction {
        normal: [0.02 / (m + 1) as f64, -0.01],
        shear: [[0.003, 0.004], [-0.002, 0.001]],
    });
    let mut state = source.rest(start).unwrap();
    let previous = advance(&mut state, duration, Method::RadauIIA, zero, loads);
    assert_ne!(state.time() - start, duration);
    let time = state.time().to_bits();
    let (mut state, transfer) = state.transfer(&target, &previous).unwrap();
    assert_eq!(state.time().to_bits(), time);
    assert_eq!(
        transfer.capture(2, 1).unwrap().previous.duration,
        duration.to_bits()
    );
    assert_eq!(
        words(transfer.old_rate()),
        words(&previous.derivative(1.0).unwrap())
    );
    let mut intentional = loads;
    intentional[2].normal[0] += 0.01;
    let successor = advance(
        &mut state,
        duration,
        Method::BackwardEuler,
        intentional,
        zero,
    );
    let point = [TurnCoordinate::from_word(1 << 61); 2];
    let observation = transfer.observe(&successor, point, 0.5).unwrap();
    assert!(observation.load_words_changed);
    close(
        observation.source_old_rate.dynamic_pressure,
        observation.mapped_old_rate.dynamic_pressure,
        2e-12,
    );
    assert!(
        (observation.successor_right.dynamic_pressure
            - observation.mapped_old_rate.dynamic_pressure)
            .abs()
            > 1e-8
    );
    assert_ne!(
        words(transfer.retained_old_rate()),
        words(&successor.derivative(0.0).unwrap())
    );
    assert!(matches!(
        transfer.observe(&previous, point, 0.5),
        Err(Error::DetailSuccessor)
    ));
}

fn history_load(t: f64) -> Loads {
    let cell = (t * 32.0).floor().min(63.0);
    let fraction = t * 32.0 - cell;
    let pulse = |time: f64, m: usize| {
        let a = if time == 0.0 || time == 2.0 {
            0.0
        } else {
            (0.5 * std::f64::consts::PI * time).sin().powi(2) / (m + 1) as f64
        };
        Traction {
            normal: [0.02 * a, -0.01 * a],
            shear: [[0.003 * a, 0.004 * a], [-0.004 * a, 0.002 * a]],
        }
    };
    std::array::from_fn(|m| {
        let a = pulse(cell / 32.0, m);
        let b = pulse((cell + 1.0) / 32.0, m);
        Traction {
            normal: std::array::from_fn(|p| {
                (1.0 - fraction) * a.normal[p] + fraction * b.normal[p]
            }),
            shear: std::array::from_fn(|j| {
                std::array::from_fn(|p| (1.0 - fraction) * a.shear[j][p] + fraction * b.shear[j][p])
            }),
        }
    })
}

fn queries(mut visit: impl FnMut([f64; 2], [TurnCoordinate; 2], f64)) {
    for depth in [0.0, 0.25, 0.5, 1.0] {
        for x in 0..8 {
            for y in 0..8 {
                visit(
                    [x as f64 / 8.0, y as f64 / 8.0],
                    [
                        TurnCoordinate::from_word(x << 61),
                        TurnCoordinate::from_word(y << 61),
                    ],
                    depth,
                );
            }
        }
    }
}

#[derive(Default)]
struct History {
    fields: Vec<[f64; 10]>,
    jumps: Vec<[f64; 2]>,
}

fn native_history(steps: usize, schedule: usize) -> History {
    let operators = [op(2, 1), op(4, 4), op(8, 8)];
    let selected = |step| match schedule {
        0 => 0,
        1 => 2,
        2 => {
            if step < steps / 2 {
                0
            } else {
                2
            }
        }
        3 => {
            if step < steps / 2 || step >= steps {
                2
            } else {
                0
            }
        }
        _ => 1,
    };
    let mut active = selected(0);
    let mut state = operators[active].rest(0.0).unwrap();
    let mut previous = None;
    let mut out = History::default();
    for step in 0..2 * steps {
        let mut transition = None;
        if selected(step) != active {
            active = selected(step);
            let (next, record) = state
                .transfer(&operators[active], previous.as_ref().unwrap())
                .unwrap();
            state = next;
            transition = Some(record);
        }
        let t = step as f64 / steps as f64;
        let dt = 1.0 / steps as f64;
        let receipt = advance(
            &mut state,
            dt,
            Method::RadauIIA,
            history_load(t),
            history_load(t + dt),
        );
        if let Some(record) = transition {
            let mut peaks = [0.0_f64; 2];
            queries(|_, point, depth| {
                let read = record.observe(&receipt, point, depth).unwrap();
                assert!(!read.load_words_changed);
                peaks[0] = peaks[0].max(
                    (read.source_old_rate.dynamic_pressure - read.mapped_old_rate.dynamic_pressure)
                        .abs(),
                );
                peaks[1] = peaks[1].max(
                    (read.mapped_old_rate.dynamic_pressure - read.successor_right.dynamic_pressure)
                        .abs(),
                );
            });
            out.jumps.push(peaks);
        }
        if [steps / 4, steps / 2, steps, 2 * steps].contains(&(step + 1)) {
            queries(|_, point, depth| {
                let read = receipt.bulk_readout(1.0, point, depth).unwrap();
                out.fields.push([
                    read.spatial.height,
                    read.spatial.gradient[0],
                    read.spatial.gradient[1],
                    read.spatial.velocity[0],
                    read.spatial.velocity[1],
                    read.spatial.velocity[2],
                    read.dynamic_pressure,
                    read.spatial.tangential_viscous_stress[0],
                    read.spatial.tangential_viscous_stress[1],
                    read.normal_traction,
                ]);
            });
        }
        previous = Some(receipt);
    }
    assert_eq!(state.time(), 2.0);
    assert_eq!(state.steps(), (2 * steps) as u64);
    out
}

fn reference_history(order: usize, steps: usize) -> History {
    let dt = 1.0 / steps as f64;
    let mut solvers: Vec<_> = (0..MODES)
        .map(|m| reference::Reference::new(parameters(), m, order, dt))
        .collect();
    let mut out = History::default();
    for step in 0..2 * steps {
        let t = step as f64 / steps as f64;
        let a = history_load(t);
        let b = history_load(t + dt);
        for m in 0..MODES {
            solvers[m].advance(a[m], b[m]);
        }
        if [steps / 4, steps / 2, steps, 2 * steps].contains(&(step + 1)) {
            queries(|turns, _, depth| {
                let mut sum = reference::Field::default();
                for solver in &solvers {
                    sum.accumulate(solver.readout(1.0, turns, depth));
                }
                out.fields.push(sum.components());
            });
        }
    }
    out
}

fn errors(actual: &History, reference: &History) -> [f64; 10] {
    assert_eq!(actual.fields.len(), reference.fields.len());
    let mut peak = [0.0_f64; 10];
    let mut error = peak;
    for (a, b) in actual.fields.iter().zip(&reference.fields) {
        for j in 0..10 {
            assert!(a[j].is_finite() && b[j].is_finite());
            peak[j] = peak[j].max(b[j].abs());
            error[j] = error[j].max((a[j] - b[j]).abs());
        }
    }
    std::array::from_fn(|j| {
        if peak[j] == 0.0 {
            error[j]
        } else {
            error[j] / peak[j]
        }
    })
}

#[test]
fn fixed_physical_switch_schedules_continue_and_measure_joint_observable_histories() {
    // Existing fixed-order targets, frozen before this transfer experiment.
    let targets = [
        0.005, 0.005, 0.005, 0.01, 0.01, 0.01, 0.01, 0.05, 0.05, 0.01,
    ];
    let reference = reference_history(14, 1024);
    for sensitivity in [
        errors(&reference_history(12, 1024), &reference),
        errors(&reference_history(14, 2048), &reference),
    ] {
        eprintln!("detail_reference_sensitivity={sensitivity:?}");
        for j in 0..10 {
            assert!(sensitivity[j] < targets[j] / 10.0);
        }
    }
    for schedule in 0..4 {
        let coarse = native_history(128, schedule);
        let fine = native_history(256, schedule);
        let coarse_error = errors(&coarse, &reference);
        let fine_error = errors(&fine, &reference);
        let temporal = errors(&coarse, &fine);
        eprintln!(
            "detail_schedule={schedule} coarse={coarse_error:?} fine={fine_error:?} temporal={temporal:?} coarse_jumps={:?} fine_jumps={:?}",
            coarse.jumps, fine.jumps
        );
        assert!(
            coarse_error
                .iter()
                .chain(&fine_error)
                .chain(&temporal)
                .all(|x| x.is_finite())
        );
        for j in 0..10 {
            assert!(temporal[j] < targets[j] / 10.0);
        }
        if schedule == 1 {
            for j in 0..10 {
                assert!(fine_error[j] < targets[j]);
            }
        }
        if schedule == 2 {
            assert_eq!(coarse.jumps.len(), 1);
            assert!(coarse.jumps[0][0] < 1e-12); // Same state AND copied old rate only.
            assert!(coarse.jumps[0][1] > 1e-8); // Actual successor derivative differs.
        }
        if schedule == 3 {
            assert_eq!(coarse.jumps.len(), 2);
            assert!(coarse.jumps[0][0] > 1e-8); // Coarsening discards observable data.
            assert!(coarse.jumps[1][0] < 1e-12);
        }
    }
}
