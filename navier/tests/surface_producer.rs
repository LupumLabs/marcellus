#![cfg(feature = "surface")]

use navier::free_surface::{phase::TurnCoordinate, response::*};

fn operator(order: usize) -> Operator {
    Operator::new(
        Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.7]).unwrap(),
        VerticalOrder::new(order, order).unwrap(),
    )
    .unwrap()
}
fn request(method: Method, step: usize) -> StepRequest {
    let mut start_load = [Traction::ZERO; MODES];
    let mut end_load = [Traction::ZERO; MODES];
    for m in 0..MODES {
        let start = 0.001 * (step + m + 1) as f64;
        let end = 0.001 * (step + m + 2) as f64;
        start_load[m].normal = [start, -start * 0.7];
        start_load[m].shear = [[start * 0.1, start * 0.2], [-start * 0.2, start * 0.1]];
        end_load[m].normal = [end, -end * 0.7];
        end_load[m].shear = [[end * 0.1, end * 0.2], [-end * 0.2, end * 0.1]];
    }
    StepRequest {
        duration: 1.0 / 32.0,
        start_load,
        end_load,
        method,
    }
}
fn relocate(producer: Producer) -> Producer {
    producer
}

#[test]
fn owned_sequences_match_borrowed_values_clocks_captures_and_work() {
    fn host_resource<T: Send + Sync + 'static>() {}
    host_resource::<Producer>();
    host_resource::<Snapshot>();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let reference = operator(6);
        let mut values = [ModeCoefficients::ZERO; MODES];
        values[0].height = [0.01, -0.004];
        values[1].height = [-0.006, 0.003];
        values[2].height = [0.002, 0.005];
        let mut state = reference.state(values, 3.0).unwrap();
        let mut producer = Producer::new(operator(6), values, 3.0).unwrap();
        let initial = producer.snapshot();
        let mut borrowed_budget = Budget::new(100_000_000);
        let mut owned_budget = Budget::new(100_000_000);
        for step in 0..8 {
            producer = relocate(producer);
            let request = request(method, step);
            let cell = reference
                .traction_cell(
                    state.time(),
                    request.duration,
                    request.start_load,
                    request.end_load,
                )
                .unwrap();
            let receipt = state
                .prepare(&cell, method, Limits::default(), &mut borrowed_budget)
                .unwrap()
                .commit();
            let prepared = producer
                .prepare(request, Limits::default(), &mut owned_budget)
                .unwrap();
            assert_eq!(prepared.receipt().endpoint(), receipt.endpoint());
            assert_eq!(prepared.receipt().source(), receipt.source());
            assert_eq!(prepared.receipt().stage_times(), receipt.stage_times());
            for m in 0..MODES {
                for phase in 0..2 {
                    let actual = prepared
                        .receipt()
                        .capture(m, phase, 0, Equation::Kinematic)
                        .unwrap();
                    let expected = receipt.capture(m, phase, 0, Equation::Kinematic).unwrap();
                    assert_eq!(actual, expected);
                }
            }
            assert_eq!(
                prepared.receipt().sample(0.5).unwrap(),
                receipt.sample(0.5).unwrap()
            );
            let committed = prepared.commit();
            assert_eq!(committed, producer.snapshot());
            assert_eq!(committed.time().to_bits(), state.time().to_bits());
            assert_eq!(committed.steps(), state.steps());
            assert_eq!(committed.steps(), step as u64 + 1);
            assert_eq!(committed.values(), state.values());
            assert_eq!(committed.parameters(), reference.parameters());
            assert_eq!(committed.order(), reference.order());
            assert_eq!(
                committed.height_phases(),
                state.values().map(|mode| mode.height)
            );
            assert_eq!(owned_budget.remaining(), borrowed_budget.remaining());
            let point = [
                TurnCoordinate::from_word(1 << 62),
                TurnCoordinate::from_word(1 << 61),
            ];
            let expected = reference.readout(state.values(), point, 1.0).unwrap();
            let actual = producer
                .operator()
                .readout(committed.values(), point, 1.0)
                .unwrap();
            assert_eq!(actual.height.to_bits(), expected.height.to_bits());
            assert_eq!(actual.gradient, expected.gradient);
            assert_eq!(actual.graph_normal, expected.graph_normal);
        }
        assert_eq!(initial.values(), &values);
        assert_eq!(initial.time(), 3.0);
        assert_eq!(initial.steps(), 0);
    }
}

#[test]
fn drop_cancel_and_preparation_refusals_preserve_the_committed_snapshot() {
    let mut producer = Producer::rest(operator(2), 0.0).unwrap();
    let initial = producer.snapshot();
    let request = request(Method::RadauIIA, 0);
    let mut budget = Budget::new(100_000_000);
    let before = budget.remaining();
    drop(
        producer
            .prepare(request, Limits::default(), &mut budget)
            .unwrap(),
    );
    assert_eq!(producer.snapshot(), initial);
    assert!(budget.remaining() < before);
    producer
        .prepare(request, Limits::default(), &mut budget)
        .unwrap()
        .cancel();
    assert_eq!(producer.snapshot(), initial);

    let mut small_budget = Budget::new(20);
    assert!(matches!(
        producer.prepare(request, Limits::default(), &mut small_budget),
        Err(Error::Work)
    ));
    assert!(small_budget.remaining() < 20);
    assert_eq!(producer.snapshot(), initial);

    let mut storage_budget = Budget::new(100);
    let limits = Limits {
        workspace_values: 4095,
        ..Limits::default()
    };
    assert!(matches!(
        producer.prepare(request, limits, &mut storage_budget),
        Err(Error::Storage { .. })
    ));
    assert_eq!(storage_budget.remaining(), 99);
    assert_eq!(producer.snapshot(), initial);

    let cancelled = Cancellation::default();
    cancelled.cancel();
    let mut cancelled_budget = Budget::with_cancellation(100, cancelled);
    assert!(matches!(
        producer.prepare(request, Limits::default(), &mut cancelled_budget),
        Err(Error::Cancelled)
    ));
    assert_eq!(cancelled_budget.remaining(), 99);
    assert_eq!(producer.snapshot(), initial);

    let mut limits_budget = Budget::new(100);
    let limits = Limits {
        relative_stage_residual: -1.0,
        ..Limits::default()
    };
    assert!(matches!(
        producer.prepare(request, limits, &mut limits_budget),
        Err(Error::Limits)
    ));
    assert_eq!(limits_budget.remaining(), 99);
    assert_eq!(producer.snapshot(), initial);
}

#[test]
fn invalid_cell_admission_spends_no_preparation_work_and_cannot_rebind_time() {
    let mut producer = Producer::rest(operator(2), 1e30).unwrap();
    let initial = producer.snapshot();
    let mut budget = Budget::new(100);
    let base = request(Method::BackwardEuler, 0);
    assert!(matches!(
        producer.prepare(base, Limits::default(), &mut budget),
        Err(Error::Time)
    ));
    let request = StepRequest {
        duration: 0.0,
        ..base
    };
    assert!(matches!(
        producer.prepare(request, Limits::default(), &mut budget),
        Err(Error::Time)
    ));
    let mut request = StepRequest {
        duration: 1e29,
        ..base
    };
    request.start_load[0].normal[0] = f64::NAN;
    assert!(matches!(
        producer.prepare(request, Limits::default(), &mut budget),
        Err(Error::Coefficient)
    ));
    assert_eq!(producer.snapshot(), initial);
    assert_eq!(budget.remaining(), 100);
}

#[test]
fn prepared_authority_survives_later_cancellation_and_publishes_its_exact_endpoint() {
    let mut producer = Producer::rest(operator(2), 0.0).unwrap();
    let cancellation = Cancellation::default();
    let mut budget = Budget::with_cancellation(100_000_000, cancellation.clone());
    let prepared = producer
        .prepare(request(Method::RadauIIA, 0), Limits::default(), &mut budget)
        .unwrap();
    let endpoint = *prepared.receipt().endpoint();
    let time = prepared.receipt().stage_times()[1];
    cancellation.cancel();
    let before = budget.remaining();
    let snapshot = prepared.commit();
    assert_eq!(snapshot.values(), &endpoint);
    assert_eq!(snapshot.time().to_bits(), time.to_bits());
    assert_eq!(snapshot.steps(), 1);
    assert_eq!(snapshot, producer.snapshot());
    assert_eq!(budget.remaining(), before);
}

#[test]
fn borrowed_transfer_retains_its_history_checks_with_the_owned_facade() {
    let source = operator(6);
    let target = operator(4);
    let mut state = source.rest(2.0).unwrap();
    let mut budget = Budget::new(100_000_000);
    let [stale, current]: [Receipt<'_>; 2] = core::array::from_fn(|step| {
        let request = request(Method::RadauIIA, step);
        let cell = source
            .traction_cell(
                state.time(),
                request.duration,
                request.start_load,
                request.end_load,
            )
            .unwrap();
        state
            .prepare(&cell, request.method, Limits::default(), &mut budget)
            .unwrap()
            .commit()
    });

    let mut foreign = Producer::rest(operator(6), current.start()).unwrap();
    let pending = foreign
        .prepare(request(Method::RadauIIA, 1), Limits::default(), &mut budget)
        .unwrap();
    let time = state.time().to_bits();
    let values = *state.values();
    let steps = state.steps();
    assert_ne!(pending.receipt().source(), current.source());

    for previous in [pending.receipt(), &stale] {
        let refusal = state.transfer(&target, previous).unwrap_err();
        let (error, recovered) = refusal.into_parts();
        assert_eq!(error, Error::DetailHistory);
        assert_eq!(recovered.time().to_bits(), time);
        assert_eq!(recovered.values(), &values);
        assert_eq!(recovered.steps(), steps);
        state = recovered;
    }

    let (transferred, _) = state.transfer(&target, &current).unwrap();
    assert_eq!(transferred.time().to_bits(), time);
    assert_eq!(transferred.steps(), steps);
}
