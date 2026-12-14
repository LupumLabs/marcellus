use super::*;

type Snapshot = Vec<(Vec<u64>, Vec<u64>, u64, u64)>;
fn snapshot(state: &ChannelState3<'_>) -> Snapshot {
    std::iter::once(state.current())
        .chain(state.previous())
        .map(|f| {
            (
                f.velocity().values().iter().map(|v| v.to_bits()).collect(),
                f.pressure().values().iter().map(|v| v.to_bits()).collect(),
                f.time().to_bits(),
                f.step(),
            )
        })
        .collect()
}
fn seed(op: &ChannelStokes3) -> ChannelState3<'_> {
    let mut state = op
        .state(vec![0.0; op.face_count()], vec![0.0; op.cells()], 0.0)
        .unwrap();
    state
        .prepare_backward_euler(
            op.acceleration(vec![0.0; op.face_count()]).unwrap(),
            1.0 / 16.0,
            policy(op),
            &mut ChannelBudget3::new(
                op.cost(ChannelMethod3::BackwardEuler)
                    .unwrap()
                    .worst_case_operations,
            ),
        )
        .unwrap()
        .commit();
    state
}

#[test]
fn zero_forcing_zero_state_accepts_both_time_methods_and_atomic_history() {
    let op = operator([3, 2, 4], [1.5, 2.0, 5.0], 0.25);
    let mut state = op
        .state(vec![0.0; op.face_count()], vec![0.0; op.cells()], 0.0)
        .unwrap();
    for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
        let mut work = ChannelBudget3::new(op.cost(method).unwrap().worst_case_operations);
        let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
        let step = if method == ChannelMethod3::BackwardEuler {
            state.prepare_backward_euler(f(), 1.0 / 16.0, policy(&op), &mut work)
        } else {
            state.prepare_radau(f(), f(), 1.0 / 16.0, policy(&op), &mut work)
        }
        .unwrap();
        assert!(
            step.candidate()
                .velocity()
                .values()
                .iter()
                .all(|x| *x == 0.0)
        );
        assert_eq!(step.receipt().diagnostics().work.defect, 0.0);
        step.commit();
    }
    assert_eq!(state.current().step(), 2);
    assert_eq!(state.current().time(), 1.0 / 8.0);
    assert_eq!(state.previous().unwrap().step(), 1);
}

#[test]
fn drop_and_early_refusals_preserve_the_complete_pair_history_and_budget() {
    let op = operator([3, 2, 4], [1.5, 2.0, 5.0], 0.25);
    let mut state = seed(&op);
    let before = snapshot(&state);
    let method = ChannelMethod3::RadauIIA;
    let cost = op.cost(method).unwrap();
    let f = || op.acceleration(vec![0.125; op.face_count()]).unwrap();
    let mut work = ChannelBudget3::new(cost.worst_case_operations);
    let prepared = state
        .prepare_radau(f(), f(), 1.0 / 16.0, policy(&op), &mut work)
        .unwrap();
    assert!(
        prepared
            .candidate()
            .velocity()
            .values()
            .iter()
            .any(|v| v.abs() > 1e-4)
    );
    drop(prepared);
    assert_eq!(snapshot(&state), before);
    assert!(work.remaining() < cost.worst_case_operations);
    let mut work = ChannelBudget3::new(cost.worst_case_operations);
    let mut l = policy(&op);
    l.workspace_values = cost.minimum_workspace_values - 1;
    assert!(matches!(
        state.prepare_radau(f(), f(), 1.0 / 16.0, l, &mut work),
        Err(ChannelError3::Storage { .. })
    ));
    assert_eq!(work.remaining(), cost.worst_case_operations);
    assert_eq!(snapshot(&state), before);
    let mut work = ChannelBudget3::new(cost.worst_case_operations - 1);
    assert!(matches!(
        state.prepare_radau(f(), f(), 1.0 / 16.0, policy(&op), &mut work),
        Err(ChannelError3::WorkAdmission { .. })
    ));
    assert_eq!(work.remaining(), cost.worst_case_operations - 1);
    assert_eq!(snapshot(&state), before);
    let foreign = operator([3, 2, 4], [1.5, 2.0, 5.0], 0.25);
    let mut work = ChannelBudget3::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_radau(
            foreign
                .acceleration(vec![0.0; foreign.face_count()])
                .unwrap(),
            f(),
            1.0 / 16.0,
            policy(&op),
            &mut work
        ),
        Err(ChannelError3::Owner)
    ));
    assert_eq!(work.remaining(), cost.worst_case_operations);
    assert_eq!(snapshot(&state), before);
}

#[test]
fn late_prime_fft_scratch_refusal_spends_rows_and_preserves_history() {
    let op = operator([37, 2, 3], [2.0, 1.0, 3.0], 0.25);
    let mut state = seed(&op);
    let before = snapshot(&state);
    let cost = op.cost(ChannelMethod3::RadauIIA).unwrap();
    let mut limits = policy(&op);
    limits.workspace_values = cost.minimum_workspace_values;
    let mut work = ChannelBudget3::new(cost.worst_case_operations);
    let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
    let err = state
        .prepare_radau(f(), f(), 1.0 / 16.0, limits, &mut work)
        .unwrap_err();
    assert!(
        matches!(err,ChannelError3::Storage{requested,limit} if requested>cost.minimum_workspace_values&&limit==cost.minimum_workspace_values),
        "{err:?}"
    );
    assert!(work.remaining() < cost.worst_case_operations);
    assert_eq!(snapshot(&state), before);
}

#[test]
fn numerical_and_source_refusals_spend_work_without_installing_a_pair() {
    let op = operator([3, 2, 4], [1.5, 2.0, 5.0], 0.25);
    let mut state = seed(&op);
    let before = snapshot(&state);
    let cost = op.cost(ChannelMethod3::RadauIIA).unwrap();
    let mut l = policy(&op);
    l.temporal_loss = 0.0;
    let mut work = ChannelBudget3::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_radau(
            op.acceleration(vec![0.125; op.face_count()]).unwrap(),
            op.acceleration(vec![0.25; op.face_count()]).unwrap(),
            1.0 / 16.0,
            l,
            &mut work
        ),
        Err(ChannelError3::Diagnostic {
            quantity: ChannelQuantity3::TemporalLoss,
            ..
        })
    ));
    assert_eq!(snapshot(&state), before);
    assert!(work.remaining() < cost.worst_case_operations);
    let mut work = ChannelBudget3::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_radau(
            op.acceleration(vec![f64::MAX; op.face_count()]).unwrap(),
            op.acceleration(vec![f64::MAX; op.face_count()]).unwrap(),
            1.0 / 16.0,
            policy(&op),
            &mut work
        ),
        Err(ChannelError3::Arithmetic(_))
    ));
    assert_eq!(snapshot(&state), before);
    assert!(work.remaining() < cost.worst_case_operations);
    let mut u = vec![0.0; op.face_count()];
    u[0] = 1.0;
    let mut state = op.state(u, vec![0.0; op.cells()], 0.0).unwrap();
    let before = snapshot(&state);
    let mut work = ChannelBudget3::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_radau(
            op.acceleration(vec![0.0; op.face_count()]).unwrap(),
            op.acceleration(vec![0.0; op.face_count()]).unwrap(),
            1.0 / 16.0,
            policy(&op),
            &mut work
        ),
        Err(ChannelError3::Diagnostic {
            quantity: ChannelQuantity3::SourceDivergence,
            ..
        })
    ));
    assert_eq!(snapshot(&state), before);
    assert!(work.remaining() < cost.worst_case_operations);
}

#[test]
fn cancellation_retains_prior_debits_and_complete_history() {
    let op = operator([3, 2, 4], [1.5, 2.0, 5.0], 0.25);
    let mut state = seed(&op);
    let method = ChannelMethod3::RadauIIA;
    let cost = op.cost(method).unwrap();
    let before = snapshot(&state);
    let cancellation = ChannelCancellation3::default();
    let mut work =
        ChannelBudget3::with_cancellation(2 * cost.worst_case_operations, cancellation.clone());
    let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
    drop(
        state
            .prepare_radau(f(), f(), 1.0 / 16.0, policy(&op), &mut work)
            .unwrap(),
    );
    let spent = 2 * cost.worst_case_operations - work.remaining();
    assert!(spent > 0);
    cancellation.cancel();
    let available = work.remaining();
    assert!(matches!(
        state.prepare_radau(f(), f(), 1.0 / 16.0, policy(&op), &mut work),
        Err(ChannelError3::Cancelled)
    ));
    assert_eq!(work.remaining(), available);
    assert_eq!(snapshot(&state), before);
}

#[test]
fn exact_channel_clock_gates_do_not_trust_rounded_readouts() {
    let op = operator([3, 1, 4], [1.5, 2.0, 5.0], 0.25);
    let cost = op.cost(ChannelMethod3::RadauIIA).unwrap();
    for (source, dt, stage, limit) in [
        (2.0_f64.powi(-200), 3.0, 0, 0.0),
        (2.0_f64.powi(53) - 2.0, 3.0, 1, 0.0),
        (0.0, f64::from_bits(1 << 51), 0, 0.0),
        (0.0, 1.0, 0, (1.0 / 3.0) * 2.0_f64.powi(-54)),
    ] {
        let mut state = op
            .state(vec![0.0; op.face_count()], vec![0.0; op.cells()], source)
            .unwrap();
        let before = snapshot(&state);
        let mut l = policy(&op);
        l.clock_error = limit;
        let t = state.stage_times(ChannelMethod3::RadauIIA, dt).unwrap();
        assert!(t.rounding_nonzero[stage]);
        let mut work = ChannelBudget3::new(cost.worst_case_operations);
        assert!(
            matches!(state.prepare_radau(op.acceleration(vec![0.0;op.face_count()]).unwrap(),op.acceleration(vec![0.0;op.face_count()]).unwrap(),dt,l,&mut work),Err(ChannelError3::Clock{stage:i,..}) if i==stage)
        );
        assert_eq!(snapshot(&state), before);
        assert_eq!(work.remaining(), cost.worst_case_operations);
    }
}

#[test]
fn zero_account_and_zero_divergence_do_not_certify_pressure_or_a_missing_wall() {
    let op = operator([3, 1, 4], [1.5, 2.0, 5.0], 0.25);
    let g = super::oracle::Coordinates::new(&op);
    let f = op.acceleration(vec![0.0; g.m]).unwrap();
    let u = op.velocity(vec![0.0; g.m]).unwrap();
    let mut p = vec![0.0; g.n];
    p[1] = 1.0;
    let p = op.pressure(p).unwrap();
    let d = op
        .measure_backward_euler(
            &u,
            &u,
            &p,
            &f,
            1.0 / 8.0,
            policy(&op).workspace_values,
            &mut ChannelBudget3::new(1000000),
        )
        .unwrap();
    assert_eq!(d.work.defect, 0.0);
    assert_eq!(d.stages()[0].maximum_divergence(), 0.0);
    assert!(d.stages()[0].maximum_momentum() > 0.1);
    let mut source = vec![0.0; g.m];
    let mut missing = vec![0.0; g.m];
    g.each(|k, c, _| {
        if c == 0 {
            source[k] = 1.0;
            missing[k] = 1.0 / (1.0 + 2.0 * (1.0 / 8.0) * g.rates[1]);
        }
    });
    let source = op.velocity(source).unwrap();
    let missing = op.velocity(missing).unwrap();
    let p = op.pressure(vec![0.0; g.n]).unwrap();
    let d = op
        .measure_backward_euler(
            &source,
            &missing,
            &p,
            &f,
            1.0 / 8.0,
            policy(&op).workspace_values,
            &mut ChannelBudget3::new(1000000),
        )
        .unwrap();
    assert!(d.stages()[0].maximum_momentum() > 0.01);
    close(d.work.defect, 0.0, 1e-12);
    assert_eq!(d.stages()[0].maximum_divergence(), 0.0);
}
