#[path = "../examples/owned_episode/episode.rs"]
mod episode;

use episode::{
    OwnerFlow, POST_RELEASE_MIN_CHANGE, Run, SCENARIOS, Scenario, Snapshot, TOTAL_AMOUNT,
    TOTAL_TOLERANCE, Trace, audit_matches_physical_return, field_change, run_scenario,
};
use navier::{
    hybrid::{
        AuditedReleaseError, DelayObservation, HybridError, Occurrence,
        program::{AuditedReleaseResult, Execution, Termination},
    },
    inventory::InventoryError,
    reference::release::audit::AuditError,
};

fn trace(scenario: Scenario) -> Trace {
    run_scenario(scenario).unwrap_or_else(|error| panic!("{}: {error}", scenario.name()))
}

fn execution(run: &Run) -> &Execution<AuditedReleaseResult> {
    run.execution.as_ref().unwrap_or_else(|error| {
        panic!(
            "{}: fixed fixture history allocation: {error}; allocator failure is not injected",
            run.label
        )
    })
}

fn resources(snapshot: &Snapshot, expected: (u64, u64, u64, usize, usize)) {
    assert_eq!(
        (
            snapshot.delays.attempts,
            snapshot.delays.accepted,
            snapshot.checks,
            snapshot.fuel,
            snapshot.audits
        ),
        expected,
    );
}

fn gate(snapshot: &Snapshot, released: bool) {
    assert_eq!(snapshot.actions, u64::from(!released));
    assert_eq!(
        snapshot.marking.as_slice(),
        if released { &[0] } else { &[1] }
    );
    assert_eq!(snapshot.state.particle().is_none(), released);
    if let Some(particle) = snapshot.state.particle() {
        assert_eq!(particle.salt_amount.to_bits(), 2.0_f64.to_bits());
    }
}

fn mass(snapshot: &Snapshot) {
    assert!((snapshot.state.total_salt() - TOTAL_AMOUNT).abs() <= TOTAL_TOLERANCE);
}

fn prefix(run: &Run, expected: &[(usize, f64, f64)]) {
    assert_eq!(execution(run).steps.len(), expected.len());
    for (step, &(instruction, from, to)) in execution(run).steps.iter().zip(expected) {
        assert_eq!(step.instruction, instruction);
        assert_eq!(
            step.receipt.measured.occurrence,
            Occurrence::Delay { from, to }
        );
        assert!((step.receipt.measured.total_salt - TOTAL_AMOUNT).abs() <= TOTAL_TOLERANCE);
        assert!(step.receipt.measured.mass_error.abs() <= TOTAL_TOLERANCE);
    }
}

fn exhausted(run: &Run) {
    assert!(matches!(
        &execution(run).termination,
        Termination::Completed(Err(AuditedReleaseError::Audit(AuditError::Exhausted)))
    ));
}

fn work_refusal(run: &Run, expected_instruction: usize) {
    let Termination::Refused {
        instruction,
        error: HybridError::InventoryCheck(InventoryError::Work),
    } = &execution(run).termination
    else {
        panic!("expected upstream checker Work refusal")
    };
    assert_eq!(*instruction, expected_instruction);
}

fn audited_release(run: &Run, time: f64, position: f64) {
    let Termination::Completed(Ok((retired, acceptance, audit))) = &execution(run).termination
    else {
        panic!("expected completed audited release")
    };
    assert_eq!(retired.time(), time);
    assert_eq!(acceptance.occurrence, Occurrence::Release { at: time });
    assert_eq!(retired.particle().unwrap().position, position);
    assert_eq!(retired.particle().unwrap().salt_amount, 2.0);
    assert!(
        retired
            .dissolved()
            .iter()
            .all(|amount| amount.to_bits() == 1.0_f64.to_bits())
    );
    let independent_source: Vec<_> = retired
        .dissolved()
        .iter()
        .map(|amount| amount.to_bits())
        .collect();
    let independent_candidate: Vec<_> = run
        .after
        .state
        .dissolved()
        .iter()
        .map(|amount| amount.to_bits())
        .collect();
    assert_eq!(audit.words().source, independent_source);
    assert_eq!(audit.words().candidate, independent_candidate);
    assert_eq!(audit.words().length, 1.0_f64.to_bits());
    assert_eq!(audit.words().position, position.to_bits());
    assert_eq!(audit.words().stock, 2.0_f64.to_bits());
    assert!(audit.numerator().is_zero());
    assert_eq!(audit_matches_physical_return(run), Some(true));
    // Literal physical deposits, independent of the word auditor's computation.
    let mut expected_candidate = vec![1.0_f64; 16];
    match time {
        0.25 => {
            expected_candidate[13] = 2.0;
            expected_candidate[14] = 2.0;
        }
        0.5 => expected_candidate[14] = 3.0,
        _ => panic!("no literal candidate for fixed fixture time {time}"),
    }
    assert_eq!(run.after.state.dissolved(), expected_candidate);
    assert_ne!(independent_source, independent_candidate);
    assert_eq!(run.after.state.time(), time);
    gate(&run.after, true);
    mass(&run.after);
}

#[test]
fn checker_observation_selects_the_real_horizon_and_receipt_prefix() {
    let low = trace(Scenario::ObservationStop);
    let high = trace(Scenario::ObservationContinue);
    for (trace, readout_value) in [(&low, false), (&high, true)] {
        let run = &trace.runs[0];
        let readout = execution(run).steps[0].readout.unwrap();
        assert!(matches!(
            readout.observation,
            DelayObservation::CheckerCredit
        ));
        assert_eq!(readout.value, readout_value);
        assert_eq!(trace.flow, OwnerFlow::OneCall);
    }
    prefix(&low.runs[0], &[(0, 0.0, 0.25)]);
    resources(&low.runs[0].after, (3, 3, 0, 3, 1));
    assert_eq!(low.runs[0].cancellation_checks, 1);
    audited_release(&low.runs[0], 0.25, 0.84375);
    prefix(&high.runs[0], &[(0, 0.0, 0.25), (1, 0.25, 0.5)]);
    resources(&high.runs[0].after, (2, 2, 2, 2, 1));
    assert_eq!(high.runs[0].cancellation_checks, 2);
    assert!(execution(&high.runs[0]).steps[1].readout.is_none());
    audited_release(&high.runs[0], 0.5, 0.875);
}

#[test]
fn cancellation_preserves_one_committed_delay_and_skips_receiver() {
    let trace = trace(Scenario::Cancellation);
    let run = &trace.runs[0];
    prefix(run, &[(0, 0.0, 0.25)]);
    assert!(matches!(
        &execution(run).termination,
        Termination::Cancelled { next: 1 }
    ));
    assert_eq!(run.cancellation_checks, 2);
    assert_eq!(run.after.state.time(), 0.25);
    assert_eq!(run.after.state.particle().unwrap().position, 0.84375);
    assert_eq!(run.after.state.dissolved(), run.before.state.dissolved());
    resources(&run.after, (3, 3, 3, 3, 2));
    gate(&run.after, false);
    mass(&run.after);
}

#[test]
fn later_checker_refusal_preserves_two_receipts_and_exact_spent_credits() {
    let trace = trace(Scenario::InventoryWork);
    let run = &trace.runs[0];
    prefix(run, &[(0, 0.0, 0.25), (1, 0.25, 0.5)]);
    work_refusal(run, 2);
    assert_eq!(run.cancellation_checks, 3);
    assert_eq!(run.after.state.time(), 0.5);
    assert_eq!(run.after.state.particle().unwrap().position, 0.875);
    assert_eq!(run.after.state.dissolved(), run.before.state.dissolved());
    resources(&run.after, (1, 2, 0, 1, 2));
    gate(&run.after, false);
    mass(&run.after);
}

#[test]
fn explicit_audit_inflow_retries_with_actual_returned_control_and_no_refuel() {
    let trace = trace(Scenario::AuditRetry);
    let first = &trace.runs[0];
    let second = &trace.runs[1];
    prefix(first, &[(0, 0.0, 0.25), (1, 0.25, 0.5)]);
    exhausted(first);
    resources(&first.after, (2, 2, 2, 2, 0));
    gate(&first.after, false);
    let mut expected_retry_input = first.after.clone();
    expected_retry_input.audits = 1;
    assert_eq!(second.before, expected_retry_input);
    assert_eq!(
        trace.flow,
        OwnerFlow::NewAuditCredit {
            inflow: 1,
            discarded: 0
        }
    );
    prefix(second, &[]);
    assert_eq!(second.cancellation_checks, 0);
    resources(&second.after, (2, 2, 2, 2, 0));
    audited_release(second, 0.5, 0.875);
    assert_eq!(Snapshot::observe(&trace.returned), second.after);
}

#[test]
fn charged_dimension_refusal_preserves_state_and_stock() {
    let trace = trace(Scenario::Dimension65);
    let run = &trace.runs[0];
    assert!(matches!(
        &execution(run).termination,
        Termination::Completed(Err(AuditedReleaseError::Audit(AuditError::Dimension {
            actual: 65
        })))
    ));
    prefix(run, &[]);
    assert_eq!(run.cancellation_checks, 0);
    assert_eq!(run.before.state.dissolved().len(), 65);
    assert_eq!(run.after.state, run.before.state);
    assert_eq!(run.after.state.total_salt(), 67.0);
    resources(&run.after, (4, 4, 4, 4, 1));
    gate(&run.after, false);
}

#[test]
fn released_returned_owner_evolves_field_without_replaying_release() {
    let trace = trace(Scenario::PostReleaseEvolution);
    let first = &trace.runs[0];
    let second = &trace.runs[1];
    prefix(first, &[(0, 0.0, 0.25), (1, 0.25, 0.5)]);
    audited_release(first, 0.5, 0.875);
    assert_eq!(trace.flow, OwnerFlow::ReturnedOwner);
    assert_eq!(second.before, first.after);
    prefix(second, &[(0, 0.5, 0.75)]);
    assert!(matches!(
        &execution(second).termination,
        Termination::Completed(Err(AuditedReleaseError::Preparation(
            HybridError::Selection(_)
        )))
    ));
    assert_eq!(second.after.state.time(), 0.75);
    resources(&second.after, (1, 1, 1, 1, 1));
    gate(&second.after, true);
    mass(&second.after);
    let (changed_words, norm) = field_change(&first.after.state, &second.after.state)
        .expect("the retained field has the same sixteen cells");
    assert!(changed_words > 0);
    assert!(
        norm > POST_RELEASE_MIN_CHANGE,
        "observed field Linf change {norm}"
    );
    assert!(
        (second.after.state.dissolved().iter().sum::<f64>() - TOTAL_AMOUNT).abs()
            <= TOTAL_TOLERANCE
    );
    assert_eq!(Snapshot::observe(&trace.returned), second.after);
}

#[test]
fn equal_physical_refused_endpoints_with_different_credit_have_different_next_calls() {
    let low = trace(Scenario::SameEndpointEmptyChecker);
    let high = trace(Scenario::SameEndpointAvailableChecker);
    let low_first = &low.runs[0];
    let high_first = &high.runs[0];
    for first in [low_first, high_first] {
        prefix(first, &[(0, 0.0, 0.25)]);
        exhausted(first);
        gate(&first.after, false);
    }
    assert_eq!(low_first.after.state, high_first.after.state);
    assert_eq!(low_first.after.marking, high_first.after.marking);
    resources(&low_first.after, (3, 3, 0, 3, 0));
    resources(&high_first.after, (3, 3, 1, 3, 0));
    let low_second = &low.runs[1];
    let high_second = &high.runs[1];
    assert_eq!(low_second.before, low_first.after);
    assert_eq!(high_second.before, high_first.after);
    prefix(low_second, &[]);
    work_refusal(low_second, 0);
    assert_eq!(low_second.after.state, low_second.before.state);
    resources(&low_second.after, (2, 3, 0, 2, 0));
    prefix(high_second, &[(0, 0.25, 0.5)]);
    exhausted(high_second);
    assert_eq!(high_second.after.state.time(), 0.5);
    resources(&high_second.after, (2, 2, 0, 2, 0));
    gate(&high_second.after, false);
    mass(&high_second.after);
}

#[test]
fn every_fixed_trace_respects_bounds_and_returns_the_observed_owner() {
    for scenario in SCENARIOS {
        let trace = trace(scenario);
        assert_eq!(trace.scenario, scenario);
        assert!(trace.runs.len() <= 2);
        for run in &trace.runs {
            assert!(run.source_instructions <= 3);
            assert!(run.before.state.dissolved().len() <= 65);
            assert!(run.after.state.dissolved().len() <= 65);
            assert!(execution(run).steps.len() <= run.source_instructions);
        }
        assert_eq!(
            Snapshot::observe(&trace.returned),
            trace.runs.last().unwrap().after
        );
    }
}
