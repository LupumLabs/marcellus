//! Call fuel follows the actual candidate across finite borrowed batches.

use super::*;
use navier::hybrid::{
    GuardedAnalysisError, GuardedBeginError, GuardedDelayStatus, GuardedRun, GuardedRunError,
    GuardedRunInstruction, GuardedRunOutcome, GuardedRunStop, PendingGuardedDelay,
    program::{Fuel, MAX_INSTRUCTIONS},
};
use navier::reference::transport::periodic::audit::{
    EndpointReport,
    polygon::{PolygonCaptureBudget, PolygonCaptureError},
};

fn begin<'a>(owner: &'a mut GuardedEpisode, work: &mut Work, fuel: usize) -> GuardedRun<'a> {
    GuardedRun::begin(
        owner,
        H,
        limit(1.0),
        Fuel::new(fuel),
        &mut work.rhs,
        &mut work.endpoint,
    )
    .unwrap()
}

// Keep the large begin result separate from run outcome storage in session tests.
fn begin_at<'a>(
    owner: &'a mut GuardedEpisode,
    work: &mut Work,
    target: f64,
    fuel: Fuel,
) -> GuardedRun<'a> {
    GuardedRun::begin(
        owner,
        target,
        limit(1.0),
        fuel,
        &mut work.rhs,
        &mut work.endpoint,
    )
    .unwrap()
}

fn begin_refusal_at(
    owner: &mut GuardedEpisode,
    work: &mut Work,
    target: f64,
    fuel: Fuel,
) -> (Fuel, GuardedBeginError) {
    match GuardedRun::begin(
        owner,
        target,
        limit(1.0),
        fuel,
        &mut work.rhs,
        &mut work.endpoint,
    ) {
        Err(refusal) => refusal.into_parts(),
        Ok(_) => panic!("the returned exhausted fuel must prevent another staging attempt"),
    }
}

fn batch<'a>(
    run: GuardedRun<'a>,
    instructions: &[GuardedRunInstruction<'_>],
    work: &mut Work,
    capture: &mut PolygonCaptureBudget,
) -> GuardedRunOutcome<'a> {
    run.run(instructions, &mut work.polygon, capture, &mut work.guards)
}

fn pending(outcome: GuardedRunOutcome<'_>, expected: GuardedRunStop) -> GuardedRun<'_> {
    match outcome {
        GuardedRunOutcome::Pending { run, stop } => {
            assert_eq!(stop, expected);
            run
        }
        GuardedRunOutcome::Ready { .. } => panic!("expected retained pending custody"),
        GuardedRunOutcome::Refused { error, .. } => panic!("unexpected refusal: {error}"),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct AssessmentStamp {
    source: Vec<u64>,
    derivative: Vec<u64>,
    rates: [u64; 2],
    audit_numerator: Register<66>,
    duration: u64,
    candidate: Vec<u64>,
    jump_numerator: Register<66>,
    numerator: Register<132>,
    limit: EndpointLimit,
    conclusion: EndpointConclusion,
}

fn assessment_stamp(report: &EndpointReport) -> AssessmentStamp {
    let words = report.audit().words();
    AssessmentStamp {
        source: words.source.to_vec(),
        derivative: words.derivative.to_vec(),
        rates: [words.right_rate, words.left_rate],
        audit_numerator: report.audit().numerator().clone(),
        duration: report.duration().to_bits(),
        candidate: report.candidate().to_vec(),
        jump_numerator: report.jump_numerator().clone(),
        numerator: report.numerator().clone(),
        limit: report.limit(),
        conclusion: report.conclusion(),
    }
}

#[derive(Debug, PartialEq)]
struct CandidateStamp {
    candidate: navier::hybrid::State,
    allocation: *const f64,
    assessment: AssessmentStamp,
    source: EpisodeSnapshot,
    boundaries: Vec<CellDelayBoundary>,
    target: u64,
    limit: EndpointLimit,
}

fn candidate_stamp(pending: &PendingGuardedDelay<'_>) -> CandidateStamp {
    CandidateStamp {
        candidate: pending.candidate().clone(),
        allocation: pending.candidate().dissolved().as_ptr(),
        assessment: assessment_stamp(pending.assessment()),
        source: pending.source().clone(),
        boundaries: pending.boundaries().to_vec(),
        target: pending.target_time().to_bits(),
        limit: pending.limit(),
    }
}

#[test]
fn charged_begin_returns_actual_fuel_after_zero_attempt_preflight_refusals() {
    for (target, accepted) in [(0.0, 1), (H, 0), (H, 1)] {
        let raw = simulation(
            vec![1.0; 3],
            0.0,
            DelayBudget {
                attempts: 0,
                accepted,
            },
        )
        .into_reference_episode()
        .unwrap();
        let mut owner = GuardedEpisode::new(raw, &[boundary(0, 2.0)]).unwrap();
        let before = owner.episode().snapshot();
        let source_ptr = owner.episode().state().dissolved().as_ptr();
        let mut work = Work::new(2, 1, 2, 2);
        let refusal = match GuardedRun::begin(
            &mut owner,
            target,
            limit(1.0),
            Fuel::new(3),
            &mut work.rhs,
            &mut work.endpoint,
        ) {
            Err(refusal) => refusal,
            Ok(_) => panic!("preflight must refuse"),
        };
        assert_eq!(refusal.remaining_fuel(), 2);
        assert!(matches!(refusal.error(), GuardedBeginError::Episode(_)));
        let (fuel, error) = refusal.into_parts();
        assert_eq!(fuel.remaining(), 2);
        match (target, accepted, error) {
            (
                0.0,
                _,
                GuardedBeginError::Episode(EpisodeError::Delay(AuditedDelayError::Preparation(
                    HybridError::Time,
                ))),
            )
            | (
                _,
                0,
                GuardedBeginError::Episode(EpisodeError::Delay(AuditedDelayError::Preparation(
                    HybridError::Delays,
                ))),
            )
            | (
                _,
                1,
                GuardedBeginError::Episode(EpisodeError::Delay(AuditedDelayError::Preparation(
                    HybridError::Attempts,
                ))),
            ) => {}
            (_, _, error) => panic!("unexpected preflight priority: {error}"),
        }
        assert_eq!(owner.episode().snapshot(), before);
        assert_eq!(owner.episode().state().dissolved().as_ptr(), source_ptr);
        assert_eq!(work.left(), [2, 1, 2, 2]);
    }
}

#[test]
fn exhausted_begin_prevents_preflight_attempt_and_numerical_work() {
    for target in [0.0, H] {
        let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
        let before = owner.episode().snapshot();
        let source_ptr = owner.episode().state().dissolved().as_ptr();
        let mut work = Work::new(2, 1, 2, 2);
        let refusal = match GuardedRun::begin(
            &mut owner,
            target,
            limit(1.0),
            Fuel::new(0),
            &mut work.rhs,
            &mut work.endpoint,
        ) {
            Err(refusal) => refusal,
            Ok(_) => panic!("fuel exhaustion must precede begin"),
        };
        let (fuel, error) = refusal.into_parts();
        assert_eq!(fuel.remaining(), 0);
        assert!(matches!(error, GuardedBeginError::FuelExhausted));
        assert_eq!(owner.episode().snapshot(), before);
        assert_eq!(owner.episode().state().dissolved().as_ptr(), source_ptr);
        assert_eq!(work.left(), [2, 1, 2, 2]);
    }
}

#[test]
fn charged_begin_retains_fuel_and_reached_debits_on_numerical_refusal() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(1, 1, 2, 2);
    let refusal = match GuardedRun::begin(
        &mut owner,
        H,
        limit(1.0),
        Fuel::new(2),
        &mut work.rhs,
        &mut work.endpoint,
    ) {
        Err(refusal) => refusal,
        Ok(_) => panic!("one RHS credit cannot complete endpoint assessment"),
    };
    let (fuel, error) = refusal.into_parts();
    assert_eq!(fuel.remaining(), 1);
    assert!(matches!(
        error,
        GuardedBeginError::Episode(EpisodeError::Delay(AuditedDelayError::Assessment(
            EndpointAssessmentError::Audit(EndpointAuditError::Affine(RhsError::Exhausted))
        )))
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0, 1, 2, 2]);
}

#[test]
fn needs_analysis_stutters_spend_retained_fuel_without_new_numerical_work() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 3, 9);
    let mut capture = PolygonCaptureBudget::new(3);
    let mut run = begin(&mut owner, &mut work, 4);
    let stamp = candidate_stamp(run.pending());
    assert_eq!(run.remaining_fuel(), 3);
    let plan = [GuardedRunInstruction::Resume; 2];
    run = pending(
        batch(run, &plan, &mut work, &mut capture),
        GuardedRunStop::BatchEnded,
    );
    assert_eq!(run.remaining_fuel(), 1);
    run = pending(
        batch(run, &plan, &mut work, &mut capture),
        GuardedRunStop::FuelExhausted { next: 1 },
    );
    assert_eq!(run.remaining_fuel(), 0);
    assert!(matches!(
        run.pending().status(),
        GuardedDelayStatus::NeedsAnalysis
    ));
    assert_eq!(candidate_stamp(run.pending()), stamp);
    assert_eq!(work.left(), [0, 0, 3, 9]);
    assert_eq!(capture.remaining(), 3);
    run = pending(
        batch(run, &plan, &mut work, &mut capture),
        GuardedRunStop::FuelExhausted { next: 0 },
    );
    assert_eq!(candidate_stamp(run.pending()), stamp);
    assert_eq!(run.cancel().remaining(), 0);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn paid_equality_and_active_stops_spend_call_fuel_without_rechecking_or_resetting() {
    for threshold in [1.0, 0.5] {
        let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, threshold)]).unwrap();
        let before = owner.episode().snapshot();
        let endpoint = nodes(before.field());
        let slabs = [PolygonSlab::new(duration(H), &endpoint)];
        let mut work = Work::new(2, 1, 2, 9);
        let mut capture = PolygonCaptureBudget::new(2);
        let mut run = begin(&mut owner, &mut work, 7);
        let stamp = candidate_stamp(run.pending());
        for phase in 0..2 {
            let mut plan = [GuardedRunInstruction::Resume; 5];
            let (count, expected_stop, expected_fuel) = if phase == 0 {
                plan[0] = GuardedRunInstruction::ReplaceAnalysis(&slabs);
                (2, GuardedRunStop::BatchEnded, 4)
            } else {
                (5, GuardedRunStop::FuelExhausted { next: 4 }, 0)
            };
            run = match run.run(
                &plan[..count],
                &mut work.polygon,
                &mut capture,
                &mut work.guards,
            ) {
                GuardedRunOutcome::Pending { run, stop } => {
                    assert_eq!(stop, expected_stop);
                    run
                }
                _ => panic!("a paid equality or active stop must retain custody"),
            };
            assert_eq!(run.remaining_fuel(), expected_fuel);
            assert!(matches!(
                run.pending().status(),
                GuardedDelayStatus::Unresolved { entry: 0, slab: 0 }
            ));
            assert_eq!(candidate_stamp(run.pending()), stamp);
            assert_eq!(work.left(), [0, 0, 1, 8]);
            assert_eq!(capture.remaining(), 1);
        }
        assert_eq!(run.cancel().remaining(), 0);
        assert_refusal_cut(&owner, &before, 1);
    }
}

#[test]
fn failed_replacement_retains_actual_candidate_checkpoint_fuel_and_new_batch_origin() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 1.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let valid = [PolygonSlab::new(duration(H), &endpoint)];
    let short = [FiniteBinary64::ZERO; 2];
    let malformed = [PolygonSlab::new(duration(H), &short)];
    let mut work = Work::new(2, 1, 3, 2);
    let mut capture = PolygonCaptureBudget::new(3);
    let mut run = begin(&mut owner, &mut work, 8);
    let stamp = candidate_stamp(run.pending());
    for phase in 0..3 {
        let mut plan = [GuardedRunInstruction::Resume; 4];
        let count = if phase == 1 {
            plan[1] = GuardedRunInstruction::ReplaceAnalysis(&malformed);
            plan[2] = GuardedRunInstruction::ReplaceAnalysis(&valid);
            4
        } else {
            plan[0] = GuardedRunInstruction::ReplaceAnalysis(&valid);
            2
        };
        run = match run.run(
            &plan[..count],
            &mut work.polygon,
            &mut capture,
            &mut work.guards,
        ) {
            GuardedRunOutcome::Pending { run, stop } if phase != 1 => {
                assert_eq!(stop, GuardedRunStop::BatchEnded);
                run
            }
            GuardedRunOutcome::Refused { run, error } if phase == 1 => {
                assert!(matches!(
                    error,
                    GuardedRunError::Analysis {
                        instruction: 1,
                        error: GuardedAnalysisError::Polygon(PolygonError::CellCount {
                            slab: 0,
                            actual: 2,
                            expected: 3
                        }),
                    }
                ));
                run
            }
            _ => panic!("expected unresolved custody around the malformed replacement"),
        };
        let (fuel, polygon, guards, captured) = [(5, 2, 1, 2), (3, 1, 1, 2), (1, 0, 0, 1)][phase];
        assert_eq!(run.remaining_fuel(), fuel);
        assert_eq!(candidate_stamp(run.pending()), stamp);
        assert!(matches!(
            run.pending().status(),
            GuardedDelayStatus::Unresolved { entry: 0, slab: 0 }
        ));
        assert_eq!(work.left(), [0, 0, polygon, guards]);
        assert_eq!(capture.remaining(), captured);
    }
    assert_eq!(run.cancel().remaining(), 1);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn capture_refusal_spends_one_call_and_returns_unpaid_checkpoint_without_suffix_work() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0); 2]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(2, 1, 2, 1);
    let mut capture = PolygonCaptureBudget::new(1);
    let mut run = begin(&mut owner, &mut work, 5);
    let stamp = candidate_stamp(run.pending());
    for phase in 0..3 {
        let mut plan = [GuardedRunInstruction::Resume; 2];
        let count = if phase == 2 {
            work.guards = CellGuardBudget::new(1);
            1
        } else {
            plan[0] = GuardedRunInstruction::ReplaceAnalysis(&slabs);
            2
        };
        run = match run.run(
            &plan[..count],
            &mut work.polygon,
            &mut capture,
            &mut work.guards,
        ) {
            GuardedRunOutcome::Pending { run, stop } if phase == 0 => {
                assert_eq!(stop, GuardedRunStop::BatchEnded);
                run
            }
            GuardedRunOutcome::Refused { run, error } if phase == 1 => {
                assert!(matches!(
                    error,
                    GuardedRunError::Analysis {
                        instruction: 0,
                        error: GuardedAnalysisError::Capture(PolygonCaptureError::Exhausted),
                    }
                ));
                run
            }
            GuardedRunOutcome::Ready { prepared, fuel } if phase == 2 => {
                assert_eq!(fuel.remaining(), 0);
                assert_eq!(work.left(), [0, 0, 0, 0]);
                assert_eq!(capture.remaining(), 0);
                assert_eq!(prepared.candidate().dissolved().as_ptr(), stamp.allocation);
                assert_eq!(assessment_stamp(prepared.assessment()), stamp.assessment);
                drop(prepared);
                assert_refusal_cut(&owner, &before, 1);
                return;
            }
            _ => panic!("expected unpaid suffix custody across capture refusal and resumption"),
        };
        assert_eq!(run.remaining_fuel(), if phase == 0 { 2 } else { 1 });
        assert_eq!(candidate_stamp(run.pending()), stamp);
        assert!(matches!(
            run.pending().status(),
            GuardedDelayStatus::NeedsGuardWork { entry: 1 }
        ));
        assert_eq!(work.left(), [0, 0, if phase == 0 { 1 } else { 0 }, 0]);
        assert_eq!(capture.remaining(), 0);
    }
    panic!("the unpaid suffix must become ready");
}

#[test]
fn retained_unpaid_suffix_owns_analysis_and_ready_stops_before_unused_calls() {
    let declaration = [boundary(0, 2.0); 4];
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let source_ptr = owner.episode().state().dissolved().as_ptr();
    let mut work = Work::new(2, 1, 2, 2);
    let mut capture = PolygonCaptureBudget::new(2);
    let mut run = begin(&mut owner, &mut work, 5);
    let stamp = candidate_stamp(run.pending());
    let mut caller_endpoint = nodes(before.field());
    let mut phase = 0;
    let (prepared, fuel) = loop {
        let outcome = {
            let slabs = [PolygonSlab::new(duration(H), &caller_endpoint)];
            let invalid = [PolygonSlab::new(duration(0.0), &[])];
            let mut plan = [GuardedRunInstruction::Resume; 3];
            let count = if phase == 0 {
                plan[0] = GuardedRunInstruction::ReplaceAnalysis(&slabs);
                2
            } else {
                plan[1] = GuardedRunInstruction::ReplaceAnalysis(&invalid);
                work.guards = CellGuardBudget::new(3);
                3
            };
            run.run(
                &plan[..count],
                &mut work.polygon,
                &mut capture,
                &mut work.guards,
            )
        };
        match outcome {
            GuardedRunOutcome::Pending {
                run: returned,
                stop,
            } if phase == 0 => {
                run = returned;
                assert_eq!(stop, GuardedRunStop::BatchEnded);
                assert_eq!(run.remaining_fuel(), 2);
                assert_eq!(candidate_stamp(run.pending()), stamp);
                assert!(matches!(
                    run.pending().status(),
                    GuardedDelayStatus::NeedsGuardWork { entry: 2 }
                ));
                caller_endpoint.fill(FiniteBinary64::ZERO);
                caller_endpoint.clear();
                caller_endpoint.shrink_to_fit();
                phase = 1;
            }
            GuardedRunOutcome::Ready { prepared, fuel } if phase == 1 => break (prepared, fuel),
            _ => panic!("the retained unpaid suffix must complete"),
        }
    };
    assert_eq!(fuel.remaining(), 1);
    assert_eq!(work.left(), [0, 0, 1, 1]);
    assert_eq!(capture.remaining(), 1);
    assert_eq!(prepared.candidate().dissolved().as_ptr(), stamp.allocation);
    assert_eq!(assessment_stamp(prepared.assessment()), stamp.assessment);
    assert_eq!(prepared.interval().source(), &before);
    assert_eq!(prepared.interval().boundaries(), declaration);
    assert_eq!(
        prepared.interval().slab_endpoint(0).unwrap(),
        before.field()
    );
    let candidate = prepared.candidate().clone();
    let returned = prepared.commit();
    assert_eq!(returned.delay().retired().dissolved().as_ptr(), source_ptr);
    assert_committed(&owner, &before, &returned, &candidate);
    assert!(matches!(
        owner.episode().snapshot().packet_status(),
        EpisodePacketStatus::Present(_)
    ));
}

#[test]
fn ready_commits_reuse_returned_fuel_and_caller_work_across_guarded_begins() {
    let mut owner =
        GuardedEpisode::new(episode(vec![2.0, 1.0, 1.0], 1.0), &[boundary(0, 100.0)]).unwrap();
    let mut work = Work::new(4, 2, 2, 2);
    let mut capture = PolygonCaptureBudget::new(2);
    let mut fuel = Fuel::new(8);
    for (step, target) in [H, 2.0 * H].into_iter().enumerate() {
        let before = owner.episode().snapshot();
        let source_ptr = owner.episode().state().dissolved().as_ptr();
        let mut run = begin_at(&mut owner, &mut work, target, fuel);
        let stamp = candidate_stamp(run.pending());
        assert_eq!(run.remaining_fuel(), 7 - 4 * step);
        assert_eq!(run.pending().source(), &before);
        assert_ne!(bits(stamp.candidate.dissolved()), before.field());
        assert_eq!(work.left(), [2 * (1 - step), 1 - step, 2 - step, 2 - step]);
        let endpoint = nodes(&stamp.assessment.candidate);
        let slabs = [PolygonSlab::new(duration(H), &endpoint)];
        let invalid = [PolygonSlab::new(duration(0.0), &[])];
        let mut phase = 0;
        loop {
            let plan = [
                GuardedRunInstruction::Resume,
                GuardedRunInstruction::ReplaceAnalysis(if phase == 0 { &slabs } else { &invalid }),
            ];
            match run.run(&plan, &mut work.polygon, &mut capture, &mut work.guards) {
                GuardedRunOutcome::Pending {
                    run: returned,
                    stop,
                } if phase == 0 => {
                    run = returned;
                    assert_eq!(stop, GuardedRunStop::BatchEnded);
                    assert_eq!(run.remaining_fuel(), 5 - 4 * step);
                    assert_eq!(candidate_stamp(run.pending()), stamp);
                    assert!(matches!(
                        run.pending().status(),
                        GuardedDelayStatus::NeedsGuardWork { entry: 0 }
                    ));
                    assert_eq!(work.left(), [2 * (1 - step), 1 - step, 1 - step, 2 - step]);
                    assert_eq!(capture.remaining(), 1 - step);
                    phase = 1;
                }
                GuardedRunOutcome::Ready {
                    prepared,
                    fuel: returned_fuel,
                } if phase == 1 => {
                    assert_eq!(returned_fuel.remaining(), 4 - 4 * step);
                    assert_eq!(prepared.candidate().dissolved().as_ptr(), stamp.allocation);
                    assert_eq!(assessment_stamp(prepared.assessment()), stamp.assessment);
                    let returned = prepared.commit();
                    fuel = returned_fuel;
                    assert_eq!(fuel.remaining(), 4 - 4 * step);
                    assert_eq!(work.left(), [2 * (1 - step), 1 - step, 1 - step, 1 - step]);
                    assert_eq!(capture.remaining(), 1 - step);
                    assert_eq!(returned.delay().retired().dissolved().as_ptr(), source_ptr);
                    assert_committed(&owner, &before, &returned, &stamp.candidate);
                    assert_eq!(
                        returned.delay().receipt().occurrence,
                        navier::hybrid::Occurrence::Delay {
                            from: f64::from_bits(before.time_bits()),
                            to: target,
                        }
                    );
                    break;
                }
                _ => panic!("each new source must become ready before the unused batch suffix"),
            }
        }
    }
    let before = owner.episode().snapshot();
    let source_ptr = owner.episode().state().dissolved().as_ptr();
    let (fuel, error) = begin_refusal_at(&mut owner, &mut work, 3.0 * H, fuel);
    assert_eq!(fuel.remaining(), 0);
    assert!(matches!(error, GuardedBeginError::FuelExhausted));
    assert_eq!(owner.episode().snapshot(), before);
    assert_eq!(owner.episode().state().dissolved().as_ptr(), source_ptr);
    assert_eq!(work.left(), [0, 0, 0, 0]);
    assert_eq!(capture.remaining(), 0);
}

#[test]
fn cancelled_analysis_refusal_reuses_returned_fuel_without_refunding_attempt_or_work() {
    let mut owner =
        GuardedEpisode::new(episode(vec![2.0, 1.0, 1.0], 1.0), &[boundary(0, 100.0)]).unwrap();
    let before = owner.episode().snapshot();
    let source_ptr = owner.episode().state().dissolved().as_ptr();
    let mut work = Work::new(4, 2, 2, 1);
    let mut capture = PolygonCaptureBudget::new(1);
    let short = [FiniteBinary64::ZERO; 2];
    let malformed = [PolygonSlab::new(duration(H), &short)];
    let mut fuel = Fuel::new(6);
    let mut cancelled_stamp: Option<CandidateStamp> = None;
    for attempt in 0..2 {
        let source = owner.episode().snapshot();
        let mut run = begin_at(&mut owner, &mut work, H, fuel);
        let stamp = candidate_stamp(run.pending());
        assert_eq!(run.remaining_fuel(), [5, 2][attempt]);
        assert_eq!(run.pending().source(), &source);
        assert_eq!(work.left(), [[2, 1, 2, 1], [0, 0, 1, 1]][attempt]);
        if let Some(cancelled) = &cancelled_stamp {
            assert_eq!(stamp.candidate, cancelled.candidate);
            assert_eq!(stamp.assessment, cancelled.assessment);
        }
        let endpoint = nodes(&stamp.assessment.candidate);
        let slabs = [PolygonSlab::new(duration(H), &endpoint)];
        let mut phase = 0;
        loop {
            let mut plan = [GuardedRunInstruction::Resume; 3];
            let count = if attempt == 0 {
                plan[1] = GuardedRunInstruction::ReplaceAnalysis(&malformed);
                plan[2] = GuardedRunInstruction::ReplaceAnalysis(&slabs);
                3
            } else if phase == 0 {
                plan[0] = GuardedRunInstruction::ReplaceAnalysis(&slabs);
                1
            } else {
                plan[1] = GuardedRunInstruction::ReplaceAnalysis(&malformed);
                2
            };
            match run.run(
                &plan[..count],
                &mut work.polygon,
                &mut capture,
                &mut work.guards,
            ) {
                GuardedRunOutcome::Refused {
                    run: returned,
                    error,
                } if attempt == 0 => {
                    assert!(matches!(
                        error,
                        GuardedRunError::Analysis {
                            instruction: 1,
                            error: GuardedAnalysisError::Polygon(PolygonError::CellCount {
                                slab: 0,
                                actual: 2,
                                expected: 3,
                            }),
                        }
                    ));
                    assert_eq!(candidate_stamp(returned.pending()), stamp);
                    fuel = returned.cancel();
                    assert_eq!(fuel.remaining(), 3);
                    assert_refusal_cut(&owner, &before, 1);
                    assert_eq!(owner.episode().state().dissolved().as_ptr(), source_ptr);
                    assert_eq!(work.left(), [2, 1, 1, 1]);
                    assert_eq!(capture.remaining(), 1);
                    cancelled_stamp = Some(stamp);
                    break;
                }
                GuardedRunOutcome::Pending {
                    run: returned,
                    stop,
                } if attempt == 1 && phase == 0 => {
                    run = returned;
                    assert_eq!(stop, GuardedRunStop::BatchEnded);
                    assert_eq!(run.remaining_fuel(), 1);
                    assert_eq!(work.left(), [0, 0, 0, 1]);
                    assert_eq!(capture.remaining(), 0);
                    phase = 1;
                }
                GuardedRunOutcome::Ready {
                    prepared,
                    fuel: returned_fuel,
                } if attempt == 1 && phase == 1 => {
                    fuel = returned_fuel;
                    assert_eq!(fuel.remaining(), 0);
                    let returned = prepared.commit();
                    assert_committed(&owner, &source, &returned, &stamp.candidate);
                    assert_eq!(returned.delay().retired().dissolved().as_ptr(), source_ptr);
                    assert_eq!(fuel.remaining(), 0);
                    break;
                }
                _ => panic!("the cancelled refusal must retry using only the retained resources"),
            }
        }
    }
    assert_eq!(
        owner.episode().delay_budget(),
        DelayBudget {
            attempts: before.delay_budget().attempts - 2,
            accepted: before.delay_budget().accepted - 1,
        }
    );
    assert_eq!(work.left(), [0, 0, 0, 0]);
    assert_eq!(capture.remaining(), 0);
}

#[test]
fn empty_and_oversized_batches_preserve_custody_fuel_and_all_work() {
    for fuel in [1, 4] {
        let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
        let before = owner.episode().snapshot();
        let mut work = Work::new(2, 1, 3, 3);
        let mut capture = PolygonCaptureBudget::new(3);
        let mut run = begin(&mut owner, &mut work, fuel);
        let stamp = candidate_stamp(run.pending());
        run = pending(
            batch(run, &[], &mut work, &mut capture),
            GuardedRunStop::BatchEnded,
        );
        assert_eq!(run.remaining_fuel(), fuel - 1);
        let oversized = [GuardedRunInstruction::Resume; MAX_INSTRUCTIONS + 1];
        run = match batch(run, &oversized, &mut work, &mut capture) {
            GuardedRunOutcome::Refused { run, error } => {
                assert!(
                    matches!(error, GuardedRunError::Size { actual } if actual == oversized.len())
                );
                run
            }
            _ => panic!("oversized admission must precede every reached call"),
        };
        assert_eq!(run.remaining_fuel(), fuel - 1);
        assert_eq!(candidate_stamp(run.pending()), stamp);
        assert_eq!(work.left(), [0, 0, 3, 3]);
        assert_eq!(capture.remaining(), 3);
        assert_eq!(run.cancel().remaining(), fuel - 1);
        assert_refusal_cut(&owner, &before, 1);
    }
}

#[test]
fn admitted_maximum_batch_charges_each_stutter_and_retains_remaining_fuel() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let mut work = Work::new(2, 1, 1, 1);
    let mut capture = PolygonCaptureBudget::new(1);
    let mut run = begin(&mut owner, &mut work, MAX_INSTRUCTIONS + 2);
    run = pending(
        batch(
            run,
            &[GuardedRunInstruction::Resume; MAX_INSTRUCTIONS],
            &mut work,
            &mut capture,
        ),
        GuardedRunStop::BatchEnded,
    );
    assert_eq!(run.remaining_fuel(), 1);
    run = pending(
        batch(
            run,
            &[GuardedRunInstruction::Resume],
            &mut work,
            &mut capture,
        ),
        GuardedRunStop::BatchEnded,
    );
    assert_eq!(run.remaining_fuel(), 0);
    run = pending(
        batch(
            run,
            &[GuardedRunInstruction::Resume],
            &mut work,
            &mut capture,
        ),
        GuardedRunStop::FuelExhausted { next: 0 },
    );
    assert_eq!(work.left(), [0, 0, 1, 1]);
    assert_eq!(capture.remaining(), 1);
    assert_eq!(run.cancel().remaining(), 0);
}

#[test]
fn exhausted_replacement_skips_polygon_capture_and_every_unused_instruction() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(2, 1, 2, 2);
    let mut capture = PolygonCaptureBudget::new(2);
    let mut run = begin(&mut owner, &mut work, 1);
    let stamp = candidate_stamp(run.pending());
    run = pending(
        batch(
            run,
            &[
                GuardedRunInstruction::ReplaceAnalysis(&slabs),
                GuardedRunInstruction::Resume,
            ],
            &mut work,
            &mut capture,
        ),
        GuardedRunStop::FuelExhausted { next: 0 },
    );
    assert_eq!(candidate_stamp(run.pending()), stamp);
    assert!(matches!(
        run.pending().status(),
        GuardedDelayStatus::NeedsAnalysis
    ));
    assert_eq!(work.left(), [0, 0, 2, 2]);
    assert_eq!(capture.remaining(), 2);
    assert_eq!(run.cancel().remaining(), 0);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn zero_fuel_cancel_preserves_source_allocation_ledgers_and_allows_explicit_release() {
    let mut owner =
        GuardedEpisode::new(episode(vec![2.0, 1.0, 1.0], 1.0), &[boundary(0, 100.0)]).unwrap();
    let before = owner.episode().snapshot();
    let source_ptr = owner.episode().state().dissolved().as_ptr();
    let mut work = Work::new(4, 2, 1, 1);
    let mut capture = PolygonCaptureBudget::new(1);
    let mut run = begin(&mut owner, &mut work, 2);
    assert_ne!(bits(run.pending().candidate().dissolved()), before.field());
    run = pending(
        batch(
            run,
            &[GuardedRunInstruction::Resume],
            &mut work,
            &mut capture,
        ),
        GuardedRunStop::BatchEnded,
    );
    assert_eq!(run.cancel().remaining(), 0);
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(owner.episode().state().dissolved().as_ptr(), source_ptr);
    assert_eq!(work.left(), [2, 1, 1, 1]);
    assert_eq!(capture.remaining(), 1);
    let before_reset = owner.episode().snapshot();
    assert!(matches!(
        before_reset.packet_status(),
        EpisodePacketStatus::Present(_)
    ));
    let mut release = ReleaseBudget::new(1);
    let returned = owner.release_audited(&mut release).unwrap();
    assert_eq!(release.remaining(), 0);
    let after = owner.episode().snapshot();
    assert_eq!(returned.snapshot(), &after);
    assert_eq!(after.time_bits(), before_reset.time_bits());
    assert_eq!(after.elapsed(), before_reset.elapsed());
    assert_eq!(after.ordinal(), before_reset.ordinal() + 1);
    assert_eq!(after.delay_budget(), before_reset.delay_budget());
    assert_eq!(
        after.remaining_actions(),
        before_reset.remaining_actions() - 1
    );
    assert!(matches!(
        after.packet_status(),
        EpisodePacketStatus::Released { .. }
    ));
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 32,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn fuel_retention_is_independent_of_needs_analysis_batch_partitions(
        available in 0_usize..25,
        partitions in proptest::collection::vec(0_usize..12, 0..10),
    ) {
        let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
        let before = owner.episode().snapshot();
        let mut work = Work::new(2, 1, 3, 3);
        let mut capture = PolygonCaptureBudget::new(3);
        let mut run = begin(&mut owner, &mut work, available + 1);
        let stamp = candidate_stamp(run.pending());
        let mut expected = available;
        for count in partitions {
            let plan = vec![GuardedRunInstruction::Resume; count];
            let reached = expected.min(count);
            let expected_stop = if count <= expected {
                GuardedRunStop::BatchEnded
            } else {
                GuardedRunStop::FuelExhausted { next: reached }
            };
            run = match batch(run, &plan, &mut work, &mut capture) {
                GuardedRunOutcome::Pending { run, stop } => {
                    prop_assert_eq!(stop, expected_stop);
                    run
                }
                _ => return Err(TestCaseError::fail("a needs-analysis batch must stay pending")),
            };
            expected -= reached;
            prop_assert_eq!(run.remaining_fuel(), expected);
            prop_assert_eq!(&candidate_stamp(run.pending()), &stamp);
            prop_assert!(matches!(run.pending().status(), GuardedDelayStatus::NeedsAnalysis));
            prop_assert_eq!(work.left(), [0, 0, 3, 3]);
            prop_assert_eq!(capture.remaining(), 3);
        }
        prop_assert_eq!(run.cancel().remaining(), expected);
        assert_refusal_cut(&owner, &before, 1);
    }
}
