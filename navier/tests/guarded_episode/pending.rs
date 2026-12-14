//! Retained candidate, analysis replacement, guard suffix and cancellation contracts.

use super::*;
use navier::hybrid::{
    GuardedAnalysisError, GuardedDelayProgress, GuardedDelayStatus, PendingGuardedDelay,
};
use navier::reference::transport::periodic::audit::EndpointReport;
use navier::reference::transport::periodic::audit::polygon::{
    PolygonCaptureBudget, PolygonCaptureError,
};

fn pending_begin<'a>(owner: &'a mut GuardedEpisode, work: &mut Work) -> PendingGuardedDelay<'a> {
    owner
        .begin_until_guarded(H, limit(1.0), &mut work.rhs, &mut work.endpoint)
        .unwrap()
}

fn pending_replace_from_words<'a>(
    pending: PendingGuardedDelay<'a>,
    endpoint_words: &[u64],
    polygon_budget: &mut PolygonBudget,
    capture_budget: &mut PolygonCaptureBudget,
) -> PendingGuardedDelay<'a> {
    let endpoint = nodes(endpoint_words);
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    pending
        .replace_analysis(&slabs, polygon_budget, capture_budget)
        .unwrap()
}

fn pending_at_unresolved<'a>(owner: &'a mut GuardedEpisode) -> PendingGuardedDelay<'a> {
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 1, 0);
    let pending = pending_begin(owner, &mut work);
    let mut capture = PolygonCaptureBudget::new(1);
    let pending =
        pending_replace_from_words(pending, before.field(), &mut work.polygon, &mut capture);
    assert_eq!(capture.remaining(), 0);
    let mut guard = CellGuardBudget::new(1);
    match pending.resume(&mut guard) {
        GuardedDelayProgress::Pending(pending) => {
            assert_eq!(guard.remaining(), 0);
            assert!(matches!(
                pending.status(),
                GuardedDelayStatus::Unresolved { entry: 0, slab: 0 }
            ));
            pending
        }
        GuardedDelayProgress::Ready(_) => panic!("equality must remain unresolved"),
    }
}

fn assert_unresolved_candidate_stamp(
    pending: &PendingGuardedDelay<'_>,
    source_words: &[u64],
    candidate_words: &[u64],
    candidate_ptr: *const f64,
    target_bits: u64,
    expected_limit: EndpointLimit,
) {
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::Unresolved { entry: 0, slab: 0 }
    ));
    assert_eq!(pending.source().field(), source_words);
    assert_eq!(bits(pending.candidate().dissolved()), candidate_words);
    assert_eq!(pending.candidate().dissolved().as_ptr(), candidate_ptr);
    assert_eq!(pending.target_time().to_bits(), target_bits);
    assert_eq!(pending.limit(), expected_limit);
}

struct EndpointReportStamp {
    source: Vec<u64>,
    derivative: Vec<u64>,
    right_rate: u64,
    left_rate: u64,
    audit_numerator: Register<66>,
    duration_bits: u64,
    candidate: Vec<u64>,
    jump_numerator: Register<66>,
    numerator: Register<132>,
    limit: EndpointLimit,
    conclusion: EndpointConclusion,
}

fn endpoint_report_stamp(report: &EndpointReport) -> EndpointReportStamp {
    let words = report.audit().words();
    EndpointReportStamp {
        source: words.source.to_vec(),
        derivative: words.derivative.to_vec(),
        right_rate: words.right_rate,
        left_rate: words.left_rate,
        audit_numerator: report.audit().numerator().clone(),
        duration_bits: report.duration().to_bits(),
        candidate: report.candidate().to_vec(),
        jump_numerator: report.jump_numerator().clone(),
        numerator: report.numerator().clone(),
        limit: report.limit(),
        conclusion: report.conclusion(),
    }
}

fn assert_endpoint_report_stamp(report: &EndpointReport, expected: &EndpointReportStamp) {
    let words = report.audit().words();
    assert_eq!(words.source, expected.source.as_slice());
    assert_eq!(words.derivative, expected.derivative.as_slice());
    assert_eq!(words.right_rate, expected.right_rate);
    assert_eq!(words.left_rate, expected.left_rate);
    assert_eq!(report.audit().numerator(), &expected.audit_numerator);
    assert_eq!(report.duration().to_bits(), expected.duration_bits);
    assert_eq!(report.candidate(), expected.candidate.as_slice());
    assert_eq!(report.jump_numerator(), &expected.jump_numerator);
    assert_eq!(report.numerator(), &expected.numerator);
    assert_eq!(report.limit(), expected.limit);
    assert_eq!(report.conclusion(), expected.conclusion);
}

fn assert_same_endpoint_report(left: &EndpointReport, right: &EndpointReport) {
    let expected = endpoint_report_stamp(left);
    assert_endpoint_report_stamp(right, &expected);
}

#[test]
fn needs_analysis_resume_spends_no_guard_credit() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 1, 3);
    let pending = pending_begin(&mut owner, &mut work);
    let candidate_ptr = pending.candidate().dissolved().as_ptr();
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsAnalysis
    ));

    let pending = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("analysis is still required"),
    };

    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsAnalysis
    ));
    assert_eq!(pending.candidate().dissolved().as_ptr(), candidate_ptr);
    assert_eq!(pending.source(), &before);
    assert_eq!(work.left(), [0, 0, 1, 3]);
}

#[test]
fn exhausted_suffix_preserves_paid_duplicate_occurrences_and_next_unpaid_entry() {
    let declaration = vec![boundary(0, 2.0); 4];
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 1, 2);
    let pending = pending_begin(&mut owner, &mut work);
    let mut capture = PolygonCaptureBudget::new(1);
    let pending =
        pending_replace_from_words(pending, before.field(), &mut work.polygon, &mut capture);

    let pending = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("four entries cannot fit in two credits"),
    };
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsGuardWork { entry: 2 }
    ));
    assert_eq!(work.guards.remaining(), 0);

    let mut suffix_credit = CellGuardBudget::new(3);
    let prepared = match pending.resume(&mut suffix_credit) {
        GuardedDelayProgress::Ready(prepared) => prepared,
        GuardedDelayProgress::Pending(_) => panic!("the unpaid suffix has three credits"),
    };
    assert_eq!(suffix_credit.remaining(), 1);
    assert_eq!(prepared.interval().boundaries(), declaration);
    drop(prepared);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn paid_unresolved_resume_is_a_no_op() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 1.0)]).unwrap();
    let pending = pending_at_unresolved(&mut owner);
    let candidate_ptr = pending.candidate().dissolved().as_ptr();
    let mut retry_credit = CellGuardBudget::new(1);

    let pending = match pending.resume(&mut retry_credit) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("a paid unresolved decision is terminal"),
    };

    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::Unresolved { entry: 0, slab: 0 }
    ));
    assert_eq!(retry_credit.remaining(), 1);
    assert_eq!(pending.candidate().dissolved().as_ptr(), candidate_ptr);
}

#[test]
fn malformed_replacement_restores_unresolved_checkpoint_candidate_and_reached_credits() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 1.0)]).unwrap();
    let pending = pending_at_unresolved(&mut owner);
    let source_words = pending.source().field().to_vec();
    let candidate_words = bits(pending.candidate().dissolved());
    let candidate_ptr = pending.candidate().dissolved().as_ptr();
    let mut work = Work::new(0, 0, 1, 1);
    let mut capture = PolygonCaptureBudget::new(1);
    let short_words = [1.0_f64.to_bits(); 2];
    let short_endpoint = nodes(&short_words);
    let malformed = [PolygonSlab::new(duration(H), &short_endpoint)];

    let refusal = match pending.replace_analysis(&malformed, &mut work.polygon, &mut capture) {
        Err(refusal) => refusal,
        Ok(_) => panic!("malformed polygon must be refused"),
    };
    let (pending, error) = refusal.into_parts();
    assert!(matches!(
        error,
        GuardedAnalysisError::Polygon(PolygonError::CellCount {
            slab: 0,
            actual: 2,
            expected: 3
        })
    ));
    assert_unresolved_candidate_stamp(
        &pending,
        &source_words,
        &candidate_words,
        candidate_ptr,
        H.to_bits(),
        limit(1.0),
    );
    assert_eq!(work.left(), [0, 0, 0, 1]);
    assert_eq!(capture.remaining(), 1);
}

#[test]
fn duration_mismatch_replacement_restores_unresolved_checkpoint_candidate_and_reached_credits() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 1.0)]).unwrap();
    let pending = pending_at_unresolved(&mut owner);
    let source_words = pending.source().field().to_vec();
    let candidate_words = bits(pending.candidate().dissolved());
    let candidate_ptr = pending.candidate().dissolved().as_ptr();
    let mut work = Work::new(0, 0, 1, 1);
    let mut capture = PolygonCaptureBudget::new(1);
    let endpoint = nodes(&source_words);
    let mismatched = [PolygonSlab::new(duration(2.0 * H), &endpoint)];

    let refusal = match pending.replace_analysis(&mismatched, &mut work.polygon, &mut capture) {
        Err(refusal) => refusal,
        Ok(_) => panic!("different duration must be refused"),
    };
    let (pending, error) = refusal.into_parts();
    assert!(matches!(
        error,
        GuardedAnalysisError::DurationMismatch { .. }
    ));
    assert_unresolved_candidate_stamp(
        &pending,
        &source_words,
        &candidate_words,
        candidate_ptr,
        H.to_bits(),
        limit(1.0),
    );
    assert_eq!(work.left(), [0, 0, 0, 1]);
    assert_eq!(capture.remaining(), 1);
}

#[test]
fn capture_exhaustion_replacement_restores_unresolved_checkpoint_candidate_and_reached_credits() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 1.0)]).unwrap();
    let pending = pending_at_unresolved(&mut owner);
    let source_words = pending.source().field().to_vec();
    let candidate_words = bits(pending.candidate().dissolved());
    let candidate_ptr = pending.candidate().dissolved().as_ptr();
    let mut work = Work::new(0, 0, 1, 1);
    let mut capture = PolygonCaptureBudget::new(0);
    let endpoint = nodes(&source_words);
    let valid = [PolygonSlab::new(duration(H), &endpoint)];

    let refusal = match pending.replace_analysis(&valid, &mut work.polygon, &mut capture) {
        Err(refusal) => refusal,
        Ok(_) => panic!("zero capture credit must be refused"),
    };
    let (pending, error) = refusal.into_parts();
    assert!(matches!(
        error,
        GuardedAnalysisError::Capture(PolygonCaptureError::Exhausted)
    ));
    assert_unresolved_candidate_stamp(
        &pending,
        &source_words,
        &candidate_words,
        candidate_ptr,
        H.to_bits(),
        limit(1.0),
    );
    assert_eq!(work.left(), [0, 0, 0, 1]);
    assert_eq!(capture.remaining(), 0);
}

#[test]
fn successful_replacement_resets_entry_zero_without_guard_work() {
    let declaration = [boundary(0, 2.0), boundary(0, 2.0)];
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 2, 1);
    let pending = pending_begin(&mut owner, &mut work);
    let mut first_capture = PolygonCaptureBudget::new(1);
    let pending = pending_replace_from_words(
        pending,
        before.field(),
        &mut work.polygon,
        &mut first_capture,
    );
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsGuardWork { entry: 0 }
    ));

    let pending = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("the second occurrence is still unpaid"),
    };
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsGuardWork { entry: 1 }
    ));
    assert_eq!(work.guards.remaining(), 0);

    let mut second_capture = PolygonCaptureBudget::new(1);
    let pending = pending_replace_from_words(
        pending,
        before.field(),
        &mut work.polygon,
        &mut second_capture,
    );
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsGuardWork { entry: 0 }
    ));
    assert_eq!(work.guards.remaining(), 0);
    assert_eq!(first_capture.remaining(), 0);
    assert_eq!(second_capture.remaining(), 0);
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn repeated_replacements_preserve_candidate_source_audit_and_request() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 2, 1);
    let pending = pending_begin(&mut owner, &mut work);

    let candidate_ptr = pending.candidate().dissolved().as_ptr();
    let candidate_words = bits(pending.candidate().dissolved());
    let source_words = pending.source().field().to_vec();
    let source_radius = amount(pending.source().radius());
    let source_ordinal = pending.source().ordinal();
    let source_rate_bits = pending.source().origin().rate_bits();
    let assessment_stamp = endpoint_report_stamp(pending.assessment());
    let target_bits = pending.target_time().to_bits();
    let request_limit = pending.limit();

    let assert_stamp = |pending: &PendingGuardedDelay<'_>| {
        assert_eq!(pending.candidate().dissolved().as_ptr(), candidate_ptr);
        assert_eq!(bits(pending.candidate().dissolved()), candidate_words);
        assert_eq!(pending.source(), &before);
        assert_eq!(pending.source().field(), source_words);
        assert_eq!(amount(pending.source().radius()), source_radius);
        assert_eq!(pending.source().ordinal(), source_ordinal);
        assert_eq!(pending.source().origin().rate_bits(), source_rate_bits);
        assert_endpoint_report_stamp(pending.assessment(), &assessment_stamp);
        assert_eq!(pending.target_time().to_bits(), target_bits);
        assert_eq!(pending.limit(), request_limit);
    };

    let mut first_capture = PolygonCaptureBudget::new(1);
    let pending = pending_replace_from_words(
        pending,
        before.field(),
        &mut work.polygon,
        &mut first_capture,
    );
    assert_stamp(&pending);
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsGuardWork { entry: 0 }
    ));

    let mut second_capture = PolygonCaptureBudget::new(1);
    let pending = pending_replace_from_words(
        pending,
        &[0.0_f64.to_bits(); 3],
        &mut work.polygon,
        &mut second_capture,
    );
    assert_stamp(&pending);
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsGuardWork { entry: 0 }
    ));
    assert_eq!(first_capture.remaining(), 0);
    assert_eq!(second_capture.remaining(), 0);
    assert_eq!(work.guards.remaining(), 1);
    assert_eq!(work.left(), [0, 0, 0, 1]);
}

#[test]
fn caller_input_can_be_dropped_after_owned_capture() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 1, 1);
    let pending = pending_begin(&mut owner, &mut work);
    let mut caller_endpoint = nodes(before.field());
    let mut capture = PolygonCaptureBudget::new(1);
    let pending = {
        let caller_slabs = [PolygonSlab::new(duration(H), &caller_endpoint)];
        pending
            .replace_analysis(&caller_slabs, &mut work.polygon, &mut capture)
            .unwrap()
    };

    caller_endpoint.fill(FiniteBinary64::ZERO);
    drop(caller_endpoint);
    let prepared = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Ready(prepared) => prepared,
        GuardedDelayProgress::Pending(_) => panic!("owned source-matching interval is separated"),
    };
    assert_eq!(
        prepared.interval().slab_endpoint(0).unwrap(),
        before.field()
    );
    assert_eq!(prepared.interval().source(), &before);
    assert_eq!(capture.remaining(), 0);
}

#[test]
fn dropping_pending_preserves_old_physical_history_cut_but_keeps_preparation_debit() {
    let mut owner =
        GuardedEpisode::new(episode(vec![2.0, 1.0, 1.0], 1.0), &[boundary(0, 100.0)]).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(4, 2, 1, 1);
    let pending = pending_begin(&mut owner, &mut work);
    assert_ne!(bits(pending.candidate().dissolved()), before.field());
    assert_eq!(work.left(), [2, 1, 1, 1]);

    drop(pending);

    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [2, 1, 1, 1]);
}

#[test]
fn pending_matches_eager_acceptance_receipt_and_debits_except_capture_reservation() {
    let declaration = [boundary(0, 2.0)];
    let mut eager_owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let mut pending_owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let eager_before = eager_owner.episode().snapshot();
    let pending_before = pending_owner.episode().snapshot();
    assert_eq!(eager_before, pending_before);
    let eager_endpoint = nodes(eager_before.field());
    let pending_endpoint = nodes(pending_before.field());
    let eager_slabs = [PolygonSlab::new(duration(H), &eager_endpoint)];
    let pending_slabs = [PolygonSlab::new(duration(H), &pending_endpoint)];
    let mut eager_work = Work::new(2, 1, 1, 1);
    let eager_prepared = eager_owner
        .prepare_until_guarded(H, limit(1.0), &eager_slabs, &mut eager_work.budgets())
        .unwrap();

    let mut pending_work = Work::new(2, 1, 1, 1);
    let mut pending = pending_begin(&mut pending_owner, &mut pending_work);
    let mut capture = PolygonCaptureBudget::new(1);
    pending = pending
        .replace_analysis(&pending_slabs, &mut pending_work.polygon, &mut capture)
        .unwrap();
    let pending_prepared = match pending.resume(&mut pending_work.guards) {
        GuardedDelayProgress::Ready(prepared) => prepared,
        GuardedDelayProgress::Pending(_) => panic!("eager and pending inputs are both separated"),
    };

    assert_eq!(
        bits(eager_prepared.candidate().dissolved()),
        bits(pending_prepared.candidate().dissolved())
    );
    assert_same_endpoint_report(eager_prepared.assessment(), pending_prepared.assessment());

    let eager_interval = eager_prepared.interval();
    let pending_interval = pending_prepared.interval();
    assert_eq!(eager_interval.source(), pending_interval.source());
    assert_eq!(eager_interval.boundaries(), pending_interval.boundaries());
    assert_eq!(eager_interval.rate_bits(), pending_interval.rate_bits());
    assert_eq!(
        eager_interval.duration_bits(),
        pending_interval.duration_bits()
    );
    assert_eq!(eager_interval.slab_count(), pending_interval.slab_count());
    for slab in 0..eager_interval.slab_count() {
        assert_eq!(
            eager_interval.slab_duration_bits(slab),
            pending_interval.slab_duration_bits(slab)
        );
        assert_eq!(
            eager_interval.slab_endpoint(slab),
            pending_interval.slab_endpoint(slab)
        );
        assert_eq!(
            eager_interval.slab_charge(slab),
            pending_interval.slab_charge(slab)
        );
        assert_eq!(
            eager_interval.slab_radius(slab),
            pending_interval.slab_radius(slab)
        );
        assert_eq!(
            eager_interval.slab_cut(slab),
            pending_interval.slab_cut(slab)
        );
    }
    assert_eq!(eager_work.left(), pending_work.left());
    assert_eq!(capture.remaining(), 0);

    let eager_candidate = eager_prepared.candidate().clone();
    let pending_candidate = pending_prepared.candidate().clone();
    let eager_returned = eager_prepared.commit();
    let pending_returned = pending_prepared.commit();
    assert_committed(
        &eager_owner,
        &eager_before,
        &eager_returned,
        &eager_candidate,
    );
    assert_committed(
        &pending_owner,
        &pending_before,
        &pending_returned,
        &pending_candidate,
    );
    assert_eq!(
        eager_returned.delay().snapshot(),
        pending_returned.delay().snapshot()
    );
    assert_eq!(eager_work.left(), pending_work.left());
}

#[test]
fn pending_accepts_maximum_64_boundaries_and_eight_slabs() {
    let declaration: Vec<_> = (0..64).map(|cell| boundary(cell, 2.0)).collect();
    let mut owner = GuardedEpisode::new(episode(vec![1.0; 64], 0.0), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H / 8.0), &endpoint); 8];
    let mut work = Work::new(2, 1, 1, 64);
    let pending = pending_begin(&mut owner, &mut work);
    let mut capture = PolygonCaptureBudget::new(1);
    let pending = pending
        .replace_analysis(&slabs, &mut work.polygon, &mut capture)
        .unwrap();
    let prepared = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Ready(prepared) => prepared,
        GuardedDelayProgress::Pending(_) => panic!("maximum manifest is fully separated"),
    };

    assert_eq!(prepared.interval().boundaries(), declaration);
    assert_eq!(prepared.interval().slab_count(), 8);
    for slab in 0..8 {
        assert!(prepared.interval().slab_charge(slab).unwrap().is_zero());
        assert_eq!(
            prepared.interval().slab_radius(slab).unwrap(),
            before.radius()
        );
        assert_eq!(
            elapsed(prepared.interval().slab_cut(slab).unwrap()),
            q(slab as i64 + 1, 128)
        );
    }
    assert_eq!(work.left(), [0; 4]);
    assert_eq!(capture.remaining(), 0);
    let candidate = prepared.candidate().clone();
    let returned = prepared.commit();
    assert_committed(&owner, &before, &returned, &candidate);
}
