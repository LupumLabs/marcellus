//! Native Ready and unresolved witnesses for ordered guarded declarations.

use super::*;
use navier::hybrid::{
    GuardedDelayProgress, GuardedDelayStatus, GuardedInterval, PendingGuardedDelay,
};
use navier::reference::transport::periodic::audit::polygon::PolygonCaptureBudget;

fn begin_pending<'a>(owner: &'a mut GuardedEpisode, work: &mut Work) -> PendingGuardedDelay<'a> {
    owner
        .begin_until_guarded(H, limit(1.0), &mut work.rhs, &mut work.endpoint)
        .unwrap()
}

fn replace_with_owned_source_endpoint<'a>(
    pending: PendingGuardedDelay<'a>,
    source_words: &[u64],
    polygon_budget: &mut PolygonBudget,
    capture_budget: &mut PolygonCaptureBudget,
) -> PendingGuardedDelay<'a> {
    let endpoint = nodes(source_words);
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    pending
        .replace_analysis(&slabs, polygon_budget, capture_budget)
        .unwrap()
}

fn assert_owned_source_interval(
    interval: &GuardedInterval,
    before: &EpisodeSnapshot,
    declaration: &[CellDelayBoundary],
) {
    assert_eq!(interval.source(), before);
    assert_eq!(interval.rate_bits(), before.origin().rate_bits());
    assert_eq!(interval.duration_bits(), H.to_bits());
    assert_eq!(interval.boundaries(), declaration);
    assert_eq!(interval.slab_count(), 1);
    assert_eq!(interval.slab_duration_bits(0), Some(H.to_bits()));
    assert_eq!(interval.slab_endpoint(0), Some(before.field()));
    assert_eq!(elapsed(interval.slab_cut(0).unwrap()), q(1, 16));
    assert!(interval.slab_charge(0).unwrap().is_zero());

    // The stationary examples enter with zero uncertainty and add no local radius.
    assert_eq!(amount(before.radius()), q(0, 1));
    let incoming = amount(before.radius());
    let outgoing = amount(interval.slab_radius(0).unwrap());
    assert_eq!(outgoing, incoming);
    assert_eq!(outgoing - incoming, q(0, 1));
}

#[test]
fn duplicate_cell_with_distinct_strict_thresholds_returns_ready() {
    let declaration = [boundary(0, 3.0), boundary(0, 2.0)];
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 1, 2);
    let pending = begin_pending(&mut owner, &mut work);
    assert_eq!(pending.boundaries(), declaration);
    assert_eq!(pending.assessment().audit().words().source, before.field());

    let mut capture = PolygonCaptureBudget::new(1);
    let pending = replace_with_owned_source_endpoint(
        pending,
        before.field(),
        &mut work.polygon,
        &mut capture,
    );
    assert_eq!(capture.remaining(), 0);

    let prepared = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Ready(prepared) => prepared,
        GuardedDelayProgress::Pending(_) => panic!("both declared thresholds are strict"),
    };
    assert_eq!(work.left(), [0; 4]);
    assert_owned_source_interval(prepared.interval(), &before, &declaration);
    drop(prepared);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn duplicate_cell_tight_second_threshold_is_unresolved_after_both_checks() {
    let declaration = [boundary(0, 3.0), boundary(0, 1.0)];
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 1, 2);
    let pending = begin_pending(&mut owner, &mut work);
    let candidate_words = bits(pending.candidate().dissolved());
    let candidate_ptr = pending.candidate().dissolved().as_ptr();
    assert_eq!(pending.boundaries(), declaration);
    assert_eq!(pending.source(), &before);
    assert_eq!(pending.target_time().to_bits(), H.to_bits());
    assert_eq!(pending.assessment().audit().words().source, before.field());

    let mut capture = PolygonCaptureBudget::new(1);
    let pending = replace_with_owned_source_endpoint(
        pending,
        before.field(),
        &mut work.polygon,
        &mut capture,
    );
    assert_eq!(capture.remaining(), 0);

    let pending = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("the second threshold is equality"),
    };
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::Unresolved { entry: 1, slab: 0 }
    ));
    assert_eq!(work.guards.remaining(), 0);
    assert_eq!(pending.boundaries(), declaration);
    assert_eq!(pending.source(), &before);
    assert_eq!(pending.source().field(), before.field());
    assert_eq!(pending.target_time().to_bits(), H.to_bits());
    assert_eq!(bits(pending.candidate().dissolved()), candidate_words);
    assert_eq!(pending.candidate().dissolved().as_ptr(), candidate_ptr);
    drop(pending);

    // Pending owns no installation authority; cancellation leaves the original cut.
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn high_unlisted_cell_does_not_prevent_declared_boundary_ready() {
    let declaration = [boundary(0, 2.0)];
    let mut owner = GuardedEpisode::new(episode(vec![1.0, 4.0, 1.0], 0.0), &declaration).unwrap();
    let before = owner.episode().snapshot();
    assert!(decode(before.field()[1]) > decode(3.0_f64.to_bits()));
    assert_eq!(owner.boundaries(), declaration);
    let mut work = Work::new(2, 1, 1, 1);
    let pending = begin_pending(&mut owner, &mut work);
    assert_eq!(pending.assessment().audit().words().source, before.field());

    let mut capture = PolygonCaptureBudget::new(1);
    let pending = replace_with_owned_source_endpoint(
        pending,
        before.field(),
        &mut work.polygon,
        &mut capture,
    );
    assert_eq!(capture.remaining(), 0);

    let prepared = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Ready(prepared) => prepared,
        GuardedDelayProgress::Pending(_) => panic!("the sole declared threshold is strict"),
    };
    assert_eq!(work.left(), [0; 4]);
    assert_owned_source_interval(prepared.interval(), &before, &declaration);
    drop(prepared);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn adding_the_high_cell_boundary_makes_entry_one_unresolved() {
    let declaration = [boundary(0, 2.0), boundary(1, 3.0)];
    let mut owner = GuardedEpisode::new(episode(vec![1.0, 4.0, 1.0], 0.0), &declaration).unwrap();
    let before = owner.episode().snapshot();
    assert!(decode(before.field()[1]) > decode(3.0_f64.to_bits()));
    let mut work = Work::new(2, 1, 1, 2);
    let pending = begin_pending(&mut owner, &mut work);
    let candidate_words = bits(pending.candidate().dissolved());
    let candidate_ptr = pending.candidate().dissolved().as_ptr();
    assert_eq!(pending.boundaries(), declaration);
    assert_eq!(pending.assessment().audit().words().source, before.field());

    let mut capture = PolygonCaptureBudget::new(1);
    let pending = replace_with_owned_source_endpoint(
        pending,
        before.field(),
        &mut work.polygon,
        &mut capture,
    );
    assert_eq!(capture.remaining(), 0);

    let pending = match pending.resume(&mut work.guards) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("the listed high cell exceeds its threshold"),
    };
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::Unresolved { entry: 1, slab: 0 }
    ));
    assert_eq!(work.guards.remaining(), 0);
    assert_eq!(pending.boundaries(), declaration);
    assert_eq!(pending.source(), &before);
    assert_eq!(pending.source().field(), before.field());
    assert_eq!(pending.target_time().to_bits(), H.to_bits());
    assert_eq!(bits(pending.candidate().dissolved()), candidate_words);
    assert_eq!(pending.candidate().dissolved().as_ptr(), candidate_ptr);
    drop(pending);

    assert_refusal_cut(&owner, &before, 1);
}
