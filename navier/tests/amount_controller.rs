//! Observable regressions for the owning, scheduled sharp amount controller.

use minerva::metis::PetriSelectionError;
use navier::{
    hybrid::{
        AmountController, AmountSample, AmountThreshold, AuditedDelayError, AuditedReleaseError,
        ControllerAdmissionError, ControllerError, ControllerStep, DelayBudget, EpisodeError,
        EpisodePacketStatus, EpisodeSnapshot, Horizon, HybridError, MassTolerance, Particle,
        ReferenceEpisode, Simulation, ThresholdDecision,
    },
    periodic::{EndpointAssessmentError, PeriodicTransport},
    reference::{
        Register,
        history::{AmountRadius, ElapsedTime},
        release::audit::{AuditBudget as ReleaseBudget, AuditError as ReleaseError},
        rhs::{AuditBudget as RhsBudget, AuditError as RhsError},
        transport::periodic::audit::{EndpointAuditError, EndpointBudget, EndpointLimit},
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use proptest::prelude::*;

type Q = BigRational;
const FIRST: f64 = 1.0 / 32.0;
const SECOND: f64 = 1.0 / 8.0;

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

// Independent IEEE decoding, without a Navier decoder or from_float call.
fn decode(word: u64) -> Q {
    let exponent = ((word >> 52) & 0x7ff) as i32;
    assert_ne!(exponent, 0x7ff);
    let fraction = word & ((1_u64 << 52) - 1);
    let (significand, shift) = if exponent == 0 {
        (fraction, -1074)
    } else {
        ((1_u64 << 52) | fraction, exponent - 1075)
    };
    let mut numerator = BigInt::from(significand);
    if word >> 63 != 0 {
        numerator = -numerator;
    }
    if shift >= 0 {
        Q::from_integer(numerator << shift as usize)
    } else {
        Q::new(numerator, BigInt::from(1_u8) << (-shift) as usize)
    }
}

fn scaled<const N: usize>(register: &Register<N>, bits: usize) -> Q {
    let bytes: Vec<_> = register
        .limbs()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect();
    Q::new(
        BigInt::from(BigUint::from_bytes_le(&bytes)),
        BigInt::from(1_u8) << bits,
    )
}

fn amount(radius: &AmountRadius) -> Q {
    scaled(radius.numerator(), 4297)
}

fn elapsed(time: &ElapsedTime) -> Q {
    scaled(time.numerator(), 1074)
}

fn abs(value: Q) -> Q {
    if value < q(0, 1) { -value } else { value }
}

// Rational alternating sums enclose exp(-x) for this short ring fixture.
fn decay(x: Q) -> (Q, Q) {
    assert!(q(0, 1) <= x && x <= q(3, 4));
    let mut term = q(1, 1);
    let mut sum = term.clone();
    let mut upper = sum.clone();
    for k in 1..=25 {
        term = -term * &x / q(k, 1);
        sum += &term;
        if k == 24 {
            upper = sum.clone();
        }
    }
    (sum, upper)
}

// The stored generator is J - 3I. A stationary packet at cell zero adds
// stock/3 + 2*stock/3*exp(-3*(t-cut)) after its actual release cut.
fn ring_reference(snapshot: &EpisodeSnapshot) -> (Q, Q) {
    let origin = snapshot.origin();
    assert_eq!(origin.field(), [2.0_f64, 1.0, 1.0].map(f64::to_bits));
    assert_eq!(origin.rate_bits(), [1.0_f64.to_bits(); 2]);
    assert_eq!(origin.velocity_bits(), 0.0_f64.to_bits());
    let (position, stock) = origin.packet_bits().unwrap();
    assert_eq!(position, 0.0_f64.to_bits());
    let time = elapsed(snapshot.elapsed());
    let (lower, upper) = decay(q(3, 1) * &time);
    let mut lower = q(4, 3) + q(2, 3) * lower;
    let mut upper = q(4, 3) + q(2, 3) * upper;
    if let EpisodePacketStatus::Released { elapsed: cut, .. } = snapshot.packet_status() {
        let stock = decode(stock);
        let (reset_lower, reset_upper) = decay(q(3, 1) * (time - elapsed(cut)));
        lower += &stock / q(3, 1) + q(2, 3) * &stock * reset_lower;
        upper += &stock / q(3, 1) + q(2, 3) * stock * reset_upper;
    }
    (lower, upper)
}

fn assert_ring_reference(snapshot: &EpisodeSnapshot) {
    let (lower, upper) = ring_reference(snapshot);
    let center = decode(snapshot.field()[0]);
    assert!(abs(&center - lower).max(abs(center - upper)) <= amount(snapshot.radius()));
}

fn oracle(snapshot: &EpisodeSnapshot, threshold: AmountThreshold) -> ThresholdDecision {
    let center = decode(snapshot.field()[0]);
    let radius = amount(snapshot.radius());
    let threshold = decode(threshold.to_bits());
    if &center + &radius < threshold {
        ThresholdDecision::Below
    } else if threshold <= center - radius {
        ThresholdDecision::AtOrAbove
    } else {
        ThresholdDecision::Unresolved
    }
}

fn assert_pending_reading(
    owner: &AmountController,
    snapshot: &EpisodeSnapshot,
    threshold: AmountThreshold,
    decision: ThresholdDecision,
) {
    let reading = owner.pending_reading().expect("expected pending evidence");
    assert_eq!(reading.installed(), owner.state());
    assert_eq!(reading.installed().time().to_bits(), snapshot.time_bits());
    assert_eq!(reading.origin(), snapshot.origin());
    assert_eq!(reading.ordinal(), snapshot.ordinal());
    assert_eq!(reading.center_bits(), snapshot.field()[0]);
    assert_eq!(reading.radius(), snapshot.radius());
    assert_eq!(reading.elapsed(), snapshot.elapsed());
    assert_eq!(reading.cell(), 0);
    assert_eq!(reading.threshold(), threshold);
    assert_eq!(reading.decision(), decision);
    assert_eq!(owner.pending_decision(), Some(reading.decision()));
    assert_eq!(reading.decision(), oracle(snapshot, threshold));
}

fn simulation() -> Simulation {
    Simulation::new(
        PeriodicTransport::new(3, 3.0, 1.0, 0.0).unwrap(),
        vec![2.0, 1.0, 1.0],
        Particle {
            position: 0.0,
            salt_amount: 0.1,
        },
        2,
        DelayBudget {
            attempts: 8,
            accepted: 8,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )
    .unwrap()
}

fn episode() -> ReferenceEpisode {
    simulation().into_reference_episode().unwrap()
}

fn threshold(value: f64) -> AmountThreshold {
    AmountThreshold::from_bits(value.to_bits()).unwrap()
}

fn sample(time: f64) -> AmountSample {
    AmountSample {
        horizon: Horizon::new(time).unwrap(),
        limit: EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Resources {
    delay: DelayBudget,
    rhs: usize,
    endpoint: usize,
    release: usize,
    actions: u64,
    marking: u64,
}

fn resources(
    owner: &AmountController,
    rhs: &RhsBudget,
    endpoint: &EndpointBudget,
    release: &ReleaseBudget,
) -> Resources {
    let snapshot = owner.snapshot();
    Resources {
        delay: snapshot.delay_budget(),
        rhs: rhs.remaining(),
        endpoint: endpoint.remaining(),
        release: release.remaining(),
        actions: snapshot.remaining_actions(),
        marking: snapshot.marking(),
    }
}

fn assert_same_installed_cut(before: &EpisodeSnapshot, after: &EpisodeSnapshot) {
    assert_eq!(after.origin(), before.origin());
    assert_eq!(after.field(), before.field());
    assert_eq!(after.time_bits(), before.time_bits());
    assert_eq!(after.packet_bits(), before.packet_bits());
    assert_eq!(after.radius(), before.radius());
    assert_eq!(after.elapsed(), before.elapsed());
    assert_eq!(after.ordinal(), before.ordinal());
    assert_eq!(after.packet_status(), before.packet_status());
    assert_eq!(after.remaining_actions(), before.remaining_actions());
    assert_eq!(after.marking(), before.marking());
    assert_eq!(
        after.delay_budget().accepted,
        before.delay_budget().accepted
    );
}

#[test]
fn earlier_release_and_pending_second_decision_survive_resume_without_work() {
    // A separate identical native probe selects one fixed threshold before the
    // controller is admitted. No changing threshold or second solve is hidden
    // inside the controller; the reference checks below use rational bounds.
    let mut probe = episode();
    let mut probe_rhs = RhsBudget::new(4);
    let mut probe_endpoint = EndpointBudget::new(2);
    let first = probe
        .advance_until_audited(
            FIRST,
            sample(FIRST).limit,
            &mut probe_rhs,
            &mut probe_endpoint,
        )
        .unwrap();
    let released = probe.release_audited(&mut ReleaseBudget::new(1)).unwrap();
    probe
        .advance_until_audited(
            SECOND,
            sample(SECOND).limit,
            &mut probe_rhs,
            &mut probe_endpoint,
        )
        .unwrap();
    let observed = probe.snapshot();
    let threshold = AmountThreshold::from_bits(observed.field()[0]).unwrap();
    assert_eq!(
        oracle(first.snapshot(), threshold),
        ThresholdDecision::AtOrAbove
    );
    assert!(ring_reference(first.snapshot()).0 > decode(threshold.to_bits()));
    assert!(amount(observed.radius()) > q(0, 1));
    assert_eq!(oracle(&observed, threshold), ThresholdDecision::Unresolved);
    assert_ring_reference(&observed);

    let mut owner = episode()
        .into_amount_controller(0, threshold, &[sample(FIRST), sample(SECOND)])
        .unwrap();
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let mut release = ReleaseBudget::new(2);
    let ControllerStep::SampleComplete {
        sample: 0,
        decision: ThresholdDecision::AtOrAbove,
        delay: Some(delay),
        release: Some(action),
    } = owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap()
    else {
        panic!("expected one first-sample release");
    };
    assert_eq!(delay.snapshot(), first.snapshot());
    assert_eq!(action.snapshot(), released.snapshot());
    assert_eq!(owner.snapshot(), *action.snapshot());
    assert_eq!(owner.sample_index(), 1);
    assert_eq!(owner.remaining_samples(), 1);
    assert_eq!(owner.pending_decision(), None);
    assert!(owner.pending_reading().is_none());
    assert!(!owner.is_complete());
    assert_ring_reference(&owner.snapshot());

    let ControllerStep::Unresolved {
        sample: 1,
        delay: Some(second_delay),
    } = owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap()
    else {
        panic!("expected the reached second flow and an unresolved decision");
    };
    let stopped = owner.snapshot();
    assert_eq!(stopped, observed);
    assert_eq!(second_delay.snapshot(), &stopped);
    assert_eq!(second_delay.retired().time().to_bits(), FIRST.to_bits());
    assert_eq!(
        second_delay.assessment().audit().words().source,
        action.snapshot().field()
    );
    assert_eq!(owner.state().time().to_bits(), SECOND.to_bits());
    assert!(owner.state().particle().is_none());
    assert_eq!(
        owner.pending_decision(),
        Some(ThresholdDecision::Unresolved)
    );
    assert_eq!(owner.sample_index(), 1);
    assert_eq!(owner.remaining_samples(), 1);
    assert_pending_reading(&owner, &stopped, threshold, ThresholdDecision::Unresolved);
    let reached = resources(&owner, &rhs, &endpoint, &release);
    assert_eq!(
        reached,
        Resources {
            delay: DelayBudget {
                attempts: 6,
                accepted: 6
            },
            rhs: 0,
            endpoint: 0,
            release: 1,
            actions: 1,
            marking: 0,
        }
    );
    for _ in 0..3 {
        assert!(matches!(
            owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap(),
            ControllerStep::Unresolved {
                sample: 1,
                delay: None
            }
        ));
        assert_eq!(owner.snapshot(), stopped);
        assert_eq!(resources(&owner, &rhs, &endpoint, &release), reached);
        assert_eq!(
            owner.pending_decision(),
            Some(ThresholdDecision::Unresolved)
        );
        assert_pending_reading(&owner, &stopped, threshold, ThresholdDecision::Unresolved);
    }
    // Explicit additional audit grants cannot authorize leaving this sample.
    rhs = RhsBudget::new(2);
    endpoint = EndpointBudget::new(1);
    release = ReleaseBudget::new(3);
    let granted = resources(&owner, &rhs, &endpoint, &release);
    assert!(matches!(
        owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap(),
        ControllerStep::Unresolved {
            sample: 1,
            delay: None
        }
    ));
    assert_eq!(resources(&owner, &rhs, &endpoint, &release), granted);
    assert_pending_reading(&owner, &stopped, threshold, ThresholdDecision::Unresolved);
    assert_eq!(owner.close(), stopped);
}

#[test]
fn release_shortage_retains_true_decision_and_retries_only_the_action() {
    let mut owner = episode()
        .into_amount_controller(0, threshold(1.5), &[sample(FIRST)])
        .unwrap();
    let mut rhs = RhsBudget::new(2);
    let mut endpoint = EndpointBudget::new(1);
    let mut release = ReleaseBudget::new(0);
    assert!(matches!(
        owner.resume(&mut rhs, &mut endpoint, &mut release),
        Err(ControllerError::Release(EpisodeError::Release(
            AuditedReleaseError::Audit(ReleaseError::Exhausted)
        )))
    ));
    let stopped = owner.snapshot();
    assert_eq!(stopped.time_bits(), FIRST.to_bits());
    assert_eq!(stopped.ordinal(), 1);
    assert_eq!(owner.sample_index(), 0);
    assert_eq!(owner.remaining_samples(), 1);
    assert_eq!(owner.pending_decision(), Some(ThresholdDecision::AtOrAbove));
    assert_pending_reading(
        &owner,
        &stopped,
        threshold(1.5),
        ThresholdDecision::AtOrAbove,
    );
    assert!(!owner.is_complete());
    assert_ring_reference(&stopped);
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 7,
                accepted: 7
            },
            rhs: 0,
            endpoint: 0,
            release: 0,
            actions: 2,
            marking: 1,
        }
    );
    release = ReleaseBudget::new(1); // Explicit grant to the retained owner.
    let ControllerStep::SampleComplete {
        sample: 0,
        decision: ThresholdDecision::AtOrAbove,
        delay: Some(delay),
        release: Some(action),
    } = owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap()
    else {
        panic!("expected the pending release and its retained historical delay");
    };
    assert_eq!(delay.snapshot(), &stopped);
    assert_eq!(delay.retired().time().to_bits(), 0.0_f64.to_bits());
    assert_eq!(delay.assessment().candidate(), stopped.field());
    assert_eq!(action.snapshot().elapsed(), stopped.elapsed());
    assert_eq!(action.snapshot().time_bits(), stopped.time_bits());
    assert_eq!(action.snapshot().ordinal(), stopped.ordinal() + 1);
    assert_eq!(action.snapshot().delay_budget(), stopped.delay_budget());
    assert_eq!(owner.snapshot(), *action.snapshot());
    assert_eq!(owner.pending_decision(), None);
    assert!(owner.pending_reading().is_none());
    assert!(owner.is_complete());
    assert_ring_reference(&owner.snapshot());
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 7,
                accepted: 7
            },
            rhs: 0,
            endpoint: 0,
            release: 0,
            actions: 1,
            marking: 0,
        }
    );
}

#[test]
fn flow_refusal_and_retry_preserve_the_first_sample_and_reached_work() {
    let mut owner = episode()
        .into_amount_controller(0, threshold(3.0), &[sample(FIRST), sample(SECOND)])
        .unwrap();
    let mut rhs = RhsBudget::new(3);
    let mut endpoint = EndpointBudget::new(2);
    let mut release = ReleaseBudget::new(0);
    assert!(matches!(
        owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap(),
        ControllerStep::SampleComplete {
            sample: 0,
            decision: ThresholdDecision::Below,
            delay: Some(_),
            release: None,
        }
    ));
    let first = owner.snapshot();
    assert_ring_reference(&first);
    assert_eq!(owner.sample_index(), 1);
    assert_eq!(owner.remaining_samples(), 1);
    assert!(matches!(
        owner.resume(&mut rhs, &mut endpoint, &mut release),
        Err(ControllerError::Delay(EpisodeError::Delay(
            AuditedDelayError::Assessment(EndpointAssessmentError::Audit(
                EndpointAuditError::Affine(RhsError::Exhausted)
            ))
        )))
    ));
    assert_same_installed_cut(&first, &owner.snapshot());
    assert_eq!(owner.sample_index(), 1);
    assert_eq!(owner.pending_decision(), None);
    assert!(owner.pending_reading().is_none());
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 6,
                accepted: 7
            },
            rhs: 0,
            endpoint: 1,
            release: 0,
            actions: 2,
            marking: 1,
        }
    );
    rhs = RhsBudget::new(2); // Explicit grant; the failed attempt remains spent.
    let ControllerStep::SampleComplete {
        sample: 1,
        decision: ThresholdDecision::Below,
        delay: Some(delay),
        release: None,
    } = owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap()
    else {
        panic!("expected the second sample after a new audit grant");
    };
    assert_eq!(delay.retired().time().to_bits(), first.time_bits());
    assert_eq!(delay.assessment().audit().words().source, first.field());
    assert_eq!(owner.snapshot().ordinal(), 2);
    assert_eq!(owner.snapshot().time_bits(), SECOND.to_bits());
    assert_ring_reference(&owner.snapshot());
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 5,
                accepted: 6
            },
            rhs: 0,
            endpoint: 0,
            release: 0,
            actions: 2,
            marking: 1,
        }
    );
    assert!(owner.is_complete());
    assert_eq!(owner.sample_index(), 2);
    assert_eq!(owner.remaining_samples(), 0);
    assert_eq!(owner.pending_decision(), None);
    assert!(owner.pending_reading().is_none());
    let completed = owner.snapshot();
    let reached = resources(&owner, &rhs, &endpoint, &release);
    for _ in 0..3 {
        assert!(matches!(
            owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap(),
            ControllerStep::Completed
        ));
        assert_eq!(owner.snapshot(), completed);
        assert_eq!(resources(&owner, &rhs, &endpoint, &release), reached);
        assert!(owner.pending_reading().is_none());
    }
    assert_eq!(owner.close(), completed);
}

#[test]
fn singleton_equality_at_the_initial_cut_requests_release_without_flow() {
    let before = episode().snapshot();
    assert!(before.radius().numerator().is_zero());
    assert_eq!(
        oracle(&before, threshold(2.0)),
        ThresholdDecision::AtOrAbove
    );
    let mut owner = episode()
        .into_amount_controller(0, threshold(2.0), &[sample(0.0)])
        .unwrap();
    let mut rhs = RhsBudget::new(0);
    let mut endpoint = EndpointBudget::new(0);
    let mut release = ReleaseBudget::new(1);
    let ControllerStep::SampleComplete {
        sample: 0,
        decision: ThresholdDecision::AtOrAbove,
        delay: None,
        release: Some(action),
    } = owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap()
    else {
        panic!("expected the closed equality branch without a zero-time flow");
    };
    assert_eq!(action.snapshot().time_bits(), before.time_bits());
    assert_eq!(action.snapshot().elapsed(), before.elapsed());
    assert_eq!(action.snapshot().ordinal(), 1);
    assert_eq!(action.snapshot().delay_budget(), before.delay_budget());
    assert_ring_reference(action.snapshot());
    assert!(owner.is_complete());
    assert!(owner.pending_reading().is_none());
    assert_eq!(rhs.remaining(), 0);
    assert_eq!(endpoint.remaining(), 0);
    assert_eq!(release.remaining(), 0);
    assert!(owner.state().particle().is_none());
}

#[test]
fn a_separated_false_sample_completes_after_stock_was_already_released() {
    let mut episode = episode();
    episode.release_audited(&mut ReleaseBudget::new(1)).unwrap();
    let before = episode.snapshot();
    let mut owner = episode
        .into_amount_controller(0, threshold(3.0), &[sample(FIRST)])
        .unwrap();
    let mut rhs = RhsBudget::new(2);
    let mut endpoint = EndpointBudget::new(1);
    let mut release = ReleaseBudget::new(0);
    let ControllerStep::SampleComplete {
        sample: 0,
        decision: ThresholdDecision::Below,
        delay: Some(delay),
        release: None,
    } = owner.resume(&mut rhs, &mut endpoint, &mut release).unwrap()
    else {
        panic!("expected useful no-action completion despite unavailable stock");
    };
    assert_eq!(
        oracle(delay.snapshot(), threshold(3.0)),
        ThresholdDecision::Below
    );
    assert!(ring_reference(delay.snapshot()).1 < q(3, 1));
    assert_ring_reference(delay.snapshot());
    assert_eq!(owner.snapshot().packet_status(), before.packet_status());
    assert_eq!(
        owner.snapshot().remaining_actions(),
        before.remaining_actions()
    );
    assert_eq!(owner.snapshot().marking(), 0);
    assert!(owner.is_complete());
    assert!(owner.pending_reading().is_none());
    assert!(owner.state().particle().is_none());
    assert_eq!(release.remaining(), 0);
}

#[test]
fn a_true_sample_with_unavailable_stock_keeps_its_established_pending_request() {
    let mut episode = episode();
    episode.release_audited(&mut ReleaseBudget::new(1)).unwrap();
    let before = episode.snapshot();
    assert_eq!(
        oracle(&before, threshold(0.0)),
        ThresholdDecision::AtOrAbove
    );
    let mut owner = episode
        .into_amount_controller(0, threshold(0.0), &[sample(0.0)])
        .unwrap();
    let mut rhs = RhsBudget::new(0);
    let mut endpoint = EndpointBudget::new(0);
    let mut release = ReleaseBudget::new(1);
    let reached = resources(&owner, &rhs, &endpoint, &release);
    for _ in 0..2 {
        assert!(matches!(
            owner.resume(&mut rhs, &mut endpoint, &mut release),
            Err(ControllerError::Release(EpisodeError::Release(
                AuditedReleaseError::Preparation(HybridError::Selection(
                    PetriSelectionError::Disabled
                ))
            )))
        ));
        assert_eq!(owner.snapshot(), before);
        assert_eq!(resources(&owner, &rhs, &endpoint, &release), reached);
        assert_eq!(owner.pending_decision(), Some(ThresholdDecision::AtOrAbove));
        assert_pending_reading(
            &owner,
            &before,
            threshold(0.0),
            ThresholdDecision::AtOrAbove,
        );
        assert_eq!(owner.sample_index(), 0);
        assert_eq!(owner.remaining_samples(), 1);
        assert!(!owner.is_complete());
    }
}

fn refused(
    owner: ReferenceEpisode,
    cell: usize,
    samples: &[AmountSample],
) -> (ReferenceEpisode, ControllerAdmissionError) {
    let before = owner.snapshot();
    let refusal = match owner.into_amount_controller(cell, threshold(1.5), samples) {
        Err(refusal) => refusal,
        Ok(_) => panic!("expected schedule admission refusal"),
    };
    let (restored, error) = refusal.into_parts();
    assert_eq!(restored.snapshot(), before);
    (restored, error)
}

#[test]
fn empty_and_oversized_schedules_restore_the_owner_before_work() {
    let (_, error) = refused(episode(), 0, &[]);
    assert!(matches!(
        error,
        ControllerAdmissionError::Length { actual: 0 }
    ));
    let samples: Vec<_> = (0..65).map(|i| sample(i as f64 / 128.0)).collect();
    let (_, error) = refused(episode(), 0, &samples);
    assert!(matches!(
        error,
        ControllerAdmissionError::Length { actual: 65 }
    ));
}

#[test]
fn malformed_cell_and_nonincreasing_schedule_restore_a_usable_owner() {
    let (mut restored, error) = refused(episode(), 3, &[sample(FIRST)]);
    assert!(matches!(
        error,
        ControllerAdmissionError::Cell { cell: 3, cells: 3 }
    ));
    let before = restored.snapshot();
    let release = restored
        .release_audited(&mut ReleaseBudget::new(1))
        .unwrap();
    assert_eq!(release.retired().time().to_bits(), before.time_bits());
    assert_eq!(
        release.snapshot().remaining_actions(),
        before.remaining_actions() - 1
    );
    assert!(restored.state().particle().is_none());

    for samples in [
        [sample(FIRST), sample(FIRST)],
        [sample(SECOND), sample(FIRST)],
    ] {
        let (_, error) = refused(episode(), 0, &samples);
        assert!(matches!(
            error,
            ControllerAdmissionError::Time { sample: 1 }
        ));
    }
    let mut evolved = episode();
    evolved
        .advance_until_audited(
            FIRST,
            sample(FIRST).limit,
            &mut RhsBudget::new(2),
            &mut EndpointBudget::new(1),
        )
        .unwrap();
    let (_, error) = refused(evolved, 0, &[sample(0.0)]);
    assert!(matches!(
        error,
        ControllerAdmissionError::Time { sample: 0 }
    ));
}

#[test]
fn a_lost_duration_is_rejected_for_the_entire_schedule_before_the_first_sample() {
    let tiny = f64::from_bits(969_u64 << 52); // 2^-54.
    assert_eq!((1.0 - tiny).to_bits(), 1.0_f64.to_bits());
    assert_ne!(
        decode(tiny.to_bits()) + decode((1.0 - tiny).to_bits()),
        q(1, 1)
    );
    let before = episode().snapshot();
    let (restored, error) = refused(episode(), 0, &[sample(0.0), sample(tiny), sample(1.0)]);
    assert!(matches!(
        error,
        ControllerAdmissionError::Time { sample: 2 }
    ));
    assert_eq!(restored.snapshot(), before);
    assert!(restored.elapsed().numerator().is_zero());
    assert_eq!(restored.close(), before);
}

#[test]
fn a_nominal_clock_that_differs_from_origin_plus_elapsed_refuses_conversion() {
    let mut raw = simulation();
    raw.advance_until(0.1).unwrap();
    let mut owner = raw.into_reference_episode().unwrap();
    owner
        .advance_until_audited(
            1.0,
            sample(1.0).limit,
            &mut RhsBudget::new(2),
            &mut EndpointBudget::new(1),
        )
        .unwrap();
    let before = owner.snapshot();
    assert_ne!(
        decode(before.origin().time_bits()) + elapsed(before.elapsed()),
        decode(before.time_bits())
    );
    let (restored, error) = refused(owner, 0, &[sample(1.0)]);
    assert!(matches!(error, ControllerAdmissionError::Clock));
    assert_eq!(restored.close(), before);
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 32,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn exact_schedule_admission_matches_the_independent_duration_oracle(
        low_exponent in 0_u64..=990,
        high_exponent in 1054_u64..=2046,
        low_fraction in 0_u64..(1_u64 << 52),
        high_fraction in 0_u64..(1_u64 << 52),
        nearby in 0_u64..=(0x7fef_ffff_ffff_ffff_u64 - 1024),
        offset in 1_u64..=1024,
        negative_zero in any::<bool>(),
    ) {
        let far_a = (low_exponent << 52) | low_fraction;
        let far_b = (high_exponent << 52) | high_fraction;
        let zero = if negative_zero { 1_u64 << 63 } else { 0 };
        // Exercise both exponent loss and close dyadics in every generated case.
        // Admission alone is tested, so extreme times cause no numerical flow.
        for (a_bits, b_bits) in [(far_a, far_b), (nearby, nearby + offset), (zero, far_b)] {
            let a = f64::from_bits(a_bits);
            let b = f64::from_bits(b_bits);
            let duration = b - a;
            prop_assert!(0.0 <= a && a < b && b.is_finite());
            prop_assert!(duration.is_finite());
            let exact = decode(a_bits) + decode(duration.to_bits()) == decode(b_bits);
            let episode = episode();
            let before = episode.snapshot();
            let result = episode.into_amount_controller(0, threshold(1.5), &[sample(a), sample(b)]);
            prop_assert_eq!(result.is_ok(), exact,
                "a={:016x}, b={:016x}, subtraction={:016x}",
                a_bits, b_bits, duration.to_bits());
            match result {
                Ok(controller) => {
                    prop_assert_eq!(controller.sample_index(), 0);
                    prop_assert_eq!(controller.remaining_samples(), 2);
                    prop_assert!(controller.pending_decision().is_none());
                    prop_assert!(controller.pending_reading().is_none());
                    prop_assert_eq!(controller.snapshot(), before.clone());
                    prop_assert_eq!(controller.close(), before);
                }
                Err(refusal) => {
                    let (restored, error) = refusal.into_parts();
                    prop_assert!(matches!(error, ControllerAdmissionError::Time { sample: 1 }),
                        "unexpected admission cause: {:?}", error);
                    prop_assert_eq!(restored.snapshot(), before.clone());
                    prop_assert_eq!(restored.close(), before);
                }
            }
        }
    }
}
