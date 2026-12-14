//! One staged delay survives analysis replacement and replenished guard work.

use navier::{
    hybrid::{
        CellDelayBoundary, DelayBudget, GuardedAnalysisError, GuardedAnalysisRefusal,
        GuardedDelayProgress, GuardedDelayStatus, GuardedEpisode, MassTolerance, Particle,
        Simulation,
    },
    periodic::PeriodicTransport,
    reference::{
        duration::Duration,
        observation::Threshold,
        operations::FiniteBinary64,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{
            CellGuardBudget, EndpointBudget, EndpointLimit,
            polygon::{PolygonBudget, PolygonCaptureBudget, PolygonSlab},
        },
    },
};

fn finite(value: f64) -> FiniteBinary64 {
    FiniteBinary64::from_bits(value.to_bits()).expect("finite fixture constant")
}

fn cancel_refusal(refusal: GuardedAnalysisRefusal<'_>) -> GuardedAnalysisError {
    let (pending, error) = refusal.into_parts();
    drop(pending);
    error
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let episode = Simulation::new(
        PeriodicTransport::new(3, 3.0, 0.0, 1.0)?,
        vec![1.0, 0.0, 0.0],
        Particle {
            position: 0.0,
            salt_amount: 1.0,
        },
        1,
        DelayBudget {
            attempts: 1,
            accepted: 1,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )?
    .into_reference_episode()?;
    let threshold = Threshold::from_bits(0.5_f64.to_bits())?;
    let policy = [
        CellDelayBoundary::new(1, threshold),
        CellDelayBoundary::new(2, threshold),
    ];
    let mut owner = GuardedEpisode::new(episode, &policy)?;
    let source = owner.episode().snapshot();
    let mut rhs = RhsBudget::new(2);
    let mut endpoint = EndpointBudget::new(1);
    let mut polygon = PolygonBudget::new(2);
    let mut capture = PolygonCaptureBudget::new(2);
    let mut first_guard = CellGuardBudget::new(1);
    let pending = owner.begin_until_guarded(
        0.25,
        EndpointLimit::from_bits(1.0_f64.to_bits()).expect("finite nonnegative fixture limit"),
        &mut rhs,
        &mut endpoint,
    )?;
    assert_eq!(pending.source(), &source);
    let candidate_words: Vec<_> = pending
        .candidate()
        .dissolved()
        .iter()
        .map(|value| value.to_bits())
        .collect();
    let candidate_allocation = pending.candidate().dissolved().as_ptr();
    assert_eq!((rhs.remaining(), endpoint.remaining()), (0, 0));

    let pending = match pending.resume(&mut first_guard) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("analysis is required before Ready"),
    };
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsAnalysis
    ));
    assert_eq!(first_guard.remaining(), 1);

    // Captured analysis keeps no borrow of these local slabs or endpoint words.
    let pending = {
        let unsafe_node = [finite(0.0), finite(1.0), finite(0.0)];
        let slabs = [PolygonSlab::new(
            Duration::from_bits(0.25_f64.to_bits()).expect("positive finite fixture duration"),
            &unsafe_node,
        )];
        pending
            .replace_analysis(&slabs, &mut polygon, &mut capture)
            .map_err(cancel_refusal)?
    };
    let pending = match pending.resume(&mut first_guard) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("the first analysis is unresolved"),
    };
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::Unresolved { entry: 0, slab: 0 }
    ));
    assert_eq!(first_guard.remaining(), 0);
    println!("Analysis unresolved at boundary 0, slab 0; the staged candidate is retained.");

    let mut retry_guard = CellGuardBudget::new(1);
    let pending = match pending.resume(&mut retry_guard) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("a paid unresolved decision needs new analysis"),
    };
    assert_eq!(retry_guard.remaining(), 1);
    assert_eq!(
        pending.candidate().dissolved().as_ptr(),
        candidate_allocation
    );
    println!("Resuming the paid stop spends no guard credit.");

    let pending = {
        let middle = [finite(7.0 / 8.0), finite(1.0 / 8.0), finite(0.0)];
        let last = [finite(49.0 / 64.0), finite(14.0 / 64.0), finite(1.0 / 64.0)];
        let h = Duration::from_bits(0.125_f64.to_bits()).expect("positive finite fixture duration");
        let slabs = [PolygonSlab::new(h, &middle), PolygonSlab::new(h, &last)];
        pending
            .replace_analysis(&slabs, &mut polygon, &mut capture)
            .map_err(cancel_refusal)?
    };
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsGuardWork { entry: 0 }
    ));
    assert_eq!((polygon.remaining(), capture.remaining()), (0, 0));
    assert_eq!(
        pending.candidate().dissolved().as_ptr(),
        candidate_allocation
    );

    let pending = match pending.resume(&mut retry_guard) {
        GuardedDelayProgress::Pending(pending) => pending,
        GuardedDelayProgress::Ready(_) => panic!("one credit cannot cover two declared boundaries"),
    };
    assert!(matches!(
        pending.status(),
        GuardedDelayStatus::NeedsGuardWork { entry: 1 }
    ));
    assert_eq!(retry_guard.remaining(), 0);
    println!("Replacement analysis covers boundary 0; boundary 1 remains unpaid.");

    let mut suffix_guard = CellGuardBudget::new(1);
    let prepared = match pending.resume(&mut suffix_guard) {
        GuardedDelayProgress::Ready(prepared) => prepared,
        GuardedDelayProgress::Pending(_) => panic!("one credit covers the remaining boundary"),
    };
    assert_eq!(suffix_guard.remaining(), 0);
    assert_eq!(
        prepared.candidate().dissolved().as_ptr(),
        candidate_allocation
    );
    assert_eq!(
        prepared
            .candidate()
            .dissolved()
            .iter()
            .map(|value| value.to_bits())
            .collect::<Vec<_>>(),
        candidate_words
    );
    assert_eq!(prepared.interval().source(), &source);
    assert_eq!(prepared.interval().boundaries(), &policy);
    assert_eq!(prepared.interval().duration_bits(), 0.25_f64.to_bits());
    assert_eq!(prepared.interval().slab_count(), 2);

    let accepted = prepared.commit();
    assert_eq!(accepted.delay().snapshot(), &owner.episode().snapshot());
    assert_eq!(
        owner.episode().state().dissolved().as_ptr(),
        candidate_allocation
    );
    assert_eq!(owner.episode().state().time(), 0.25);
    assert_eq!(owner.episode().ordinal(), 1);
    assert_eq!(
        owner.episode().delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 0
        }
    );
    println!("Ready installs the original candidate once at 0.25 s, accepted ordinal 1.");
    println!(
        "Installed field: {:?}; reached credits: rhs=2, endpoint=1, polygon=2, capture=2, guards=3.",
        owner.episode().state().dissolved()
    );
    Ok(())
}
