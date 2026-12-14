use navier::{
    hybrid::{AuditedDelayError, DelayBudget, HybridError, MassTolerance, Particle, Simulation},
    periodic::{EndpointAssessmentError, PeriodicTransport},
    reference::{
        duration::Duration,
        rhs::AuditBudget,
        transport::periodic::{
            InputError,
            audit::{EndpointBudget, EndpointConclusion, EndpointLimit},
        },
    },
};
use proptest::prelude::*;

fn simulation(cells: usize, diffusivity: f64) -> Simulation {
    let mut source = vec![1.0; cells];
    source[0] = 2.0;
    Simulation::new(
        PeriodicTransport::new(cells, cells as f64, diffusivity, 0.0).unwrap(),
        source,
        Particle {
            position: 0.5,
            salt_amount: 1.0,
        },
        3,
        DelayBudget {
            attempts: 4,
            accepted: 3,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )
    .unwrap()
}

fn bits(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}
fn limit(value: f64) -> EndpointLimit {
    EndpointLimit::from_bits(value.to_bits()).unwrap()
}

#[test]
fn committed_receipt_retains_the_native_candidate_source_and_computed_duration() {
    let mut sim = simulation(3, 1.0);
    sim.advance_until(1.0).unwrap();
    let source = sim.state().clone();
    let mut rhs = AuditBudget::new(2);
    let mut endpoint = EndpointBudget::new(1);
    let target = 1.1;
    let pending = sim
        .prepare_until_audited(target, limit(1.0), &mut rhs, &mut endpoint)
        .unwrap();
    let candidate = pending.candidate().clone();
    let report = pending.assessment();
    assert_eq!(
        report.duration().to_bits(),
        (target - source.time()).to_bits()
    );
    assert_ne!(report.duration().to_bits(), 0.1_f64.to_bits());
    assert_eq!(report.audit().words().source, bits(source.dissolved()));
    assert_eq!(report.candidate(), bits(candidate.dissolved()));
    assert_eq!(report.audit().words().right_rate, 1.0_f64.to_bits());
    assert_eq!(report.audit().words().left_rate, 1.0_f64.to_bits());
    assert_eq!(report.limit(), limit(1.0));
    assert_eq!(report.conclusion(), EndpointConclusion::WithinLimit);
    let (retired, acceptance, report) = pending.commit();
    assert_eq!(retired, source);
    assert_eq!(sim.state(), &candidate);
    assert_eq!(acceptance.total_salt, candidate.total_salt());
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 2,
            accepted: 1
        }
    );
    assert_eq!(sim.remaining_actions(), 3);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!((rhs.remaining(), endpoint.remaining()), (0, 0));
    sim.advance_until(1.2).unwrap();
    assert_eq!(report.candidate(), bits(candidate.dissolved()));
    assert_eq!(report.audit().words().source, bits(source.dissolved()));
}

#[test]
fn inconclusive_assessment_does_not_replace_the_existing_commit_policy() {
    let mut sim = simulation(3, 1.0);
    let pending = sim
        .prepare_until_audited(
            0.5,
            limit(0.0),
            &mut AuditBudget::new(2),
            &mut EndpointBudget::new(1),
        )
        .unwrap();
    assert_eq!(
        pending.assessment().conclusion(),
        EndpointConclusion::Inconclusive
    );
    let candidate = pending.candidate().clone();
    let (_, _, report) = pending.commit();
    assert_eq!(sim.state(), &candidate);
    assert_eq!(report.conclusion(), EndpointConclusion::Inconclusive);
}

#[test]
fn cancellation_and_each_audit_exhaustion_preserve_the_live_owner() {
    for (credits, endpoints) in [(0, 1), (1, 1), (2, 0), (2, 1)] {
        let mut sim = simulation(3, 1.0);
        let source = sim.state().clone();
        let mut rhs = AuditBudget::new(credits);
        let mut endpoint = EndpointBudget::new(endpoints);
        match sim.prepare_until_audited(0.01, limit(1.0), &mut rhs, &mut endpoint) {
            Ok(pending) => {
                assert_eq!((credits, endpoints), (2, 1));
                assert_eq!(
                    pending.assessment().audit().words().source,
                    bits(source.dissolved())
                );
            }
            Err(AuditedDelayError::Assessment(EndpointAssessmentError::Audit(_))) => {
                assert!(credits < 2 || endpoints == 0)
            }
            Err(error) => panic!("unexpected refusal: {error}"),
        }
        assert_eq!(sim.state(), &source);
        assert_eq!(
            sim.delay_budget(),
            DelayBudget {
                attempts: 3,
                accepted: 3
            }
        );
        assert_eq!(sim.remaining_actions(), 3);
        assert_eq!(sim.marking(), &[1]);
        assert_eq!(rhs.remaining(), 0);
        assert_eq!(
            endpoint.remaining(),
            if credits < 2 { endpoints } else { 0 }
        );
    }
}

#[test]
fn preflight_refusal_spends_no_attempt_or_audit_work() {
    for (cells, target) in [(3, f64::NAN), (3, 0.0), (65, f64::NAN), (65, 1.0)] {
        let mut sim = simulation(cells, 0.0);
        let source = sim.state().clone();
        let mut rhs = AuditBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        match sim.prepare_until_audited(target, limit(1.0), &mut rhs, &mut endpoint) {
            Err(AuditedDelayError::Preparation(HybridError::Time)) => {
                assert!(!target.is_finite() || target == 0.0)
            }
            Err(AuditedDelayError::Assessment(EndpointAssessmentError::Input(
                InputError::Dimension { actual },
            ))) => assert_eq!((cells, actual), (65, 65)),
            _ => panic!("unexpected preflight result"),
        }
        assert_eq!(sim.state(), &source);
        assert_eq!(
            sim.delay_budget(),
            DelayBudget {
                attempts: 4,
                accepted: 3
            }
        );
        assert_eq!((rhs.remaining(), endpoint.remaining()), (2, 1));
    }
}

#[test]
fn native_capture_owns_signed_words_after_input_buffers_change() {
    let model = PeriodicTransport::new(64, 64.0, 0.0, 0.0).unwrap();
    let mut source = vec![-0.0; 64];
    source[0] = -1.0;
    let mut candidate = source.clone();
    let duration = Duration::from_bits(f64::MAX.to_bits()).unwrap();
    let report = model
        .assess_endpoint(
            &source,
            &candidate,
            duration,
            limit(0.0),
            &mut AuditBudget::new(2),
            &mut EndpointBudget::new(1),
        )
        .unwrap();
    let original = bits(&source);
    source.fill(9.0);
    candidate.fill(7.0);
    assert_eq!(report.audit().words().source, original);
    assert_eq!(report.candidate(), original);
    assert_eq!(report.duration(), duration);
    assert_eq!(report.conclusion(), EndpointConclusion::WithinLimit);
    assert!(report.numerator().is_zero());
}

#[test]
fn native_build_refusal_spends_only_the_attempt() {
    let mut sim = Simulation::new(
        PeriodicTransport::new(3, 3.0, 0.0, 1e308).unwrap(),
        vec![1.0; 3],
        Particle {
            position: 0.5,
            salt_amount: 1.0,
        },
        3,
        DelayBudget {
            attempts: 4,
            accepted: 3,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )
    .unwrap();
    let source = sim.state().clone();
    let mut rhs = AuditBudget::new(2);
    let mut endpoint = EndpointBudget::new(1);
    assert!(matches!(
        sim.prepare_until_audited(10.0, limit(1.0), &mut rhs, &mut endpoint),
        Err(AuditedDelayError::Preparation(HybridError::Numerical(_)))
    ));
    assert_eq!(sim.state(), &source);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 3,
            accepted: 3
        }
    );
    assert_eq!((rhs.remaining(), endpoint.remaining()), (2, 1));
    assert_eq!(sim.remaining_actions(), 3);
    assert_eq!(sim.marking(), &[1]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn preparation_matches_the_existing_native_path_and_preserves_receipts(cells in 3usize..10, ticks in 1u32..1000, commit in any::<bool>()) {
        let mut audited = simulation(cells, 0.125);
        let mut ordinary = simulation(cells, 0.125);
        let initial = audited.state().clone();
        let target = f64::from(ticks) / 1024.0;
        let expected = ordinary.prepare_until(target).unwrap().candidate().clone();
        let mut rhs = AuditBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let prepared = audited.prepare_until_audited(target, limit(100.0), &mut rhs, &mut endpoint).unwrap();
        prop_assert_eq!(prepared.candidate(), &expected);
        prop_assert_eq!(prepared.assessment().candidate(), bits(expected.dissolved()));
        prop_assert_eq!(prepared.assessment().audit().words().source, bits(initial.dissolved()));
        prop_assert_eq!(prepared.assessment().duration().to_bits(), target.to_bits());
        if commit {
            let (retired, _, report) = prepared.commit();
            prop_assert_eq!(retired, initial);
            prop_assert_eq!(audited.state(), &expected);
            prop_assert_eq!(report.candidate(), bits(expected.dissolved()));
        } else {
            drop(prepared);
            prop_assert_eq!(audited.state(), &initial);
        }
        prop_assert_eq!(audited.delay_budget(), DelayBudget { attempts: 3, accepted: if commit {2} else {3} });
        prop_assert_eq!((rhs.remaining(), endpoint.remaining()), (0, 0));
    }
}

#[test]
fn committed_audits_retain_a_contiguous_delay_release_delay_chain() {
    let mut sim = simulation(3, 0.125);
    let initial = sim.state().clone();
    let mut rhs = AuditBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let (retired, first_receipt, first) = sim
        .advance_until_audited(0.1, limit(0.0), &mut rhs, &mut endpoint)
        .unwrap();
    assert_eq!(retired, initial);
    assert_eq!(first.audit().words().source, bits(initial.dissolved()));
    assert_eq!(first.candidate(), bits(sim.state().dissolved()));
    assert_eq!(first.conclusion(), EndpointConclusion::Inconclusive);
    assert_eq!(first_receipt.total_salt, sim.state().total_salt());
    let mut release_budget = navier::reference::release::audit::AuditBudget::new(1);
    let (before_release, _, release) = sim.release_audited(&mut release_budget).unwrap();
    assert_eq!(first.candidate(), bits(before_release.dissolved()));
    assert_eq!(release.words().source, first.candidate());
    let (retired, _, last) = sim
        .advance_until_audited(0.2, limit(0.0), &mut rhs, &mut endpoint)
        .unwrap();
    assert_eq!(release.words().candidate, bits(retired.dissolved()));
    assert_eq!(last.audit().words().source, release.words().candidate);
    assert_eq!(last.candidate(), bits(sim.state().dissolved()));
    assert_eq!(last.duration().to_bits(), (0.2_f64 - 0.1).to_bits());
    assert_eq!(
        (
            rhs.remaining(),
            endpoint.remaining(),
            release_budget.remaining()
        ),
        (0, 0, 0)
    );
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 2,
            accepted: 1
        }
    );
    assert_eq!(sim.remaining_actions(), 2);
    assert_eq!(sim.marking(), &[0]);
}

#[test]
fn committed_audit_refusal_retains_state_and_charged_work() {
    for (credits, endpoints, target, spent) in [
        (0, 1, 0.1, true),
        (1, 1, 0.1, true),
        (2, 0, 0.1, true),
        (2, 1, 0.0, false),
    ] {
        let mut sim = simulation(3, 0.125);
        let source = sim.state().clone();
        let mut rhs = AuditBudget::new(credits);
        let mut endpoint = EndpointBudget::new(endpoints);
        let result = sim.advance_until_audited(target, limit(0.0), &mut rhs, &mut endpoint);
        if spent {
            assert!(matches!(
                result,
                Err(AuditedDelayError::Assessment(
                    EndpointAssessmentError::Audit(_)
                ))
            ));
        } else {
            assert!(matches!(
                result,
                Err(AuditedDelayError::Preparation(HybridError::Time))
            ));
        }
        assert_eq!(sim.state(), &source);
        assert_eq!(
            sim.delay_budget(),
            DelayBudget {
                attempts: if spent { 3 } else { 4 },
                accepted: 3
            }
        );
        assert_eq!(rhs.remaining(), if spent { 0 } else { credits });
        assert_eq!(endpoint.remaining(), endpoints);
        assert_eq!(sim.remaining_actions(), 3);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn report_chain_survives_an_intervening_refusal(cells in 3usize..10, ticks in 1u32..1000) {
        let mut sim = simulation(cells, 0.125);
        let first_time = f64::from(ticks) / 1024.0;
        let second_time = first_time + 0.125;
        let mut rhs = AuditBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let (_, _, first) = sim.advance_until_audited(first_time, limit(0.0), &mut rhs, &mut endpoint).unwrap();
        let checkpoint = sim.state().clone();
        prop_assert!(sim.advance_until_audited(second_time, limit(0.0), &mut rhs, &mut endpoint).is_err());
        prop_assert_eq!(sim.state(), &checkpoint);
        prop_assert_eq!(sim.delay_budget(), DelayBudget { attempts: 2, accepted: 2 });
        prop_assert_eq!(first.candidate(), bits(checkpoint.dissolved()));
        let (retired, _, second) = sim.advance_until_audited(second_time, limit(0.0), &mut AuditBudget::new(2), &mut EndpointBudget::new(1)).unwrap();
        prop_assert_eq!(retired, checkpoint);
        prop_assert_eq!(second.audit().words().source, first.candidate());
        prop_assert_eq!(second.candidate(), bits(sim.state().dissolved()));
        prop_assert_eq!(second.duration().to_bits(), (second_time - first_time).to_bits());
        prop_assert_eq!(sim.delay_budget(), DelayBudget { attempts: 1, accepted: 1 });
    }
}
