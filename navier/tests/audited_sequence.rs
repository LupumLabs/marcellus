use minerva::metis::PetriSelectionError;
use navier::{
    hybrid::{
        AuditedDelayError, AuditedReleaseError, DelayBudget, Horizon, HybridError, MassTolerance,
        Particle, Simulation,
        evolution::{
            AdmissionError, MAX_REQUESTS, Owner, Receipt, Refusal, Request, Sequence, Termination,
        },
        program::Fuel,
    },
    periodic::PeriodicTransport,
    reference::{
        release::audit::{AuditBudget as ReleaseBudget, AuditError as ReleaseError},
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit},
    },
};
use proptest::prelude::*;

fn owner(cells: usize, fuel: usize, rhs: usize, endpoint: usize, release: usize) -> Owner {
    Owner {
        simulation: Simulation::new(
            PeriodicTransport::new(cells, 1.0, 0.02, 0.01).unwrap(),
            vec![1.0; cells],
            Particle {
                position: 0.125,
                salt_amount: 1.0,
            },
            1,
            DelayBudget {
                attempts: 16,
                accepted: 16,
            },
            MassTolerance {
                absolute: 1e-9,
                relative: 1e-9,
            },
        )
        .unwrap(),
        rhs: RhsBudget::new(rhs),
        endpoint: EndpointBudget::new(endpoint),
        release: ReleaseBudget::new(release),
        fuel: Fuel::new(fuel),
    }
}

fn delay(time: f64) -> Request {
    Request::Delay {
        horizon: Horizon::new(time).unwrap(),
        limit: EndpointLimit::from_bits(0).unwrap(),
    }
}

fn source(receipt: &Receipt) -> &[f64] {
    match receipt {
        Receipt::Delayed { retired, .. } | Receipt::Released { retired, .. } => retired.dissolved(),
    }
}

fn candidate(receipt: &Receipt) -> &[u64] {
    match receipt {
        Receipt::Delayed { report, .. } => report.candidate(),
        Receipt::Released { report, .. } => report.words().candidate,
    }
}

fn bits(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn assert_continuity(initial: &[f64], receipts: &[Receipt], final_state: &[f64]) {
    let mut previous = bits(initial);
    for receipt in receipts {
        assert_eq!(bits(source(receipt)), previous);
        match receipt {
            Receipt::Delayed { report, .. } => assert_eq!(report.audit().words().source, previous),
            Receipt::Released { report, .. } => assert_eq!(report.words().source, previous),
        }
        previous = candidate(receipt).to_vec();
    }
    assert_eq!(bits(final_state), previous);
}

#[test]
fn mixed_commits_return_contiguous_reports_and_exact_debits() {
    let mut requests = [delay(0.25), Request::Release, delay(0.5)];
    let sequence = Sequence::new(&requests).unwrap();
    requests[0] = delay(-1.0);
    assert!(matches!(requests[0], Request::Delay { horizon, .. } if horizon.value() == -1.0));
    let dispatch = sequence.execute(owner(4, 5, 7, 3, 2), || false);
    let run = dispatch.execution.unwrap();
    assert!(matches!(run.termination(), Termination::Completed));
    assert!(matches!(
        run.receipts(),
        [
            Receipt::Delayed { .. },
            Receipt::Released { .. },
            Receipt::Delayed { .. }
        ]
    ));
    assert_continuity(
        &[1.0; 4],
        run.receipts(),
        dispatch.owner.simulation.state().dissolved(),
    );
    assert_eq!(dispatch.owner.simulation.state().time(), 0.5);
    assert!(dispatch.owner.simulation.state().particle().is_none());
    assert_eq!(dispatch.owner.simulation.remaining_actions(), 0);
    assert_eq!(
        dispatch.owner.simulation.delay_budget(),
        DelayBudget {
            attempts: 14,
            accepted: 14
        }
    );
    assert_eq!(dispatch.owner.rhs.remaining(), 3);
    assert_eq!(dispatch.owner.endpoint.remaining(), 1);
    assert_eq!(dispatch.owner.release.remaining(), 1);
    assert_eq!(dispatch.owner.fuel.remaining(), 2);
}

#[test]
fn cancellation_precedes_fuel_and_completion_precedes_cancellation() {
    let empty = Sequence::new(&[])
        .unwrap()
        .execute(owner(3, 0, 0, 0, 0), || panic!("empty sequence"));
    assert!(matches!(
        empty.execution.unwrap().termination(),
        Termination::Completed
    ));
    let sequence = Sequence::new(&[Request::Release]).unwrap();
    for stopped in [true, false] {
        let mut callbacks = 0;
        let dispatch = sequence.execute(owner(3, 0, 1, 1, 1), || {
            callbacks += 1;
            stopped
        });
        let run = dispatch.execution.unwrap();
        assert_eq!(callbacks, 1);
        assert!(run.receipts().is_empty());
        assert!(matches!(
            (stopped, run.termination()),
            (true, Termination::Cancelled) | (false, Termination::FuelExhausted)
        ));
        assert_eq!(dispatch.owner.fuel.remaining(), 0);
        assert_eq!(dispatch.owner.release.remaining(), 1);
        assert_eq!(dispatch.owner.simulation.remaining_actions(), 1);
    }
    let mut callbacks = 0;
    let dispatch = sequence.execute(owner(3, 1, 0, 0, 1), || {
        callbacks += 1;
        false
    });
    assert!(matches!(
        dispatch.execution.unwrap().termination(),
        Termination::Completed
    ));
    assert_eq!(callbacks, 1);
}

#[test]
fn refusal_retains_spent_work_and_can_be_retried_with_returned_resources() {
    let sequence = Sequence::new(&[delay(0.25)]).unwrap();
    let initial = owner(4, 3, 4, 0, 1);
    let before = initial.simulation.state().clone();
    let dispatch = sequence.execute(initial, || false);
    let run = dispatch.execution.unwrap();
    assert!(matches!(
        run.termination(),
        Termination::Refused(Refusal::Delay(AuditedDelayError::Assessment(_)))
    ));
    assert!(run.receipts().is_empty());
    assert_eq!(dispatch.owner.simulation.state(), &before);
    assert_eq!(
        dispatch.owner.simulation.delay_budget(),
        DelayBudget {
            attempts: 15,
            accepted: 16
        }
    );
    assert_eq!(dispatch.owner.rhs.remaining(), 2);
    assert_eq!(dispatch.owner.fuel.remaining(), 2);
    let mut returned = dispatch.owner;
    returned.endpoint = EndpointBudget::new(1);
    let retry = sequence.execute(returned, || false);
    assert!(matches!(
        retry.execution.unwrap().termination(),
        Termination::Completed
    ));
    assert_eq!(
        retry.owner.simulation.delay_budget(),
        DelayBudget {
            attempts: 14,
            accepted: 15
        }
    );
    assert_eq!(retry.owner.fuel.remaining(), 1);
    assert_eq!(retry.owner.rhs.remaining(), 0);
    assert_eq!(retry.owner.release.remaining(), 1);
    let refused = sequence.execute(retry.owner, || false);
    assert!(matches!(
        refused.execution.unwrap().termination(),
        Termination::Refused(Refusal::Delay(AuditedDelayError::Preparation(
            HybridError::Time
        )))
    ));
    assert_eq!(
        refused.owner.simulation.delay_budget(),
        DelayBudget {
            attempts: 14,
            accepted: 15
        }
    );
    assert_eq!(refused.owner.fuel.remaining(), 0);
}

#[test]
fn source_admission_enforces_the_profile_bound() {
    assert!(Sequence::new(&vec![Request::Release; MAX_REQUESTS]).is_ok());
    assert!(
        matches!(Sequence::new(&vec![Request::Release; MAX_REQUESTS + 1]), Err(AdmissionError::Size { actual }) if actual == MAX_REQUESTS + 1)
    );
}

#[test]
fn full_sequence_uses_receipts_to_reach_the_final_minerva_firing() {
    let mut requests: Vec<_> = (1..MAX_REQUESTS).map(|time| delay(time as f64)).collect();
    requests.push(Request::Release);
    let sequence = Sequence::new(&requests).unwrap();
    for (fuel, cancel_at) in [
        (MAX_REQUESTS, MAX_REQUESTS),
        (MAX_REQUESTS, MAX_REQUESTS - 1),
        (MAX_REQUESTS - 1, MAX_REQUESTS),
    ] {
        let simulation = Simulation::new(
            PeriodicTransport::new(4, 1.0, 0.02, 0.01).unwrap(),
            vec![1.0; 4],
            Particle {
                position: 0.125,
                salt_amount: 1.0,
            },
            1,
            DelayBudget {
                attempts: MAX_REQUESTS as u64,
                accepted: MAX_REQUESTS as u64,
            },
            MassTolerance {
                absolute: 1e-9,
                relative: 1e-9,
            },
        )
        .unwrap();
        let initial = Owner {
            simulation,
            rhs: RhsBudget::new(2 * MAX_REQUESTS),
            endpoint: EndpointBudget::new(MAX_REQUESTS),
            release: ReleaseBudget::new(1),
            fuel: Fuel::new(fuel),
        };
        let mut polls = 0;
        let dispatch = sequence.execute(initial, || {
            let cancelled = polls == cancel_at;
            polls += 1;
            cancelled
        });
        let run = dispatch.execution.unwrap();
        assert_eq!(polls, MAX_REQUESTS);
        let completed = fuel == MAX_REQUESTS && cancel_at == MAX_REQUESTS;
        assert_eq!(run.receipts().len(), MAX_REQUESTS - usize::from(!completed));
        assert_eq!(
            dispatch.owner.simulation.state().time(),
            (MAX_REQUESTS - 1) as f64
        );
        assert_eq!(
            dispatch.owner.simulation.remaining_actions(),
            u64::from(!completed)
        );
        assert_eq!(dispatch.owner.release.remaining(), usize::from(!completed));
        assert_eq!(dispatch.owner.rhs.remaining(), 2);
        assert_eq!(dispatch.owner.endpoint.remaining(), 1);
        assert_eq!(dispatch.owner.fuel.remaining(), fuel - run.receipts().len());
        assert_continuity(
            &[1.0; 4],
            run.receipts(),
            dispatch.owner.simulation.state().dissolved(),
        );
        if completed {
            assert!(matches!(run.termination(), Termination::Completed));
            assert!(matches!(
                run.receipts().last(),
                Some(Receipt::Released { .. })
            ));
        } else if cancel_at < MAX_REQUESTS {
            assert!(matches!(run.termination(), Termination::Cancelled));
        } else {
            assert!(matches!(run.termination(), Termination::FuelExhausted));
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn bounded_mixed_runs_retain_prefixes_and_charge_only_reached_work(
        delays in prop::collection::vec(any::<bool>(), 0..10),
        cells in 3_usize..9,
        fuel in 0_usize..12,
        rhs in 0_usize..20,
        endpoint in 0_usize..10,
        release in 0_usize..3,
        cancel_at in 0_usize..12,
    ) {
        let requests: Vec<_> = delays.iter().enumerate().map(|(i, &is_delay)| {
            if is_delay { delay((i + 1) as f64 / 8.0) } else { Request::Release }
        }).collect();
        let mut callbacks = 0;
        let dispatch = Sequence::new(&requests).unwrap().execute(owner(cells, fuel, rhs, endpoint, release), || {
            let cancelled = callbacks == cancel_at;
            callbacks += 1;
            cancelled
        });
        let run = dispatch.execution.unwrap();
        let count = run.receipts().len();
        let successful_delays = run.receipts().iter().filter(|receipt| matches!(receipt, Receipt::Delayed { .. })).count();
        let successful_releases = count - successful_delays;
        let refused = usize::from(matches!(run.termination(), Termination::Refused(_)));
        prop_assert_eq!(dispatch.owner.fuel.remaining() + count + refused, fuel);
        prop_assert!(count <= requests.len());
        prop_assert!(successful_releases <= 1);
        prop_assert_eq!(dispatch.owner.simulation.remaining_actions() as usize + successful_releases, 1);
        prop_assert_eq!(dispatch.owner.simulation.delay_budget().accepted as usize + successful_delays, 16);
        prop_assert!(dispatch.owner.rhs.remaining() + 2 * successful_delays <= rhs);
        prop_assert!(dispatch.owner.endpoint.remaining() + successful_delays <= endpoint);
        prop_assert!(dispatch.owner.release.remaining() + successful_releases <= release);
        let refused_delay = usize::from(matches!(run.termination(), Termination::Refused(Refusal::Delay(_))));
        let refused_release = usize::from(matches!(run.termination(), Termination::Refused(Refusal::Release(_))));
        prop_assert!(rhs <= dispatch.owner.rhs.remaining() + 2 * successful_delays + 2 * refused_delay);
        prop_assert!(endpoint <= dispatch.owner.endpoint.remaining() + successful_delays + refused_delay);
        prop_assert!(release <= dispatch.owner.release.remaining() + successful_releases + refused_release);
        let attempts = 16 - dispatch.owner.simulation.delay_budget().attempts as usize;
        prop_assert!(successful_delays <= attempts && attempts <= successful_delays + refused_delay);
        match run.termination() {
            Termination::Completed => {
                prop_assert_eq!(count, requests.len());
                prop_assert_eq!(callbacks, count);
            }
            Termination::Cancelled => {
                prop_assert_eq!(count, cancel_at);
                prop_assert_eq!(callbacks, count + 1);
            }
            Termination::FuelExhausted => {
                prop_assert_eq!(dispatch.owner.fuel.remaining(), 0);
                prop_assert_eq!(callbacks, count + 1);
            }
            Termination::Refused(_) => prop_assert_eq!(callbacks, count + 1),
        }
        for (request, receipt) in requests.iter().zip(run.receipts()) {
            prop_assert!(matches!((request, receipt), (Request::Delay { .. }, Receipt::Delayed { .. }) | (Request::Release, Receipt::Released { .. })), "receipt kind differs from its request");
        }
        assert_continuity(&vec![1.0; cells], run.receipts(), dispatch.owner.simulation.state().dissolved());

        let mut returned = dispatch.owner;
        let live = successful_releases == 0;
        let marking = [u64::from(live)];
        let before = returned.simulation.state().clone();
        prop_assert_eq!(returned.simulation.marking(), &marking);
        prop_assert_eq!(returned.simulation.release_enabled(), live);

        let mut empty = ReleaseBudget::new(0);
        let error = returned.simulation.prepare_release_audited(&mut empty).err().unwrap();
        if live {
            prop_assert!(matches!(error, AuditedReleaseError::Audit(ReleaseError::Exhausted)));
            let mut credit = ReleaseBudget::new(1);
            drop(returned.simulation.prepare_release_audited(&mut credit).unwrap());
            prop_assert_eq!(credit.remaining(), 0);
        } else {
            prop_assert!(matches!(error, AuditedReleaseError::Preparation(
                HybridError::Selection(PetriSelectionError::Disabled))));
        }
        prop_assert_eq!(returned.simulation.state(), &before);
        prop_assert_eq!(returned.simulation.marking(), &marking);
        prop_assert_eq!(returned.simulation.remaining_actions(), u64::from(live));

        returned.release = ReleaseBudget::new(1);
        returned.fuel = Fuel::new(1);
        let retry = Sequence::new(&[Request::Release]).unwrap().execute(returned, || false);
        let retried = retry.execution.unwrap();
        if live {
            prop_assert!(matches!(retried.termination(), Termination::Completed));
            prop_assert!(matches!(retried.receipts(), [Receipt::Released { .. }]), "retry must commit one release");
        } else {
            prop_assert!(matches!(retried.termination(), Termination::Refused(Refusal::Release(
                AuditedReleaseError::Preparation(HybridError::Selection(PetriSelectionError::Disabled))))));
            prop_assert!(retried.receipts().is_empty());
        }
        assert_continuity(before.dissolved(), retried.receipts(), retry.owner.simulation.state().dissolved());
        prop_assert_eq!(retry.owner.simulation.marking(), &[0]);
        prop_assert!(!retry.owner.simulation.release_enabled());
        prop_assert!(retry.owner.simulation.state().particle().is_none());
        prop_assert_eq!(retry.owner.simulation.remaining_actions(), 0);
        prop_assert_eq!(retry.owner.release.remaining(), usize::from(!live));
        prop_assert_eq!(retry.owner.fuel.remaining(), 0);
    }
}
