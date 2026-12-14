use navier::{
    hybrid::{
        AuditedReleaseError, DelayBudget, Horizon, HybridError, MassTolerance, Particle,
        Simulation,
        program::{AuditedOwner, Fuel, Instruction, Next, Owner, Program, Target, Termination},
    },
    inventory::{InventoryBudget, InventoryPolicy},
    periodic::PeriodicTransport,
    reference::release::audit::{AuditBudget, AuditError},
};
use proptest::prelude::*;

fn owner(audits: usize) -> AuditedOwner {
    owner_with_cells(audits, 4)
}

fn owner_with_cells(audits: usize, cells: usize) -> AuditedOwner {
    AuditedOwner::new(
        Owner {
            simulation: Simulation::new(
                PeriodicTransport::new(cells, 1.0, 0.01, 0.0).unwrap(),
                vec![1.0; cells],
                Particle {
                    position: 0.125,
                    salt_amount: 2.0,
                },
                1,
                DelayBudget {
                    attempts: 4,
                    accepted: 4,
                },
                MassTolerance {
                    absolute: 1e-12,
                    relative: 1e-12,
                },
            )
            .unwrap(),
            checks: InventoryBudget::new(4),
            fuel: Fuel::new(4),
        },
        AuditBudget::new(audits),
    )
}

fn policy() -> InventoryPolicy {
    InventoryPolicy::new(4, 1, 1_000_000_000).unwrap()
}

fn program(times: &[f64]) -> Program {
    Program::new(
        &times
            .iter()
            .enumerate()
            .map(|(index, &time)| Instruction {
                horizon: Horizon::new(time).unwrap(),
                next: Next::Always(if index + 1 == times.len() {
                    Target::Stop
                } else {
                    Target::Instruction(index + 1)
                }),
            })
            .collect::<Vec<_>>(),
    )
    .unwrap()
}

#[test]
fn completed_prefix_releases_the_same_audited_field_and_returns_all_credits() {
    let dispatch = program(&[0.25, 0.5]).execute_then_audited_release(owner(2), policy(), || false);
    let execution = dispatch.execution.unwrap();
    assert_eq!(execution.steps.len(), 2);
    let Termination::Completed(Ok((retired, acceptance, audit))) = execution.termination else {
        panic!("completed release");
    };
    let control = dispatch.owner.control();
    assert_eq!(retired.time(), 0.5);
    assert!(retired.particle().is_some());
    assert_eq!(
        acceptance.occurrence,
        navier::hybrid::Occurrence::Release { at: 0.5 }
    );
    assert_eq!(control.simulation.state().time(), 0.5);
    assert!(control.simulation.state().particle().is_none());
    assert_eq!(control.simulation.marking(), &[0]);
    assert_eq!(control.simulation.remaining_actions(), 0);
    assert_eq!(
        audit.words().source,
        retired
            .dissolved()
            .iter()
            .map(|x| x.to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        audit.words().candidate,
        control
            .simulation
            .state()
            .dissolved()
            .iter()
            .map(|x| x.to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(control.checks.remaining(), 2);
    assert_eq!(control.fuel.remaining(), 2);
    assert_eq!(
        control.simulation.delay_budget(),
        DelayBudget {
            attempts: 2,
            accepted: 2
        }
    );
    assert_eq!(dispatch.owner.audit_remaining(), 1);
    let (control, audit) = dispatch.owner.into_parts();
    assert_eq!(control.simulation.state().time(), 0.5);
    assert_eq!(audit.remaining(), 1);
}

#[test]
fn release_refusal_is_a_completion_payload_and_retains_the_checked_prefix() {
    let dispatch = program(&[0.25]).execute_then_audited_release(owner(0), policy(), || false);
    let execution = dispatch.execution.unwrap();
    assert_eq!(execution.steps.len(), 1);
    assert!(matches!(
        execution.termination,
        Termination::Completed(Err(AuditedReleaseError::Audit(AuditError::Exhausted)))
    ));
    assert_eq!(dispatch.owner.control().simulation.state().time(), 0.25);
    assert!(
        dispatch
            .owner
            .control()
            .simulation
            .state()
            .particle()
            .is_some()
    );
    assert_eq!(dispatch.owner.control().simulation.remaining_actions(), 1);
    assert_eq!(dispatch.owner.control().checks.remaining(), 3);
    assert_eq!(dispatch.owner.control().fuel.remaining(), 3);
    assert_eq!(dispatch.owner.audit_remaining(), 0);
    let (control, _) = dispatch.owner.into_parts();
    let dispatch = program(&[]).execute_then_audited_release(
        AuditedOwner::new(control, AuditBudget::new(1)),
        policy(),
        || panic!("empty source"),
    );
    assert!(matches!(
        dispatch.execution.unwrap().termination,
        Termination::Completed(Ok(_))
    ));
    assert_eq!(dispatch.owner.audit_remaining(), 0);
    assert_eq!(dispatch.owner.control().checks.remaining(), 3);
    assert_eq!(dispatch.owner.control().fuel.remaining(), 3);
}

#[test]
fn upstream_and_preparation_refusals_keep_their_priority_and_credit() {
    let dispatch = program(&[-1.0]).execute_then_audited_release(owner(2), policy(), || false);
    assert!(matches!(
        dispatch.execution.unwrap().termination,
        Termination::Refused {
            instruction: 0,
            error: HybridError::Time
        }
    ));
    assert_eq!(dispatch.owner.control().simulation.state().time(), 0.0);
    assert_eq!(dispatch.owner.audit_remaining(), 2);
    assert_eq!(dispatch.owner.control().fuel.remaining(), 3);
    let dispatch =
        program(&[]).execute_then_audited_release(owner(2), policy(), || panic!("empty source"));
    let dispatch = program(&[])
        .execute_then_audited_release(dispatch.owner, policy(), || panic!("empty source"));
    assert!(matches!(
        dispatch.execution.unwrap().termination,
        Termination::Completed(Err(AuditedReleaseError::Preparation(
            HybridError::Selection(_)
        )))
    ));
    assert_eq!(dispatch.owner.audit_remaining(), 1);
    assert_eq!(dispatch.owner.control().simulation.remaining_actions(), 0);
}

proptest! {
    #[test]
    fn stops_never_reach_the_audit(completed in 0usize..3, cancellation in any::<bool>(), audits in any::<usize>()) {
        let (mut control, audit) = owner(audits).into_parts();
        control.fuel = Fuel::new(if cancellation { 4 } else { completed });
        let mut calls = 0;
        let dispatch = program(&[0.25, 0.5, 0.75]).execute_then_audited_release(
            AuditedOwner::new(control, audit), policy(), || {
                let stop = cancellation && calls == completed;
                calls += 1;
                stop
            });
        let execution = dispatch.execution.unwrap();
        prop_assert_eq!(execution.steps.len(), completed);
        match execution.termination {
            Termination::Cancelled { next } if cancellation => prop_assert_eq!(next, completed),
            Termination::FuelExhausted { next } if !cancellation => prop_assert_eq!(next, completed),
            _ => panic!("unexpected stop"),
        }
        prop_assert_eq!(dispatch.owner.audit_remaining(), audits);
        prop_assert_eq!(dispatch.owner.control().simulation.state().time(), completed as f64 * 0.25);
        prop_assert!(dispatch.owner.control().simulation.state().particle().is_some());
        prop_assert_eq!(dispatch.owner.control().simulation.marking(), &[1]);
        prop_assert_eq!(dispatch.owner.control().simulation.remaining_actions(), 1);
        prop_assert_eq!(dispatch.owner.control().checks.remaining(), 4 - completed as u64);
    }
}

#[test]
fn charged_audit_refusal_preserves_physical_state_and_returns_spent_credit() {
    let owner = owner_with_cells(2, 65);
    let initial = owner.control().simulation.state().clone();
    let dispatch =
        program(&[]).execute_then_audited_release(owner, policy(), || panic!("empty source"));
    assert!(matches!(
        dispatch.execution.unwrap().termination,
        Termination::Completed(Err(AuditedReleaseError::Audit(AuditError::Dimension {
            actual: 65
        })))
    ));
    assert_eq!(dispatch.owner.audit_remaining(), 1);
    assert_eq!(dispatch.owner.control().simulation.state(), &initial);
    assert_eq!(dispatch.owner.control().simulation.remaining_actions(), 1);
    assert_eq!(dispatch.owner.control().simulation.marking(), &[1]);
    assert_eq!(dispatch.owner.control().checks.remaining(), 4);
    assert_eq!(dispatch.owner.control().fuel.remaining(), 4);
}
