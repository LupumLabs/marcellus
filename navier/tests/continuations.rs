use std::f64::consts::{PI, TAU};

use navier::{
    hybrid::{
        DelayBudget, DelayObservation, DelayPlan, Horizon, HybridError, InventoryAcceptance,
        MassTolerance, Occurrence, Particle, Simulation, State,
    },
    inventory::{InventoryBudget, InventoryError, InventoryPolicy},
    periodic::PeriodicTransport,
};
use proptest::prelude::*;

fn simulation(attempts: u64, accepted: u64) -> Simulation {
    Simulation::new(
        PeriodicTransport::new(16, 1.0, 0.01, 0.0).unwrap(),
        (0..16)
            .map(|cell| 1.0 + 0.5 * (TAU * cell as f64 / 16.0).cos())
            .collect(),
        Particle {
            position: 0.25,
            salt_amount: 2.0,
        },
        1,
        DelayBudget { attempts, accepted },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )
    .unwrap()
}

fn policy() -> InventoryPolicy {
    InventoryPolicy::new(16, 1, 1_000_000_000).unwrap()
}

fn plan(exact: f64, inexact: f64) -> DelayPlan {
    DelayPlan {
        first: Horizon::new(0.25).unwrap(),
        exact: Horizon::new(exact).unwrap(),
        inexact: Horizon::new(inexact).unwrap(),
    }
}

#[test]
fn bounded_caller_retains_a_second_time_refusal() {
    let mut sim = simulation(2, 2);
    let mut checks = InventoryBudget::new(2);
    let contact = plan(0.25, 0.25)
        .execute(&mut sim, policy(), &mut checks)
        .unwrap();
    assert_eq!(
        contact.first.measured.occurrence,
        Occurrence::Delay {
            from: 0.0,
            to: 0.25
        }
    );
    let continuation = contact.continuation.unwrap();
    assert_eq!(
        continuation.exact_inventory,
        contact.first.inventory.is_exact()
    );
    assert!(matches!(continuation.result, Err(HybridError::Time)));
    assert_eq!(sim.state().time(), 0.25);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 1,
            accepted: 1
        }
    );
    assert_eq!(checks.remaining(), 1);
}

#[test]
fn bounded_caller_retains_work_spent_by_a_second_build_refusal() {
    let mut sim = Simulation::new(
        PeriodicTransport::new(16, 1.0, 0.01, 1e100).unwrap(),
        vec![1.0; 16],
        Particle {
            position: 0.25,
            salt_amount: 2.0,
        },
        1,
        DelayBudget {
            attempts: 2,
            accepted: 2,
        },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )
    .unwrap();
    let mut checks = InventoryBudget::new(2);
    let contact = plan(f64::MAX, f64::MAX)
        .execute(&mut sim, policy(), &mut checks)
        .unwrap();
    assert_eq!(
        contact.first.measured.occurrence,
        Occurrence::Delay {
            from: 0.0,
            to: 0.25
        }
    );
    assert!(matches!(
        contact.continuation.unwrap().result,
        Err(HybridError::Numerical(_))
    ));
    assert_eq!(sim.state().time(), 0.25);
    assert_eq!(sim.state().dissolved(), &[1.0; 16]);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 1
        }
    );
    assert_eq!(checks.remaining(), 1);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(sim.remaining_actions(), 1);
}

#[test]
fn bounded_caller_preserves_first_call_refusal_order() {
    let mut sim = simulation(0, 0);
    let initial = sim.state().clone();
    let mut checks = InventoryBudget::new(0);
    let mut request = plan(0.5, 0.75);
    request.first = Horizon::new(-1.0).unwrap();
    let wrong_shape = InventoryPolicy::new(3, 0, 1).unwrap();
    assert!(matches!(
        request.execute(&mut sim, wrong_shape, &mut checks),
        Err(HybridError::InventoryCheck(InventoryError::Shape { .. }))
    ));
    assert!(matches!(
        request.execute(&mut sim, policy(), &mut checks),
        Err(HybridError::Time)
    ));
    assert_eq!(sim.state(), &initial);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 0
        }
    );
    assert_eq!(checks.remaining(), 0);
}

#[test]
fn bounded_caller_uses_both_exact_and_inexact_receipts() {
    for (field, expected_exact) in [
        (vec![1.0; 16], true),
        (
            (0..16)
                .map(|cell| 1.0 + 0.5 * (TAU * cell as f64 / 16.0).cos())
                .collect(),
            false,
        ),
    ] {
        let mut sim = Simulation::new(
            PeriodicTransport::new(16, 1.0, 0.01, 0.0).unwrap(),
            field,
            Particle {
                position: 0.25,
                salt_amount: 2.0,
            },
            1,
            DelayBudget {
                attempts: 2,
                accepted: 2,
            },
            MassTolerance {
                absolute: 1e-12,
                relative: 1e-12,
            },
        )
        .unwrap();
        let mut checks = InventoryBudget::new(2);
        let contact = plan(0.5, 0.75)
            .execute(&mut sim, policy(), &mut checks)
            .unwrap();
        assert_eq!(contact.first.inventory.is_exact(), expected_exact);
        let continuation = contact.continuation.unwrap();
        assert_eq!(continuation.exact_inventory, expected_exact);
        let target = if expected_exact { 0.5 } else { 0.75 };
        assert_eq!(
            continuation.result.unwrap().measured.occurrence,
            Occurrence::Delay {
                from: 0.25,
                to: target
            }
        );
        assert_eq!(sim.state().time(), target);
        assert_eq!(checks.remaining(), 0);
    }
}

fn next_horizon(receipt: &InventoryAcceptance, endpoint: &State) -> f64 {
    let Occurrence::Delay { to, .. } = receipt.measured.occurrence else {
        panic!("expected an ODE arrival");
    };
    assert_eq!(to, endpoint.time());
    to + if endpoint.dissolved()[0] < 1.475 {
        0.5
    } else {
        0.125
    }
}

#[test]
fn actual_endpoint_selects_the_next_ode_segment() {
    let mut sim = simulation(2, 2);
    let initial = sim.state().clone();
    let mut checks = InventoryBudget::new(2);
    let first = sim
        .advance_until_checked(0.25, policy(), &mut checks)
        .unwrap();
    let middle = sim.state().clone();
    let horizon = next_horizon(&first.1, &middle);
    assert_eq!(horizon, 0.75);
    assert!(initial.dissolved()[0] >= 1.475);

    let second = sim
        .advance_until_checked(horizon, policy(), &mut checks)
        .unwrap();
    assert_eq!(first.0, initial);
    assert_eq!(second.0, middle);
    assert_eq!(
        second.1.measured.occurrence,
        Occurrence::Delay {
            from: 0.25,
            to: 0.75
        }
    );

    let rate = 4.0 * 0.01 * 16.0_f64.powi(2) * (PI / 16.0).sin().powi(2);
    for (cell, &actual) in sim.state().dissolved().iter().enumerate() {
        let expected = 1.0 + 0.5 * (-rate * horizon).exp() * (TAU * cell as f64 / 16.0).cos();
        assert!((actual - expected).abs() < 2e-14);
    }
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 0
        }
    );
    assert_eq!(checks.remaining(), 0);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(sim.remaining_actions(), 1);
}

#[test]
fn equal_ode_endpoints_do_not_supply_each_others_checker_credit() {
    let mut cold = simulation(2, 2);
    let mut warm = simulation(2, 2);
    let mut cold_checks = InventoryBudget::new(1);
    let mut warm_checks = InventoryBudget::new(2);
    let first = cold
        .advance_until_checked(0.25, policy(), &mut cold_checks)
        .unwrap();
    let warm_first = warm
        .advance_until_checked(0.25, policy(), &mut warm_checks)
        .unwrap();
    let installed = cold.state().clone();
    assert_eq!(warm.state(), &installed);
    assert!(!DelayObservation::CheckerCredit.read(&first.1, &cold.delay_budget(), &cold_checks));
    assert!(DelayObservation::CheckerCredit.read(
        &warm_first.1,
        &warm.delay_budget(),
        &warm_checks
    ));
    assert!(DelayObservation::DelayAllowances.read(&first.1, &cold.delay_budget(), &cold_checks));
    let horizon = next_horizon(&first.1, &installed);

    assert!(matches!(
        cold.advance_until_checked(horizon, policy(), &mut cold_checks),
        Err(HybridError::InventoryCheck(InventoryError::Work))
    ));
    let (retired, _) = warm
        .advance_until_checked(horizon, policy(), &mut warm_checks)
        .unwrap();
    assert_eq!(retired, installed);
    assert_eq!(cold.state(), &installed);
    assert_eq!(
        cold.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 1
        }
    );
    assert_eq!(
        warm.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 0
        }
    );
    assert_eq!(cold_checks.remaining(), 0);
    assert_eq!(warm_checks.remaining(), 0);
    assert_eq!(
        first.1.measured.occurrence,
        Occurrence::Delay {
            from: 0.0,
            to: 0.25
        }
    );
    assert_eq!(cold.marking(), &[1]);
    assert_eq!(cold.remaining_actions(), 1);
}

#[test]
fn checked_readouts_select_a_literal_from_the_actual_receipt() {
    let mut sim = simulation(2, 2);
    let mut checks = InventoryBudget::new(2);
    let (_, receipt) = sim
        .advance_until_checked(0.25, policy(), &mut checks)
        .unwrap();
    let installed = sim.state().clone();
    let delays = sim.delay_budget();
    let exact = DelayObservation::ExactInventory.read(&receipt, &delays, &checks);
    assert_eq!(
        exact,
        receipt
            .inventory
            .scaled_drift()
            .iter()
            .all(|&word| word == 0)
    );
    assert!(DelayObservation::CheckerCredit.read(&receipt, &delays, &checks));
    assert!(DelayObservation::DelayAllowances.read(&receipt, &delays, &checks));
    assert_eq!(sim.state(), &installed);
    assert_eq!(sim.delay_budget(), delays);
    assert_eq!(checks.remaining(), 1);

    let target = if exact { 0.5 } else { 0.75 };
    let (retired, second) = sim
        .advance_until_checked(target, policy(), &mut checks)
        .unwrap();
    assert_eq!(retired, installed);
    assert_eq!(sim.state().time(), target);
    assert!(!DelayObservation::CheckerCredit.read(&second, &sim.delay_budget(), &checks));
    assert!(!DelayObservation::DelayAllowances.read(&second, &sim.delay_budget(), &checks));
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(sim.remaining_actions(), 1);
}

proptest! {
    #[test]
    fn bounded_caller_stops_from_actual_resource_snapshots(
        attempts in 0_u64..4, accepted in 0_u64..4, checks in 0_u64..4,
    ) {
        let mut sim = simulation(attempts, accepted);
        let initial = sim.state().clone();
        let mut work = InventoryBudget::new(checks);
        let result = plan(0.5, 0.75).execute(&mut sim, policy(), &mut work);
        let completed = attempts.min(accepted).min(checks).min(2);
        let spent_attempts = if completed == 0 && attempts > 0 && accepted > 0 { 1 } else { completed };
        match result {
            Err(error) => {
                prop_assert_eq!(completed, 0);
                if accepted == 0 {
                    prop_assert!(matches!(error, HybridError::Delays));
                } else if attempts == 0 {
                    prop_assert!(matches!(error, HybridError::Attempts));
                } else {
                    prop_assert!(matches!(error, HybridError::InventoryCheck(InventoryError::Work)));
                }
                prop_assert_eq!(sim.state(), &initial);
            }
            Ok(contact) => {
                prop_assert!(completed > 0);
                match contact.continuation {
                    None => {
                        prop_assert_eq!(completed, 1);
                        prop_assert_eq!(sim.state().time(), 0.25);
                    }
                    Some(next) => {
                        prop_assert_eq!(completed, 2);
                        prop_assert!(next.result.is_ok());
                        prop_assert_eq!(next.exact_inventory, contact.first.inventory.is_exact());
                        prop_assert_eq!(sim.state().time(), if next.exact_inventory { 0.5 } else { 0.75 });
                    }
                }
            }
        }
        prop_assert_eq!(sim.delay_budget(), DelayBudget { attempts: attempts - spent_attempts, accepted: accepted - completed });
        prop_assert_eq!(work.remaining(), checks - completed);
        prop_assert_eq!(sim.marking(), &[1]);
        prop_assert_eq!(sim.remaining_actions(), 1);
    }

    #[test]
    fn finite_checked_histories_respect_each_resource_bound(
        attempts in 0_u64..7, accepted in 0_u64..7, checks in 0_u64..7,
        requested in 0_u64..7,
    ) {
        let mut sim = simulation(attempts, accepted);
        let mut work = InventoryBudget::new(checks);
        let completed = requested.min(attempts).min(accepted).min(checks);
        let mut horizon = 0.25;
        for _ in 0..completed {
            let source = sim.state().clone();
            let (retired, receipt) = sim.advance_until_checked(horizon, policy(), &mut work).unwrap();
            prop_assert_eq!(retired, source);
            horizon = next_horizon(&receipt, sim.state());
        }
        let installed = sim.state().clone();
        let mut spent_attempts = completed;
        if completed < requested {
            let result = sim.advance_until_checked(horizon, policy(), &mut work);
            if accepted == completed {
                prop_assert!(matches!(result, Err(HybridError::Delays)));
            } else if attempts == completed {
                prop_assert!(matches!(result, Err(HybridError::Attempts)));
            } else {
                prop_assert!(matches!(result, Err(HybridError::InventoryCheck(InventoryError::Work))));
                spent_attempts += 1;
            }
        }
        prop_assert_eq!(sim.state(), &installed);
        prop_assert_eq!(sim.delay_budget(), DelayBudget {
            attempts: attempts - spent_attempts, accepted: accepted - completed,
        });
        prop_assert_eq!(work.remaining(), checks - completed);
        prop_assert_eq!(work.has_credit(), checks > completed);
        prop_assert_eq!(sim.delay_budget().has_allowances(),
            accepted > completed && attempts > spent_attempts);
        prop_assert_eq!(sim.marking(), &[1]);
        prop_assert_eq!(sim.remaining_actions(), 1);
    }
}
