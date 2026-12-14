use std::f64::consts::TAU;

use navier::{
    hybrid::{
        DelayBudget, DelayObservation, Horizon, HybridError, InventoryAcceptance, MassTolerance,
        Particle, Simulation,
        program::{
            AdmissionError, Fuel, Instruction, MAX_INSTRUCTIONS, Next, Owner, Program, Target,
            Termination,
        },
    },
    inventory::{InventoryBudget, InventoryError, InventoryPolicy},
    periodic::PeriodicTransport,
};
use proptest::prelude::*;

fn simulation(smooth: bool, velocity: f64, attempts: u64, accepted: u64) -> Simulation {
    Simulation::new(
        PeriodicTransport::new(16, 1.0, 0.01, velocity).unwrap(),
        (0..16)
            .map(|cell| {
                if smooth {
                    1.0 + 0.5 * (TAU * cell as f64 / 16.0).cos()
                } else {
                    1.0
                }
            })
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

fn instruction(time: f64, next: Next) -> Instruction {
    Instruction {
        horizon: Horizon::new(time).unwrap(),
        next,
    }
}

fn sequence(times: &[f64]) -> Program {
    Program::new(
        &times
            .iter()
            .enumerate()
            .map(|(index, &time)| {
                instruction(
                    time,
                    Next::Always(if index + 1 == times.len() {
                        Target::Stop
                    } else {
                        Target::Instruction(index + 1)
                    }),
                )
            })
            .collect::<Vec<_>>(),
    )
    .unwrap()
}

fn same_receipt(actual: &InventoryAcceptance, expected: &InventoryAcceptance) {
    assert_eq!(actual.inventory, expected.inventory);
    assert_eq!(actual.measured.occurrence, expected.measured.occurrence);
    assert_eq!(
        actual.measured.total_salt.to_bits(),
        expected.measured.total_salt.to_bits()
    );
    assert_eq!(
        actual.measured.mass_error.to_bits(),
        expected.measured.mass_error.to_bits()
    );
    assert_eq!(
        actual.measured.minimum_dissolved.to_bits(),
        expected.measured.minimum_dissolved.to_bits()
    );
}

#[test]
fn source_admission_checks_unreachable_edges_and_owns_literals() {
    let mut source = [
        instruction(0.25, Next::Always(Target::Stop)),
        instruction(0.5, Next::Always(Target::Instruction(1))),
    ];
    assert!(matches!(
        Program::new(&source),
        Err(AdmissionError::Target {
            instruction: 1,
            target: 1
        })
    ));
    source[1].next = Next::Always(Target::Stop);
    let program = Program::new(&source).unwrap();
    source[0].horizon = Horizon::new(-1.0).unwrap();
    assert_eq!(source[0].horizon.value(), -1.0);
    let mut sim = simulation(false, 0.0, 1, 1);
    let run = program
        .execute(
            &mut sim,
            policy(),
            &mut InventoryBudget::new(1),
            &mut Fuel::new(1),
            || false,
        )
        .unwrap();
    assert!(matches!(run.termination, Termination::Completed(())));
    assert_eq!(sim.state().time(), 0.25);
    let largest = vec![instruction(1.0, Next::Always(Target::Stop)); MAX_INSTRUCTIONS];
    assert!(Program::new(&largest).is_ok());
    let oversized =
        vec![instruction(1.0, Next::Always(Target::Instruction(usize::MAX))); MAX_INSTRUCTIONS + 1];
    assert!(matches!(
        Program::new(&oversized),
        Err(AdmissionError::Size { .. })
    ));
}

#[test]
fn empty_and_terminal_sources_do_not_consult_another_boundary() {
    let mut sim = simulation(false, 0.0, 1, 1);
    let mut checks = InventoryBudget::new(1);
    let run = sequence(&[])
        .execute(&mut sim, policy(), &mut checks, &mut Fuel::new(0), || {
            panic!("empty source")
        })
        .unwrap();
    assert!(run.steps.is_empty());
    assert!(matches!(run.termination, Termination::Completed(())));
    let mut calls = 0;
    let run = sequence(&[0.25])
        .execute(&mut sim, policy(), &mut checks, &mut Fuel::new(1), || {
            calls += 1;
            assert_eq!(calls, 1);
            false
        })
        .unwrap();
    assert!(matches!(run.termination, Termination::Completed(())));
}

#[test]
fn cancellation_and_fuel_retain_prefix_without_charging_the_next_call() {
    for completed in 0..3 {
        for cancellation in [false, true] {
            let mut sim = simulation(false, 0.0, 3, 3);
            let mut checks = InventoryBudget::new(3);
            let mut fuel = Fuel::new(if cancellation { 3 } else { completed });
            let mut boundaries = 0;
            let run = sequence(&[0.25, 0.5, 0.75])
                .execute(&mut sim, policy(), &mut checks, &mut fuel, || {
                    let stop = cancellation && boundaries == completed;
                    boundaries += 1;
                    stop
                })
                .unwrap();
            assert_eq!(run.steps.len(), completed);
            if cancellation {
                assert!(
                    matches!(run.termination, Termination::Cancelled { next } if next == completed)
                );
                assert_eq!(fuel.remaining(), 3 - completed);
            } else {
                assert!(
                    matches!(run.termination, Termination::FuelExhausted { next } if next == completed)
                );
                assert_eq!(fuel.remaining(), 0);
            }
            assert_eq!(sim.state().time(), completed as f64 * 0.25);
            assert_eq!(
                sim.delay_budget(),
                DelayBudget {
                    attempts: 3 - completed as u64,
                    accepted: 3 - completed as u64
                }
            );
            assert_eq!(checks.remaining(), 3 - completed as u64);
            assert_eq!(sim.marking(), &[1]);
            assert_eq!(sim.remaining_actions(), 1);
        }
    }
    let mut sim = simulation(false, 0.0, 0, 0);
    let initial = sim.state().clone();
    let mut fuel = Fuel::new(0);
    let mut boundaries = 0;
    let run = sequence(&[-1.0])
        .execute(
            &mut sim,
            policy(),
            &mut InventoryBudget::new(0),
            &mut fuel,
            || {
                boundaries += 1;
                true
            },
        )
        .unwrap();
    assert!(matches!(
        run.termination,
        Termination::Cancelled { next: 0 }
    ));
    assert_eq!(boundaries, 1);
    assert_eq!(fuel.remaining(), 0);
    assert_eq!(sim.state(), &initial);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 0
        }
    );
}

#[test]
fn first_refusal_preserves_public_priority_and_consumes_only_reached_work() {
    for (wrong_shape, time, attempts, accepted, checks, expected) in [
        (true, -1.0, 0, 0, 0, "shape"),
        (false, -1.0, 0, 0, 0, "time"),
        (false, 0.25, 0, 0, 0, "delays"),
        (false, 0.25, 0, 1, 0, "attempts"),
        (false, 0.25, 1, 1, 0, "checks"),
    ] {
        let mut sim = simulation(false, 0.0, attempts, accepted);
        let initial = sim.state().clone();
        let mut checks = InventoryBudget::new(checks);
        let mut fuel = Fuel::new(2);
        let policy = if wrong_shape {
            InventoryPolicy::new(3, 0, 1).unwrap()
        } else {
            policy()
        };
        let run = sequence(&[time, 1.0])
            .execute(&mut sim, policy, &mut checks, &mut fuel, || false)
            .unwrap();
        let Termination::Refused {
            instruction: 0,
            error,
        } = run.termination
        else {
            panic!("first refusal")
        };
        let actual = match error {
            HybridError::InventoryCheck(InventoryError::Shape { .. }) => "shape",
            HybridError::Time => "time",
            HybridError::Delays => "delays",
            HybridError::Attempts => "attempts",
            HybridError::InventoryCheck(InventoryError::Work) => "checks",
            error => panic!("unexpected refusal {error:?}"),
        };
        assert_eq!(actual, expected);
        assert_eq!(sim.state(), &initial);
        assert_eq!(
            sim.delay_budget(),
            DelayBudget {
                attempts: attempts - u64::from(expected == "checks"),
                accepted
            }
        );
        assert_eq!(checks.remaining(), 0);
        assert_eq!(fuel.remaining(), 1);
        assert!(run.steps.is_empty());
    }
}

#[test]
fn later_provider_refusal_keeps_the_first_receipt_and_attempt_debit() {
    let mut sim = simulation(false, 1e100, 2, 2);
    let mut checks = InventoryBudget::new(2);
    let mut fuel = Fuel::new(2);
    let run = sequence(&[0.25, f64::MAX])
        .execute(&mut sim, policy(), &mut checks, &mut fuel, || false)
        .unwrap();
    assert_eq!(run.steps.len(), 1);
    assert!(matches!(
        run.termination,
        Termination::Refused {
            instruction: 1,
            error: HybridError::Numerical(_)
        }
    ));
    assert_eq!(sim.state().time(), 0.25);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 1
        }
    );
    assert_eq!(checks.remaining(), 1);
    assert_eq!(fuel.remaining(), 0);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(sim.remaining_actions(), 1);
}

#[test]
fn later_checker_and_time_refusals_retain_every_committed_receipt() {
    for checker_refusal in [false, true] {
        let mut sim = simulation(false, 0.0, 3, 3);
        let mut checks = InventoryBudget::new(2);
        let mut fuel = Fuel::new(4);
        let final_time = if checker_refusal { 0.75 } else { 0.5 };
        let run = sequence(&[0.25, 0.5, final_time])
            .execute(&mut sim, policy(), &mut checks, &mut fuel, || false)
            .unwrap();
        assert_eq!(run.steps.len(), 2);
        let Termination::Refused {
            instruction: 2,
            error,
        } = run.termination
        else {
            panic!("third refusal")
        };
        if checker_refusal {
            assert!(matches!(
                error,
                HybridError::InventoryCheck(InventoryError::Work)
            ));
        } else {
            assert!(matches!(error, HybridError::Time));
        }
        assert_eq!(sim.state().time(), 0.5);
        assert_eq!(
            sim.delay_budget(),
            DelayBudget {
                attempts: u64::from(!checker_refusal),
                accepted: 1
            }
        );
        assert_eq!(checks.remaining(), 0);
        assert_eq!(fuel.remaining(), 1);
    }
}

#[test]
fn maximum_source_bounds_execution_even_with_machine_maximum_fuel() {
    let times: Vec<_> = (1..=MAX_INSTRUCTIONS)
        .map(|index| index as f64 * 0.25)
        .collect();
    let program = sequence(&times);
    let mut sim = simulation(false, 0.0, MAX_INSTRUCTIONS as u64, MAX_INSTRUCTIONS as u64);
    let mut checks = InventoryBudget::new(MAX_INSTRUCTIONS as u64);
    let mut fuel = Fuel::new(usize::MAX);
    let run = program
        .execute(&mut sim, policy(), &mut checks, &mut fuel, || false)
        .unwrap();
    assert!(matches!(run.termination, Termination::Completed(())));
    assert_eq!(run.steps.len(), MAX_INSTRUCTIONS);
    assert_eq!(sim.state().time(), *times.last().unwrap());
    assert_eq!(fuel.remaining(), usize::MAX - MAX_INSTRUCTIONS);
    assert_eq!(checks.remaining(), 0);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 0
        }
    );
    let again = program
        .execute(&mut sim, policy(), &mut checks, &mut fuel, || false)
        .unwrap();
    assert!(matches!(
        again.termination,
        Termination::Refused {
            instruction: 0,
            error: HybridError::Time
        }
    ));
    assert!(again.steps.is_empty());
    assert_eq!(fuel.remaining(), usize::MAX - MAX_INSTRUCTIONS - 1);
}

#[test]
fn actual_inventory_readout_selects_both_branches_under_a_positive_tolerance() {
    let program = Program::new(&[
        instruction(
            0.25,
            Next::Observe {
                observation: DelayObservation::ExactInventory,
                when_true: Target::Instruction(1),
                when_false: Target::Instruction(2),
            },
        ),
        instruction(0.5, Next::Always(Target::Stop)),
        instruction(0.75, Next::Always(Target::Stop)),
    ])
    .unwrap();
    let mut seen = [false; 2];
    for smooth in [false, true] {
        let mut sim = simulation(smooth, 0.0, 2, 2);
        let run = program
            .execute(
                &mut sim,
                policy(),
                &mut InventoryBudget::new(2),
                &mut Fuel::new(2),
                || false,
            )
            .unwrap();
        assert!(matches!(run.termination, Termination::Completed(())));
        let value = run.steps[0].readout.unwrap().value;
        assert_eq!(value, run.steps[0].receipt.inventory.is_exact());
        seen[usize::from(value)] = true;
        assert_eq!(run.steps[1].instruction, if value { 1 } else { 2 });
        assert_eq!(sim.state().time(), if value { 0.5 } else { 0.75 });
    }
    assert_eq!(seen, [true, true]);
}

#[test]
fn same_physical_endpoint_with_different_checker_credit_selects_or_stops() {
    let program = Program::new(&[
        instruction(
            0.25,
            Next::Observe {
                observation: DelayObservation::CheckerCredit,
                when_true: Target::Instruction(1),
                when_false: Target::Stop,
            },
        ),
        instruction(0.5, Next::Always(Target::Stop)),
    ])
    .unwrap();
    let mut receipts = Vec::new();
    for credit in [1, 2] {
        let mut sim = simulation(false, 0.0, 2, 2);
        let mut checks = InventoryBudget::new(credit);
        let mut fuel = Fuel::new(2);
        let run = program
            .execute(&mut sim, policy(), &mut checks, &mut fuel, || false)
            .unwrap();
        assert!(matches!(run.termination, Termination::Completed(())));
        assert_eq!(run.steps.len(), credit as usize);
        assert_eq!(run.steps[0].readout.unwrap().value, credit == 2);
        assert_eq!(sim.state().dissolved(), &[1.0; 16]);
        assert_eq!(sim.state().time(), 0.25 * credit as f64);
        receipts.push(run.steps[0].receipt);
    }
    same_receipt(&receipts[0], &receipts[1]);
}

proptest! {
    #[test]
    fn admission_requires_every_edge_to_be_forward_and_in_bounds(
        length in 1usize..270, chosen in 0usize..270,
        target in 0usize..270, true_branch in any::<bool>(),
    ) {
        let mut source = vec![instruction(1.0, Next::Always(Target::Stop)); length];
        let index = chosen % length;
        source[index].next = Next::Observe {
            observation: DelayObservation::ExactInventory,
            when_true: if true_branch { Target::Instruction(target) } else { Target::Stop },
            when_false: if true_branch { Target::Stop } else { Target::Instruction(target) },
        };
        let valid = length <= MAX_INSTRUCTIONS && target > index && target < length;
        prop_assert_eq!(Program::new(&source).is_ok(), valid);
    }

    #[test]
    fn finite_paths_match_direct_calls_and_preserve_the_petri_frame(
        nodes in prop::collection::vec((0u8..3, any::<bool>(), any::<bool>(), 0usize..30, 0usize..30, 0u8..8), 1..30),
        attempts in 0u64..32, accepted in 0u64..32, credits in 0u64..32,
        fuel_limit in 0usize..32, cancel_at in 0usize..32, smooth in any::<bool>(), released in any::<bool>(),
    ) {
        let source: Vec<_> = nodes.iter().enumerate().map(|(index, &(obs, stop_yes, stop_no, yes, no, time))| {
            let target = |stop, offset| if stop || index + 1 == nodes.len() { Target::Stop } else { Target::Instruction(index + 1 + offset % (nodes.len() - index - 1)) };
            instruction(f64::from(time) * 0.25, Next::Observe {
                observation: match obs { 0 => DelayObservation::ExactInventory, 1 => DelayObservation::CheckerCredit, _ => DelayObservation::DelayAllowances },
                when_true: target(stop_yes, yes), when_false: target(stop_no, no),
            })
        }).collect();
        let program = Program::new(&source).unwrap();
        let mut actual = simulation(smooth, 0.0, attempts, accepted);
        let mut expected = simulation(smooth, 0.0, attempts, accepted);
        if released {
            actual.prepare_release().unwrap().commit();
            expected.prepare_release().unwrap().commit();
        }
        let mut actual_checks = InventoryBudget::new(credits);
        let mut expected_checks = InventoryBudget::new(credits);
        let mut fuel = Fuel::new(fuel_limit);
        let mut boundaries = 0;
        let run = program.execute(&mut actual, policy(), &mut actual_checks, &mut fuel, || {
            let cancel = boundaries == cancel_at;
            boundaries += 1;
            cancel
        }).unwrap();
        let mut indices = Vec::new();
        let mut current = Some(0);
        let mut calls = 0;
        let expected_termination = loop {
            let Some(index) = current else { break Termination::Completed(()) };
            if calls == cancel_at { break Termination::Cancelled { next: index }; }
            if calls == fuel_limit { break Termination::FuelExhausted { next: index }; }
            calls += 1;
            let receipt = match expected.advance_until_checked(source[index].horizon.value(), policy(), &mut expected_checks) {
                Ok((_, receipt)) => receipt,
                Err(error) => break Termination::Refused { instruction: index, error },
            };
            let step = &run.steps[indices.len()];
            same_receipt(&step.receipt, &receipt);
            indices.push(index);
            let Next::Observe { observation, when_true, when_false } = source[index].next else { unreachable!() };
            let value = match observation {
                DelayObservation::ExactInventory => receipt.inventory.is_exact(),
                DelayObservation::CheckerCredit => expected_checks.remaining() != 0,
                DelayObservation::DelayAllowances => expected.delay_budget().attempts != 0 && expected.delay_budget().accepted != 0,
            };
            prop_assert_eq!(step.readout.unwrap().value, value);
            prop_assert_eq!(step.readout.unwrap().observation, observation);
            current = match if value { when_true } else { when_false } { Target::Stop => None, Target::Instruction(next) => Some(next) };
        };
        prop_assert_eq!(format!("{:?}", run.termination), format!("{expected_termination:?}"));
        prop_assert_eq!(run.steps.iter().map(|step| step.instruction).collect::<Vec<_>>(), indices);
        prop_assert_eq!(actual.state(), expected.state());
        prop_assert_eq!(actual.delay_budget(), expected.delay_budget());
        prop_assert_eq!(actual_checks.remaining(), expected_checks.remaining());
        prop_assert_eq!(fuel.remaining(), fuel_limit - calls);
        prop_assert_eq!(actual.marking(), if released { &[0] } else { &[1] });
        prop_assert_eq!(actual.remaining_actions(), u64::from(!released));
    }
}

#[test]
fn completed_receiver_uses_the_returned_owner_and_credits_once() {
    let owner = Owner {
        simulation: simulation(false, 0.0, 4, 4),
        checks: InventoryBudget::new(4),
        fuel: Fuel::new(4),
    };
    let token = String::from("receiver consumed");
    let mut boundaries = 0;
    let dispatch = sequence(&[0.25, 0.5]).execute_then(
        owner,
        policy(),
        || {
            boundaries += 1;
            assert!(boundaries <= 2);
            false
        },
        |mut owner, steps| {
            assert_eq!(owner.simulation.state().time(), 0.5);
            assert_eq!(
                owner.simulation.delay_budget(),
                DelayBudget {
                    attempts: 2,
                    accepted: 2
                }
            );
            assert_eq!(owner.checks.remaining(), 2);
            assert_eq!(owner.fuel.remaining(), 2);
            assert_eq!(
                steps.iter().map(|s| s.instruction).collect::<Vec<_>>(),
                [0, 1]
            );
            let last = steps[1].receipt;
            let next = sequence(&[0.75])
                .execute(
                    &mut owner.simulation,
                    policy(),
                    &mut owner.checks,
                    &mut owner.fuel,
                    || false,
                )
                .unwrap();
            assert!(matches!(next.termination, Termination::Completed(())));
            owner.simulation.prepare_release().unwrap().commit();
            ((token, last), owner)
        },
    );
    let run = dispatch.execution.unwrap();
    let Termination::Completed((token, last)) = run.termination else {
        panic!("receiver not called")
    };
    assert_eq!(token, "receiver consumed");
    same_receipt(&last, &run.steps[1].receipt);
    assert_eq!(run.steps.len(), 2);
    assert_eq!(boundaries, 2);
    let Owner {
        simulation: sim,
        checks,
        fuel,
    } = dispatch.owner;
    assert_eq!(sim.state().time(), 0.75);
    assert_eq!(checks.remaining(), 1);
    assert_eq!(fuel.remaining(), 1);
    assert_eq!(sim.remaining_actions(), 0);
    assert_eq!(sim.marking(), &[0]);
}

#[test]
fn stopped_programs_never_invoke_the_receiver() {
    for prefix in 0..2 {
        for stop in ["cancelled", "exhausted", "refused"] {
            let owner = Owner {
                simulation: simulation(false, 0.0, prefix as u64, prefix as u64),
                checks: InventoryBudget::new(2),
                fuel: Fuel::new(if stop == "exhausted" { prefix } else { 2 }),
            };
            let mut boundaries = 0;
            let dispatch = sequence(&[0.25, 0.5]).execute_then(
                owner,
                policy(),
                || {
                    let cancelled = stop == "cancelled" && boundaries == prefix;
                    boundaries += 1;
                    cancelled
                },
                |_, _| -> ((), Owner) { panic!("stopped program dispatched its receiver") },
            );
            let run = dispatch.execution.unwrap();
            match (stop, run.termination) {
                ("cancelled", Termination::Cancelled { next })
                | ("exhausted", Termination::FuelExhausted { next }) => assert_eq!(next, prefix),
                ("refused", Termination::Refused { instruction, .. }) => {
                    assert_eq!(instruction, prefix)
                }
                _ => panic!("wrong stop reason"),
            }
            assert_eq!(run.steps.len(), prefix);
            let Owner {
                simulation: sim,
                checks,
                fuel,
            } = dispatch.owner;
            assert_eq!(sim.state().time(), prefix as f64 * 0.25);
            assert_eq!(sim.marking(), &[1]);
            assert_eq!(sim.remaining_actions(), 1);
            assert_eq!(checks.remaining(), 2 - prefix as u64);
            assert_eq!(
                fuel.remaining(),
                match stop {
                    "exhausted" => 0,
                    "refused" => 1 - prefix,
                    _ => 2 - prefix,
                }
            );
        }
    }
}

#[test]
fn empty_program_dispatches_without_fuel_or_a_cancellation_check() {
    let owner = Owner {
        simulation: simulation(false, 0.0, 0, 0),
        checks: InventoryBudget::new(0),
        fuel: Fuel::new(0),
    };
    let dispatch = sequence(&[]).execute_then(
        owner,
        policy(),
        || panic!("empty program consulted cancellation"),
        |mut owner, steps| {
            assert!(steps.is_empty());
            assert_eq!(owner.checks.remaining(), 0);
            assert_eq!(owner.fuel.remaining(), 0);
            let release = owner.simulation.prepare_release().unwrap().commit().1;
            (release, owner)
        },
    );
    let run = dispatch.execution.unwrap();
    assert!(matches!(run.termination, Termination::Completed(_)));
    assert!(run.steps.is_empty());
    assert_eq!(dispatch.owner.simulation.remaining_actions(), 0);
}

#[test]
fn receiver_failure_retains_completed_sender_evidence() {
    let mut owner = Owner {
        simulation: simulation(false, 0.0, 1, 1),
        checks: InventoryBudget::new(1),
        fuel: Fuel::new(1),
    };
    owner.simulation.prepare_release().unwrap().commit();
    let dispatch = sequence(&[0.25]).execute_then(
        owner,
        policy(),
        || false,
        |mut owner, _| {
            let release = owner
                .simulation
                .prepare_release()
                .map(|prepared| prepared.commit().1);
            (release, owner)
        },
    );
    let run = dispatch.execution.unwrap();
    assert!(matches!(run.termination, Termination::Completed(Err(_))));
    assert_eq!(run.steps.len(), 1);
    let Owner {
        simulation: sim,
        checks,
        fuel,
    } = dispatch.owner;
    assert_eq!(sim.state().time(), 0.25);
    assert_eq!(checks.remaining(), 0);
    assert_eq!(fuel.remaining(), 0);
    assert_eq!(sim.marking(), &[0]);
    assert_eq!(sim.remaining_actions(), 0);
}
