use minerva::metis::PetriSelectionError;
use navier::{
    hybrid::{DelayBudget, HybridError, MassTolerance, Occurrence, Particle, Simulation},
    inventory::{InventoryBudget, InventoryError, InventoryPolicy, InventorySide},
    periodic::PeriodicTransport,
};

fn simulation(actions: u64, attempts: u64, accepted: u64) -> Simulation {
    Simulation::new(
        PeriodicTransport::new(16, 1.0, 0.01, 0.2).unwrap(),
        vec![1.0; 16],
        Particle {
            position: 0.97,
            salt_amount: 2.0,
        },
        actions,
        DelayBudget { attempts, accepted },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )
    .unwrap()
}

#[test]
fn state_shape_refusal_precedes_measured_negative_value_refusal() {
    for actual in [2, 4] {
        let result = Simulation::new(
            PeriodicTransport::new(3, 1.0, 0.01, 0.0).unwrap(),
            vec![-1.0; actual],
            Particle {
                position: 0.5,
                salt_amount: 10.0,
            },
            1,
            DelayBudget {
                attempts: 1,
                accepted: 1,
            },
            MassTolerance {
                absolute: 0.0,
                relative: 0.0,
            },
        );
        assert!(matches!(
            result,
            Err(HybridError::Numerical(navier::NumericalError::Shape {
                expected: 3,
                actual: received,
            })) if received == actual
        ));
    }
}

#[test]
fn constructor_preserves_initial_state_and_budgets() {
    for (cells, actions) in [(3, 0), (16, 4), (65, 4)] {
        let mut dissolved = vec![-0.0_f64, 0.25, 1.5];
        dissolved.resize(cells, 0.0);
        let dissolved_bits: Vec<_> = dissolved.iter().map(|value| value.to_bits()).collect();
        let particle = Particle {
            position: -0.0,
            salt_amount: 0.5,
        };
        let budget = DelayBudget {
            attempts: 7,
            accepted: 3,
        };
        let sim = Simulation::new(
            PeriodicTransport::new(cells, 1.0, 0.0, 0.0).unwrap(),
            dissolved,
            particle,
            actions,
            budget,
            MassTolerance {
                absolute: 0.0,
                relative: 0.0,
            },
        )
        .unwrap();

        assert_eq!(sim.state().time().to_bits(), 0.0_f64.to_bits());
        assert_eq!(sim.state().dissolved().len(), cells);
        assert_eq!(
            sim.state()
                .dissolved()
                .iter()
                .map(|value| value.to_bits())
                .collect::<Vec<_>>(),
            dissolved_bits
        );
        let stored_particle = sim.state().particle().unwrap();
        assert_eq!(
            stored_particle.position.to_bits(),
            particle.position.to_bits()
        );
        assert_eq!(
            stored_particle.salt_amount.to_bits(),
            particle.salt_amount.to_bits()
        );
        assert_eq!(sim.remaining_actions(), actions);
        assert_eq!(sim.delay_budget(), budget);
        assert_eq!(sim.marking(), &[1]);
    }
}

#[test]
fn constructor_checks_particle_position_before_later_inputs() {
    let result = Simulation::new(
        PeriodicTransport::new(3, 1.0, 0.0, 0.0).unwrap(),
        vec![],
        Particle {
            position: f64::NAN,
            salt_amount: 0.0,
        },
        1,
        DelayBudget {
            attempts: 1,
            accepted: 1,
        },
        MassTolerance {
            absolute: f64::INFINITY,
            relative: 0.0,
        },
    );
    assert!(matches!(
        result,
        Err(HybridError::Numerical(navier::NumericalError::Parameter(
            "particle position in [0,L)"
        )))
    ));
}

#[test]
fn constructor_checks_particle_amount_before_tolerance() {
    let result = Simulation::new(
        PeriodicTransport::new(3, 1.0, 0.0, 0.0).unwrap(),
        vec![-1.0; 3],
        Particle {
            position: 0.0,
            salt_amount: f64::INFINITY,
        },
        1,
        DelayBudget {
            attempts: 1,
            accepted: 1,
        },
        MassTolerance {
            absolute: f64::NAN,
            relative: 0.0,
        },
    );
    assert!(matches!(
        result,
        Err(HybridError::Numerical(navier::NumericalError::Parameter(
            "particle salt amount"
        )))
    ));
}

#[test]
fn constructor_checks_finite_tolerance_before_initial_inventory() {
    let result = Simulation::new(
        PeriodicTransport::new(3, 1.0, 0.0, 0.0).unwrap(),
        vec![-1.0; 3],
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
            absolute: 0.0,
            relative: f64::INFINITY,
        },
    );
    assert!(matches!(
        result,
        Err(HybridError::Numerical(navier::NumericalError::Parameter(
            "mass tolerance"
        )))
    ));
}

#[test]
fn constructor_checks_initial_inventory_before_state_shape() {
    let result = Simulation::new(
        PeriodicTransport::new(3, 1.0, 0.0, 0.0).unwrap(),
        vec![-1.0],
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
            absolute: 0.0,
            relative: 0.0,
        },
    );
    assert!(matches!(
        result,
        Err(HybridError::Numerical(navier::NumericalError::Parameter(
            "initial inventory"
        )))
    ));
}

#[test]
fn constructor_checks_measured_values_after_shape_admission() {
    let result = Simulation::new(
        PeriodicTransport::new(3, 1.0, 0.0, 0.0).unwrap(),
        vec![1.0, -0.5, 1.0],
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
            absolute: 0.0,
            relative: 0.0,
        },
    );
    assert!(matches!(
        result,
        Err(HybridError::Numerical(navier::NumericalError::Negative {
            cell: 1,
            value: -0.5,
        }))
    ));
}

#[test]
fn advancement_returns_the_same_candidate_and_keeps_acceptance_grades_distinct() {
    let mut measured = simulation(1, 3, 2);
    let mut checked = simulation(1, 3, 2);
    let source = measured.state().clone();
    let pending = measured.prepare_until(0.5).unwrap();
    let candidate = pending.candidate().clone();
    drop(pending);
    let (retired, receipt) = measured.advance_until(0.5).unwrap();
    assert_eq!(retired, source);
    assert_eq!(*measured.state(), candidate);
    assert_eq!(receipt.occurrence, Occurrence::Delay { from: 0.0, to: 0.5 });
    assert_eq!(receipt.total_salt, candidate.total_salt());
    assert_eq!(
        measured.delay_budget(),
        DelayBudget {
            attempts: 1,
            accepted: 1
        }
    );

    let policy = InventoryPolicy::new(16, 1, 1_000_000_000).unwrap();
    let mut work = InventoryBudget::new(2);
    let (retired, receipt) = checked
        .advance_until_checked(0.5, policy, &mut work)
        .unwrap();
    assert_eq!(retired, source);
    assert_eq!(*checked.state(), candidate);
    assert_eq!(
        receipt.measured.occurrence,
        Occurrence::Delay { from: 0.0, to: 0.5 }
    );
    assert_eq!(receipt.measured.total_salt, candidate.total_salt());
    assert_eq!(work.remaining(), 1);
    assert_eq!(
        receipt.inventory,
        policy
            .check(source.dissolved(), candidate.dissolved(), &mut work)
            .unwrap()
    );
    assert_eq!(
        checked.delay_budget(),
        DelayBudget {
            attempts: 2,
            accepted: 1
        }
    );
    assert_eq!(checked.remaining_actions(), 1);
    assert_eq!(checked.marking(), &[1]);
}

#[test]
fn measured_release_can_hide_an_absorbed_packet() {
    let dissolved = vec![2.0_f64.powi(54); 3];
    let mut sim = Simulation::new(
        PeriodicTransport::new(3, 3.0, 0.0, 0.0).unwrap(),
        dissolved.clone(),
        Particle {
            position: 0.0,
            salt_amount: 1.0,
        },
        1,
        DelayBudget {
            attempts: 0,
            accepted: 0,
        },
        MassTolerance {
            absolute: 0.0,
            relative: 0.0,
        },
    )
    .unwrap();

    let (retired, receipt) = sim.prepare_release().unwrap().commit();
    assert_eq!(retired.particle().unwrap().salt_amount, 1.0);
    assert!(sim.state().particle().is_none());
    // Adding the unit packet is absorbed; the exact reset residual is one.
    assert_eq!(sim.state().dissolved(), dissolved);
    assert_eq!(receipt.mass_error, 0.0);
    assert_eq!(sim.remaining_actions(), 0);
}

#[test]
fn release_inventory_refusal_preserves_both_owners_for_retry() {
    let mut sim = Simulation::new(
        PeriodicTransport::new(3, 3.0, 0.0, 0.0).unwrap(),
        vec![1e16, 0.0, 0.0],
        Particle {
            position: 0.5,
            salt_amount: 2.0,
        },
        1,
        DelayBudget {
            attempts: 0,
            accepted: 0,
        },
        MassTolerance {
            absolute: 0.0,
            relative: 0.0,
        },
    )
    .unwrap();
    let source = sim.state().clone();
    for _ in 0..2 {
        assert!(matches!(
            sim.prepare_release(),
            Err(HybridError::Inventory {
                error: 2.0,
                allowed: 0.0
            })
        ));
        assert_eq!(*sim.state(), source);
        assert_eq!(sim.marking(), &[1]);
        assert_eq!(sim.remaining_actions(), 1);
    }
}

#[test]
fn all_delay_paths_validate_time_before_empty_allowances() {
    for mode in 0..4 {
        let mut sim = simulation(1, 0, 0);
        let source = sim.state().clone();
        let policy = InventoryPolicy::new(16, 0, 1).unwrap();
        let mut work = InventoryBudget::new(0);
        for target in [
            0.0,
            -0.0,
            -f64::from_bits(1),
            -1.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            f64::from_bits(0xfff0_0000_0000_0001),
            f64::from_bits(1),
            1.0,
            f64::MAX,
        ] {
            let result = match mode {
                0 => sim.prepare_until(target).map(|_| ()),
                1 => sim.advance_until(target).map(|_| ()),
                2 => sim
                    .prepare_until_checked(target, policy, &mut work)
                    .map(|_| ()),
                _ => sim
                    .advance_until_checked(target, policy, &mut work)
                    .map(|_| ()),
            };
            if target.is_finite() && target > 0.0 {
                assert!(matches!(result, Err(HybridError::Delays)));
            } else {
                assert!(matches!(result, Err(HybridError::Time)));
            }
            assert_eq!(*sim.state(), source);
            assert_eq!(
                sim.delay_budget(),
                DelayBudget {
                    attempts: 0,
                    accepted: 0
                }
            );
            assert_eq!(work.remaining(), 0);
            assert_eq!(sim.remaining_actions(), 1);
            assert_eq!(sim.marking(), &[1]);
        }
    }
}

#[test]
fn advancement_refusal_preserves_preflight_order_and_spent_work() {
    let mut sim = simulation(1, 0, 0);
    let source = sim.state().clone();
    let policy = InventoryPolicy::new(16, 0, 1).unwrap();
    let wrong_shape = InventoryPolicy::new(15, 0, 1).unwrap();
    let mut work = InventoryBudget::new(0);
    assert!(matches!(
        sim.advance_until_checked(f64::NAN, wrong_shape, &mut work),
        Err(HybridError::InventoryCheck(InventoryError::Shape { .. }))
    ));
    assert!(matches!(
        sim.advance_until_checked(f64::NAN, policy, &mut work),
        Err(HybridError::Time)
    ));
    assert!(matches!(
        sim.advance_until_checked(0.5, policy, &mut work),
        Err(HybridError::Delays)
    ));
    assert_eq!(*sim.state(), source);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 0
        }
    );
    assert_eq!(work.remaining(), 0);

    let mut sim = simulation(1, 2, 2);
    assert!(matches!(
        sim.advance_until_checked(0.5, policy, &mut work),
        Err(HybridError::InventoryCheck(InventoryError::Work))
    ));
    assert_eq!(*sim.state(), source);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 1,
            accepted: 2
        }
    );
    assert_eq!(sim.remaining_actions(), 1);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(work.remaining(), 0);
}

#[test]
fn cancellation_preserves_physics_and_only_charges_attempted_work() {
    let mut sim = simulation(1, 10, 5);
    let source = sim.state().clone();
    {
        let pending = sim.prepare_until(1.0).unwrap();
        assert_eq!(pending.candidate().time(), 1.0);
        assert!((pending.candidate().particle().unwrap().position - 0.17).abs() < 1e-14);
    }
    assert_eq!(*sim.state(), source);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(sim.remaining_actions(), 1);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 9,
            accepted: 5
        }
    );
    drop(sim.prepare_release().unwrap());
    assert_eq!(*sim.state(), source);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(sim.remaining_actions(), 1);
}

#[test]
fn release_conserves_salt_and_delay_survives_the_last_firing() {
    let mut sim = simulation(1, 10, 5);
    sim.advance_until(0.3).unwrap();
    let before = sim.state().clone();
    let pending = sim.prepare_release().unwrap();
    let expected = pending.candidate().clone();
    let (retired, receipt) = pending.commit();
    assert_eq!(retired, before);
    assert_eq!(*sim.state(), expected);
    assert!(sim.state().particle().is_none());
    assert_eq!(receipt.occurrence, Occurrence::Release { at: 0.3 });
    assert_eq!(receipt.total_salt, sim.state().total_salt());
    assert!((receipt.total_salt - 18.0).abs() < 1e-12);
    assert_eq!(sim.marking(), &[0]);
    assert_eq!(sim.remaining_actions(), 0);
    assert!(!sim.release_enabled());
    assert!(matches!(
        sim.prepare_release(),
        Err(HybridError::Selection(PetriSelectionError::Disabled))
    ));
    sim.advance_until(2.0).unwrap();
    assert_eq!(sim.state().time(), 2.0);
    assert!((sim.state().total_salt() - 18.0).abs() < 1e-12);
}

#[test]
fn horizon_observation_is_distinct_from_an_action_at_the_same_time() {
    let mut sim = simulation(1, 10, 5);
    sim.advance_until(1.0).unwrap();
    let arrival = sim.state().clone();
    sim.prepare_release().unwrap().commit();
    assert_eq!(arrival.time(), sim.state().time());
    assert_ne!(arrival.dissolved(), sim.state().dissolved());
}

#[test]
fn equal_dissolved_observations_do_not_determine_the_effect_of_release() {
    let make = |position| {
        Simulation::new(
            PeriodicTransport::new(16, 1.0, 0.01, 0.0).unwrap(),
            vec![1.0; 16],
            Particle {
                position,
                salt_amount: 2.0,
            },
            1,
            DelayBudget {
                attempts: 5,
                accepted: 5,
            },
            MassTolerance {
                absolute: 1e-12,
                relative: 1e-12,
            },
        )
        .unwrap()
    };
    let mut left = make(0.0);
    let mut right = make(0.5);
    // The observer sees the whole dissolved field, but no particle position.
    assert_eq!(left.state().dissolved(), right.state().dissolved());
    left.advance_until(0.5).unwrap();
    right.advance_until(0.5).unwrap();
    assert_eq!(left.state().dissolved(), right.state().dissolved());
    left.prepare_release().unwrap().commit();
    right.prepare_release().unwrap().commit();
    assert_eq!(left.marking(), right.marking());
    assert_eq!(left.state().total_salt(), right.state().total_salt());
    assert_ne!(left.state().dissolved(), right.state().dissolved());
}

#[test]
fn independent_resource_refusals_preserve_state() {
    let mut sim = simulation(0, 1, 5);
    let source = sim.state().clone();
    assert!(sim.release_enabled());
    assert!(matches!(
        sim.prepare_release(),
        Err(HybridError::Selection(PetriSelectionError::Budget))
    ));
    assert_eq!(*sim.state(), source);
    drop(sim.prepare_until(0.5).unwrap());
    assert!(matches!(sim.prepare_until(0.5), Err(HybridError::Attempts)));
    assert_eq!(*sim.state(), source);
    let mut sim = simulation(1, 5, 0);
    assert!(matches!(sim.prepare_until(0.5), Err(HybridError::Delays)));
    assert_eq!(sim.delay_budget().attempts, 5);
}

#[test]
fn invalid_time_and_input_are_refused_without_work() {
    let mut sim = simulation(1, 10, 5);
    for time in [0.0, -1.0, f64::INFINITY, f64::NAN] {
        assert!(matches!(sim.prepare_until(time), Err(HybridError::Time)));
    }
    assert_eq!(sim.delay_budget().attempts, 10);
    let bad = Simulation::new(
        PeriodicTransport::new(3, 1.0, 0.01, 0.0).unwrap(),
        vec![1.0, -0.5, 1.0],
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
            absolute: 1e-12,
            relative: 0.0,
        },
    );
    assert!(bad.is_err());
}

#[test]
fn failed_numerical_candidate_keeps_both_owners_reusable() {
    // Overflowed displacement refuses the candidate while retaining spent work.
    let model = PeriodicTransport::new(3, 1e300, 0.0, 1e100).unwrap();
    let mut extreme = Simulation::new(
        model,
        vec![1.0; 3],
        Particle {
            position: 0.0,
            salt_amount: 1.0,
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
    .unwrap();
    let extreme_source = extreme.state().clone();
    assert!(extreme.prepare_until(1e300).is_err());
    assert_eq!(*extreme.state(), extreme_source);
    assert_eq!(extreme.delay_budget().attempts, 3);
    assert_eq!(extreme.delay_budget().accepted, 4);
    assert_eq!(extreme.remaining_actions(), 1);
    assert_eq!(extreme.marking(), &[1]);
    extreme.prepare_release().unwrap().commit();
    assert_eq!(extreme.marking(), &[0]);
    assert_eq!(extreme.state().total_salt(), 4.0);
}

#[test]
fn checked_commit_installs_the_same_words_and_returns_the_matching_report() {
    let mut sim = simulation(1, 3, 2);
    let source = sim.state().clone();
    let policy = InventoryPolicy::new(16, 1, 1_000_000_000).unwrap();
    let mut work = InventoryBudget::new(2);
    let pending = sim.prepare_until_checked(0.5, policy, &mut work).unwrap();
    let expected = pending.candidate().clone();
    let expected_words: Vec<_> = expected.dissolved().iter().map(|x| x.to_bits()).collect();
    assert_eq!(work.remaining(), 1);
    let (retired, report) = pending.commit();
    assert_eq!(retired, source);
    assert_eq!(*sim.state(), expected);
    assert_eq!(
        sim.state()
            .dissolved()
            .iter()
            .map(|x| x.to_bits())
            .collect::<Vec<_>>(),
        expected_words
    );
    assert_eq!(report.measured.total_salt, sim.state().total_salt());
    assert_eq!(
        report.measured.occurrence,
        Occurrence::Delay { from: 0.0, to: 0.5 }
    );
    let recomputed = policy
        .check(source.dissolved(), sim.state().dissolved(), &mut work)
        .unwrap();
    assert_eq!(report.inventory, recomputed);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 2,
            accepted: 1
        }
    );
    assert_eq!(sim.remaining_actions(), 1);
    assert_eq!(sim.marking(), &[1]);
}

#[test]
fn checked_cancellation_preserves_both_success_allowances_and_spends_work() {
    let mut sim = simulation(1, 3, 2);
    let source = sim.state().clone();
    let policy = InventoryPolicy::new(16, 1, 1_000_000_000).unwrap();
    let mut work = InventoryBudget::new(1);
    drop(sim.prepare_until_checked(0.5, policy, &mut work).unwrap());
    assert_eq!(work.remaining(), 0);
    assert_eq!(*sim.state(), source);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 2,
            accepted: 2
        }
    );
    assert_eq!(sim.remaining_actions(), 1);
    assert_eq!(sim.marking(), &[1]);
    assert!(matches!(
        sim.prepare_until_checked(0.5, policy, &mut work),
        Err(HybridError::InventoryCheck(InventoryError::Work))
    ));
    assert_eq!(*sim.state(), source);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 1,
            accepted: 2
        }
    );
    assert_eq!(work.remaining(), 0);
    sim.prepare_release().unwrap().commit();
    let mut work = InventoryBudget::new(1);
    sim.prepare_until_checked(0.5, policy, &mut work)
        .unwrap()
        .commit();
    assert_eq!(sim.remaining_actions(), 0);
    assert_eq!(sim.marking(), &[0]);
}

#[test]
fn checked_preflight_and_delay_refusals_do_not_spend_checker_work() {
    let mut sim = simulation(1, 1, 1);
    let source = sim.state().clone();
    let policy = InventoryPolicy::new(16, 0, 1).unwrap();
    let mut work = InventoryBudget::new(1);
    assert!(matches!(
        sim.prepare_until_checked(0.0, policy, &mut work),
        Err(HybridError::Time)
    ));
    let wrong_dimension = InventoryPolicy::new(15, 0, 1).unwrap();
    assert!(matches!(
        sim.prepare_until_checked(1.0, wrong_dimension, &mut work),
        Err(HybridError::InventoryCheck(InventoryError::Shape {
            side: InventorySide::Source,
            expected: 15,
            actual: 16
        }))
    ));
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 1,
            accepted: 1
        }
    );
    drop(sim.prepare_until(1.0).unwrap());
    assert!(matches!(
        sim.prepare_until_checked(1.0, policy, &mut work),
        Err(HybridError::Attempts)
    ));
    assert_eq!(*sim.state(), source);
    assert_eq!(work.remaining(), 1);
    let mut sim = simulation(1, 1, 0);
    assert!(matches!(
        sim.prepare_until_checked(1.0, policy, &mut work),
        Err(HybridError::Delays)
    ));
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 1,
            accepted: 0
        }
    );
    assert_eq!(work.remaining(), 1);
}

#[test]
fn numerical_builder_failure_preserves_checker_credit_in_both_checked_paths() {
    for immediate in [false, true] {
        let mut sim = simulation(1, 1, 1);
        let source = sim.state().clone();
        let policy = InventoryPolicy::new(16, 0, 1).unwrap();
        let mut work = InventoryBudget::new(2);
        let result = if immediate {
            sim.advance_until_checked(f64::MAX, policy, &mut work)
                .map(|_| ())
        } else {
            sim.prepare_until_checked(f64::MAX, policy, &mut work)
                .map(|_| ())
        };
        assert!(matches!(
            result,
            Err(HybridError::Numerical(navier::NumericalError::Nonfinite))
        ));
        assert_eq!(*sim.state(), source);
        assert_eq!(
            sim.delay_budget(),
            DelayBudget {
                attempts: 0,
                accepted: 1,
            }
        );
        assert_eq!(work.remaining(), 2);
    }
}

#[test]
fn exact_refusal_preserves_physics_and_does_not_downgrade_to_measured_acceptance() {
    let mut sim = Simulation::new(
        PeriodicTransport::new(3, 1.0, 0.0, 0.0).unwrap(),
        vec![1e16, 1.0, 0.0],
        Particle {
            position: 0.0,
            salt_amount: 1.0,
        },
        1,
        DelayBudget {
            attempts: 2,
            accepted: 1,
        },
        MassTolerance {
            absolute: 4.0,
            relative: 0.0,
        },
    )
    .unwrap();
    let source = sim.state().clone();
    // The FFT round trip loses the unit next to 1e16; measured acceptance permits it.
    let measured = sim.prepare_until(1.0).unwrap();
    assert_ne!(measured.candidate().dissolved(), source.dissolved());
    drop(measured);
    let mut work = InventoryBudget::new(1);
    assert!(matches!(
        sim.advance_until_checked(1.0, InventoryPolicy::new(3, 0, 1).unwrap(), &mut work),
        Err(HybridError::InventoryCheck(InventoryError::Drift))
    ));
    assert_eq!(*sim.state(), source);
    assert_eq!(
        sim.delay_budget(),
        DelayBudget {
            attempts: 0,
            accepted: 1
        }
    );
    assert_eq!(sim.remaining_actions(), 1);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(work.remaining(), 0);
}
