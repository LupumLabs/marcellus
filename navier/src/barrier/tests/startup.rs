use super::*;

fn startup_problem(boundary: Boundary, amount: Scalar) -> Problem {
    Problem::new(
        Parameters {
            epsilon: scalar(1, 2),
            kappa: Scalar::ONE,
            outer_radius: Scalar::integer(2),
            minimum_radius: scalar(1, 2),
            boundary,
        },
        vec![Observation {
            outer_radius: Scalar::integer(2),
            amount: AmountBounds::exact(amount).unwrap(),
        }],
    )
    .unwrap()
}

fn checked_startup(problem: &Problem, durations: &[Scalar]) -> Pair {
    let mut work = budget();
    let pair = propose_startup(problem, scalar(1, 8), durations, &mut work).unwrap();
    assert!(work.remaining_operations() < MAX_OPERATIONS);
    assert_eq!(work.remaining_boxes(), MAX_BOXES);
    let result = evaluate(problem, &pair, &mut budget()).unwrap();
    assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
    assert!(result.checked_history().is_some());
    println!(
        "startup: {:?}, {} slabs, {}/{} patches, {} construction operations, {} checker operations, {} boxes",
        problem.parameters().boundary,
        durations.len(),
        pair.upper_deficit.mesh().breaks().len() - 1,
        pair.lower_deficit.mesh().breaks().len() - 1,
        MAX_OPERATIONS - work.remaining_operations(),
        result.operations(),
        result.boxes()
    );
    pair
}

#[test]
fn startup_proposals_pass_the_independent_checker_for_both_wall_policies() {
    for boundary in [
        Boundary::Closed,
        Boundary::Controlled(Scalar::ZERO),
        Boundary::Controlled(scalar(1, 2)),
        Boundary::Controlled(Scalar::ONE),
    ] {
        for amount in [Scalar::ZERO, scalar(7, 6), scalar(7, 3)] {
            let problem = startup_problem(boundary, amount);
            let pair = checked_startup(&problem, &[scalar(1, 8192)]);
            assert!(pair.upper_deficit.initial_radius() < Scalar::ONE);
            assert!(pair.lower_deficit.initial_radius() > Scalar::ONE);
            assert_eq!(pair.upper_deficit.slabs()[0].duration(), scalar(1, 8192));
            let result = evaluate(&problem, &pair, &mut budget()).unwrap();
            assert_eq!(
                result.interval(),
                &problem.fallback(scalar(1, 8192)).unwrap()
            );
        }
    }
}

#[test]
fn startup_slab_partition_preserves_exact_shared_traces_and_endpoint() {
    let problem = startup_problem(Boundary::Controlled(scalar(1, 2)), scalar(7, 6));
    let one = checked_startup(&problem, &[scalar(1, 8192)]);
    let split = checked_startup(&problem, &[scalar(1, 16384), scalar(1, 16384)]);
    for (one, split) in [
        (&one.upper_deficit, &split.upper_deficit),
        (&one.lower_deficit, &split.lower_deficit),
    ] {
        assert_eq!(one.initial_radius(), split.initial_radius());
        assert_eq!(one.mesh().breaks(), split.mesh().breaks());
        assert_eq!(one.horizon(), split.horizon());
        assert_eq!(one.slabs()[0].end_radius(), split.slabs()[1].end_radius());
        for (single, pieces) in one.slabs()[0].patches().iter().zip(
            split.slabs()[0]
                .patches()
                .iter()
                .zip(split.slabs()[1].patches()),
        ) {
            for j in 0..4 {
                let middle: BigRational = pieces
                    .0
                    .coefficients()
                    .iter()
                    .map(|row| row[j].exact())
                    .sum();
                assert_eq!(middle, pieces.1.coefficients()[0][j].exact());
                let end: BigRational = pieces
                    .1
                    .coefficients()
                    .iter()
                    .map(|row| row[j].exact())
                    .sum();
                let single_end: BigRational =
                    single.coefficients().iter().map(|row| row[j].exact()).sum();
                assert_eq!(end, single_end);
            }
        }
    }
}

#[test]
fn startup_never_shortens_an_infeasible_requested_horizon() {
    let problem = startup_problem(Boundary::Closed, scalar(7, 6));
    assert_eq!(
        propose_startup(&problem, scalar(1, 8), &[Scalar::ONE], &mut budget()).unwrap_err(),
        StartupError::Geometry(Role::UpperDeficit)
    );
    assert_eq!(
        propose_startup(&problem, scalar(1, 8), &[scalar(1, 1024)], &mut budget()).unwrap_err(),
        StartupError::Geometry(Role::LowerDeficit)
    );
    let duration = scalar(1, 8192);
    assert_eq!(
        checked_startup(&problem, &[duration]).upper_deficit.slabs()[0].duration(),
        duration
    );
}

#[test]
fn startup_invalid_requests_spend_no_work() {
    let problem = startup_problem(Boundary::Closed, Scalar::ZERO);
    for (rho, durations) in [
        (Scalar::ZERO, vec![Scalar::ONE]),
        (Scalar::integer(-1), vec![Scalar::ONE]),
        (Scalar::ONE, vec![]),
        (Scalar::ONE, vec![Scalar::ZERO]),
        (Scalar::ONE, vec![scalar(1, 8192); MAX_SLABS + 1]),
    ] {
        let mut work = budget();
        assert_eq!(
            propose_startup(&problem, rho, &durations, &mut work).unwrap_err(),
            StartupError::Request
        );
        assert_eq!(work.remaining_operations(), MAX_OPERATIONS);
        assert_eq!(work.remaining_boxes(), MAX_BOXES);
    }
}

#[test]
fn startup_refuses_geometry_patch_and_encoding_obstructions() {
    let problem = startup_problem(Boundary::Closed, Scalar::ZERO);
    assert_eq!(
        propose_startup(&problem, Scalar::ONE, &[scalar(1, 8192)], &mut budget()).unwrap_err(),
        StartupError::Geometry(Role::UpperDeficit)
    );
    assert_eq!(
        propose_startup(
            &problem,
            scalar(1, 1 << 60),
            &[scalar(1, 8192)],
            &mut budget()
        )
        .unwrap_err(),
        StartupError::Encoding
    );
    let mut previous = integer(1);
    let observations = (1..=16)
        .map(|index| {
            let outer_radius = scalar(16 + index, 16);
            let end = outer_radius.exact().pow(3);
            let amount = (&end - &previous) / integer(6);
            previous = end;
            Observation {
                outer_radius,
                amount: AmountBounds::exact(input(&amount)).unwrap(),
            }
        })
        .collect();
    let fragmented = Problem::new(problem.parameters(), observations).unwrap();
    assert_eq!(
        propose_startup(
            &fragmented,
            scalar(1, 4096),
            &[scalar(1, 8192)],
            &mut budget()
        )
        .unwrap_err(),
        StartupError::Patches(Role::UpperDeficit)
    );
}

#[test]
fn startup_does_not_create_knots_at_slope_continuous_shell_joins() {
    let mut previous = integer(1);
    let observations = (1..=64)
        .map(|index| {
            let outer_radius = scalar(64 + index, 64);
            let end = outer_radius.exact().pow(3);
            let amount = (&end - &previous) / integer(3);
            previous = end;
            Observation {
                outer_radius,
                amount: AmountBounds::exact(input(&amount)).unwrap(),
            }
        })
        .collect();
    let base = startup_problem(Boundary::Closed, Scalar::ZERO);
    let problem = Problem::new(base.parameters(), observations).unwrap();
    let pair = checked_startup(&problem, &[scalar(1, 8192)]);
    assert_eq!(pair.upper_deficit.mesh().breaks().len(), 2);
    assert_eq!(pair.lower_deficit.mesh().breaks().len(), 2);
    assert_eq!(
        pair.lower_deficit.slabs()[0].end_radius(),
        pair.lower_deficit.initial_radius()
    );
}

#[test]
fn startup_failure_keeps_started_work_and_does_not_spend_boxes() {
    let problem = startup_problem(Boundary::Closed, scalar(7, 6));
    let mut work = budget();
    propose_startup(&problem, scalar(1, 8), &[scalar(1, 8192)], &mut work).unwrap();
    let required = MAX_OPERATIONS - work.remaining_operations();
    for credits in [0, 1, 10, required - 1] {
        let mut work = Budget::new(credits, 17).unwrap();
        assert_eq!(
            propose_startup(&problem, scalar(1, 8), &[scalar(1, 8192)], &mut work).unwrap_err(),
            StartupError::Work(CheckError::Operations)
        );
        assert_eq!(work.remaining_operations(), 0);
        assert_eq!(work.remaining_boxes(), 17);
    }
    let mut exact = Budget::new(required, 0).unwrap();
    propose_startup(&problem, scalar(1, 8), &[scalar(1, 8192)], &mut exact).unwrap();
    assert_eq!(exact.remaining_operations(), 0);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn bounded_startup_profiles_preserve_observation_order(first in 0i64..=9, second in 0i64..=9, controlled in any::<bool>()) {
        let boundary = if controlled { Boundary::Controlled(scalar(1, 2)) } else { Boundary::Closed };
        let base = startup_problem(boundary, Scalar::ZERO);
        let problem = Problem::new(base.parameters(), vec![Observation {
            outer_radius: Scalar::integer(2),
            amount: AmountBounds::new(scalar(first.min(second), 4), scalar(first.max(second), 4)).unwrap(),
        }]).unwrap();
        checked_startup(&problem, &[scalar(1, 8192)]);
    }
}

#[test]
fn startup_handles_both_orientations_of_saturated_shell_transitions() {
    let base = startup_problem(Boundary::Closed, Scalar::ZERO);
    for amounts in [
        [Scalar::ZERO, scalar(37, 24)],
        [scalar(19, 24), Scalar::ZERO],
        [scalar(19, 48), scalar(37, 48)],
    ] {
        let observations = [scalar(3, 2), Scalar::integer(2)]
            .into_iter()
            .zip(amounts)
            .map(|(outer_radius, amount)| Observation {
                outer_radius,
                amount: AmountBounds::exact(amount).unwrap(),
            })
            .collect();
        let problem = Problem::new(base.parameters(), observations).unwrap();
        checked_startup(&problem, &[scalar(1, 8192)]);
    }
}
