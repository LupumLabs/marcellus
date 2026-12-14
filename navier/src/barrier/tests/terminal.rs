use super::*;

fn saturated_pair(mesh: &[Scalar]) -> Pair {
    let proposal = history(mesh, &[Scalar::ONE], scalar(1, 4), integer(4), integer(0));
    Pair {
        upper_deficit: proposal.clone(),
        lower_deficit: proposal,
    }
}

#[test]
fn only_verified_histories_enable_observations() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let mut pair = improving_pair();
    for mut remaining in [Budget::new(0, 1).unwrap(), Budget::new(100, 0).unwrap()] {
        let result = evaluate(&problem, &pair, &mut remaining).unwrap();
        assert!(result.checked_history().is_none());
    }
    pair.lower_deficit.slabs[0].patches[0].coefficients[0][0] = Scalar::ONE;
    let result = evaluate(&problem, &pair, &mut budget()).unwrap();
    assert!(result.checked_history().is_none());
    assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
}

#[test]
fn exact_saturated_observations_cover_dry_crossing_and_liquid_shells() {
    for boundary in [Boundary::Closed, Boundary::Controlled(Scalar::ONE)] {
        let problem = problem(boundary, scalar(61, 192));
        // Radius 9/8 lands exactly on this mapped patch boundary.
        let pair = saturated_pair(&[Scalar::ZERO, scalar(217, 488), Scalar::ONE]);
        let checked = evaluate(&problem, &pair, &mut budget())
            .unwrap()
            .checked_history()
            .unwrap();
        for (left, right, expected) in [
            (Scalar::ZERO, scalar(1, 2), integer(0)),
            (scalar(1, 2), Scalar::ONE, integer(0)),
            (scalar(1, 2), scalar(9, 8), rat(217, 1536)),
            (Scalar::ONE, scalar(5, 4), rat(61, 192)),
            (scalar(9, 8), scalar(5, 4), rat(271, 1536)),
            (scalar(9, 8), scalar(9, 8), integer(0)),
        ] {
            let mut remaining = budget();
            let result = checked.shell(left, right, &mut remaining).unwrap();
            assert_eq!(result.amount().lower(), &expected);
            assert_eq!(result.amount().upper(), &expected);
            assert_eq!(result.inner_radius(), left);
            assert_eq!(result.outer_radius(), right);
            assert_eq!(result.history().horizon(), &rat(1, 4));
            assert!(std::ptr::eq(result.history().problem(), &problem));
            assert!(std::ptr::eq(result.history().proposals(), &pair));
            assert_eq!(
                result.operations() + remaining.remaining_operations(),
                MAX_OPERATIONS
            );
            assert_eq!(remaining.remaining_boxes(), MAX_BOXES);
        }
        let exchange = checked.exchange(&mut budget()).unwrap();
        assert_eq!(exchange.lower(), &integer(0));
        assert_eq!(exchange.upper(), &integer(0));
        assert!(std::ptr::eq(exchange.history().problem(), &problem));
    }
}

#[test]
fn signed_exchange_retains_preparation_uncertainty_and_wall_policy() {
    let pair = fallback_pair();
    let liquid_volume = rat(61, 192);
    let lower_total = rat(61, 1536);
    let upper_total = rat(61, 768);
    let terminal_upper = (rat(125, 192) - rat(19, 20).pow(3) / integer(3)) * integer(5);
    let terminal_lower = &liquid_volume * integer(4);
    for boundary in [Boundary::Closed, Boundary::Controlled(scalar(1, 4))] {
        let problem = bounded_problem(boundary, input(&lower_total), input(&upper_total));
        let checked = evaluate(&problem, &pair, &mut budget())
            .unwrap()
            .checked_history()
            .unwrap();
        let mut remaining = budget();
        let exchange = checked.exchange(&mut remaining).unwrap();
        if boundary == Boundary::Closed {
            assert_eq!(exchange.lower(), &integer(0));
            assert_eq!(exchange.upper(), &integer(0));
        } else {
            assert_eq!(
                exchange.lower(),
                &(&terminal_lower - (&liquid_volume * integer(5) - &lower_total))
            );
            assert_eq!(
                exchange.upper(),
                &(&terminal_upper - (&liquid_volume * integer(5) - &upper_total))
            );
            assert!(exchange.lower() < &integer(0));
            assert!(exchange.upper() > &integer(0));
        }
        assert_eq!(
            exchange.operations() + remaining.remaining_operations(),
            MAX_OPERATIONS
        );
        assert_eq!(remaining.remaining_boxes(), MAX_BOXES);
    }
}

#[test]
fn observation_refusal_preserves_history_and_spent_work() {
    let problem = problem(Boundary::Closed, scalar(61, 192));
    let pair = saturated_pair(&[Scalar::ZERO, Scalar::ONE]);
    let evaluation = evaluate(&problem, &pair, &mut budget()).unwrap();
    let checked = evaluation.checked_history().unwrap();
    for (left, right) in [
        (Scalar::integer(-1), Scalar::ONE),
        (Scalar::ONE, Scalar::ZERO),
        (Scalar::ZERO, Scalar::integer(2)),
    ] {
        let mut remaining = budget();
        assert!(matches!(
            checked.shell(left, right, &mut remaining),
            Err(ObservationError::Shell)
        ));
        assert_eq!(remaining.remaining_operations(), MAX_OPERATIONS);
    }
    for operations in [0, 7, 25] {
        let mut remaining = Budget::new(operations, 0).unwrap();
        assert!(matches!(
            checked.shell(Scalar::ONE, scalar(5, 4), &mut remaining),
            Err(ObservationError::Check(CheckError::Operations))
        ));
        assert_eq!(remaining.remaining_operations(), 0);
        let mut remaining = Budget::new(operations, 0).unwrap();
        assert!(matches!(
            checked.exchange(&mut remaining),
            Err(ObservationError::Check(CheckError::Operations))
        ));
        assert_eq!(remaining.remaining_operations(), 0);
    }
    assert_eq!(evaluation.refinement(), Refinement::InequalitiesVerified);
    let result = checked
        .shell(Scalar::ZERO, scalar(5, 4), &mut budget())
        .unwrap();
    assert_eq!(result.amount().lower(), &rat(61, 192));
}

#[test]
fn moving_interface_queries_use_physical_geometry() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let pair = improving_pair();
    let checked = evaluate(&problem, &pair, &mut budget())
        .unwrap()
        .checked_history()
        .unwrap();
    let dry = checked
        .shell(Scalar::ZERO, scalar(19, 20), &mut budget())
        .unwrap();
    assert_eq!(dry.amount().lower(), &integer(0));
    assert_eq!(dry.amount().upper(), &integer(0));
    // The lower graph is still dry here; the upper graph has liquid support.
    let crossing = checked
        .shell(scalar(19, 20), scalar(39, 40), &mut budget())
        .unwrap();
    let volume = (rat(39, 40).pow(3) - rat(19, 20).pow(3)) / integer(3);
    assert_eq!(crossing.amount().lower(), &integer(0));
    assert_eq!(crossing.amount().upper(), &volume);
    let total = checked
        .shell(Scalar::ZERO, scalar(5, 4), &mut budget())
        .unwrap();
    // Independent endpoint bounds can lose the positive lower release bound.
    assert_eq!(total.amount().lower(), &integer(0));
    assert!(total.amount().upper() > &integer(0));
    assert!(total.amount().upper() <= &((rat(5, 4).pow(3)) / integer(3)));
}

#[test]
fn a_crossing_shell_retains_a_nontrivial_geometric_lower_bound() {
    let problem = problem(Boundary::Closed, scalar(2013, 6400));
    let pair = Pair {
        upper_deficit: shifted_history(
            scalar(999, 1000),
            &[Scalar::ZERO, Scalar::ONE],
            &[scalar(1997, 2000)],
            scalar(1, 4),
            rat(401, 100),
            integer(0),
        ),
        lower_deficit: history(
            &[Scalar::ZERO, Scalar::ONE],
            &[Scalar::ONE],
            scalar(1, 4),
            integer(4),
            integer(0),
        ),
    };
    let checked = evaluate(&problem, &pair, &mut budget())
        .unwrap()
        .checked_history()
        .unwrap();
    let left = scalar(3997, 4000);
    let right = scalar(11, 10);
    let result = checked.shell(left, right, &mut budget()).unwrap();
    let lower_liquid_volume = (right.exact().pow(3) - integer(1)) / integer(3);
    let upper_liquid_volume = (right.exact().pow(3) - rat(1997, 2000).pow(3)) / integer(3);
    let expected = integer(5) * lower_liquid_volume - rat(401, 100) * upper_liquid_volume;
    assert!(expected > integer(0));
    assert_eq!(result.amount().lower(), &expected);
    assert_eq!(
        result.amount().upper(),
        &((right.exact().pow(3) - left.exact().pow(3)) / integer(3))
    );
}

#[test]
fn a_checked_moving_history_can_establish_positive_outward_exchange() {
    let problem = problem(Boundary::Controlled(Scalar::ZERO), Scalar::ZERO);
    let mut pair = improving_pair();
    pair.lower_deficit = history(
        &[Scalar::ZERO, Scalar::ONE],
        &[scalar(39, 40)],
        scalar(1, 4),
        rat(9, 2),
        rat(1, 4),
    );
    let checked = evaluate(&problem, &pair, &mut budget())
        .unwrap()
        .checked_history()
        .unwrap();
    let exchange = checked.exchange(&mut budget()).unwrap();
    let lower = (rat(125, 192) - rat(39, 40).pow(3) / integer(3)) * rat(19, 4) - rat(305, 192);
    assert!(lower > integer(0));
    assert_eq!(exchange.lower(), &lower);
    assert!(exchange.upper() >= exchange.lower());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn saturated_shell_amount_is_the_exact_liquid_volume(first in 0u16..=125, second in 0u16..=125) {
        let problem = problem(Boundary::Controlled(Scalar::ONE), scalar(61, 192));
        let pair = saturated_pair(&[Scalar::ZERO, scalar(1, 7), scalar(3, 5), Scalar::ONE]);
        let checked = evaluate(&problem, &pair, &mut budget()).unwrap().checked_history().unwrap();
        let left = scalar(i64::from(first.min(second)), 100);
        let right = scalar(i64::from(first.max(second)), 100);
        let expected = ((right.exact().pow(3) - left.exact().max(integer(1)).pow(3)) / integer(3)).max(integer(0));
        let result = checked.shell(left, right, &mut budget()).unwrap();
        prop_assert_eq!(result.amount().lower(), &expected);
        prop_assert_eq!(result.amount().upper(), &expected);
    }

    #[test]
    fn curved_terminal_observations_are_invariant_under_exact_mesh_and_time_refinement(first in 0u16..=125, second in 0u16..=125) {
        let problem = problem(Boundary::Controlled(Scalar::ZERO), Scalar::ZERO);
        let pair = improving_pair();
        let refined = Pair {
            upper_deficit: history(&[Scalar::ZERO, scalar(1, 2), Scalar::ONE], &[scalar(39, 40), scalar(19, 20)], scalar(1, 8), integer(5), integer(0)),
            lower_deficit: history(&[Scalar::ZERO, scalar(1, 3), Scalar::ONE], &[scalar(159, 160), scalar(79, 80)], scalar(1, 8), rat(9, 2), rat(1, 4)),
        };
        let first_history = evaluate(&problem, &pair, &mut budget()).unwrap().checked_history().unwrap();
        let second_history = evaluate(&problem, &refined, &mut budget()).unwrap().checked_history().unwrap();
        let left = scalar(i64::from(first.min(second)), 100);
        let right = scalar(i64::from(first.max(second)), 100);
        let first_shell = first_history.shell(left, right, &mut budget()).unwrap();
        let second_shell = second_history.shell(left, right, &mut budget()).unwrap();
        prop_assert_eq!(first_shell.amount(), second_shell.amount());
        let first_exchange = first_history.exchange(&mut budget()).unwrap();
        let second_exchange = second_history.exchange(&mut budget()).unwrap();
        prop_assert_eq!(first_exchange.lower(), second_exchange.lower());
        prop_assert_eq!(first_exchange.upper(), second_exchange.upper());
    }
}
