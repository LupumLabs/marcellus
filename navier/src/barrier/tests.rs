use super::*;
use arithmetic::{Arithmetic, integer};
use polynomial::{Poly, unit};
use proptest::prelude::*;

mod research;
mod startup;
mod terminal;

fn scalar(n: i64, d: u64) -> Scalar {
    Scalar::ratio(n, d).unwrap()
}
fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}
fn input(r: &BigRational) -> Scalar {
    scalar(r.numer().try_into().unwrap(), r.denom().try_into().unwrap())
}

fn problem(boundary: Boundary, amount: Scalar) -> Problem {
    Problem::new(
        Parameters {
            epsilon: scalar(1, 5),
            kappa: Scalar::ONE,
            outer_radius: scalar(5, 4),
            minimum_radius: scalar(1, 2),
            boundary,
        },
        vec![Observation {
            outer_radius: scalar(5, 4),
            amount: AmountBounds::exact(amount).unwrap(),
        }],
    )
    .unwrap()
}

// P = L(t) * (s*y + q*y^2), expressed on each local patch.
fn history(
    mesh: &[Scalar],
    ends: &[Scalar],
    duration: Scalar,
    s: BigRational,
    q: BigRational,
) -> Proposal {
    shifted_history(Scalar::ONE, mesh, ends, duration, s, q)
}

fn shifted_history(
    initial: Scalar,
    mesh: &[Scalar],
    ends: &[Scalar],
    duration: Scalar,
    s: BigRational,
    q: BigRational,
) -> Proposal {
    let mut start = initial.exact();
    let x = rat(125, 192);
    let slabs = ends
        .iter()
        .map(|end| {
            let delta = end.exact() - &start;
            let length = [
                &x - start.pow(3) / integer(3),
                -&start * &start * &delta,
                -&start * &delta * &delta,
                -delta.pow(3) / integer(3),
            ];
            let patches = mesh
                .windows(2)
                .map(|pair| {
                    let left = pair[0].exact();
                    let width = pair[1].exact() - &left;
                    let space = [
                        &s * &left + &q * &left * &left,
                        &s * &width + integer(2) * &q * &left * &width,
                        &q * &width * &width,
                        integer(0),
                    ];
                    Graph::new(std::array::from_fn(|i| {
                        std::array::from_fn(|j| input(&(&length[i] * &space[j])))
                    }))
                })
                .collect();
            start = end.exact();
            Slab::new(duration, *end, patches).unwrap()
        })
        .collect();
    Proposal::new(initial, Mesh::new(mesh.to_vec()).unwrap(), slabs).unwrap()
}

#[test]
fn an_inflated_initial_zero_retains_the_original_preparation_class() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let mut pair = fallback_pair();
    pair.lower_deficit = shifted_history(
        scalar(257, 256),
        &[Scalar::ZERO, Scalar::ONE],
        &[scalar(1269, 1280)],
        scalar(1, 4),
        rat(9, 2),
        rat(1, 4),
    );
    let result = evaluate(&problem, &pair, &mut budget()).unwrap();
    assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
    assert_eq!(
        result.interval().lower(),
        &((integer(1) - rat(1269, 1280).pow(3)) / rat(3, 5))
    );
    assert!(result.interval().lower() > &integer(0));
}

#[test]
fn initial_zero_order_and_positive_annulus_are_checked_before_residuals() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let mut pair = fallback_pair();
    pair.upper_deficit.initial_radius = scalar(257, 256);
    refused(&problem, &pair, Stage::Initial);
    pair.upper_deficit.initial_radius = Scalar::ONE;
    pair.lower_deficit.initial_radius = scalar(255, 256);
    refused(&problem, &pair, Stage::Initial);
    pair.lower_deficit.initial_radius = scalar(5, 4);
    refused(&problem, &pair, Stage::Radius);
    pair.lower_deficit.initial_radius = Scalar::ONE;
    pair.lower_deficit.slabs[0].end_radius = scalar(5, 4);
    refused(&problem, &pair, Stage::Radius);
}

fn fallback_pair() -> Pair {
    let mesh = [Scalar::ZERO, Scalar::ONE];
    Pair {
        upper_deficit: history(
            &mesh,
            &[scalar(19, 20)],
            scalar(1, 4),
            integer(5),
            integer(0),
        ),
        lower_deficit: history(&mesh, &[Scalar::ONE], scalar(1, 4), integer(4), integer(0)),
    }
}

fn improving_pair() -> Pair {
    let mut pair = fallback_pair();
    pair.lower_deficit = history(
        &[Scalar::ZERO, Scalar::ONE],
        &[scalar(79, 80)],
        scalar(1, 4),
        rat(9, 2),
        rat(1, 4),
    );
    pair
}

fn budget() -> Budget {
    Budget::new(MAX_OPERATIONS, MAX_BOXES).unwrap()
}

#[test]
fn elementary_barriers_reproduce_the_analytic_interval_for_both_boundaries() {
    for boundary in [Boundary::Controlled(scalar(1, 4)), Boundary::Closed] {
        let problem = problem(boundary, scalar(61, 768));
        let pair = fallback_pair();
        let mut budget = budget();
        let result = evaluate(&problem, &pair, &mut budget).unwrap();
        assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
        assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
        assert_eq!(result.interval().upper(), &rat(1141, 4800));
        assert!(std::ptr::eq(result.problem(), &problem));
        assert!(std::ptr::eq(result.proposals(), &pair));
        assert_eq!(
            result.operations() + budget.remaining_operations(),
            MAX_OPERATIONS
        );
        assert_eq!(result.boxes() + budget.remaining_boxes(), MAX_BOXES);
    }
}

#[test]
fn curved_continuum_barrier_establishes_positive_release() {
    for boundary in [Boundary::Controlled(Scalar::ZERO), Boundary::Closed] {
        let problem = problem(boundary, Scalar::ZERO);
        let pair = improving_pair();
        let result = evaluate(&problem, &pair, &mut budget()).unwrap();
        assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
        assert_eq!(result.interval().lower(), &rat(18961, 307200));
        assert_eq!(result.interval().upper(), &rat(1141, 4800));
        assert!(result.interval().lower() > problem.fallback(scalar(1, 4)).unwrap().lower());
    }
}

#[test]
fn saturated_stationary_graphs_certify_zero_release() {
    for boundary in [Boundary::Controlled(Scalar::ONE), Boundary::Closed] {
        let problem = problem(boundary, scalar(61, 192));
        let stationary = history(
            &[Scalar::ZERO, scalar(1, 3), Scalar::ONE],
            &[Scalar::ONE, Scalar::ONE],
            scalar(1, 8),
            integer(4),
            integer(0),
        );
        let pair = Pair {
            upper_deficit: stationary.clone(),
            lower_deficit: stationary,
        };
        let result = evaluate(&problem, &pair, &mut budget()).unwrap();
        assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
        assert_eq!(result.interval().lower(), &integer(0));
        assert_eq!(result.interval().upper(), &integer(0));
    }
}

#[test]
fn an_empty_first_shell_and_full_second_shell_retain_the_startup_kink() {
    for boundary in [Boundary::Controlled(scalar(1, 4)), Boundary::Closed] {
        let parameters = problem(boundary, Scalar::ZERO).parameters();
        let problem = Problem::new(
            parameters,
            vec![
                Observation {
                    outer_radius: scalar(9, 8),
                    amount: AmountBounds::exact(Scalar::ZERO).unwrap(),
                },
                Observation {
                    outer_radius: scalar(5, 4),
                    amount: AmountBounds::exact(scalar(271, 1536)).unwrap(),
                },
            ],
        )
        .unwrap();
        let start = rat(1, 3);
        let kink = rat(243, 512);
        let outer = rat(125, 192);
        for x in [
            start.clone(),
            (&start + &kink) / integer(2),
            kink.clone(),
            (&kink + &outer) / integer(2),
            outer,
        ] {
            let expected = integer(5) * (x.clone().min(kink.clone()) - &start)
                + integer(4) * (&x - &kink).max(integer(0));
            for role in [Role::UpperDeficit, Role::LowerDeficit] {
                assert_eq!(primitive(&problem, role, &x), expected);
            }
        }
        let pair = fallback_pair();
        let result = evaluate(&problem, &pair, &mut budget()).unwrap();
        assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
        assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
    }
}

#[test]
fn a_lower_zero_may_start_moving_outward_at_a_time_join() {
    for boundary in [Boundary::Controlled(scalar(1, 4)), Boundary::Closed] {
        let problem = problem(boundary, scalar(61, 768));
        let mut pair = fallback_pair();
        pair.lower_deficit = history(
            &[Scalar::ZERO, Scalar::ONE],
            &[Scalar::ONE, scalar(81, 80)],
            scalar(1, 8),
            integer(4),
            integer(0),
        );
        let result = evaluate(&problem, &pair, &mut budget()).unwrap();
        assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
        assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
        assert_eq!(result.interval().lower(), &integer(0));
    }
}

#[test]
fn the_closed_horizon_includes_exactly_the_radius_floor() {
    let problem = problem(Boundary::Controlled(Scalar::ZERO), Scalar::ZERO);
    let mesh = [Scalar::ZERO, Scalar::ONE];
    let pair = Pair {
        upper_deficit: history(&mesh, &[scalar(1, 2)], scalar(5, 2), integer(5), integer(0)),
        lower_deficit: history(&mesh, &[Scalar::ONE], scalar(5, 2), integer(4), integer(0)),
    };
    let result = evaluate(&problem, &pair, &mut budget()).unwrap();
    assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
    assert_eq!(result.interval(), &problem.fallback(scalar(5, 2)).unwrap());
    assert_eq!(result.interval().upper(), &rat(35, 24));
    assert_eq!(
        problem.fallback(scalar(2561, 1024)),
        Err(InputError::CommonHorizon)
    );
}

#[test]
fn both_incident_slabs_must_satisfy_the_kinetic_law() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    for (ends, failed_slab) in [
        ([scalar(79, 80), scalar(19, 20)], 0),
        ([scalar(39, 40), scalar(77, 80)], 1),
    ] {
        let mut pair = fallback_pair();
        pair.upper_deficit = history(
            &[Scalar::ZERO, Scalar::ONE],
            &ends,
            scalar(1, 8),
            integer(5),
            integer(0),
        );
        let result = evaluate(&problem, &pair, &mut budget()).unwrap();
        assert_eq!(
            result.refinement(),
            Refinement::Unverified(CheckError::Violated {
                role: Role::UpperDeficit,
                slab: failed_slab,
                patch: 0,
                stage: Stage::Kinetic,
            })
        );
        assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
    }
}

#[test]
fn nonuniform_mesh_and_time_partition_retain_the_same_interval() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let mesh = [Scalar::ZERO, scalar(1, 3), Scalar::ONE];
    let pair = Pair {
        upper_deficit: history(
            &mesh,
            &[scalar(39, 40), scalar(19, 20)],
            scalar(1, 8),
            integer(5),
            integer(0),
        ),
        lower_deficit: history(
            &mesh,
            &[scalar(159, 160), scalar(79, 80)],
            scalar(1, 8),
            rat(9, 2),
            rat(1, 4),
        ),
    };
    let result = evaluate(&problem, &pair, &mut budget()).unwrap();
    assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
    assert_eq!(result.interval().lower(), &rat(18961, 307200));
    assert_eq!(result.interval().upper(), &rat(1141, 4800));
}

fn refused(problem: &Problem, pair: &Pair, expected: Stage) {
    let mut remaining = budget();
    let result = evaluate(problem, pair, &mut remaining).unwrap();
    assert!(
        matches!(result.refinement(), Refinement::Unverified(CheckError::Violated { stage, .. }) if stage == expected),
        "{:?}",
        result.refinement()
    );
    assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
    assert_eq!(
        result.operations() + remaining.remaining_operations(),
        MAX_OPERATIONS
    );
    assert_eq!(result.boxes() + remaining.remaining_boxes(), MAX_BOXES);
}

#[test]
fn a_good_bulk_sign_does_not_replace_the_kinetic_law() {
    let problem = problem(Boundary::Controlled(Scalar::ZERO), Scalar::ZERO);
    let mut pair = fallback_pair();
    pair.upper_deficit = history(
        &[Scalar::ZERO, Scalar::ONE],
        &[Scalar::ONE],
        scalar(1, 4),
        integer(5),
        integer(0),
    );
    refused(&problem, &pair, Stage::Kinetic);
}

#[test]
fn a_kinetically_admissible_linear_lower_graph_still_needs_diffusion() {
    let problem = problem(Boundary::Controlled(Scalar::ZERO), Scalar::ZERO);
    let mut pair = improving_pair();
    pair.lower_deficit = history(
        &[Scalar::ZERO, Scalar::ONE],
        &[scalar(79, 80)],
        scalar(1, 4),
        rat(9, 2),
        integer(0),
    );
    refused(&problem, &pair, Stage::Bulk);
}

#[test]
fn the_outer_policy_and_initial_preparation_are_separate_obligations() {
    let pair = improving_pair();
    refused(
        &problem(Boundary::Controlled(scalar(1, 2)), Scalar::ZERO),
        &pair,
        Stage::OuterBoundary,
    );
    refused(
        &problem(Boundary::Closed, scalar(61, 192)),
        &pair,
        Stage::Initial,
    );
}

#[test]
fn spatial_and_temporal_resets_cannot_hide_between_valid_patches() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let mesh = [Scalar::ZERO, scalar(1, 2), Scalar::ONE];
    let mut pair = improving_pair();
    pair.lower_deficit = history(&mesh, &[scalar(79, 80)], scalar(1, 4), rat(9, 2), rat(1, 4));
    pair.lower_deficit.slabs[0].patches[1].coefficients[0][0] = scalar(1, 2);
    refused(&problem, &pair, Stage::SpatialJoin);

    pair.lower_deficit = history(
        &[Scalar::ZERO, Scalar::ONE],
        &[scalar(159, 160), scalar(79, 80)],
        scalar(1, 8),
        rat(9, 2),
        rat(1, 4),
    );
    let coefficient =
        pair.lower_deficit.slabs[1].patches[0].coefficients[0][1].exact() - rat(1, 100);
    pair.lower_deficit.slabs[1].patches[0].coefficients[0][1] = input(&coefficient);
    refused(&problem, &pair, Stage::TemporalJoin);
}

#[test]
fn matching_values_do_not_hide_a_spatial_slope_jump() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let mesh = [Scalar::ZERO, scalar(1, 2), Scalar::ONE];
    let mut pair = improving_pair();
    pair.lower_deficit = history(&mesh, &[scalar(79, 80)], scalar(1, 4), rat(9, 2), rat(1, 4));
    let coefficient = pair.lower_deficit.slabs[0].patches[1].coefficients[0][1].exact();
    pair.lower_deficit.slabs[0].patches[1].coefficients[0][1] = input(&(coefficient - rat(1, 100)));
    refused(&problem, &pair, Stage::SpatialJoin);
}

#[test]
fn zero_and_slope_are_checked_independently_of_bulk() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let mut pair = improving_pair();
    pair.lower_deficit.slabs[0].patches[0].coefficients[0][0] = scalar(-1, 100);
    refused(&problem, &pair, Stage::Zero);
    pair.lower_deficit = history(
        &[Scalar::ZERO, Scalar::ONE],
        &[Scalar::ONE],
        scalar(1, 4),
        integer(3),
        integer(0),
    );
    refused(&problem, &pair, Stage::Slope);
}

#[test]
fn exhaustion_keeps_the_fallback_and_spent_work() {
    let problem = problem(Boundary::Closed, Scalar::ZERO);
    let pair = improving_pair();
    for (operations, boxes, expected) in [
        (0, 20, CheckError::Operations),
        (10, 20, CheckError::Operations),
        (1000, 0, CheckError::Boxes),
    ] {
        let mut budget = Budget::new(operations, boxes).unwrap();
        let result = evaluate(&problem, &pair, &mut budget).unwrap();
        assert_eq!(result.refinement(), Refinement::Unverified(expected));
        assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
        assert_eq!(
            result.operations() + budget.remaining_operations(),
            operations
        );
        assert_eq!(result.boxes() + budget.remaining_boxes(), boxes);
    }
}

#[test]
fn capacity_and_common_horizon_are_admission_conditions() {
    let saturated = problem(Boundary::Closed, scalar(61, 192));
    assert_eq!(
        saturated.fallback(scalar(1, 4)).unwrap().upper(),
        &integer(0)
    );
    assert_eq!(
        saturated.fallback(Scalar::integer(3)),
        Err(InputError::CommonHorizon)
    );
    let parameters = saturated.parameters();
    assert!(matches!(
        Problem::new(
            parameters,
            vec![Observation {
                outer_radius: parameters.outer_radius,
                amount: AmountBounds::exact(Scalar::ONE).unwrap()
            }]
        ),
        Err(InputError::Observations)
    ));
    let mut pair = improving_pair();
    pair.lower_deficit = history(
        &[Scalar::ZERO, Scalar::ONE],
        &[Scalar::ONE],
        scalar(1, 8),
        integer(4),
        integer(0),
    );
    assert!(matches!(
        evaluate(&saturated, &pair, &mut budget()),
        Err(InputError::HorizonMismatch)
    ));
}

#[test]
fn coefficients_and_work_have_fixed_admission_limits() {
    assert_eq!(Scalar::ratio(0, u64::MAX), Ok(Scalar::ZERO));
    assert_eq!(Scalar::ratio(i64::MIN, 1 << 63), Ok(Scalar::integer(-1)));
    assert_eq!(Scalar::ratio(1, 0), Err(InputError::Denominator));
    assert!(scalar(i64::MIN, u64::MAX) < Scalar::ZERO);
    assert!(Budget::new(MAX_OPERATIONS + 1, 0).is_err());
    assert!(Budget::new(0, MAX_BOXES + 1).is_err());
    let mut credit = budget();
    let mut a = Arithmetic(&mut credit);
    let mut value = integer(2);
    for _ in 0..11 {
        value = a.mul(&value, &value).unwrap();
    }
    assert_eq!(a.mul(&value, &value), Err(CheckError::Arithmetic));
}

#[test]
fn positive_corners_do_not_establish_a_nonnegative_polynomial() {
    let mut coefficients = [[Scalar::ZERO; 4]; 4];
    coefficients[0][0] = scalar(3, 16);
    coefficients[0][1] = Scalar::integer(-1);
    coefficients[0][2] = Scalar::ONE;
    let p = Poly::graph(&Graph::new(coefficients));
    let mut credit = budget();
    let range = p
        .range(&unit(), &unit(), &mut Arithmetic(&mut credit))
        .unwrap();
    assert!(range.lo < integer(0));
    assert!(range.hi > integer(0));
    assert_eq!(rat(3, 16) - rat(1, 2) + rat(1, 4), rat(-1, 16));
}

fn primitive(problem: &Problem, role: Role, x: &BigRational) -> BigRational {
    let segment = problem
        .initial(role)
        .iter()
        .find(|s| s.start <= *x && *x <= s.end)
        .unwrap();
    &segment.value + &segment.slope * (x - &segment.start)
}

fn bounded_problem(boundary: Boundary, lower: Scalar, upper: Scalar) -> Problem {
    let parameters = problem(boundary, Scalar::ZERO).parameters();
    Problem::new(
        parameters,
        vec![Observation {
            outer_radius: parameters.outer_radius,
            amount: AmountBounds::new(lower, upper).unwrap(),
        }],
    )
    .unwrap()
}

#[test]
fn amount_bounds_reject_invalid_claims_and_preserve_stored_endpoints() {
    for (lower, upper) in [
        (Scalar::integer(-1), Scalar::ZERO),
        (Scalar::ONE, Scalar::ZERO),
    ] {
        assert_eq!(
            AmountBounds::new(lower, upper),
            Err(InputError::AmountBounds)
        );
    }
    for (lower, upper) in [(f64::NAN, 1.), (0., f64::INFINITY), (-1., 1.), (1., 0.)] {
        assert_eq!(
            AmountBounds::from_stored_bounds(lower, upper),
            Err(InputError::AmountBounds)
        );
    }
    let zero = AmountBounds::exact(Scalar::ZERO).unwrap();
    assert_eq!(AmountBounds::from_stored_bounds(-0., 0.).unwrap(), zero);
    for value in [f64::from_bits(1), f64::MIN_POSITIVE, 0.1, f64::MAX] {
        let bounds = AmountBounds::from_stored_bounds(value, value).unwrap();
        let exact = BigRational::from_float(value).unwrap();
        assert_eq!(bounds.lower(), &exact);
        assert_eq!(bounds.upper(), &exact);
    }
    let parameters = problem(Boundary::Closed, Scalar::ZERO).parameters();
    let overfull = Observation {
        outer_radius: parameters.outer_radius,
        amount: AmountBounds::new(Scalar::ZERO, Scalar::ONE).unwrap(),
    };
    assert!(matches!(
        Problem::new(parameters, vec![overfull]),
        Err(InputError::Observations)
    ));
}

#[test]
fn closed_wall_and_capacity_use_opposite_amount_extrema() {
    let volume = rat(61, 192);
    let lower = scalar(60, 192);
    let problem = bounded_problem(Boundary::Closed, lower, scalar(61, 192));
    assert_eq!(
        problem.closed_value(Role::UpperDeficit),
        &(integer(5) * &volume - lower.exact())
    );
    assert_eq!(
        problem.closed_value(Role::LowerDeficit),
        &(integer(4) * &volume)
    );
    assert_eq!(
        problem.fallback(scalar(1, 4)).unwrap().upper(),
        &rat(5, 768)
    );
    let point = bounded_problem(Boundary::Closed, lower, lower);
    assert_eq!(
        point.fallback(scalar(1, 4)).unwrap(),
        problem.fallback(scalar(1, 4)).unwrap()
    );
    let controlled = bounded_problem(Boundary::Controlled(Scalar::ZERO), lower, scalar(61, 192));
    assert_eq!(
        controlled.fallback(scalar(1, 4)).unwrap().upper(),
        &rat(1141, 4800)
    );
}

#[test]
fn full_shell_uncertainty_keeps_fallback_and_problem_identity() {
    for boundary in [Boundary::Closed, Boundary::Controlled(Scalar::ZERO)] {
        let problem = bounded_problem(boundary, Scalar::ZERO, scalar(61, 192));
        let pair = fallback_pair();
        let result = evaluate(&problem, &pair, &mut budget()).unwrap();
        assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
        assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
        assert!(std::ptr::eq(result.problem(), &problem));
        assert_eq!(
            result.problem().observations()[0].amount.upper(),
            &rat(61, 192)
        );
    }
}

#[test]
fn bounded_amounts_can_establish_positive_release_with_initial_margin() {
    for boundary in [Boundary::Closed, Boundary::Controlled(Scalar::ZERO)] {
        let problem = bounded_problem(boundary, Scalar::ZERO, scalar(1, 4096));
        let mut pair = fallback_pair();
        pair.lower_deficit = shifted_history(
            scalar(257, 256),
            &[Scalar::ZERO, Scalar::ONE],
            &[scalar(1269, 1280)],
            scalar(1, 4),
            rat(9, 2),
            rat(1, 4),
        );
        let result = evaluate(&problem, &pair, &mut budget()).unwrap();
        assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
        assert_eq!(result.interval().lower(), &rat(53603891, 1258291200));
        assert!(result.interval().lower() > &integer(0));
    }
}

#[test]
fn a_point_certificate_does_not_authorize_wider_observations() {
    let pair = improving_pair();
    let point = problem(Boundary::Closed, Scalar::ZERO);
    assert_eq!(
        evaluate(&point, &pair, &mut budget()).unwrap().refinement(),
        Refinement::InequalitiesVerified
    );
    let widened = bounded_problem(Boundary::Closed, Scalar::ZERO, scalar(1, 8));
    refused(&widened, &pair, Stage::Initial);
    let result = evaluate(&widened, &pair, &mut Budget::new(0, 0).unwrap()).unwrap();
    assert_eq!(
        result.refinement(),
        Refinement::Unverified(CheckError::Operations)
    );
    assert_eq!(result.interval(), &widened.fallback(scalar(1, 4)).unwrap());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn bernstein_bounds_contain_independent_power_evaluation(coefficients in prop::array::uniform16(-5i64..=5), t in 0i64..=20, y in 0i64..=20) {
        let graph = Graph::new(std::array::from_fn(|i| std::array::from_fn(|j| Scalar::integer(coefficients[4*i+j]))));
        let time = arithmetic::Bounds { lo: rat(1, 7), hi: rat(5, 7) };
        let space = arithmetic::Bounds { lo: rat(1, 9), hi: rat(8, 9) };
        let mut credit = budget();
        let mut arithmetic = Arithmetic(&mut credit);
        let derived = Poly::graph(&graph).mul(&Poly::time().pow(5, &mut arithmetic).unwrap(), &mut arithmetic).unwrap();
        let range = derived.range(&time, &space, &mut arithmetic).unwrap();
        let tt = &time.lo + (&time.hi - &time.lo) * rat(t, 20);
        let yy = &space.lo + (&space.hi - &space.lo) * rat(y, 20);
        let mut value = integer(0);
        for i in 0..4 {
            for j in 0..4 { value += integer(coefficients[4*i+j]) * tt.pow(i as i32) * yy.pow(j as i32); }
        }
        value *= tt.pow(5);
        prop_assert!(range.lo <= value && value <= range.hi);
    }

    #[test]
    fn scalar_order_is_exact_at_full_input_width(n in any::<i64>(), m in any::<i64>(), d in 1u64.., e in 1u64..) {
        let left = scalar(n, d);
        let right = scalar(m, e);
        prop_assert_eq!(left.cmp(&right), left.exact().cmp(&right.exact()));
    }

    #[test]
    fn stored_observation_bounds_match_independent_rational_decoding(bits in any::<u64>()) {
        let value = f64::from_bits(bits);
        let bounds = AmountBounds::from_stored_bounds(value, value);
        if value.is_finite() && value >= 0. {
            let expected = BigRational::from_float(value).unwrap();
            let bounds = bounds.unwrap();
            prop_assert_eq!(bounds.lower(), &expected);
            prop_assert_eq!(bounds.upper(), &expected);
        } else {
            prop_assert_eq!(bounds, Err(InputError::AmountBounds));
        }
    }

    #[test]
    fn uncertain_initial_extremes_cover_profiles_and_widen_monotonically(
        values in prop::array::uniform8(0i64..=8), slack in 0i64..=8,
    ) {
        let ends = [rat(1, 3), rat(729, 1536), rat(125, 192)];
        let volumes = [&ends[1] - &ends[0], &ends[2] - &ends[1]];
        let widths = [&volumes[0] / integer(4), &volumes[1] / integer(4)];
        let amounts: [BigRational; 2] = std::array::from_fn(|shell| {
            values[4*shell..4*shell+4].iter().map(|v| rat(*v, 8) * &widths[shell]).sum()
        });
        let parameters = problem(Boundary::Closed, Scalar::ZERO).parameters();
        let make = |scale: i64| Problem::new(parameters, (0..2).map(|shell| {
            let radius = [scalar(9, 8), scalar(5, 4)][shell];
            let margin = &volumes[shell] * rat(slack * scale, 16);
            let lower = (&amounts[shell] - &margin).max(integer(0));
            let upper = (&amounts[shell] + &margin).min(volumes[shell].clone());
            Observation { outer_radius: radius, amount: AmountBounds::new(input(&lower), input(&upper)).unwrap() }
        }).collect()).unwrap();
        let tight = make(1);
        let wide = make(2);
        let mut material = integer(0);
        let mut x = ends[0].clone();
        for (i, value) in values.into_iter().enumerate() {
            for j in 0..=3 {
                let offset = &widths[i/4] * rat(j, 3);
                let xx = &x + &offset;
                let deficit = integer(5) * (&xx - &ends[0]) - (&material + rat(value, 8) * &offset);
                let lo = primitive(&tight, Role::LowerDeficit, &xx);
                let hi = primitive(&tight, Role::UpperDeficit, &xx);
                prop_assert!(lo <= deficit && deficit <= hi);
                prop_assert!(primitive(&wide, Role::LowerDeficit, &xx) <= lo);
                prop_assert!(hi <= primitive(&wide, Role::UpperDeficit, &xx));
            }
            material += rat(value, 8) * &widths[i/4];
            x += &widths[i/4];
        }
        for p in [&tight, &wide] {
            let low: BigRational = p.observations().iter().map(|o| o.amount.lower()).sum();
            let high: BigRational = p.observations().iter().map(|o| o.amount.upper()).sum();
            prop_assert_eq!(p.closed_value(Role::UpperDeficit), &(integer(5) * (&x - &ends[0]) - low));
            prop_assert_eq!(p.closed_value(Role::LowerDeficit), &(integer(5) * (&x - &ends[0]) - high));
        }
        prop_assert!(tight.fallback(scalar(1, 4)).unwrap().upper() <= wide.fallback(scalar(1, 4)).unwrap().upper());
    }

    #[test]
    fn initial_extremes_cover_profiles_with_the_same_two_shell_amounts(values in prop::array::uniform8(0i64..=8)) {
        let ends = [rat(1, 3), rat(729, 1536), rat(125, 192)];
        let widths = [(&ends[1] - &ends[0]) / integer(4), (&ends[2] - &ends[1]) / integer(4)];
        let amounts: [BigRational; 2] = std::array::from_fn(|shell| {
            values[4*shell..4*shell+4].iter().map(|v| rat(*v, 8) * &widths[shell]).sum()
        });
        let parameters = problem(Boundary::Closed, Scalar::ZERO).parameters();
        let problem = Problem::new(parameters, vec![
            Observation { outer_radius: scalar(9, 8), amount: AmountBounds::exact(input(&amounts[0])).unwrap() },
            Observation { outer_radius: scalar(5, 4), amount: AmountBounds::exact(input(&amounts[1])).unwrap() },
        ]).unwrap();
        let mut material = integer(0);
        let mut x = ends[0].clone();
        for (i, value) in values.into_iter().enumerate() {
            for j in 0..=3 {
                let offset = &widths[i/4] * rat(j, 3);
                let xx = &x + &offset;
                let concentration_integral = &material + rat(value, 8) * &offset;
                let deficit = integer(5) * (&xx - &ends[0]) - concentration_integral;
                prop_assert!(primitive(&problem, Role::LowerDeficit, &xx) <= deficit);
                prop_assert!(deficit <= primitive(&problem, Role::UpperDeficit, &xx));
            }
            material += rat(value, 8) * &widths[i/4];
            x += &widths[i/4];
        }
        prop_assert_eq!(primitive(&problem, Role::LowerDeficit, &x), primitive(&problem, Role::UpperDeficit, &x));
    }
}
