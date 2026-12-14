use super::*;

fn closed_problem(amount: AmountBounds) -> Problem {
    Problem::new(
        Parameters {
            epsilon: scalar(1, 2),
            kappa: Scalar::ONE,
            outer_radius: Scalar::integer(2),
            minimum_radius: scalar(1, 2),
            boundary: Boundary::Closed,
        },
        vec![Observation {
            outer_radius: Scalar::integer(2),
            amount,
        }],
    )
    .unwrap()
}

// Reference cubic-quadratic polynomial: P(z,y) = (8/3 - (1 + delta*z)^3/3) * (s*y + q*y^2).
fn graph(end_radius: Scalar, s: BigRational, q: BigRational) -> Proposal {
    let delta = end_radius.exact() - integer(1);
    let length = [
        rat(7, 3),
        -&delta,
        -delta.pow(2),
        -delta.pow(3) / integer(3),
    ];
    let space = [integer(0), s, q, integer(0)];
    let coefficients =
        std::array::from_fn(|i| std::array::from_fn(|j| input(&(&length[i] * &space[j]))));
    Proposal::new(
        Scalar::ONE,
        Mesh::new(vec![Scalar::ZERO, Scalar::ONE]).unwrap(),
        vec![Slab::new(scalar(1, 4), end_radius, vec![Graph::new(coefficients)]).unwrap()],
    )
    .unwrap()
}

fn empty_pair() -> Pair {
    Pair {
        upper_deficit: graph(scalar(7, 8), integer(2), integer(0)),
        lower_deficit: graph(scalar(255, 256), rat(3, 2), rat(1, 8)),
    }
}

#[test]
fn reported_positive_release_witness_passes_the_production_checker() {
    let problem = closed_problem(AmountBounds::exact(Scalar::ZERO).unwrap());
    let pair = empty_pair();
    let mut work = budget();
    let result = evaluate(&problem, &pair, &mut work).unwrap();
    assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
    assert_eq!(result.interval().lower(), &rat(195841, 25165824));
    assert_eq!(result.interval().upper(), &rat(169, 768));
    assert!(result.checked_history().is_some());
    assert!(std::ptr::eq(result.problem(), &problem));
    assert!(std::ptr::eq(result.proposals(), &pair));
    assert_eq!(
        result.operations() + work.remaining_operations(),
        MAX_OPERATIONS
    );
    assert_eq!(result.boxes() + work.remaining_boxes(), MAX_BOXES);

    let mut exhausted = Budget::new(0, MAX_BOXES).unwrap();
    let refused = evaluate(&problem, &pair, &mut exhausted).unwrap();
    assert_eq!(refused.interval(), &problem.fallback(scalar(1, 4)).unwrap());
    assert!(refused.checked_history().is_none());
}

#[test]
fn the_other_admissible_preparation_has_exactly_zero_release() {
    let problem = closed_problem(AmountBounds::exact(scalar(7, 3)).unwrap());
    let stationary = graph(Scalar::ONE, integer(1), integer(0));
    let pair = Pair {
        upper_deficit: stationary.clone(),
        lower_deficit: stationary,
    };
    let result = evaluate(&problem, &pair, &mut budget()).unwrap();
    assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
    assert_eq!(result.interval().lower(), &integer(0));
    assert_eq!(result.interval().upper(), &integer(0));
}

#[test]
fn a_release_witness_for_empty_liquid_does_not_enclose_every_preparation() {
    let problem = closed_problem(AmountBounds::new(Scalar::ZERO, scalar(7, 3)).unwrap());
    let pair = empty_pair();
    let result = evaluate(&problem, &pair, &mut budget()).unwrap();
    assert!(matches!(result.refinement(), Refinement::Unverified(_)));
    assert_eq!(result.interval(), &problem.fallback(scalar(1, 4)).unwrap());
    assert_eq!(result.interval().lower(), &integer(0));
    assert!(result.checked_history().is_none());
}

#[test]
fn outward_auxiliary_motion_keeps_the_physical_release_intersection() {
    let problem = closed_problem(AmountBounds::exact(Scalar::ZERO).unwrap());
    let mut pair = empty_pair();
    pair.lower_deficit = graph(scalar(17, 16), integer(1), integer(0));
    let result = evaluate(&problem, &pair, &mut budget()).unwrap();
    assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
    assert_eq!(result.interval().lower(), &integer(0));
    assert_eq!(result.interval().upper(), &rat(169, 768));
    assert!(result.checked_history().is_some());
}
