use super::*;
use crate::reciprocal_graph::TraceInterval;

fn problem(n: usize, waves: Vec<[i32; 2]>) -> Problem {
    let mass = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| if i == j { Q::ONE } else { Q::ZERO })
                .collect()
        })
        .collect();
    Problem {
        mass,
        viscosity: vec![vec![Q::ZERO; n]; n],
        restoring: vec![Q::ONE; 2 * waves.len()],
        wind: from_fn(|_| vec![Q::ZERO; n]),
        waves,
        duration: Q::ONE,
    }
}

fn trace<const N: usize>(rows: &[[f64; N]]) -> Matrix<TraceInterval> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|&word| TraceInterval {
                    lower: word,
                    upper: word,
                })
                .collect()
        })
        .collect()
}

#[test]
fn b4_uses_only_the_retained_stages_and_spends_their_residual() {
    let old = problem(1, vec![[1, 0]]);
    let full = problem(3, vec![[1, 0]]);
    let full_trace = trace(&[[1.0, 1.0, 1.0], [0.0; 3]]);
    let source = State {
        velocity: vec![1e-6],
        height: vec![0.0; 2],
    };
    let mut old_step = advance::solve(&old, &source, trace(&[[1.0], [0.0]])).unwrap();
    let prepared = Prepared::new(&full, &full_trace).unwrap();

    // The incoming pressure is zero, yet the retained stage heights generate
    // a nonzero return. The enriched primal has not been formed yet.
    let (prediction, old_cert) = b4(&old, &source, &old_step, &prepared).unwrap();
    assert_eq!(prediction.velocity_stage_rows, 6);
    assert!(prediction.observers.iter().all(|obs| obs.interval[1] < 0));

    old_step.stages[0].height[0] += 1e-8;
    let (wider, perturbed_old) = b4(&old, &source, &old_step, &prepared).unwrap();
    assert!(wider.source_error_square_upper > prediction.source_error_square_upper);
    for (a, b) in prediction.observers.iter().zip(&wider.observers) {
        assert!(b.radius_upper > a.radius_upper);
    }
    old_step.trace[0][0].upper = 2.0;
    assert!(matches!(
        b4(&old, &source, &old_step, &prepared),
        Err(Error::NonNestedB4)
    ));

    let embedded = State {
        velocity: vec![1e-6, 0.0, 0.0],
        height: source.height.clone(),
    };
    let stages = prepared.solve(&embedded, &full.wind).unwrap();
    let full_cert = certificate::verify_stages(&full, &embedded, &full_trace, &stages).unwrap();
    prediction.check_difference(&full_cert, &old_cert).unwrap();
    wider.check_difference(&full_cert, &perturbed_old).unwrap();
}

#[test]
fn b5_predicts_signed_subsets_with_one_chart_before_all_primal_solves() {
    let mut problem = problem(3, vec![[1, 0], [0, 4]]);
    problem.wind[0][0] = Q::new(1.into(), 1_000_000.into());
    let trace = trace(&[[1.0, 1.0, 0.0], [0.0; 3], [0.0, 0.0, 1.0], [0.0; 3]]);
    let prepared = Prepared::new(&problem, &trace).unwrap();
    let predictor = B5::new(&prepared, 1).unwrap();
    let delta = |a, b| State {
        velocity: vec![0.0, a, b],
        height: vec![0.0; 4],
    };
    let input = delta(1e-6, 2e-6);
    let joint = predictor.predict(&input).unwrap();
    let first = predictor.predict(&delta(1e-6, 0.0)).unwrap();
    let second = predictor.predict(&delta(0.0, 2e-6)).unwrap();
    let reversed = predictor.predict(&delta(-1e-6, -2e-6)).unwrap();
    let empty = predictor.predict(&delta(0.0, 0.0)).unwrap();
    assert_eq!(joint.velocity_stage_rows, 6);
    assert!(joint.observers[0].interval[0] > 0);
    assert_eq!(first.observers[1].interval, joint.observers[1].interval);
    assert!(second.observers[1].interval[0] <= 0 && second.observers[1].interval[1] >= 0);
    assert_eq!(reversed.rhs_square_upper, joint.rhs_square_upper);
    assert_eq!(empty.rhs_square_upper, Q::ZERO);
    joint.check_additivity([&first, &second]).unwrap();
    for ((positive, negative), zero) in joint
        .observers
        .iter()
        .zip(&reversed.observers)
        .zip(&empty.observers)
    {
        assert_eq!(
            negative.interval,
            [-positive.interval[1], -positive.interval[0]]
        );
        assert_eq!(negative.radius_upper, positive.radius_upper);
        assert_eq!(zero.interval, [0, 0]);
        assert_eq!(zero.radius_upper, Q::ZERO);
        assert_eq!(zero.decision, Decision::WithinTolerance);
    }
    let mut invalid = input.clone();
    invalid.height[1] = 1e-12;
    assert!(matches!(
        predictor.predict(&invalid),
        Err(Error::InvalidB5Perturbation)
    ));

    let carry = State {
        velocity: vec![3e-6, 1e-6, 2e-6],
        height: vec![4e-6; 4],
    };
    let reset = State {
        velocity: vec![3e-6, 0.0, 0.0],
        height: carry.height.clone(),
    };
    let audit = predictor.audit();
    let primal = |state, wind| {
        let stages = prepared.solve(state, wind).unwrap();
        audit.verify(state, &stages, wind).unwrap()
    };
    joint
        .check_difference(
            &primal(&carry, &problem.wind),
            &primal(&reset, &problem.wind),
        )
        .unwrap();
    joint
        .check_homogeneous(&primal(&input, &from_fn(|_| vec![Q::ZERO; 3])))
        .unwrap();
}

#[test]
fn b5_perturbed_transpose_residual_spends_the_observer_budget() {
    let problem = problem(2, vec![[1, 0]]);
    let trace = trace(&[[0.0, 1.0], [0.0, 0.0]]);
    let prepared = Prepared::new(&problem, &trace).unwrap();
    let mut predictor = B5::new(&prepared, 1).unwrap();
    let input = State {
        velocity: vec![0.0, 1e-6],
        height: vec![0.0; 2],
    };
    let nominal = predictor.predict(&input).unwrap();
    assert_eq!(nominal.observers[0].decision, Decision::ExceedsTolerance);
    let mut adjoint = prepared.transpose(&[2.0_f64.sqrt(), 0.0]).unwrap();
    // Changing only a height multiplier leaves the weak source pairing alone.
    adjoint[0].height[0] += 0.25;
    let [origin, _] = certificate::cosine_weights(&problem.waves).next().unwrap();
    predictor.duals.observers[0] =
        CertifiedDual::check(predictor.audit(), &[origin, Bounds::ZERO], &adjoint).unwrap();
    let degraded = predictor.predict(&input).unwrap();
    let [before, after] = [&nominal.observers[0], &degraded.observers[0]];
    assert!(after.dual_residual_square_upper > before.dual_residual_square_upper);
    assert!(after.radius_upper > before.radius_upper);
    assert!(after.interval[0] < before.interval[0] && before.interval[1] < after.interval[1]);
    assert_eq!(after.decision, Decision::Inconclusive);

    let stages = prepared.solve(&input, &problem.wind).unwrap();
    let primal = predictor
        .audit()
        .verify(&input, &stages, &problem.wind)
        .unwrap();
    degraded.check_homogeneous(&primal).unwrap();
}
