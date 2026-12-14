use super::super::{
    TraceInterval,
    decision::{Decision, HEIGHT_TOLERANCE_FM, classify},
};
use super::*;
use arithmetic::Bounds;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn observation(value: Q) -> Observation {
    Observation {
        lower: value.clone(),
        upper: value,
        radius: Q::ZERO,
    }
}

#[test]
fn mass_and_viscous_form_check_exact_pivots() {
    let mass = [vec![q(2, 1), Q::ONE], vec![Q::ONE, q(2, 1)]];
    let ldl = Ldl::factor(&mass, true).unwrap();
    let residual = [q(3, 1), q(-3, 1)].map(|r| Bounds([r.clone(), r]));
    assert_eq!(ldl.dual_square_upper(residual.into()), q(18, 1));

    let rank_one = [vec![Q::ONE; 2], vec![Q::ONE; 2]];
    assert!(Ldl::factor(&rank_one, false).is_some());
    assert!(Ldl::factor(&rank_one, true).is_none());
    let indefinite = [vec![Q::ZERO, Q::ONE], vec![Q::ONE, Q::ONE]];
    assert!(Ldl::factor(&indefinite, false).is_none());
    let nonsymmetric = [vec![Q::ONE, Q::ZERO], vec![Q::ONE, Q::ONE]];
    assert!(Ldl::factor(&nonsymmetric, false).is_none());
}

#[test]
fn rejects_missing_or_invalid_trace_entries() {
    let rows = vec![vec![TraceInterval {
        lower: 0.0,
        upper: 0.0,
    }]];
    assert!(Trace::new(&rows, 1, 1).is_ok());
    assert_eq!(Trace::new(&rows, 1, 2).err(), Some(Error::IncompleteTrace));
    assert_eq!(Trace::new(&rows, 2, 1).err(), Some(Error::IncompleteTrace));
    for [lower, upper] in [[1.0, 0.0], [0.0, f64::INFINITY], [f64::NAN, 0.0]] {
        assert_eq!(
            Trace::new(&[vec![TraceInterval { lower, upper }]], 1, 1).err(),
            Some(Error::InvalidTraceInterval)
        );
    }
}

fn equilibrium_fixture() -> (Problem, State, Step) {
    let problem = Problem {
        mass: vec![vec![q(2, 1)]],
        viscosity: vec![vec![Q::ZERO]],
        restoring: vec![q(4, 1); 2],
        wind: [vec![q(4, 1)], vec![q(4, 1)]],
        waves: vec![[1, 0]],
        duration: q(1, 16),
    };
    let initial = State {
        velocity: vec![0.0],
        height: vec![1.0, 0.0],
    };
    let step = Step {
        trace: [1.0, 0.0]
            .map(|x| vec![TraceInterval { lower: x, upper: x }])
            .into(),
        stages: [initial.clone(), initial.clone()],
    };
    (problem, initial, step)
}

#[test]
fn uses_both_stage_equations_and_rejects_missing_coordinates() {
    let (problem, initial, mut step) = equilibrium_fixture();
    let certificate = verify(&problem, &initial, &step).unwrap();
    assert_eq!(certificate.residual_square_upper, Q::ZERO);
    assert_eq!(certificate.endpoint_energy_radius_upper, Q::ZERO);

    step.stages[0].velocity[0] = 1.0;
    let certificate = verify(&problem, &initial, &step).unwrap();
    assert_eq!(certificate.residual_square_upper, q(3459, 256));
    assert!(certificate.point.radius > Q::ZERO);

    step.stages[0].velocity[0] = 0.0;
    step.stages[0].height[0] = 1.25;
    let certificate = verify(&problem, &initial, &step).unwrap();
    assert_eq!(certificate.residual_square_upper, q(3459, 2048));

    step.stages[0].height.pop();
    assert_eq!(
        verify(&problem, &initial, &step).err(),
        Some(Error::IncompleteState)
    );
    step.stages[0] = initial.clone();
    step.trace.pop();
    assert_eq!(
        verify(&problem, &initial, &step).err(),
        Some(Error::IncompleteTrace)
    );
}

#[test]
fn rejects_invalid_physical_problem_and_nonfinite_state() {
    let (mut problem, mut initial, step) = equilibrium_fixture();
    let mass_entry = std::mem::replace(&mut problem.mass[0][0], Q::ZERO);
    assert_eq!(
        verify(&problem, &initial, &step).err(),
        Some(Error::MassNotPositiveDefinite)
    );
    problem.mass[0][0] = mass_entry;

    problem.viscosity[0][0] = -Q::ONE;
    assert_eq!(
        verify(&problem, &initial, &step).err(),
        Some(Error::ViscousFormNotNonnegative)
    );
    problem.viscosity[0][0] = Q::ZERO;

    let wave = std::mem::take(&mut problem.waves[0]);
    assert_eq!(
        verify(&problem, &initial, &step).err(),
        Some(Error::InvalidWave)
    );
    problem.waves[0] = wave;

    let weight = std::mem::replace(&mut problem.restoring[0], Q::ZERO);
    assert_eq!(
        verify(&problem, &initial, &step).err(),
        Some(Error::InvalidProblem)
    );
    problem.restoring[0] = weight;

    initial.velocity[0] = f64::NAN;
    assert_eq!(
        verify(&problem, &initial, &step).err(),
        Some(Error::NonFiniteState)
    );
}

#[test]
fn point_and_square_use_normalized_cosines_and_signed_sinc() {
    let waves = [[1, 0], [0, 4], [0, 6]];
    let endpoint = [Q::ONE, q(20, 1), Q::ONE, q(-20, 1), Q::ONE, q(10, 1)];
    let [point, square] = observation::bounds(&waves, &vec![Q::ONE; 6], &endpoint, &Q::ZERO);
    assert_eq!(point.radius, Q::ZERO);
    assert_eq!(square.radius, Q::ZERO);
    assert!(point.lower.pow(2) <= q(18, 1) && point.upper.pow(2) >= q(18, 1));
    // These modes give the square reading (4 - 2 sqrt(2)/3) / pi.
    assert!(square.lower > q(97, 100));
    assert!(square.upper < q(98, 100));
}

#[test]
fn signed_differences_round_both_ways_at_tolerance() {
    let zero = observation(Q::ZERO);
    let tolerance = q(1, 10_000_000);
    let quarter_femtometre = q(1, 4_000_000_000_000_000);
    let above = observation(&tolerance + &quarter_femtometre);
    let below = observation(&tolerance - &quarter_femtometre);
    let [lo, hi] = difference_femtometres(&observation(tolerance), &zero).unwrap();
    assert_eq!([lo, hi], [HEIGHT_TOLERANCE_FM; 2]);
    assert_eq!(
        classify(lo, hi, HEIGHT_TOLERANCE_FM),
        Decision::WithinTolerance
    );
    let [lo, hi] = difference_femtometres(&above, &zero).unwrap();
    assert_eq!([lo, hi], [HEIGHT_TOLERANCE_FM, HEIGHT_TOLERANCE_FM + 1]);
    assert_eq!(
        classify(lo, hi, HEIGHT_TOLERANCE_FM),
        Decision::Inconclusive
    );
    let [lo, hi] = difference_femtometres(&zero, &below).unwrap();
    assert_eq!([lo, hi], [-HEIGHT_TOLERANCE_FM, -HEIGHT_TOLERANCE_FM + 1]);
    assert_eq!(
        classify(lo, hi, HEIGHT_TOLERANCE_FM),
        Decision::WithinTolerance
    );
}

#[test]
fn rejects_femtometre_overflow_for_reading_or_difference() {
    let far = observation(q(10_000, 1));
    assert_eq!(far.femtometres(), Err(Error::ObservationOutOfRange));

    let positive = observation(q(8_000, 1));
    let negative = observation(q(-8_000, 1));
    assert!(positive.femtometres().is_ok() && negative.femtometres().is_ok());
    assert_eq!(
        difference_femtometres(&positive, &negative),
        Err(Error::ObservationOutOfRange)
    );
    assert_eq!(
        difference_femtometres(&negative, &positive),
        Err(Error::ObservationOutOfRange)
    );
}
