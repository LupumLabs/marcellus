use super::*;
use crate::stretching::word_ratio;
use num_bigint::BigInt;
use std::ffi::OsString;

fn ratio(numerator: i64, denominator: i64) -> Q {
    Q::new(numerator.into(), denominator.into())
}

#[test]
fn graph_requires_finite_unique_pairs_and_a_positive_water_depth() {
    assembly::chart_checked().unwrap();
    assert!(
        Geometry::new(&[[1, 0]], &[0.25, -0.125], &Q::ONE)
            .unwrap()
            .wet_depth
            > 0.0
    );
    assert!(Geometry::new(&[[1, 0]], &[0.75, 0.0], &Q::ONE).is_err());
    assert!(Geometry::new(&[[1, 0]], &[f64::NAN, 0.0], &Q::ONE).is_err());
    assert!(Geometry::new(&[[1, 0]], &[0.0], &Q::ONE).is_err());
    assert!(Geometry::new(&[[1, 0], [1, 0]], &[0.0; 4], &Q::ONE).is_err());
    assert!(Geometry::new(&[[0, 0]], &[0.0; 2], &Q::ONE).is_err());
    assert!(Geometry::new(&[[-1, 0]], &[0.0; 2], &Q::ONE).is_err());
    assert!(
        Geometry::new(&[[1, 0]], &[0.0; 2], &Q::ONE)
            .unwrap()
            .support(6)
            .is_err()
    );
}

#[test]
fn outward_dyadics_contain_exact_rational_limbs_even_at_underflow() {
    let tiny = Q::new(1.into(), BigInt::from(1) << 1200);
    for value in [Q::ZERO, ratio(1, 3), ratio(-17, 3), tiny.clone(), -tiny] {
        let bounds = TraceInterval::rational(&value).unwrap();
        assert!(word_ratio(bounds.lower.to_bits()) <= value);
        assert!(value <= word_ratio(bounds.upper.to_bits()));
    }
}

#[test]
fn graph_band_accounts_for_both_signs_through_the_actual_basis_degree() {
    for (degree, first_pairs, following_pairs) in [(3, 30, 273), (5, 63, 1488)] {
        let graph = Geometry::new(&WAVES, &[0.0; RETAINED_HEIGHT_ROWS], &Q::ONE).unwrap();
        let first = graph.support(degree).unwrap();
        assert_eq!(first.len(), first_pairs);
        assert!(first.contains(&[1, -2]));
        let band = height_band(&WAVES, &[&first]).unwrap();
        let generated = vec![0.0; 2 * band.len()];
        let full = Geometry::new(&band, &generated, &Q::ONE).unwrap();
        let full = full.support(degree).unwrap();
        assert_eq!(full.len(), following_pairs);
        let following = height_band(&band, &[&first, &full]).unwrap();
        assert_eq!(following.len(), following_pairs);
        assert_eq!(following[..band.len()], band);
    }
}

#[test]
fn returning_generated_pressure_prevents_the_one_way_unforced_energy_gain() {
    let problem = Problem {
        mass: vec![vec![Q::ONE]],
        viscosity: vec![vec![Q::ZERO]],
        restoring: vec![Q::ONE, Q::ONE],
        wind: [vec![Q::ZERO], vec![Q::ZERO]],
        waves: vec![[2, 0]],
        duration: ratio(1, 16),
    };
    let trace = vec![
        vec![TraceInterval {
            lower: 2.0,
            upper: 2.0,
        }],
        vec![TraceInterval {
            lower: 0.0,
            upper: 0.0,
        }],
    ];
    // For the one-way model v'=0 and eta'=2v. Its unforced work defect
    // is positive or negative according to the incoming generated height.
    for (incoming, delta) in [(Q::ZERO, ratio(1, 128)), (-Q::ONE, ratio(-15, 128))] {
        let end = &incoming + ratio(1, 8);
        assert_eq!((end.pow(2) - incoming.pow(2)) / BigInt::from(2), delta);
    }
    let state = State {
        velocity: vec![1.0],
        height: vec![0.0; 2],
    };
    let coupled = advance::solve(&problem, &state, trace.clone()).unwrap();
    let velocity = coupled.stages[1].velocity[0];
    let height = coupled.stages[1].height[0];
    let change = (velocity * velocity + height * height - 1.0) / 2.0;
    assert!((change + 1.0 / 295426.0).abs() < 1e-14);
    let accepted = verify(&problem, &state, &coupled).unwrap();
    assert!(accepted.residual_square_upper < ratio(1, 10_i64.pow(18)));

    let one_way = Step {
        trace,
        stages: [1.0 / 24.0, 1.0 / 8.0].map(|height| State {
            velocity: vec![1.0],
            height: vec![height, 0.0],
        }),
    };
    let rejected = verify(&problem, &state, &one_way).unwrap();
    // Stage 2 alone contributes b_2 D² (2 eta_2)² = 1/16384.
    assert!(rejected.residual_square_upper > ratio(1, 16_384));
}

#[test]
fn real_coarsen_and_hold_use_the_complete_b5_band_and_separate_the_observers() {
    let options = crate::parse(["--vertical", "coarsen", "--reciprocal-graph"].map(OsString::from))
        .unwrap()
        .unwrap();
    let example = crate::run(options).unwrap();
    let report = example.graph.reciprocal.as_ref().unwrap();
    let fixtures = [
        (18, [30, 273], [438, 440], [6, 7]),
        (42, [63, 1488], [515, 518], [8, 9]),
    ];
    for (arm, (velocity_rows, bands, point_nm, square_nm)) in report.arms.iter().zip(fixtures) {
        assert_eq!(arm.velocity_rows, velocity_rows);
        assert_eq!(arm.bands, bands);
        let [first, following] = arm.clocks;
        assert_eq!([first.start, first.duration], [0.25, 1.0 / 16.0]);
        assert_eq!(first.stages, [13.0 / 48.0, 5.0 / 16.0]);
        assert_eq!(
            [following.start, following.duration],
            [first.stages[1], first.duration]
        );
        assert_eq!(following.stages, [1.0 / 3.0, 3.0 / 8.0]);

        let [full, projected] = &arm.following;
        assert_eq!(arm.first.trace_pairs, bands[0]);
        assert_eq!(full.graph_pairs, bands[0]);
        assert_eq!(projected.graph_pairs, WAVES.len());
        assert_eq!(full.trace_pairs, bands[1]);
        assert_eq!(projected.trace_pairs, bands[0]);
        assert!(arm.pressure_lower > 0.0);
        assert!(arm.first.wet_depth > 0.99 && projected.wet_depth > 0.99 && full.wet_depth > 0.99);

        let [point, square] = &arm.decisions;
        for (outcome, range_nm, decision) in [
            (point, point_nm, Decision::ExceedsTolerance),
            (square, square_nm, Decision::WithinTolerance),
        ] {
            let [lo, hi] = outcome.interval;
            assert_eq!(outcome.decision, decision);
            assert!(lo <= hi);
            assert!(lo > range_nm[0] * 1_000_000 && hi < range_nm[1] * 1_000_000);
            assert!(hi - lo < 100);
        }
    }
    let mut output = Vec::new();
    example.write(&mut output).unwrap();
    let output = String::from_utf8(output).unwrap();
    assert_eq!(
        output
            .lines()
            .filter(|line| line.starts_with("reciprocal_graph_difference,")
                && line.contains(",100000000,"))
            .count(),
        4
    );
}
