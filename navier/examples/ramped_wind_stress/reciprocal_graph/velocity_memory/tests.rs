use super::*;
use crate::{PRESSURE_DEPTH, PRESSURE_POINT, WORK, commit_cell, start_ramp, transfer_cell};
use navier::free_surface::response::{Budget, Operator, Parameters};

fn ratio(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn recorded<'o>(fine: &'o Operator, coarse: &'o Operator) -> (Receipt<'o>, Receipt<'o>) {
    let (mut state, mut probe) = start_ramp(fine, PRESSURE_POINT, PRESSURE_DEPTH).unwrap();
    let mut budget = Budget::new(WORK);
    for i in 0..JOIN_CELL - 1 {
        commit_cell(&mut state, &mut probe, None, i, &mut budget).unwrap();
    }
    let previous = commit_cell(&mut state, &mut probe, None, JOIN_CELL - 1, &mut budget).unwrap();
    let (mut state, _) =
        transfer_cell(state, coarse, &previous, &mut probe, None, &mut budget).unwrap();
    let first = commit_cell(&mut state, &mut probe, None, JOIN_CELL, &mut budget).unwrap();
    let following = commit_cell(&mut state, &mut probe, None, JOIN_CELL + 1, &mut budget).unwrap();
    (first.into_receipt(), following.into_receipt())
}

fn in_range(interval: [f64; 2], [min, max]: [f64; 2]) {
    let [lo, hi] = interval;
    assert!(min < lo && lo <= hi && hi < max, "{interval:?}");
}

#[test]
fn real_coarsen_transfers_added_velocity_under_the_same_complete_height_graph() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let (first, following) = recorded(&fine, &coarse);

    let slab = Slab::enriched(&first);
    let (forms, flat) = slab
        .problem(&first, slab.velocity_waves().to_vec())
        .unwrap();
    // For (1,4), |k|²=17, beta0=r² and chi0=r. These exact diagonal
    // integrals exercise the kinetic and strain terms of both new sectors.
    let [p, t] = [18, 22];
    assert_eq!(forms.mass[p][p], ratio(1, 5) + ratio(4, 51));
    assert_eq!(
        forms.viscosity[p][p],
        (ratio(20, 3) + ratio(4, 17) + ratio(17, 5)) * ratio(1, 8)
    );
    assert_eq!(forms.mass[t][t], ratio(17, 3));
    assert_eq!(forms.viscosity[t][t], ratio(85, 6));
    assert_eq!(forms.mass[p][p], forms.mass[p + 1][p + 1]);
    assert_eq!(forms.mass[p][t], Q::ZERO);
    assert_eq!(forms.viscosity[p][t], Q::ZERO);
    assert_eq!(flat[6][p], Q::ONE);
    assert_eq!(forms.restoring[6], ratio(25, 8));
    assert!(
        forms
            .wind
            .iter()
            .all(|load| load[18..].iter().all(|word| *word == Q::ZERO))
    );

    // A reset on a source whose new velocities already vanish is identity.
    let source = slab.receipt_state(first.source(), slab.velocity_waves().len());
    let (reset, delta) = reset_sources(&slab, &source, [true, true]);
    assert!(same_words(&source.height, &reset.height));
    assert!(same_words(&source.velocity, &reset.velocity));
    assert!(
        delta
            .velocity
            .iter()
            .chain(&delta.height)
            .all(|&value| value == 0.0)
    );

    assembly::chart_checked().unwrap();
    let arm = Arm::new(&first, &following).unwrap();
    assert_eq!(arm.velocity_rows, [18, 30]);
    assert_eq!(arm.clocks[0].stages, [13.0 / 48.0, 5.0 / 16.0]);
    assert_eq!(arm.clocks[1].stages, [1.0 / 3.0, 3.0 / 8.0]);
    assert_eq!(
        [arm.b4.chart.graph_pairs, arm.b4.chart.height_pairs],
        [3, 38]
    );
    assert_eq!(
        [arm.b5.chart.graph_pairs, arm.b5.chart.height_pairs],
        [38, 371]
    );
    assert_eq!(arm.b5.chart.axes, [17, 34]);
    assert!(arm.b5.chart.wet_depth > 0.9956);

    let b4 = &arm.b4.comparison;
    let b5 = &arm.b5.comparison;
    for (comparison, point, square, point_decision) in [
        (b4, [52e6, 54e6], [0.08e6, 0.1e6], Decision::WithinTolerance),
        (
            b5,
            [115e6, 116e6],
            [0.28e6, 0.30e6],
            Decision::ExceedsTolerance,
        ),
    ] {
        let [origin_dual, square_dual] = &comparison.prediction.observers;
        assert_eq!(origin_dual.decision, point_decision);
        assert_eq!(square_dual.decision, Decision::WithinTolerance);
        in_range(origin_dual.interval.map(|x| x as f64), point);
        in_range(square_dual.interval.map(|x| x as f64), square);
        in_range(comparison.primal[0].map(|x| x as f64), point);
        in_range(comparison.primal[1].map(|x| x as f64), square);
    }
    in_range(b5.added_pair_origin.map(|x| x as f64), [116e6, 117e6]);
    let pressure = arm.b4.added_pressure_acceleration.outward().unwrap();
    in_range(pressure, [3.0e-6, 3.1e-6]);

    let b4 = &arm.b4.enriched;
    assert_eq!(b4.source.speed.outward().unwrap(), [0.0; 2]);
    in_range(b4.endpoint.speed.outward().unwrap(), [1.38e-6, 1.39e-6]);
    in_range(b4.endpoint.curl.outward().unwrap(), [1.80e-6, 1.81e-6]);
    assert_eq!(arm.b5.reset.source.speed.outward().unwrap(), [0.0; 2]);
    in_range(
        arm.b5.carry.endpoint.speed.outward().unwrap(),
        [6.40e-6, 6.42e-6],
    );
    in_range(
        arm.b5.reset.endpoint.speed.outward().unwrap(),
        [5.54e-6, 5.56e-6],
    );
    let memory = &arm.b5.homogeneous;
    in_range(memory.endpoint.speed.outward().unwrap(), [0.86e-6, 0.88e-6]);
    in_range(memory.endpoint.curl.outward().unwrap(), [7.64e-8, 7.65e-8]);
    assert!(upper(&arm.b5.superposition_error_upper).unwrap() < 1e-14);
    assert!(upper(&memory.certificate.residual_square_upper).unwrap() < 1e-37);
    for pair in &arm.b5.single_wave {
        assert_eq!(pair.observers[0].decision, Decision::WithinTolerance);
    }
    let [first, second] = &arm.b5.single_wave;
    let [first_origin, first_square] = &first.observers;
    let [second_origin, second_square] = &second.observers;
    assert!(0 < first_origin.interval[0] && first_origin.interval[1] < second_origin.interval[0]);
    assert!(0 < second_square.interval[0] && second_square.interval[1] < first_square.interval[0]);
}
