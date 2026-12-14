use super::super::{PRESSURE_DEPTH, PRESSURE_POINT, WORK, natural};
use super::CellCurlRow;
use crate::comparison::{
    CURL_TOLERANCE_DENOMINATOR, DifferenceInterval, ToleranceDecision, phase_box, point_interval,
    receipt_curl_difference, tolerance,
};
use crate::test_trials::two_cell_refinement;
use navier::free_surface::response::{
    Budget, CellLocalTime, Loads, MODES, Operator, Parameters, Receipt, Traction, VerticalOrder,
    VorticityCoefficient, VorticityDepth,
};
use num_bigint::BigInt;
use num_rational::BigRational;

fn shear(pa: f64) -> Loads {
    let mut load = [Traction::ZERO; MODES];
    // Cartesian y shear, cosine phase of the (1, 0) mode.
    load[0].shear[1][0] = pa;
    load
}

fn exact(value: &VorticityCoefficient) -> BigRational {
    let exponent = value.binary_exponent();
    let scale = BigInt::from(1) << exponent.unsigned_abs();
    let numerator = BigInt::from(natural(value.numerator()));
    let denominator = BigInt::from(natural(value.denominator()));
    let numerator = if value.is_negative() {
        -numerator
    } else {
        numerator
    };
    if exponent < 0 {
        BigRational::new(numerator, denominator * scale)
    } else {
        BigRational::new(numerator * scale, denominator)
    }
}

fn direct_vertical_curl(receipt: &Receipt<'_>, budget: &mut Budget) -> [BigRational; 2] {
    let depth = VorticityDepth::new(PRESSURE_DEPTH).unwrap();
    let time = CellLocalTime::new(0.75).unwrap();
    let point = receipt
        .vorticity(depth, time, budget)
        .unwrap()
        .point(PRESSURE_POINT)
        .unwrap();
    let interval = &point.components()[2];
    [exact(interval.lower()), exact(interval.upper())]
}

#[test]
fn signed_successor_ramp_exceeds_between_three_passing_nodes() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let [mut candidate_budget, mut hold_budget] = [Budget::new(WORK), Budget::new(WORK)];
    let loads = [0.0, 1.0 / 32.0, -1.0 / 256.0].map(shear);
    let [candidate, hold] = two_cell_refinement(
        &coarse,
        &fine,
        loads,
        [&mut candidate_budget, &mut hold_budget],
    );
    let depth = VorticityDepth::new(PRESSURE_DEPTH).unwrap();
    let nodes = [0.0, 0.5, 1.0].map(|theta| {
        receipt_curl_difference(
            (&candidate, &mut candidate_budget),
            (&hold, &mut hold_budget),
            depth,
            CellLocalTime::new(theta).unwrap(),
        )
        .unwrap()
    });
    let phases = phase_box(PRESSURE_POINT);
    let tolerance = tolerance(CURL_TOLERANCE_DENOMINATOR);
    for node in &nodes {
        let vertical = point_interval(&node[2], &phases);
        assert_eq!(vertical.decision(&tolerance), ToleranceDecision::Within);
    }

    let [candidate_lower, candidate_upper] =
        direct_vertical_curl(&candidate, &mut candidate_budget);
    let [hold_lower, hold_upper] = direct_vertical_curl(&hold, &mut hold_budget);
    let interior =
        DifferenceInterval::new(candidate_lower - hold_upper, candidate_upper - hold_lower);
    assert!(interior.lower() > &tolerance);

    let row = CellCurlRow::compare(1, nodes.each_ref(), &phases);
    let vertical = &row.components[2];
    assert_eq!(
        vertical.peak.decision(&tolerance),
        ToleranceDecision::Exceeds
    );
    assert!(vertical.peak.lower() >= interior.lower());
    assert!(vertical.concealed_at_start(&tolerance));
    assert!(vertical.witness > BigRational::new(1.into(), 2.into()));
    assert!(vertical.witness < BigRational::from_integer(1.into()));
}
