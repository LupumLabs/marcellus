use super::super::comparison::phase_box;
use super::super::{
    CellLocalTime, HorizontalObservationMask, JOIN_CELL, Operator, Options, PRESSURE_POINT,
    Parameters, handoff_scan::MatchedTrials, parse, run,
};
use super::*;
use std::ffi::OsString;

fn q(numerator: i64, denominator: i64) -> BigRational {
    BigRational::new(numerator.into(), denominator.into())
}

fn component_nodes(samples: [BigRational; 3]) -> [PhaseCoefficients; 3] {
    samples.map(|sample| {
        let mut node = std::array::from_fn(|_| BigRational::ZERO);
        node[0] = sample;
        node
    })
}

fn exact_phases() -> PhaseBox {
    std::array::from_fn(|_| [q(1, 1), q(1, 1)])
}

#[test]
fn a_signed_stationary_value_can_dominate_every_node() {
    for sign in [-1, 1] {
        let nodes = component_nodes([q(0, 1), q(sign * 15, 16), q(sign * 3, 4)]);
        let phases = exact_phases();
        let exposure = Exposure::compare(nodes.each_ref(), &phases);
        assert_eq!(exposure.peak, DifferenceInterval::new(q(1, 1), q(1, 1)));
        assert_eq!(exposure.witness, q(2, 3));
        for node in &nodes {
            assert!(point_interval(node, &phases).absolute().upper() < exposure.peak.lower());
        }
    }
}

#[test]
fn the_best_lower_witness_can_differ_from_the_upper_corner_maximizer() {
    let mut nodes = component_nodes([q(0, 1), q(1, 4), q(0, 1)]);
    nodes[1][1] = q(1, 2);
    nodes[2][1] = q(1, 1);
    let mut phases = exact_phases();
    phases[0] = [q(0, 1), q(10, 1)];

    // The unsigned upper envelope is 10*theta*(1-theta) + theta. Its
    // maximum is at 11/20, while the lower envelope is theta.
    let exposure = Exposure::compare(nodes.each_ref(), &phases);
    assert_eq!(exposure.peak, DifferenceInterval::new(q(1, 1), q(121, 40)));
    assert_eq!(exposure.witness, q(1, 1));
}

#[test]
fn degenerate_linear_and_constant_cases_preserve_earliest_ties_and_cancellation() {
    let phases = exact_phases();
    let linear = component_nodes([q(-3, 1), q(0, 1), q(3, 1)]);
    let exposure = Exposure::compare(linear.each_ref(), &phases);
    assert_eq!(exposure.peak, DifferenceInterval::new(q(3, 1), q(3, 1)));
    assert_eq!(exposure.witness, q(0, 1));

    let constant = component_nodes([q(-1, 3), q(-1, 3), q(-1, 3)]);
    let exposure = Exposure::compare(constant.each_ref(), &phases);
    assert_eq!(exposure.peak, DifferenceInterval::new(q(1, 3), q(1, 3)));
    assert_eq!(exposure.witness, q(0, 1));
    let [lower, upper] = exposure.peak.outward_words(PROBE_POINT_FRACTIONAL_BITS);
    let scale = BigInt::from(1) << PROBE_POINT_FRACTIONAL_BITS;
    assert_eq!(&lower * 3, &scale - 1);
    assert_eq!(&upper * 3, &scale + 2);

    let mut opposite_phases = phases;
    opposite_phases[PHASES - 1] = [q(-1, 1), q(-1, 1)];
    let cancelled = linear.map(|mut node| {
        node[PHASES - 1] = node[0].clone();
        node
    });
    let exposure = Exposure::compare(cancelled.each_ref(), &opposite_phases);
    assert_eq!(exposure.peak, DifferenceInterval::new(q(0, 1), q(0, 1)));
    assert_eq!(exposure.witness, q(0, 1));
}

#[test]
fn sign_sensitive_shared_phase_products_can_leave_the_lower_bound_at_zero() {
    let mut nodes = component_nodes([q(2, 1), q(2, 1), q(2, 1)]);
    for node in &mut nodes {
        node[1] = q(-4, 1);
    }
    let mut phases = exact_phases();
    phases[0] = [q(1, 4), q(3, 4)];
    phases[1] = [q(-1, 4), q(1, 2)];

    let exposure = Exposure::compare(nodes.each_ref(), &phases);
    assert_eq!(exposure.peak, DifferenceInterval::new(q(0, 1), q(5, 2)));
    assert_eq!(exposure.start, exposure.peak);
    assert_eq!(exposure.witness, q(0, 1));
}

#[test]
fn the_absolute_tolerance_includes_equality_and_leaves_straddles_unresolved() {
    use ToleranceDecision::{Exceeds, Unresolved, Within};
    let limit = tolerance(CURL_TOLERANCE_DENOMINATOR);
    let samples = component_nodes([-&limit, -&limit, -&limit]);
    for ([low, high], expected) in [([1, 1], Within), ([1, 2], Unresolved), ([2, 3], Exceeds)] {
        let mut phases = exact_phases();
        phases[0] = [q(low, 1), q(high, 1)];
        let exposure = Exposure::compare(samples.each_ref(), &phases);
        assert_eq!(exposure.peak.decision(&limit), expected);
        assert!(!exposure.concealed_at_start(&limit));
    }

    let samples = component_nodes([
        limit.clone(),
        &limit * BigInt::from(2),
        &limit * BigInt::from(3),
    ]);
    let exposure = Exposure::compare(samples.each_ref(), &exact_phases());
    assert!(exposure.concealed_at_start(&limit));
}

fn operator(order: VerticalOrder) -> Operator {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    Operator::new(parameters, order).unwrap()
}

fn nodal_readings(trials: &mut MatchedTrials<'_>) -> [ModalCurlDifference; 3] {
    [0.0, 0.5, 1.0].map(|theta| trials.curl_at(CellLocalTime::new(theta).unwrap()).unwrap())
}

#[test]
fn actual_refine_successor_curl_grows_after_the_exactly_zero_start() {
    let coarse = operator(VerticalOrder::STARTING);
    let fine = operator(VerticalOrder::new(4, 3).unwrap());
    let phases = phase_box(PRESSURE_POINT);
    let mut hold = MatchedTrials::new(&coarse, &coarse, JOIN_CELL, None).unwrap();
    let hold = nodal_readings(&mut hold);
    let hold = CellCurlRow::compare(JOIN_CELL, hold.each_ref(), &phases);
    let mut refine = MatchedTrials::new(&coarse, &fine, JOIN_CELL, None).unwrap();
    let refine = nodal_readings(&mut refine);
    let refine = CellCurlRow::compare(JOIN_CELL, refine.each_ref(), &phases);
    for (hold, refine) in hold.components.iter().zip(&refine.components) {
        let zero = DifferenceInterval::new(q(0, 1), q(0, 1));
        assert_eq!(hold.peak, zero);
        assert_eq!(hold.start, zero);
        assert_eq!(hold.witness, BigRational::ZERO);
        assert_eq!(refine.start, zero);
        assert!(refine.peak.lower() > &BigRational::ZERO);
        assert!(refine.concealed_at_start(&tolerance(CURL_TOLERANCE_DENOMINATOR)));
    }
}

#[test]
fn unsampled_actual_receipt_agrees_with_interpolation_on_all_axes_under_different_masks() {
    let coarse = operator(VerticalOrder::STARTING);
    let fine = operator(VerticalOrder::new(4, 3).unwrap());
    let phases = phase_box(PRESSURE_POINT);
    let mut unmasked = MatchedTrials::new(&fine, &coarse, JOIN_CELL, None).unwrap();
    let nodes = nodal_readings(&mut unmasked);
    let masks = [0, 5].map(|bits| HorizontalObservationMask::from_bits(bits).unwrap());
    let mut masked = MatchedTrials::new(&fine, &coarse, JOIN_CELL, Some(masks)).unwrap();
    assert_eq!(nodes, nodal_readings(&mut masked));
    let sample = masked
        .curl_at(CellLocalTime::new(3.0 / 8.0).unwrap())
        .unwrap();
    let bounds = CellCurlRow::compare(JOIN_CELL, nodes.each_ref(), &phases);
    let theta = q(3, 8);

    for (axis, component) in sample.iter().enumerate() {
        let exposure = &bounds.components[axis];
        let quadratics: [Quadratic; PHASES] = std::array::from_fn(|phase| {
            Quadratic::through_nodes(nodes.each_ref().map(|node| &node[axis][phase]))
        });
        assert_eq!(
            *component,
            quadratics
                .each_ref()
                .map(|polynomial| polynomial.at(&theta)),
        );
        assert!(
            component
                .iter()
                .any(|coefficient| coefficient != &BigRational::ZERO)
        );
        assert!(point_interval(component, &phases).absolute().upper() <= exposure.peak.upper());
        assert!(BigRational::ZERO <= exposure.witness && exposure.witness <= q(1, 1));
        let witness = quadratics
            .each_ref()
            .map(|polynomial| polynomial.at(&exposure.witness));
        assert_eq!(
            point_interval(&witness, &phases).absolute().lower(),
            exposure.peak.lower()
        );
    }
}

#[test]
fn whole_cell_report_is_opt_in_and_appended_after_both_legacy_sections() {
    let parse = |arguments: &[&str]| {
        parse(arguments.iter().map(OsString::from))
            .unwrap()
            .unwrap()
    };
    assert!(!parse(&[]).cell_curl);
    assert!(!parse(&["--vertical-enstrophy", "--handoff-scan"]).cell_curl);
    let only_cell = parse(&["--cell-curl"]);
    assert!(only_cell.cell_curl && !only_cell.handoff_scan && !only_cell.vertical_enstrophy);
    let all = parse(&["--handoff-scan", "--cell-curl", "--vertical-enstrophy"]);
    assert!(all.handoff_scan && all.cell_curl && all.vertical_enstrophy);

    let mut extended = Vec::new();
    let mut report = run(all).unwrap();
    report.write(&mut extended).unwrap();
    let cell_curl = report.cell_curl.take().unwrap();
    let mut legacy = Vec::new();
    report.write(&mut legacy).unwrap();
    assert!(extended.starts_with(&legacy));
    let extra = std::str::from_utf8(&extended[legacy.len()..]).unwrap();
    assert!(extra.starts_with("\nWhole-cell matched curl exposure\n"));
    assert!(extra.ends_with("curl_x,1,none,1\ncurl_y,1,none,1\ncurl_z,3,none,3\n"));
    assert_eq!(
        cell_curl
            .rows
            .iter()
            .map(|row| row.boundary)
            .collect::<Vec<_>>(),
        (1..CELLS).collect::<Vec<_>>()
    );
    for row in &cell_curl.rows {
        for component in CURL_COMPONENTS {
            let start = boundary_time(row.boundary);
            let end = boundary_time(row.boundary + 1);
            assert!(extra.lines().any(|line| {
                line.starts_with(&format!("{},{start},{end},{component},", row.boundary))
            }));
        }
    }

    let standalone = run(Options {
        cell_curl: true,
        ..Options::default()
    })
    .unwrap();
    assert!(standalone.handoff_scan.is_none());
    let mut standalone_output = Vec::new();
    standalone
        .cell_curl
        .unwrap()
        .write(&mut standalone_output)
        .unwrap();
    assert_eq!(standalone_output, extra.as_bytes());
}
