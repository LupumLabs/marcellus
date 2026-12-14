use super::*;
use crate::{
    JOIN_CELL, Operator, Options, Parameters, Vertical, handoff_scan::MatchedTrials, parse, run,
};
use std::ffi::OsString;

fn q(numerator: i64, denominator: i64) -> BigRational {
    BigRational::new(numerator.into(), denominator.into())
}

fn zero_field() -> ModalCurlDifference {
    from_fn(|_| from_fn(|_| BigRational::ZERO))
}

fn analytic_rule(
    mut field: impl FnMut(BigRational, BigRational) -> ModalCurlDifference,
) -> VolumeCurlRow {
    let exact_node = |bits| BigRational::from_float(f64::from_bits(bits)).unwrap();
    VolumeCurlRule::new()
        .measure(1, |depth, time| {
            Ok(field(exact_node(depth.bits()), exact_node(time.bits())))
        })
        .unwrap()
        .0
}

#[test]
fn phase_energy_uses_the_full_orthonormal_catalogue_and_unit_measure() {
    let row = analytic_rule(|r, theta| {
        let mut field = zero_field();
        let shape = r.pow(2) * theta;
        // Six distinct amplitudes of one shape have sum of squares 91.
        field[0] = from_fn(|phase| &shape * BigInt::from(phase + 1));
        field[1][3] = q(-2, 1);
        field
    });
    assert_eq!(row.components, [q(91, 15), q(4, 1), q(0, 1)]);
    assert_eq!(row.total(), q(151, 15));
}

#[test]
fn mixed_signed_cross_terms_and_full_degree_are_integrated_exactly() {
    let row = analytic_rule(|r, theta| {
        let mut field = zero_field();
        let product = &r * &theta;
        let mixed = &product - product.pow(2) * BigInt::from(2);
        // Opposite phase amplitudes each contribute the same square. Within
        // each phase the mixed monomials have a negative cross term.
        field[0][0] = mixed.clone();
        field[0][1] = -mixed;
        field[2][PHASES - 1] = r.pow(9) * theta.pow(2);
        field
    });
    let mixed = q(1, 9) - q(4, 16) + q(4, 25);
    assert_eq!(row.components, [mixed * BigInt::from(2), q(0, 1), q(1, 95)]);
}

#[test]
fn rms_decisions_use_exact_values_and_the_vector_passes_only_at_its_own_limit() {
    let limit = tolerance(CURL_TOLERANCE_DENOMINATOR).pow(2);
    let mut row = VolumeCurlRow {
        boundary: 1,
        components: [limit.clone(), BigRational::ZERO, BigRational::ZERO],
    };
    assert_eq!(
        rms_decision(&row.total(), &limit),
        ToleranceDecision::Within
    );

    // This contribution is smaller than a Q64 step. The exact sum fails
    // even though its outward lower endpoint rounds down to the limit.
    row.components[1] = q(1, 2).pow(80);
    assert!(
        row.components
            .iter()
            .all(|value| rms_decision(value, &limit) == ToleranceDecision::Within)
    );
    let total = row.total();
    let [lower, _] = DifferenceInterval::new(total.clone(), total.clone())
        .outward_words(PROBE_POINT_FRACTIONAL_BITS);
    assert_eq!(
        BigRational::new(lower, BigInt::from(1) << PROBE_POINT_FRACTIONAL_BITS),
        limit
    );
    assert_eq!(rms_decision(&total, &limit), ToleranceDecision::Exceeds);
}

#[test]
fn hold_has_exact_zero_in_every_successor() {
    let report = run(Options {
        vertical: Vertical::Hold,
        volume_curl: true,
        ..Options::default()
    })
    .unwrap();
    assert!(report.handoff_scan.is_none() && report.cell_curl.is_none());
    let rows = report.volume_curl.unwrap().rows;
    assert_eq!(rows.len(), CELLS - 1);
    for row in rows {
        assert_eq!(row.components, from_fn(|_| BigRational::ZERO));
        assert_eq!(row.total(), BigRational::ZERO);
    }
}

#[test]
fn refinement_has_positive_energy_after_an_exact_zero_start_at_every_depth() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let mut trials = MatchedTrials::new(&coarse, &fine, JOIN_CELL, None).unwrap();
    let (row, _) = VolumeCurlRule::new()
        .measure(JOIN_CELL, |depth, time| {
            let reading = trials.curl_at_depth(depth, time)?;
            if time.bits() == 0.0_f64.to_bits() {
                assert_eq!(reading, zero_field());
            }
            Ok(reading)
        })
        .unwrap();
    assert!(
        row.components
            .iter()
            .all(|value| value > &BigRational::ZERO)
    );
}

#[test]
fn volume_appends_after_the_legacy_reports_and_covers_every_successor() {
    let args = ["--vertical-enstrophy", "--handoff-scan", "--cell-curl"];
    let parse_args = |args: &[&str]| parse(args.iter().map(OsString::from)).unwrap().unwrap();
    let legacy = parse_args(&args);
    assert!(!parse_args(&[]).volume_curl && !legacy.volume_curl);
    let standalone = parse_args(&["--volume-curl"]);
    assert!(standalone.volume_curl && !standalone.cell_curl && !standalone.handoff_scan);
    let all = parse(
        args.into_iter()
            .chain(["--volume-curl"])
            .map(OsString::from),
    )
    .unwrap()
    .unwrap();
    assert!(all.volume_curl && all.cell_curl && all.handoff_scan && all.vertical_enstrophy);

    let mut old_output = Vec::new();
    run(legacy).unwrap().write(&mut old_output).unwrap();
    let mut new_output = Vec::new();
    let report = run(all).unwrap();
    report.write(&mut new_output).unwrap();
    assert!(new_output.starts_with(&old_output));
    let extra = std::str::from_utf8(&new_output[old_output.len()..]).unwrap();
    assert!(extra.starts_with("\nMatched full-volume curl difference\n"));
    let volume = report.volume_curl.unwrap();
    assert_eq!(
        volume
            .rows
            .iter()
            .map(|row| row.boundary)
            .collect::<Vec<_>>(),
        (1..CELLS).collect::<Vec<_>>()
    );
    for row in &volume.rows {
        for component in CURL_COMPONENTS.into_iter().chain(["curl_total"]) {
            let start = boundary_time(row.boundary);
            let end = boundary_time(row.boundary + 1);
            assert!(extra.lines().any(|line| {
                line.starts_with(&format!("{},{start},{end},{component},", row.boundary))
            }));
        }
    }
}
