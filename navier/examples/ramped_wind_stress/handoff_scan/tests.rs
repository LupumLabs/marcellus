use super::super::comparison::ToleranceDecision;
use super::super::{JOIN_CELL, Options, Parameters, Vertical, parse, run as run_example};
use super::*;
use navier::free_surface::response::VORTICITY_WORK_BOUND;
use num_bigint::BigUint;
use num_rational::BigRational;
use std::ffi::OsString;

fn operator(order: VerticalOrder) -> Operator {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    Operator::new(parameters, order).unwrap()
}

fn fine_order() -> VerticalOrder {
    VerticalOrder::new(4, 3).unwrap()
}

fn masks() -> Masks {
    let options = Options::default();
    [options.before_mask, options.after_mask]
}

fn compare_boundary(
    source: &Operator,
    target: &Operator,
    boundary: usize,
    masks: Masks,
) -> io::Result<ScanRow> {
    let mut trials = MatchedTrials::new(source, target, boundary, Some(masks))?;
    let start = trials.curl_at(CellLocalTime::new(0.0).unwrap())?;
    trials.scan_row(boundary, &start, &phase_box(PRESSURE_POINT))
}

#[test]
fn coarsen_scan_appends_to_the_join_and_enstrophy_and_samples_each_boundary() {
    let plain = parse(["--vertical", "coarsen"].map(OsString::from))
        .unwrap()
        .unwrap();
    assert!(!plain.handoff_scan);
    let enstrophy = parse(["--vertical", "coarsen", "--vertical-enstrophy"].map(OsString::from))
        .unwrap()
        .unwrap();
    assert!(!enstrophy.handoff_scan);
    let extended = parse(
        [
            "--vertical",
            "coarsen",
            "--handoff-scan",
            "--vertical-enstrophy",
        ]
        .map(OsString::from),
    )
    .unwrap()
    .unwrap();
    assert!(extended.handoff_scan && extended.vertical_enstrophy);
    assert_eq!(extended.vertical, Vertical::Coarsen);

    let mut base_output = Vec::new();
    let base = run_example(plain).unwrap();
    assert!(base.handoff_scan.is_none());
    base.write(&mut base_output).unwrap();
    let mut enstrophy_output = Vec::new();
    run_example(enstrophy)
        .unwrap()
        .write(&mut enstrophy_output)
        .unwrap();
    assert!(enstrophy_output.starts_with(&base_output));
    let mut extended_output = Vec::new();
    let report = run_example(extended).unwrap();
    report.write(&mut extended_output).unwrap();
    assert!(extended_output.starts_with(&enstrophy_output));
    let extra = std::str::from_utf8(&extended_output[enstrophy_output.len()..]).unwrap();
    assert!(extra.starts_with("\nMatched single-handoff scan\n"));
    assert!(extra.contains("full,5,0.3125\nquarter,4,0.25\n"));
    assert!(extra.contains("pressure,1,0.0625,none,none\n"));
    assert!(extra.contains(
        "curl_x,1,0.0625,none,none\ncurl_y,1,0.0625,none,none\ncurl_z,2,0.125,none,none\n"
    ));

    let scan = report.handoff_scan.as_ref().unwrap();
    assert_eq!(
        scan.rows.iter().map(|row| row.boundary).collect::<Vec<_>>(),
        (1..CELLS).collect::<Vec<_>>()
    );
    for row in &scan.rows {
        assert!(extra.lines().any(|line| line.starts_with(&format!(
            "{},{},",
            row.boundary,
            boundary_time(row.boundary)
        ))));
        assert_eq!(
            row.pressure
                .decision(&tolerance(PRESSURE_TOLERANCE_DENOMINATOR)),
            ToleranceDecision::Exceeds
        );
        assert!(row.curl[0].lower() > &tolerance(CURL_TOLERANCE_DENOMINATOR));
        assert!(row.curl[1].lower() > &tolerance(CURL_TOLERANCE_DENOMINATOR));
    }
    let join = &scan.rows[JOIN_CELL - 1];
    assert_eq!(join.cameras, report.cameras);

    // The main join reports the candidate jump. Subtract the independently
    // followed fine-order hold jump to recover the scan's matched comparison.
    let fine = operator(fine_order());
    let control = run_trial(
        &fine,
        &fine,
        JOIN_CELL,
        TrialReadout::ScanHold,
        PRESSURE_SITE,
        0,
    )
    .unwrap();
    let control_pressure = control.pressure_jump_q64.unwrap();
    assert_ne!(control_pressure, [BigInt::ZERO, BigInt::ZERO]);
    assert_eq!(
        join.pressure.outward_words(PROBE_POINT_FRACTIONAL_BITS),
        [
            &report.pressure.lower_q64 - &control_pressure[1],
            &report.pressure.upper_q64 - &control_pressure[0],
        ]
    );
}

#[test]
fn observation_masks_change_only_the_camera_bounds() {
    let fine = operator(fine_order());
    let coarse = operator(VerticalOrder::STARTING);
    let [all, one] = masks();
    let a = compare_boundary(&fine, &coarse, JOIN_CELL, [all, one]).unwrap();
    let b = compare_boundary(&fine, &coarse, JOIN_CELL, [one, all]).unwrap();
    assert_eq!(a.pressure, b.pressure);
    assert_eq!(a.curl, b.curl);
    for index in 0..CAMERAS.len() {
        assert_eq!(a.cameras[0][index].upper_q32, BigUint::ZERO);
        assert_eq!(b.cameras[1][index].upper_q32, BigUint::ZERO);
        assert_eq!(a.cameras[1][index], b.cameras[0][index]);
        assert!(a.cameras[1][index].upper_q32 > BigUint::ZERO);
    }
}

#[test]
fn hold_and_refine_have_exact_zero_start_right_curl_difference() {
    let fine = operator(fine_order());
    let coarse = operator(VerticalOrder::STARTING);
    let hold = compare_boundary(&coarse, &coarse, JOIN_CELL, masks()).unwrap();
    let refine = compare_boundary(&coarse, &fine, JOIN_CELL, masks()).unwrap();
    for row in [&hold, &refine] {
        for curl in &row.curl {
            assert_eq!([curl.lower(), curl.upper()], [&BigRational::ZERO; 2]);
        }
    }
    assert!(hold.pressure.lower() <= &BigRational::ZERO);
    assert!(hold.pressure.upper() >= &BigRational::ZERO);
    let pressure_tolerance = tolerance(PRESSURE_TOLERANCE_DENOMINATOR);
    assert_eq!(
        hold.pressure.decision(&pressure_tolerance),
        ToleranceDecision::Within
    );
    assert!(refine.pressure.upper() < &-pressure_tolerance);
}

#[test]
fn matching_requires_original_predecessor_forcing_clocks_and_site_words() {
    let fine = operator(fine_order());
    let coarse = operator(VerticalOrder::STARTING);
    let candidate = run_trial(
        &fine,
        &coarse,
        JOIN_CELL,
        TrialReadout::ScanCandidate(masks()),
        PRESSURE_SITE,
        0,
    )
    .unwrap();
    let mut hold = run_trial(
        &fine,
        &fine,
        JOIN_CELL,
        TrialReadout::CurlOnly,
        PRESSURE_SITE,
        0,
    )
    .unwrap();
    assert!(hold.pressure_jump_q64.is_none());
    let valid = |hold: &Trial<'_>| {
        validate_pair(&candidate, hold, &fine, &coarse, JOIN_CELL, PRESSURE_SITE).is_ok()
    };
    assert!(valid(&hold));
    assert!(!valid(&candidate));

    let original = hold.words;
    hold.words[2][1].transfer.previous.stage_transverse[0][0] ^= 1;
    assert!(!valid(&hold));
    hold.words = original;
    hold.words[0][1].successor.original_load[1][2][1] ^= 1;
    assert!(!valid(&hold));
    hold.words = original;
    hold.words[1][0].successor.stage_times[0] ^= 1;
    assert!(!valid(&hold));
    hold.words = original;
    hold.words[1][1].successor.source_poloidal[0] ^= 1;
    assert!(!valid(&hold));
    hold.words = original;
    let state = fine.rest(0.0).unwrap();
    hold.site = ResponseProbe::bind(
        &state,
        [TurnCoordinate::from_word(0); 2],
        candidate.site.depth(),
    )
    .location();
    assert!(!valid(&hold));
}

#[test]
fn volume_reads_each_node_once_per_arm_independent_of_masks_and_probe_site() {
    let fine = operator(fine_order());
    let coarse = operator(VerticalOrder::STARTING);
    let rule = VolumeCurlRule::new();
    let compare = |masks, site| {
        let mut trials = MatchedTrials::new_at(&fine, &coarse, JOIN_CELL, masks, site, 0).unwrap();
        let remaining = |trials: &MatchedTrials<'_>| {
            [
                trials.candidate.budget.remaining(),
                trials.hold.budget.remaining(),
            ]
        };
        let before = remaining(&trials);
        let result = rule
            .measure(JOIN_CELL, |depth, time| trials.curl_at_depth(depth, time))
            .unwrap();
        assert_eq!(
            remaining(&trials),
            before.map(|work| work - 30 * VORTICITY_WORK_BOUND)
        );
        result
    };
    let reference = compare(None, PRESSURE_SITE);
    let masks = [0, 5].map(|bits| HorizontalObservationMask::from_bits(bits).unwrap());
    assert_eq!(compare(Some(masks), PRESSURE_SITE), reference);
    let off_grid_site = ([TurnCoordinate::from_word(0); 2], 5.0 / 16.0);
    assert_eq!(compare(Some(masks), off_grid_site), reference);
}

#[test]
fn first_proven_exceedance_preserves_an_earlier_unresolved_sample() {
    use ToleranceDecision::{Exceeds, Unresolved, Within};
    assert_eq!(
        first_exceedance([(1, Within), (2, Unresolved), (3, Unresolved), (4, Exceeds)]),
        (Some(4), Some(2))
    );
    assert_eq!(
        first_exceedance([(1, Within), (2, Exceeds), (3, Unresolved)]),
        (Some(2), None)
    );
    assert_eq!(
        first_exceedance([(1, Within), (2, Unresolved), (3, Within)]),
        (None, Some(2))
    );
    assert_eq!(first_exceedance([(1, Within)]), (None, None));
}
