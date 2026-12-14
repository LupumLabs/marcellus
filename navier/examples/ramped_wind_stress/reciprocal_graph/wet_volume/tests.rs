use super::*;
use crate::handoff_scan::MatchedTrials;
use crate::reciprocal_graph::decision::{Decision, HEIGHT_TOLERANCE_FM, classify};
use navier::free_surface::response::{Operator, Parameters, VerticalOrder};

fn measure_coarsen_arm(arm: usize, detail: Detail<&Receipt<'_>>) -> ArmReport {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let trials = MatchedTrials::new(&fine, &coarse, JOIN_CELL, None).unwrap();
    super::super::assembly::chart_checked().unwrap();
    ArmReport::measure(ARMS[arm], trials.successors()[arm], detail).unwrap()
}

#[test]
fn real_coarsen_reports_wet_volume_effect_and_separates_observers() {
    let report = measure_coarsen_arm(0, Detail::Volume);
    assert_eq!(report.order, [2, 1]);
    assert_eq!([report.stage_rows, report.height_rows], [60, 76]);
    assert!(report.wet_depth > 0.997);
    assert!(report.cross_wave_mass_entries > 0 && report.cross_wave_strain_entries > 0);
    assert!(report.pivot_lower.iter().all(|lower| *lower > Q::ZERO));
    let [point, square] = report.deltas[2].heights;
    assert!(point[0] > 1_560_000_000 && point[1] < 1_570_000_000);
    assert!(square[0] > 62_000_000 && square[1] < 63_000_000);
    assert!(point[1] - point[0] <= 4 && square[1] - square[0] <= 4);
    let [point_interaction, square_interaction] = report.interaction;
    assert!(point_interaction[1] < -1_000_000);
    assert!(square_interaction[1] < -2_000_000);

    // These RMS values describe the difference field in the common wet domain.
    let full = &report.deltas[2];
    let ratio = |n: i64, d: i64| Q::new(n.into(), d.into());
    assert!(full.speed.lower() > ratio(40, 1_000_000));
    assert!(full.speed.upper() < ratio(43, 1_000_000));
    assert!(full.curl.lower() > ratio(180, 1_000_000));
    assert!(full.curl.upper() < ratio(185, 1_000_000));
    assert!(full.viscous_dissipation.lower() > Q::ZERO);
    let max_radius = ratio(1, 1_000_000_000_000_000);
    assert!(
        report
            .radius_upper
            .into_iter()
            .all(|[q, r]| q > Q::ZERO && r < max_radius)
    );
}

#[test]
fn matched_hold_square_exceeds_tolerance_only_with_both_wet_forms() {
    let report = measure_coarsen_arm(1, Detail::Volume);
    assert_eq!(report.order, [4, 3]);

    let [mass, strain, both] = report.deltas.as_slice() else {
        panic!("expected both individual wet-form controls and the combined advance");
    };
    let square_decision = |delta: &Measured| {
        let [lower, upper] = delta.heights[1];
        classify(lower, upper, HEIGHT_TOLERANCE_FM)
    };
    assert_eq!(square_decision(mass), Decision::WithinTolerance);
    assert_eq!(square_decision(strain), Decision::WithinTolerance);
    assert_eq!(square_decision(both), Decision::ExceedsTolerance);
    assert!(both.heights[1][0] > 0);
    let square_interaction = report.interaction[1];
    assert!(square_interaction[1] < 0, "{square_interaction:?}");
}

#[test]
fn nonlinear_flags_preserve_the_highest_requested_detail() {
    for flags in [
        ["--wet-volume", "--wet-nonlinear", "--wet-kinetic-power"],
        ["--wet-nonlinear", "--wet-kinetic-power", "--wet-volume"],
    ] {
        let options = crate::parse(flags.map(std::ffi::OsString::from))
            .unwrap()
            .unwrap();
        assert_eq!(options.wet_detail, Some(Detail::Nonlinear));
    }
}

#[test]
fn chart_handoff_includes_nonlinear_detail_in_any_flag_order() {
    for flags in [
        ["--wet-chart-handoff", "--wet-nonlinear", "--wet-volume"],
        [
            "--wet-kinetic-power",
            "--wet-nonlinear",
            "--wet-chart-handoff",
        ],
    ] {
        let options = crate::parse(flags.map(std::ffi::OsString::from))
            .unwrap()
            .unwrap();
        assert_eq!(
            options.wet_detail,
            Some(Detail::Following(SuccessorDetail::ChartHandoff, ()))
        );
    }
}

#[test]
fn moving_stages_preserve_the_next_cell_in_any_flag_order() {
    for flags in [
        ["--wet-moving-stages", "--wet-volume", "--wet-chart-handoff"],
        [
            "--wet-nonlinear",
            "--wet-chart-handoff",
            "--wet-moving-stages",
        ],
    ] {
        let options = crate::parse(flags.map(std::ffi::OsString::from))
            .unwrap()
            .unwrap();
        assert_eq!(
            options.wet_detail,
            Some(Detail::Following(SuccessorDetail::MovingStages, ()))
        );
    }
}

#[test]
fn moving_ball_requires_a_strict_gain_and_allows_self_map_equality() {
    use super::super::moving_decision::{SCALE, admit};
    assert!(admit(SCALE - 3, 2, 1));
    assert!(!admit(SCALE - 3, 2, 2));
    assert!(!admit(SCALE - 3, 3, 0));
    assert!(!admit(SCALE, 0, 0));
    assert!(!admit(0, u64::MAX, 0));
    assert!(!admit(u64::MAX, u64::MAX, u64::MAX));
}

#[test]
fn source_family_includes_the_full_moving_comparison_in_any_flag_order() {
    for flags in [
        [
            "--wet-source-family",
            "--wet-moving-stages",
            "--wet-chart-handoff",
        ],
        [
            "--wet-nonlinear",
            "--wet-chart-handoff",
            "--wet-source-family",
        ],
    ] {
        let options = crate::parse(flags.map(std::ffi::OsString::from))
            .unwrap()
            .unwrap();
        assert_eq!(
            options.wet_detail,
            Some(Detail::Following(SuccessorDetail::SourceFamily, ()))
        );
    }
}

#[test]
fn freezing_a_stage_chart_changes_the_local_root_on_matched_water() {
    let options =
        crate::parse(["--vertical", "hold", "--wet-source-family"].map(std::ffi::OsString::from))
            .unwrap()
            .unwrap();
    let mut output = Vec::new();
    crate::run(options).unwrap().write(&mut output).unwrap();
    let output = String::from_utf8(output).unwrap();
    let row = |name: &str, kind: &str| {
        let fields = |arm| {
            let prefix = format!("{name},{arm},{kind}");
            output
                .lines()
                .find_map(|line| line.strip_prefix(&prefix))
                .unwrap()
        };
        let candidate = fields("candidate");
        assert_eq!(candidate, fields("hold"));
        candidate
            .split(',')
            .map(|entry| entry.parse::<f64>().unwrap())
            .collect::<Vec<_>>()
    };
    let moving = row("moving_wet_residual", "moving,");
    let frozen = row("moving_wet_residual", "frozen_on_moving,");
    assert!(moving[1] < 1e-9 && frozen[0] > 1e-5);
    for stage in ["1,", "2,"] {
        let values = row("moving_wet_stage", stage);
        assert!(values[0] > 0.9 && values[1] > 0.0);
    }
    let delta = row("moving_wet_delta", "");
    assert!(delta[0] > -5.31e9 && delta[1] < -5.30e9);
    assert!(delta[2] > -2.07e9 && delta[3] < -2.05e9);
    assert!(delta[4] > 0.0 && delta[6] > 0.0);
    let family = row("wet_source_delta", "");
    for (bound, nominal) in [
        (&family[0..2], &delta[0..2]),
        (&family[2..4], &delta[2..4]),
        (&family[4..6], &delta[4..6]),
        (&family[6..8], &family[4..6]),
        (&family[8..10], &delta[6..8]),
    ] {
        assert!(bound[0] <= nominal[0] && nominal[1] <= bound[1]);
    }
    assert!(family[1] < -5.30e9 && family[3] < -2.05e9);
    assert!(family[6] > 0.0 && family[8] > 0.0);
    let input = row("wet_source_input", "");
    assert!(input[0] > 0.0 && input[1] > 0.0 && input[2] > 0.5);
    assert!(input[3] > 0.0 && input[3] < 1.0);
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "full refine replay: cargo test --release --example ramped_wind_stress real_refine_resolves_source_family_comparison"
)]
fn real_refine_resolves_source_family_comparison() {
    let options =
        crate::parse(["--vertical", "refine", "--wet-source-family"].map(std::ffi::OsString::from))
            .unwrap()
            .unwrap();
    let mut output = Vec::new();
    crate::run(options).unwrap().write(&mut output).unwrap();
    let text = String::from_utf8(output).unwrap();
    let row = |record: &str, arm: &str| {
        let prefix = format!("{record},{arm},");
        text.lines()
            .find(|line| line.starts_with(&prefix))
            .unwrap_or_else(|| panic!("missing {record} for {arm}"))
    };
    let field = |record, arm, column| {
        row(record, "arm")
            .split(',')
            .zip(row(record, arm).split(','))
            .find(|(name, _)| *name == column)
            .unwrap_or_else(|| panic!("missing {column} in {record} for {arm}"))
            .1
    };
    for (arm, finite_space, [origin_um, square_um], speed_um_per_s) in [
        (
            "candidate",
            [4, 3, 70, 75],
            [(-7.1, -6.8), (-3.0, -2.7)],
            (85.0, 100.0),
        ),
        (
            "hold",
            [2, 1, 30, 38],
            [(-5.5, -5.1), (-2.2, -1.9)],
            (30.0, 36.0),
        ),
    ] {
        let sizes = [
            "poloidal_order",
            "transverse_order",
            "velocity_rows_per_stage",
            "height_pairs",
        ]
        .map(|name| {
            field("moving_wet_system", arm, name)
                .parse::<usize>()
                .unwrap()
        });
        assert_eq!(sizes, finite_space, "{arm} admitted space");

        for ([lo, hi], (min_um, max_um)) in [
            (["point_lo_fm", "point_hi_fm"], origin_um),
            (["quarter_square_lo_fm", "quarter_square_hi_fm"], square_um),
        ] {
            let read = |record| [lo, hi].map(|key| field(record, arm, key).parse::<i64>().unwrap());
            let [lower, upper] = read("wet_source_delta");
            let [nominal_lo, nominal_hi] = read("moving_wet_delta");
            assert!(lower <= nominal_lo && nominal_lo <= nominal_hi && nominal_hi <= upper);
            if arm == "candidate" {
                assert!(
                    lower < nominal_lo && nominal_hi < upper,
                    "{arm} {lo} includes source variation"
                );
            }
            assert!(
                (upper - lower) as f64 * 1.0e-6 < 1.0,
                "{arm} {lo} width exceeds 1 nm"
            );
            assert!(
                lower as f64 * 1.0e-9 > min_um && upper as f64 * 1.0e-9 < max_um,
                "{arm} {lo} interval [{lower}, {upper}] fm"
            );
        }

        let [speed_lo, speed_hi] = [
            "source_wet_speed_difference_rms_lo_m_s",
            "source_wet_speed_difference_rms_hi_m_s",
        ]
        .map(|name| field("wet_source_delta", arm, name).parse::<f64>().unwrap() * 1.0e6);
        let (speed_min, speed_max) = speed_um_per_s;
        assert!(
            speed_min < speed_lo && speed_lo <= speed_hi && speed_hi < speed_max,
            "{arm} source-domain speed difference [{speed_lo}, {speed_hi}] µm/s"
        );
    }
}

#[test]
fn chart_moments_match_the_radau_tableau_through_the_admitted_degree() {
    use super::super::chart_moment::radau_excess;
    let third = Q::new(1.into(), 3.into());
    for degree in 0..=10 {
        let (n, d) = radau_excess(degree).unwrap();
        let quadrature =
            Q::new(3.into(), 4.into()) * third.pow(degree as i32) + Q::new(1.into(), 4.into());
        assert_eq!(
            Q::new(n.into(), d.into()),
            quadrature - Q::new(1.into(), (degree + 1).into())
        );
    }
    assert_eq!(radau_excess(11), None);
    assert_eq!(radau_excess(u32::MAX), None);
}

#[test]
fn zero_volume_chart_refresh_changes_the_following_water_motion() {
    let options =
        crate::parse(["--vertical", "hold", "--wet-chart-handoff"].map(std::ffi::OsString::from))
            .unwrap()
            .unwrap();
    let mut bytes = Vec::new();
    crate::run(options).unwrap().write(&mut bytes).unwrap();
    let text = String::from_utf8(bytes).unwrap();
    let read = |record: &str, column: &str| {
        let row = |arm| {
            let prefix = format!("{record},{arm},");
            text.lines().find(|line| line.starts_with(&prefix)).unwrap()
        };
        let position = row("arm")
            .split(',')
            .position(|name| name == column)
            .unwrap();
        let values = ["candidate", "hold"].map(|arm| row(arm).split(',').nth(position).unwrap());
        assert_eq!(values[0], values[1], "matched hold {record} {column}");
        values[0].parse::<f64>().unwrap()
    };
    let sweep = |column| read("wet_chart_sweep", column);
    assert_eq!(sweep("mean_volume_change_lo_m"), 0.0);
    assert_eq!(sweep("mean_volume_change_hi_m"), 0.0);
    assert!(sweep("swept_energy_hi_j_m2") < -2.0e-7);
    assert!(sweep("radau_minus_swept_lo_j_m2") > 9.0e-16);
    assert!(sweep("radau_minus_swept_hi_j_m2") < 1.0e-15);

    let delta = |column| read("wet_successor_delta", column);
    assert!(delta("point_lo_fm") > -7.33e9 && delta("point_hi_fm") < -7.31e9);
    assert!(delta("quarter_square_lo_fm") > -2.90e9 && delta("quarter_square_hi_fm") < -2.87e9);
    assert!(delta("updated_wet_speed_difference_rms_lo_m_s") > 4.4e-5);
    assert!(delta("middepth_curl_difference_rms_lo_s_inv") > 1.9e-4);
}

#[test]
fn local_ball_allows_boundary_membership_and_requires_strict_contraction() {
    use super::super::nonlinear_decision::{SCALE, admit};
    assert!(admit(SCALE - 1, 1, SCALE));
    assert!(!admit(SCALE, 0, 0));
    assert!(!admit(SCALE - 1, 2, 0));
    assert!(!admit(0, 0, SCALE + 1));
    assert!(!admit(u64::MAX, u64::MAX, u64::MAX));
}

#[test]
fn local_root_crosses_the_three_wave_power_tolerance_inside_one_wind_cell() {
    let trial = measure_coarsen_arm(0, Detail::Nonlinear).nonlinear.unwrap();
    assert!(trial.residual_square.upper() < trial.first_residual_square.lower());
    let tolerance = Q::new(150_000.into(), 1_000_000_000_000_i64.into());
    for stage in &trial.stages {
        let full = &stage.projections[0];
        assert!(full.defect_watts.is_zero());
        assert_eq!(full.rms_cap_watts, Q::ZERO);
    }
    let first = &trial.stages[0].projections[1];
    let second = &trial.stages[1].projections[1];
    assert!(first.defect_watts.lower() > Q::ZERO && first.defect_watts.upper() < tolerance);
    assert!(first.rms_cap_watts > tolerance);
    assert!(second.defect_watts.lower() > tolerance);
    let [wind, replay] = trial.paired;
    assert!(wind.heights[1][1] < -HEIGHT_TOLERANCE_FM);
    assert!(replay.heights[1][0] > 0 && replay.heights[1][1] < HEIGHT_TOLERANCE_FM);
    assert!(replay.speed.lower() > Q::ZERO && replay.curl.lower() > Q::ZERO);
}

#[test]
fn surface_power_and_forced_elevation_rank_the_two_arms_differently() {
    let options = crate::parse(
        ["--vertical", "coarsen", "--wet-kinetic-power"].map(std::ffi::OsString::from),
    )
    .unwrap()
    .unwrap();
    let mut output = Vec::new();
    crate::run(options).unwrap().write(&mut output).unwrap();
    let text = String::from_utf8(output).unwrap();
    let row = |prefix: &str| {
        text.lines()
            .find(|line| line.starts_with(prefix))
            .unwrap_or_else(|| panic!("missing row {prefix}"))
    };
    for (arm, decision, square_decision) in [
        (
            "candidate",
            "within_by_signed_work",
            Decision::ExceedsTolerance,
        ),
        ("hold", "exceeds", Decision::WithinTolerance),
    ] {
        let mask = row(&format!(
            "wet_kinetic_power_projection,{arm},2,5/16,wind_only,original_three,"
        ));
        assert!(mask.split(',').any(|field| field == decision), "{mask}");
        let updated = row(&format!(
            "wet_kinetic_power_projection,{arm},2,5/16,convective_replay,original_three,"
        ));
        assert!(
            updated.split(',').any(|field| field == "exceeds"),
            "{updated}"
        );

        let header = row("wet_kinetic_power_replay,arm,");
        let replay = row(&format!("wet_kinetic_power_replay,{arm},"));
        let field = |name| {
            header
                .split(',')
                .zip(replay.split(','))
                .find(|(key, _)| *key == name)
                .unwrap()
                .1
        };
        let square = ["square_delta_lo_fm", "square_delta_hi_fm"]
            .map(|name| field(name).parse::<i64>().unwrap());
        assert_eq!(
            classify(square[0], square[1], HEIGHT_TOLERANCE_FM),
            square_decision
        );
        let linear_upper: f64 = field("linear_residual_square_upper_j_m2_inv")
            .parse()
            .unwrap();
        let nonlinear_lower: f64 = field("nonlinear_residual_square_lo_j_m2_inv")
            .parse()
            .unwrap();
        assert!(nonlinear_lower > linear_upper && linear_upper > 0.0);
    }
}
