use super::{Detail, JOIN_CELL, Q, successor::check_ramp_tail};
use crate::{
    CELLS, DURATION, WORK, boundary_time,
    projected_convection::validate_receipt_join,
    reciprocal_graph::moving_decision::{SCALE, admit},
    traction_at,
};
use navier::free_surface::response::{
    Budget, Limits, Method, Operator, Parameters, Receipt, State, VerticalOrder,
};
use std::{collections::BTreeMap, ffi::OsString, io};

fn operator() -> Operator {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    Operator::new(parameters, VerticalOrder::STARTING).unwrap()
}

fn scheduled_receipt<'o>(state: &mut State<'o>, cell: usize, budget: &mut Budget) -> Receipt<'o> {
    let load = state
        .operator()
        .traction_cell(
            state.time(),
            DURATION,
            traction_at(cell),
            traction_at(cell + 1),
        )
        .unwrap();
    state
        .prepare(&load, Method::RadauIIA, Limits::default(), budget)
        .unwrap()
        .commit()
}

fn ramp_receipts(operator: &Operator) -> [Receipt<'_>; 4] {
    let mut state = operator.rest(0.0).unwrap();
    let mut budget = Budget::new(WORK);
    (0..CELLS)
        .map(|cell| scheduled_receipt(&mut state, cell, &mut budget))
        .skip(JOIN_CELL)
        .collect::<Vec<_>>()
        .try_into()
        .ok()
        .unwrap()
}

#[test]
fn wet_ramp_tail_keeps_the_deepest_detail_in_either_flag_order() {
    for flags in [
        ["--wet-ramp-tail", "--wet-source-family", "--wet-volume"],
        [
            "--wet-chart-handoff",
            "--wet-moving-stages",
            "--wet-ramp-tail",
        ],
    ] {
        let options = crate::parse(flags.map(OsString::from)).unwrap().unwrap();
        assert_eq!(options.wet_detail, Some(Detail::RampTail([(); 3])));
    }
}

#[test]
fn ramp_tail_checks_consecutive_native_receipts() {
    let operator = operator();
    let [b4, b5, b6, b7] = ramp_receipts(&operator);
    let [_, _, same_b6, same_b7] = ramp_receipts(&operator);
    validate_receipt_join(&b4, &b5).unwrap();
    let [(six, six_clock), (seven, seven_clock)] =
        check_ramp_tail(&b5, [&same_b6, &same_b7]).unwrap();
    assert_eq!(six.source(), b6.source());
    assert_eq!(seven.source(), b7.source());
    assert_eq!(six_clock.start, boundary_time(6));
    assert_eq!(seven_clock.stages[1], boundary_time(8));

    let error = check_ramp_tail(&b5, [&b6, &b6]).err().unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(
        error
            .to_string()
            .contains("B7 receipt disagrees with the scheduled Radau clock")
    );

    let mut rest = operator.rest(boundary_time(6)).unwrap();
    let other_b6 = scheduled_receipt(&mut rest, 6, &mut Budget::new(WORK));
    let error = check_ramp_tail(&b5, [&other_b6, &b7]).err().unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("B5/B6 receipt join (Source)"));
}

#[test]
fn ramp_tail_rejects_a_changed_terminal_wind() {
    let operator = operator();
    let mut state = operator.rest(0.0).unwrap();
    let mut budget = Budget::new(WORK);
    let b7_index = JOIN_CELL + 3;
    let [b5, b6] = (0..b7_index)
        .map(|cell| scheduled_receipt(&mut state, cell, &mut budget))
        .skip(JOIN_CELL + 1)
        .collect::<Vec<_>>()
        .try_into()
        .ok()
        .unwrap();
    let wind = traction_at(b7_index);
    let load = operator
        .traction_cell(state.time(), DURATION, wind, wind)
        .unwrap();
    let b7 = state
        .prepare(&load, Method::RadauIIA, Limits::default(), &mut budget)
        .unwrap()
        .commit();
    validate_receipt_join(&b6, &b7).unwrap();
    let error = check_ramp_tail(&b5, [&b6, &b7]).err().unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("B7 receipt"));
}

type Row<'a> = BTreeMap<&'a str, &'a str>;

fn row<'a>(report: &'a str, record: &str, key: &[&str]) -> Row<'a> {
    let find = |fields: &[&str]| {
        report
            .lines()
            .find(|line| {
                line.split(',')
                    .take(fields.len())
                    .eq(fields.iter().copied())
            })
            .unwrap_or_else(|| panic!("missing report row {fields:?}"))
    };
    let header = find(&[record, "arm"]);
    let fields = [record]
        .into_iter()
        .chain(key.iter().copied())
        .collect::<Vec<_>>();
    header.split(',').zip(find(&fields).split(',')).collect()
}

#[test]
#[ignore = "full ramp replay: cargo test --release --example ramped_wind_stress real_refine_encloses_certified_ramp_tail -- --ignored"]
fn real_refine_encloses_certified_ramp_tail() {
    let options = crate::parse(["--vertical", "refine", "--wet-ramp-tail"].map(OsString::from))
        .unwrap()
        .unwrap();
    let mut output = Vec::new();
    crate::run(options).unwrap().write(&mut output).unwrap();
    let report = String::from_utf8(output).unwrap();
    let stages = [
        ("B5", "shared", 5),
        ("B6", "moving", 6),
        ("B6", "refresh_frozen", 6),
        ("B7", "moving", 7),
        ("B7", "refresh_frozen", 7),
        ("B7", "reset_receipt_source_then_move", 7),
    ];
    for (arm, frozen_method) in [("candidate", "frozen_newton"), ("hold", "frozen_picard")] {
        let source = row(&report, "wet_source_input", &[arm]);
        let b5 = row(&report, "wet_source_certificate", &[arm, "moving"]);
        let b5_space = row(&report, "moving_wet_system", &[arm]);
        let certificates = stages.map(|(cell, trajectory, index)| {
            let step = row(&report, "wet_ramp_tail_step", &[arm, cell, trajectory]);
            let certificate = row(
                &report,
                "wet_ramp_tail_certificate",
                &[arm, cell, trajectory],
            );
            let number = |name| step[name].parse::<f64>().unwrap();
            let start = boundary_time(index);
            assert_eq!(number("start_s"), start);
            assert_eq!(number("stage_one_s"), start + DURATION / 3.0);
            assert_eq!(number("end_s"), boundary_time(index + 1));
            assert_eq!(number("duration_s"), DURATION);
            assert_eq!(step["velocity_pairs"], "5");
            for field in [
                "poloidal_order",
                "transverse_order",
                "velocity_rows_per_stage",
                "height_pairs",
            ] {
                assert_eq!(step[field], b5_space[field], "{arm} {cell} {field}");
            }
            let method = if trajectory == "refresh_frozen" {
                frozen_method
            } else {
                "moving_newton"
            };
            assert_eq!(step["certificate"], method);
            assert_eq!(certificate["certificate"], method);
            let [center, variation, defect] = [
                "center_gain_q48",
                "variation_gain_q48",
                "relative_defect_q48",
            ]
            .map(|name| {
                if cell == "B5" {
                    assert_eq!(certificate[name], b5[name]);
                }
                certificate[name].parse::<u64>().unwrap()
            });
            assert!(
                admit(center, variation, defect),
                "{arm} {cell} {trajectory}"
            );
            let contraction = certificate["contraction_upper"].parse::<f64>().unwrap();
            assert!(contraction < 1.0 && contraction >= (center + variation) as f64 / SCALE as f64);
            assert!(certificate["ball_radius"].parse::<Q>().unwrap() > Q::ZERO);
            assert!(
                certificate["endpoint_energy_radius_upper"]
                    .parse::<f64>()
                    .unwrap()
                    > 0.0
            );
            assert!(
                certificate["endpoint_relative_mass_lower"]
                    .parse::<f64>()
                    .unwrap()
                    > 0.0
            );
            certificate
        });
        let input_radius = |i: usize| certificates[i]["source_energy_radius_upper"];
        let output_radius = |i: usize| certificates[i]["endpoint_energy_radius_upper"];
        assert_eq!(input_radius(0), source["b4_endpoint_energy_radius_upper"]);
        for (prior, next) in [(0, 1), (0, 2), (1, 3), (2, 4)] {
            assert_eq!(
                output_radius(prior),
                input_radius(next),
                "{arm} posterior transfer to {}",
                stages[next].1
            );
        }
        assert_eq!(input_radius(5).parse::<f64>().unwrap(), 0.0);

        let reset = row(&report, "wet_ramp_tail_reset_input", &[arm]);
        let distance_square = reset["height_distance_square_j_m2"].parse::<Q>().unwrap();
        let carried_square = reset["carried_energy_radius_square_j_m2"]
            .parse::<Q>()
            .unwrap();
        let output_upper = Q::from_float(output_radius(1).parse::<f64>().unwrap()).unwrap();
        assert!(Q::ZERO < carried_square && carried_square <= output_upper.pow(2));
        assert!(
            distance_square > carried_square,
            "{arm} reset input overlaps the moving posterior"
        );
        assert_eq!(reset["separated"], "true");
    }

    for (arm, comparison, point_um, square_um, curl) in [
        (
            "candidate",
            "moving_minus_refresh_frozen",
            (-32.0, -18.0),
            (-15.0, -9.0),
            (8e-4, 1.1e-3),
        ),
        (
            "hold",
            "moving_minus_refresh_frozen",
            (-21.0, -18.0),
            (-11.0, -8.0),
            (4e-4, 5e-4),
        ),
        (
            "candidate",
            "continuation_minus_reset",
            (-85.0, -80.0),
            (-40.0, -35.0),
            (3.9e-4, 4.5e-4),
        ),
        (
            "hold",
            "continuation_minus_reset",
            (-62.0, -58.0),
            (-33.0, -29.0),
            (7.9e-4, 8.4e-4),
        ),
    ] {
        let delta = row(&report, "wet_ramp_tail_delta", &[arm, comparison]);
        for (fields, (min, max)) in [
            (["point_lo_fm", "point_hi_fm"], point_um),
            (["quarter_square_lo_fm", "quarter_square_hi_fm"], square_um),
        ] {
            let [lo, hi] = fields.map(|name| delta[name].parse::<i64>().unwrap() as f64 * 1e-9);
            assert!(
                min < lo && lo <= hi && hi < max,
                "{arm} {comparison} {fields:?} [{lo}, {hi}] µm"
            );
        }
        let [lo, hi] = [
            "middepth_curl_difference_rms_lo_s_inv",
            "middepth_curl_difference_rms_hi_s_inv",
        ]
        .map(|name| delta[name].parse::<f64>().unwrap());
        assert!(
            curl.0 < lo && lo <= hi && hi < curl.1,
            "{arm} {comparison} curl [{lo}, {hi}] s⁻¹"
        );
    }
}
