use super::*;
use crate::moving_graph_kinematics::{
    CartesianProfiles, Clearance, clearance, height_phases, stored_poloidal,
};
use crate::moving_graph_kinetic_energy::tests::{DEFAULT, SCALED};
use crate::moving_graph_wind_impulse::trajectory::Trajectory;
use crate::projected_convection::galerkin::forced::homogeneous_stages;
use crate::stretching::word_ratio;
use crate::{DURATION, Options, WORK, parse, run};
use navier::free_surface::response::{
    Budget, Coefficients, Limits, Loads, ModeCoefficients, Operator, Parameters, State, Traction,
};
use std::{collections::BTreeSet, ffi::OsString};

const REST: Coefficients = [ModeCoefficients::ZERO; MODES];
const CALM: Loads = [Traction::ZERO; MODES];

fn commit<'o>(
    state: &mut State<'o>,
    duration: f64,
    method: Method,
    [start, end]: [Loads; 2],
) -> Receipt<'o> {
    let load = state
        .operator()
        .traction_cell(state.time(), duration, start, end)
        .unwrap();
    state
        .prepare(&load, method, Limits::default(), &mut Budget::new(WORK))
        .unwrap()
        .commit()
}

#[test]
fn coarsen_cli_reports_the_two_bands_at_both_endpoints() {
    assert!(
        run(Options::default())
            .unwrap()
            .graph
            .height_update
            .is_none()
    );
    let options =
        parse(["--vertical", "coarsen", "--moving-graph-height-update"].map(OsString::from))
            .unwrap()
            .unwrap();
    assert!(options.moving_graph_height_update);
    assert!(!options.handoff_scan);
    let report = run(options).unwrap().graph.height_update.unwrap();
    assert_eq!(report.boundary, 4);
    assert_eq!(order_words(report.before), [4, 3]);
    let reference_origins: [[[i128; 2]; 2]; 2] = [
        [
            [
                -155_351_155_751_796_147_067_939,
                -977_930_631_227_256_563_922_373,
            ],
            [
                -154_399_870_648_806_830_352_104,
                -962_830_475_961_271_736_390_019,
            ],
        ],
        [
            [
                -168_240_983_901_220_466_816_125,
                -1_029_387_646_791_457_698_102_389,
            ],
            [
                -167_222_526_576_432_606_131_112,
                -1_013_534_336_067_810_359_981_001,
            ],
        ],
    ];
    let reference_footprints: [[i128; 2]; 2] = [
        [
            -93_322_829_795_279_462_044_916,
            -290_813_347_325_041_684_877_707,
        ],
        [
            -102_575_924_629_925_054_892_949,
            -307_268_601_293_093_308_483_341,
        ],
    ];
    for (i, arm) in report.arms.iter().enumerate() {
        assert_eq!(
            arm.clocks.each_ref().map(CellClock::endpoint),
            [0.3125, 0.375]
        );
        assert_eq!(arm.rate_degree, [8, 12][i]);
        assert!(arm.wet_depth_lower_q96[0] > BigInt::ZERO);
        assert_eq!(
            arm.bands.each_ref().map(|band| band.source_pairs),
            [3, [27, 60][i]]
        );
        for (j, band) in arm.bands.iter().enumerate() {
            let [install, following] = band
                .elevations
                .each_ref()
                .map(ElevationReadings::outward_words);
            for (k, words) in [&install, &following].into_iter().enumerate() {
                let expected = reference_origins[i][k][j];
                assert_eq!(words[0], [expected, expected + 1].map(BigInt::from));
                assert!(words[2][0] > BigInt::ZERO);
            }
            assert!(following[3][0] > BigInt::ZERO && following[3][1] < install[3][0]);
            // The test values come from a tighter, independent Machin bracket for pi.
            let low = reference_footprints[i][j];
            assert!(following[1][0] <= BigInt::from(low));
            assert!(following[1][1] >= BigInt::from(low + 1));
        }
    }

    let mut output = Vec::new();
    report.write(&mut output).unwrap();
    let output = String::from_utf8(output).unwrap();
    let mut keys = BTreeSet::new();
    let mut source_rows = 0;
    for row in output.lines() {
        let columns: Vec<_> = row.split(',').collect();
        if columns.len() < 2 || !ARMS.contains(&columns[1]) {
            continue;
        }
        match columns[0] {
            "height_update_source" => source_rows += 1,
            "height_update_sample" => assert!(keys.insert((columns[1], columns[2], columns[4]))),
            _ => panic!("unexpected height-update row"),
        }
    }
    assert_eq!((source_rows, keys.len()), (2, 8));
}

#[test]
fn be_and_radau_preserve_dense_words_and_advance_both_phases_and_limbs() {
    let parameters = Parameters::new(SCALED).unwrap();
    let order = VerticalOrder::STARTING;
    let op = Operator::new(parameters, order).unwrap();
    let galerkin = Galerkin::new(parameters, order);
    let mut values = REST;
    values[0].height = [0.0625, -0.015625];
    values[0].poloidal[0] = [-0.025, 0.05];
    values[1].height = [0.03125, 0.015625];
    values[1].transverse[0] = [0.125, -0.0625];
    values[2].poloidal[1] = [-0.015625, 0.03125];
    let mut middle = CALM;
    middle[0].normal = [0.03125, -0.0625];
    middle[1].shear[0] = [0.125, -0.015625];
    let duration = DURATION + 2.0_f64.powi(-34);
    for [first_method, next_method] in [
        [Method::BackwardEuler, Method::RadauIIA],
        [Method::RadauIIA, Method::BackwardEuler],
    ] {
        let mut state = op.state(values, 1_048_576.0).unwrap();
        let first = commit(&mut state, duration, first_method, [CALM, middle]);
        let following = commit(&mut state, duration, next_method, [middle, CALM]);
        assert_ne!(
            first.stage_times().last().unwrap() - first.start(),
            duration
        );
        assert_ne!(
            following.stage_times().last().unwrap() - following.start(),
            duration
        );
        let joined = JoinedReceipts::new(&first, &following).unwrap();

        let [h, _, _, _, _, k0] = parameters.bits().map(word_ratio);
        let trajectory = Trajectory::new(&first, &h, &k0);
        let mut vertices = vec![(Q::ZERO, first.source())];
        if first_method == Method::RadauIIA {
            vertices.push((Q::new(1.into(), 3.into()), &first.stages()[0]));
        }
        vertices.push((Q::ONE, first.endpoint()));
        for (theta, stored) in vertices {
            let powers = [Q::ONE, theta.clone(), theta.pow(2)];
            let actual_height = trajectory.height.spectrum_at(&powers);
            let expected_height = Spectrum::from_phases(&height_phases(stored));
            assert!(
                actual_height
                    .subtract(expected_height)
                    .first_wave()
                    .is_none()
            );
            let actual = trajectory.velocity_profiles_at(&powers[..=first_method.stages()]);
            let vertical = stored_poloidal(stored, order);
            let expected = CartesianProfiles::new(stored, order, &vertical, &h, &k0);
            for (a, b) in actual.into_iter().zip(expected.components()) {
                assert_eq!(a.len(), b.len());
                for (left, right) in a.into_iter().zip(b) {
                    assert!(left.subtract(right.clone()).first_wave().is_none());
                }
            }
        }

        let impulse = IntegratedHeight::measure(&first).unwrap();
        assert_eq!(impulse.rate_degree, 4 * first_method.stages());
        let bands = HeightBands::from_spectrum(impulse.elevation);
        let [before, installed] = bands.installed(&first);
        assert_eq!(before.velocity, installed.velocity);
        assert_ne!(before.height, installed.height);
        assert_ne!(
            before.height_inverse_root_two,
            installed.height_inverse_root_two
        );
        assert!(bands.retained.iter().any(|pair| {
            !pair.rational.contains(&Q::ZERO) && !pair.inverse_root_two.contains(&Q::ZERO)
        }));
        assert!(bands.generated.iter().any(|(_, pair)| {
            !pair.rational.contains(&Q::ZERO) && !pair.inverse_root_two.contains(&Q::ZERO)
        }));
        let actual = bands.follow(&joined).unwrap();
        let homogeneous =
            homogeneous_stages(&galerkin, &installed.difference(&before), &following).unwrap();
        let endpoint = homogeneous.last().unwrap();
        let expected_origin: ExactMean = (0..MODES)
            .map(|mode| PhasePair::from_stage(endpoint, mode).origin())
            .sum();
        assert_eq!(actual[0].elevations[1].origin, expected_origin);
        assert!(!bands.generated.is_empty());
        assert_eq!(actual[1].elevations[1].mechanical_energy.sign(), Sign::Plus);
        let arm = ArmReport::measure(&first, &following).unwrap();
        assert!(arm.clocks.iter().all(|clock| clock.duration == duration));
        assert_eq!(
            arm.clocks.each_ref().map(|clock| clock.method),
            [first_method, next_method]
        );
    }
}

#[test]
fn the_flat_graph_has_zero_update_and_a_wet_endpoint_cannot_certify_a_dry_cell() {
    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut transverse_wind = CALM;
    transverse_wind[0].shear[1] = [0.125, -0.0625];
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = op.rest(0.0).unwrap();
        let first = commit(&mut state, DURATION, method, [CALM, transverse_wind]);
        let following = commit(&mut state, DURATION, method, [transverse_wind, CALM]);
        let measured = ArmReport::measure(&first, &following).unwrap();
        assert_eq!(
            measured.wet_depth_lower_q96,
            ExactMean::from_parts([Q::ONE, Q::ZERO]).outward_words()
        );
        for band in &measured.bands {
            assert_eq!(band.source_pairs, 0);
            for sample in &band.elevations {
                assert_eq!(
                    sample.outward_words(),
                    std::array::from_fn(|_| [BigInt::ZERO, BigInt::ZERO])
                );
            }
        }
    }

    let mut initial = REST;
    initial[0].height[0] = 0.75;
    initial[0].poloidal[0][0] = -1.25;
    let matrix = op.matrices(0).unwrap();
    let row0 = -1.25 * matrix.strain()[0][0] + 0.125 * matrix.restoring();
    let row1 = -1.25 * matrix.strain()[1][0];
    let mut dry_wind = CALM;
    dry_wind[0].normal[0] = row0 - 2.0 * row1;
    dry_wind[0].shear[0][1] = -row1;
    let mut state = op.state(initial, 0.0).unwrap();
    let first = commit(&mut state, 0.5, Method::BackwardEuler, [dry_wind; 2]);
    let following = commit(&mut state, DURATION, Method::BackwardEuler, [dry_wind; 2]);
    assert_eq!(
        clearance(&Q::ONE, &height_phases(first.endpoint())),
        Clearance::Proved
    );
    let error = ArmReport::measure(&first, &following)
        .err()
        .expect("whole-cell wetness refusal");
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("whole-cell wet depth"));
}

#[test]
fn receipt_join_rejects_foreign_clock_state_and_wind() {
    let parameters = Parameters::new(DEFAULT).unwrap();
    let op = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let foreign = Operator::new(parameters, op.order()).unwrap();
    let mut nominal = op.rest(0.0).unwrap();
    let method = Method::BackwardEuler;
    let first = commit(&mut nominal, DURATION, method, [CALM; 2]);
    let original = commit(&mut nominal, DURATION, method, [CALM; 2]);
    assert!(JoinedReceipts::new(&first, &original).is_ok());

    let mut changed = REST;
    changed[0].height[0] = 0.125;
    let mut wind = CALM;
    wind[0].shear[1][0] = 0.125;
    for (owner, time, values, load, cause) in [
        (&foreign, DURATION, REST, CALM, "Operator"),
        (&op, 0.0, REST, CALM, "Time"),
        (&op, DURATION, changed, CALM, "Source"),
        (&op, DURATION, REST, wind, "Wind"),
    ] {
        let mut state = owner.state(values, time).unwrap();
        let wrong = commit(&mut state, DURATION, method, [load; 2]);
        let error = JoinedReceipts::new(&first, &wrong)
            .err()
            .expect("receipt join refusal");
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
        assert!(error.to_string().contains(cause));
    }
}
