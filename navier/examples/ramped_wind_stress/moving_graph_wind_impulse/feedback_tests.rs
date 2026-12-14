use super::super::{TimeRule, WindImpulseCell, degrees};
use super::*;
use crate::moving_graph_kinetic_energy::tests::{DEFAULT, SCALED};
use crate::{DURATION, Options, WORK, parse, run};
use navier::free_surface::response::{
    Budget, Limits, Loads, Method, ModeCoefficients, Operator, Parameters, State, Traction,
};
use std::ffi::OsString;

const REST: [ModeCoefficients; MODES] = [ModeCoefficients::ZERO; MODES];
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
fn both_methods_install_on_the_carried_graph_and_advance_the_full_pair() {
    let order = VerticalOrder::STARTING;
    let parameters = Parameters::new(SCALED).unwrap();
    let op = Operator::new(parameters, order).unwrap();
    let galerkin = Galerkin::new(parameters, order);
    let mut initial = REST;
    initial[0].height = [0.0625, -0.015625];
    let wind = |scale: f64| {
        let mut load = CALM;
        load[0].normal = [scale / 16.0, scale / 32.0];
        // Across (0,2). The (1,0) graph makes this load excite (1,2)
        // on both height and velocity limbs after the first kick.
        load[1].shear[0] = [scale / 8.0, -scale / 32.0];
        load
    };
    let [start, join, second_end, end] = [0.5, 1.0, -0.25, 0.75].map(wind);
    for [outer, middle] in [
        [Method::BackwardEuler, Method::RadauIIA],
        [Method::RadauIIA, Method::BackwardEuler],
    ] {
        let mut nominal = op.state(initial, 1.0).unwrap();
        let first = commit(&mut nominal, DURATION, outer, [start, join]);
        let second = commit(&mut nominal, DURATION, middle, [join, second_end]);
        let suffix = commit(&mut nominal, DURATION, outer, [second_end, end]);
        let (_, degree) = degrees(order, outer.stages());
        let (_, original_kick) =
            WindImpulseCell::measure(&first, &TimeRule::new(degree), false).unwrap();
        let source = ExactStage::from_words(second.source(), order);
        let unperturbed = forced_stages_from_state(&galerkin, &source, &second).unwrap();
        let mut initial_carried = source.clone();
        initial_carried
            .velocity
            .add_scaled(&original_kick.increment, &Q::ONE);
        let carried = forced_stages_from_state(&galerkin, &initial_carried, &second).unwrap();
        let carried_end = carried.last().unwrap();

        let mut replay = TwoKickAdvance::new(&first, &second).unwrap();
        assert_eq!(replay.first_energy, original_kick.self_energy);
        assert!(replay.depth_lower.iter().all(|v| v.sign() == Sign::Plus));
        assert_eq!(
            replay.first_height_effect,
            WakeEndpoint::origin_elevation(&carried_end.difference(unperturbed.last().unwrap()))
        );
        assert_ne!(replay.first_height_effect.sign(), Sign::NoSign);
        assert!(
            carried_end
                .height_inverse_root_two
                .iter()
                .flatten()
                .any(|height| *height != Q::ZERO)
        );
        for installed in [&replay.pair.reference, &replay.pair.feedback] {
            assert_eq!(installed.height, carried_end.height);
            assert_eq!(
                installed.height_inverse_root_two,
                carried_end.height_inverse_root_two
            );
            assert_ne!(installed.velocity, carried_end.velocity);
        }
        assert_ne!(
            replay.pair.feedback.velocity,
            replay.pair.reference.velocity
        );
        let at_kick = replay.sample();
        assert_eq!(at_kick.time, endpoint_time(&second));
        assert_eq!(at_kick.origin_elevation, ExactMean::default());
        assert_eq!(at_kick.mechanical_energy.sign(), Sign::Plus);

        let direct = [&replay.pair.reference, &replay.pair.feedback]
            .map(|state| forced_stages_from_state(&galerkin, state, &suffix).unwrap());
        let stages = replay.pair.advance_stages(&galerkin, &suffix).unwrap();
        for (i, stage) in stages.iter().enumerate() {
            assert_eq!(stage, &[direct[0][i].clone(), direct[1][i].clone()]);
        }
        replay.advance(&suffix).unwrap();
        assert_eq!(&replay.pair.reference, direct[0].last().unwrap());
        assert_eq!(&replay.pair.feedback, direct[1].last().unwrap());
        assert_eq!(replay.sample().time, endpoint_time(&suffix));
        assert_ne!(replay.sample().origin_elevation, ExactMean::default());
    }
}

#[test]
fn flat_affine_wind_has_two_zero_kicks_and_preserves_the_exact_solution() {
    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut nominal = op.rest(0.0).unwrap();
    let mut left = CALM;
    left[0].shear[1] = [0.125, -0.0625];
    let mut right = CALM;
    right[0].shear[1] = [-0.25, 0.125];
    let first = commit(&mut nominal, DURATION, Method::RadauIIA, [CALM, left]);
    let second = commit(&mut nominal, DURATION, Method::BackwardEuler, [left, right]);
    let suffix = commit(&mut nominal, DURATION, Method::RadauIIA, [right, CALM]);
    let mut replay = TwoKickAdvance::new(&first, &second).unwrap();
    assert_eq!(replay.first_energy, ExactMean::default());
    assert_eq!(replay.first_height_effect, ExactMean::default());
    assert_eq!(
        replay.depth_lower,
        std::array::from_fn(|_| ExactMean::from_parts([Q::ONE, Q::ZERO]))
    );
    let source = ExactStage::from_words(first.endpoint(), op.order());
    let expected = forced_stages_from_state(&replay.galerkin, &source, &second).unwrap();
    assert_eq!(&replay.pair.reference, expected.last().unwrap());
    assert_eq!(replay.pair.reference, replay.pair.feedback);
    replay.advance(&suffix).unwrap();
    assert_eq!(replay.pair.reference, replay.pair.feedback);
    assert_eq!(replay.sample().mechanical_energy, ExactMean::default());
}

#[test]
fn first_recorded_path_must_be_wet_even_if_its_endpoint_is_wet() {
    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut initial = REST;
    initial[0].height[0] = 0.75;
    initial[0].poloidal[0][0] = -1.25;
    let matrix = op.matrices(0).unwrap();
    let row0 = -1.25 * matrix.strain()[0][0] + 0.125 * matrix.restoring();
    let row1 = -1.25 * matrix.strain()[1][0];
    let mut wind = CALM;
    wind[0].normal[0] = row0 - 2.0 * row1;
    wind[0].shear[0][1] = -row1;
    let mut nominal = op.state(initial, 0.0).unwrap();
    let first = commit(&mut nominal, 0.5, Method::BackwardEuler, [wind; 2]);
    let second = commit(&mut nominal, DURATION, Method::BackwardEuler, [wind; 2]);
    assert!(first.endpoint()[0].height[0].abs() < 0.5);
    let Err(error) = TwoKickAdvance::new(&first, &second) else {
        panic!("wet endpoint must not certify the whole path");
    };
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert!(error.to_string().contains("first recorded"));
}

#[test]
fn feedback_is_opt_in_and_requires_original_receipt_joins() {
    let options = parse([OsString::from("--moving-graph-wind-impulse-feedback")])
        .unwrap()
        .unwrap();
    assert!(options.moving_graph_wind_impulse_feedback);
    assert!(!options.handoff_scan);
    assert!(!options.moving_graph_wind_impulse_wake);
    assert!(
        run(Options::default())
            .unwrap()
            .moving_graph_wind_impulse_feedback
            .is_none()
    );

    let parameters = Parameters::new(DEFAULT).unwrap();
    let op = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let foreign = Operator::new(parameters, op.order()).unwrap();
    let mut nominal = op.rest(0.0).unwrap();
    let first = commit(&mut nominal, DURATION, Method::BackwardEuler, [CALM; 2]);
    let second = commit(&mut nominal, DURATION, Method::BackwardEuler, [CALM; 2]);
    let mut changed = foreign.state(*first.endpoint(), DURATION).unwrap();
    let wrong_operator = commit(&mut changed, DURATION, Method::BackwardEuler, [CALM; 2]);
    let Err(error) = TwoKickAdvance::new(&first, &wrong_operator) else {
        panic!("foreign receipt joined the feedback advance");
    };
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    assert!(error.to_string().contains("Operator"));

    let mut changed = op.state(REST, nominal.time()).unwrap();
    let mut wind = CALM;
    wind[0].shear[1][0] = 0.125;
    let wrong_wind = commit(&mut changed, DURATION, Method::BackwardEuler, [wind; 2]);
    let mut replay = TwoKickAdvance::new(&first, &second).unwrap();
    let error = replay.advance(&wrong_wind).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    assert!(error.to_string().contains("Wind"));
    assert_eq!(replay.sample().time, endpoint_time(&second));
}
