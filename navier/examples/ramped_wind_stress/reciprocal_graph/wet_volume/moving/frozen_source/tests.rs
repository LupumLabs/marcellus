use super::*;
use crate::{
    JOIN_CELL, PRESSURE_DEPTH, PRESSURE_POINT, WORK, commit_cell,
    reciprocal_graph::{
        assembly::{Geometry, height_band},
        wet_volume::{
            Ldl,
            convection::{CertifiedEndpoint, WeakRows},
            moving::equations::StageForms,
            row_audit::StageEquation,
            state_rows,
        },
    },
    start_ramp,
};
use navier::free_surface::response::{Budget, Operator, Parameters, VerticalOrder, WAVES};

#[test]
fn same_source_changes_when_its_frozen_chart_changes() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let order = VerticalOrder::STARTING;
    let operator = Operator::new(parameters, order).unwrap();
    let (mut ramp, mut probe) = start_ramp(&operator, PRESSURE_POINT, PRESSURE_DEPTH).unwrap();
    let mut budget = Budget::new(WORK);
    let cells: Vec<_> = (0..=JOIN_CELL + 1)
        .map(|i| commit_cell(&mut ramp, &mut probe, None, i, &mut budget).unwrap())
        .skip(JOIN_CELL)
        .collect();
    let [b4, b5] = cells.as_slice() else {
        panic!("expected B4 and B5");
    };
    let slab = Slab::enriched(b5.receipt());
    let original = slab.receipt_state(b4.receipt().source(), WAVES.len());
    let graph = Geometry::new(&WAVES, &original.height, slab.depth()).unwrap();
    let waves = height_band(
        &WAVES,
        &[
            &graph.support(slab.degree).unwrap(),
            &slab.support(&graph).unwrap(),
        ],
    )
    .unwrap();
    let (problem, _) = slab.problem(b5.receipt(), waves).unwrap();
    let (nv, nh) = (problem.mass.len(), problem.restoring.len());

    // The [1,0] transverse cosine has profile r sqrt(2) cos(x). Its
    // squared surface value detects the [2,0] cosine shape perturbation.
    let shear = 2 * order.poloidal();
    let shape = 2 * problem
        .waves
        .iter()
        .position(|wave| *wave == [2, 0])
        .unwrap();
    let flat = State {
        velocity: vec![0.0; nv],
        height: vec![0.0; nh],
    };
    let mut source = flat.clone();
    source.height[shape] = 1.0 / 1024.0;
    source.velocity[shear] = 1.0 / 256.0;
    let mut second = flat.clone();
    second.velocity[shear] = 1.0 / 16.0;
    let stage = |words: &State| ExactState::decode(words, nv, nh).unwrap();
    let initial = stage(&source);
    let stages = [stage(&flat), stage(&second)];
    let forms = [&flat, &source].map(|chart| StageForms::new(&slab, &problem, chart).unwrap());
    let factor = Ldl::factor(&forms[0].mass).unwrap();
    let mut prior = CertifiedEndpoint {
        words: flat,
        energy_radius: Q::new(1.into(), 256.into()),
        relative_mass_lower: Q::ONE,
    };
    let source_square = &problem.mass[shear][shear] * initial.velocity[shear].pow(2)
        + &problem.restoring[shape] * initial.height[shape].pow(2);
    assert!(source_square < prior.energy_radius.pow(2));

    let restoring: Vec<_> = problem.restoring.iter().map(I::exact).collect();
    let duration = I::exact(&problem.duration);
    let radau = Radau::checked().unwrap();
    let measure = |forms: &StageForms, initial: &ExactState, stages: &[ExactState; 2]| {
        let weak = WeakRows::borrowing_primitives(&slab, &forms.primitives.centers);
        let load = weak
            .enclosed_load(&stages[0], forms.primitives.tail_through(3 * slab.degree))
            .unwrap();
        let wind: Vec<_> = problem.wind[0]
            .iter()
            .zip(load)
            .map(|(wind, load)| I::exact(wind).subtract(&load))
            .collect();
        StageEquation {
            mass: &forms.mass,
            viscosity: &forms.strain,
            trace: &forms.trace,
            restoring: &restoring,
            duration: &duration,
            wind: &wind,
        }
        .residual(&state_rows(initial), &stages.each_ref().map(state_rows), 0)
    };
    let chart_difference = |initial: &ExactState, stages: &[ExactState; 2]| {
        let [held, refreshed] = forms
            .each_ref()
            .map(|chart| measure(chart, initial, stages));
        assert_eq!(held[1], refreshed[1]);
        refreshed[0]
            .iter()
            .zip(&held[0])
            .map(|(a, b)| a.subtract(b))
            .collect::<Vec<_>>()
    };

    // This first stage has zero velocity and height, with nonzero
    // acceleration from the other stage and the perturbed incoming velocity.
    let difference = chart_difference(&initial, &stages);
    assert!(difference[shear].strictly_positive());
    let acceleration = radau.acceleration(&initial, &stages, 0);
    let posterior = Posterior::new(&slab, &problem, &prior).unwrap();
    let changes = ChartChanges::new(&slab, &problem, &posterior).unwrap();
    let dual_norm = |row: &[I]| factor.dual_square(row).sqrt_nonnegative().upper();
    assert!(dual_norm(&difference) <= &changes.mass * velocity_norm(&forms[0].mass, &acceleration));

    // With the same pair of charts, a velocity-only change in the source
    // changes the difference through the mixed term -alpha ΔM ξ.
    let mut still = initial;
    still.velocity[shear] = Q::ZERO;
    let still_difference = chart_difference(&still, &stages);
    assert!(
        still_difference[shear]
            .subtract(&difference[shear])
            .strictly_positive()
    );

    // Off-stage trial velocity changes the first momentum derivative.
    // A held chart misses this variation.
    second.velocity[shear] += 1.0 / 64.0;
    let changed = chart_difference(&still, &[stage(&prior.words), stage(&second)]);
    let derivative_difference: Vec<_> = changed
        .iter()
        .zip(still_difference)
        .map(|(a, b)| a.subtract(&b))
        .collect();
    assert!(derivative_difference[shear].strictly_positive());
    let weighted_response = sqrt_upper(&radau.weights[0]) * dual_norm(&derivative_difference);
    let trial: Vec<_> = (0..nv)
        .map(|i| {
            if i == shear {
                Q::new(1.into(), 64.into())
            } else {
                Q::ZERO
            }
        })
        .collect();
    let weighted_input = sqrt_upper(&radau.weights[1]) * velocity_norm(&forms[0].mass, &trial);
    assert!(weighted_response <= radau.time_gain * changes.mass * weighted_input);

    prior.energy_radius = Q::ZERO;
    let posterior = Posterior::new(&slab, &problem, &prior).unwrap();
    let identity = ChartChanges::new(&slab, &problem, &posterior).unwrap();
    assert!(
        [
            identity.mass,
            identity.strain,
            identity.trace,
            identity.convection
        ]
        .into_iter()
        .all(|gain| gain == Q::ZERO)
    );
}

#[test]
fn family_admission_rounds_each_gain_outward() {
    let nominal = Q::new(1.into(), 3.into());
    let result = admit_family(&Q::ONE, &nominal, &Q::ZERO, &Q::ZERO).unwrap();
    assert_eq!(result.words, [SCALE.div_ceil(3), 0, 0]);
    assert!(result.contraction >= nominal);
    assert_eq!(result.root_radius, Q::ZERO);

    let near_one = Q::new((SCALE - 1).into(), SCALE.into());
    let half_word = Q::new(1.into(), (2 * SCALE).into());
    assert!(admit_family(&Q::ONE, &near_one, &half_word, &Q::ZERO).is_err());
    assert!(admit_family(&Q::ZERO, &Q::ZERO, &Q::ZERO, &Q::ZERO).is_err());
}
