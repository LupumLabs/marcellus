use super::*;
use crate::{
    PRESSURE_DEPTH, PRESSURE_POINT, WORK, commit_cell,
    moving_graph_kinematics::spectrum::ExactMean,
    reciprocal_graph::{Problem, assembly::height_band},
    start_ramp,
};
use navier::free_surface::response::{Budget, Operator, Parameters, VerticalOrder};

fn q(numerator: i64, denominator: i64) -> Q {
    Q::new(numerator.into(), denominator.into())
}

fn rows<const N: usize, const M: usize>(values: [[i64; M]; N]) -> Vec<Vec<I>> {
    values.map(|row| row.map(I::integer).to_vec()).to_vec()
}

fn with_slab(test: impl FnOnce(&Slab, &Problem, &Geometry<'_>)) {
    let parameters = Parameters::new([2.0, 3.0, 0.125, 1.0, 0.125, 0.5]).unwrap();
    let operator = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let (mut state, mut probe) = start_ramp(&operator, PRESSURE_POINT, PRESSURE_DEPTH).unwrap();
    let cell = commit_cell(&mut state, &mut probe, None, 0, &mut Budget::new(WORK)).unwrap();
    let slab = Slab::enriched(cell.receipt());
    let geometry = Geometry::new(&WAVES, &[0.0; 6], slab.depth()).unwrap();
    let band = height_band(&WAVES, &[&slab.support(&geometry).unwrap()]).unwrap();
    let (flat, _) = slab.problem(cell.receipt(), band).unwrap();
    test(&slab, &flat, &geometry);
}

#[test]
fn enclosing_box_covers_graph_and_requires_positive_depth() {
    let root_two = sqrt_upper(&q(2, 1)).unwrap();
    let depth = q(2, 1);
    let mut geometry = Geometry::new(&WAVES, &[-0.25, 0.125, 0.0, 0.0, 0.0, 0.0], &depth).unwrap();
    assert_eq!(
        column_top(&geometry, &root_two).unwrap(),
        Q::ONE + q(3, 16) * &root_two
    );
    geometry.wet_depth = 0.0;
    assert!(column_top(&geometry, &root_two).is_err());
    assert!(Geometry::new(&WAVES, &[1.5, 0.0, 0.0, 0.0, 0.0, 0.0], &depth).is_err());
}

#[test]
fn vertical_gram_and_derivatives_have_the_expected_scale() {
    assert_eq!(legendre_bounds(0, &Q::ONE).unwrap(), (Q::ONE, Q::ZERO));
    assert_eq!(legendre_bounds(2, &Q::ONE).unwrap(), (q(9, 1), q(72, 1)));
    let top = q(5, 4);
    let (evaluation, derivative) = legendre_bounds(2, &top).unwrap();
    assert!(evaluation > q(9, 1));
    assert_eq!(derivative, q(72, 1));
    assert_eq!(polynomial::sup(&[Q::ZERO, -Q::ONE], &top), top);
}

#[test]
fn anisotropic_added_wave_uses_physical_wavenumber_and_depth_in_both_phases() {
    with_slab(|slab, _, _| {
        let wave = [2, 4];
        let frequency_square = q(5, 1); // (2/2)^2 + (4/2)^2
        assert_eq!(
            horizontal_frequency_square(&[wave, [3, 0]], slab.wavenumber()).unwrap(),
            frequency_square
        );
        let first_row = slab.row_waves().position(|k| k == wave).unwrap();
        let transverse = 2 * VerticalOrder::STARTING.poloidal();
        let top = q(5, 4);
        let expected_speed_square = q(2, 1) * &frequency_square * top.pow(2);
        let expected_gradient_square =
            q(2, 1) * &frequency_square * (&frequency_square * top.pow(2) + q(1, 4));
        let tolerance = Q::new(1.into(), BigInt::from(1) << 80);
        for phase in 0..2 {
            let mut velocity = vec![Q::ZERO; slab.row_waves().count()];
            velocity[first_row + transverse + phase] = -Q::ONE;
            let [speed, gradient] = center_caps(slab, &velocity, &top).unwrap();
            for (actual, expected) in [
                (speed.pow(2), &expected_speed_square),
                (gradient.pow(2), &expected_gradient_square),
            ] {
                assert!(actual >= *expected && actual - expected < tolerance);
            }
        }
    });
}

#[test]
fn relative_mass_uses_checked_positive_pivots_including_the_small_ratio_path() {
    let flat = rows([[2, 0], [0, 1]]);
    let wet = rows([[2, 0], [0, 1]]);
    let near = relative_mass_lower(&flat, &wet).unwrap();
    assert!(near > q(9, 10) && near < Q::ONE);
    let wet = [
        vec![I::exact(&q(1, 16)), I::default()],
        vec![I::default(), I::exact(&q(1, 2))],
    ];
    let small = relative_mass_lower(&flat, &wet).unwrap();
    assert!(small > Q::ZERO && small < q(1, 32));
    assert!(relative_mass_lower(&flat, &rows([[2, 1], [0, 1]])).is_err());
    assert!(relative_mass_lower(&flat, &rows([[2, 2], [2, 1]])).is_err());
}

#[test]
fn weight_norm_binds_both_stage_heights_and_actual_cartesian_mass() {
    with_slab(|slab, flat, geometry| {
        let mass: Vec<Vec<_>> = flat
            .mass
            .iter()
            .map(|r| r.iter().map(I::exact).collect())
            .collect();
        let factor = Ldl::factor(&mass).unwrap();
        let nh = flat.restoring.len();
        let nv = flat.mass.len();
        let trace = vec![vec![I::default(); nv]; nh];
        let restoring: Vec<_> = flat.restoring.iter().map(I::exact).collect();
        let wind = [vec![I::default(); nv], vec![I::default(); nv]];
        let audit = Audit {
            mass: &mass,
            mass_factor: &factor,
            viscosity: &mass,
            trace: &trace,
            restoring: &restoring,
            duration: &I::integer(1),
            wind: &wind,
        };
        let mut mismatched = flat.mass.clone();
        mismatched[0][0] *= q(2, 1);
        assert!(Bounds::new(slab, geometry, &mismatched, &audit, &flat.waves).is_err());
        let bounds = Bounds::new(slab, geometry, &flat.mass, &audit, &flat.waves).unwrap();
        let zero = || ExactState {
            velocity: vec![Q::ZERO; nv],
            height: vec![Q::ZERO; nh],
        };
        let center = [zero(), zero()];
        let mut candidate = [zero(), zero()];
        candidate[0].velocity[0] = -Q::ONE;
        candidate[1].height[0] = q(2, 1);
        let expected = &flat.mass[0][0] * q(3, 4) + &flat.restoring[0];
        let square = bounds.distance_square_upper(&center, &candidate).unwrap();
        assert!(square >= expected && square - expected < q(1, 1_000_000));
        candidate[1].height.pop().unwrap();
        assert!(bounds.distance_square_upper(&center, &candidate).is_err());
    });
}

#[test]
fn mass_dual_gain_uses_both_phases_of_the_omitted_normal_mask() {
    let factor = Ldl::factor(&rows([[2, 0], [0, 4]])).unwrap();
    let waves = [WAVES[0], [2, 4], WAVES[1], WAVES[2]];
    let trace = rows([
        [40, 0],
        [0, 40],
        [2, 0],
        [0, 2],
        [4, 0],
        [0, 4],
        [3, 0],
        [0, 3],
    ]);
    assert_eq!(
        tail_gain(&factor, &trace, &waves, &q(3, 4)).unwrap(),
        q(2, 1)
    );
    assert_eq!(
        tail_gain(&factor, &rows([[1, 0]; 6]), &WAVES, &Q::ONE).unwrap(),
        Q::ZERO
    );
}

#[test]
fn radius_and_candidate_use_the_same_q48_gate_with_outward_rounding() {
    let (beta, a, slope) = (q(1, 100), q(4, 5), q(1, 4));
    let (radius, contraction, [gain_word, defect_word]) =
        checked_radius(&beta, &a, &slope).unwrap();
    assert!(radius > beta && contraction < Q::ONE);
    assert!(beta.clone() + &contraction * &radius < radius);
    let scales = radau_weights().unwrap().1;
    assert!(scales[0].pow(2) >= q(4, 3));
    assert_eq!(scales[1], q(2, 1));
    let ball = Ball {
        beta,
        radius,
        contraction,
        center_speed_upper: [Q::ZERO, Q::ZERO],
        center_gradient_upper: [Q::ZERO, Q::ZERO],
        center_jacobian_upper: [Q::ZERO, Q::ZERO],
        stage_scales: scales,
        gain_word,
        defect_word,
    };
    let distance = ball.radius.pow(2);
    let residual_square = I::exact(&q(1, 256));
    let candidate = ball
        .candidate_error_upper(&distance, &residual_square)
        .unwrap();
    assert_eq!(candidate.ball_words, [gain_word, defect_word, SCALE]);
    assert_eq!(
        candidate.weighted_error_upper,
        q(1, 16) / (Q::ONE - &ball.contraction)
    );
    assert!(
        ball.candidate_error_upper(&(distance + q(1, 1_000_000)), &residual_square)
            .is_err()
    );
    assert!(
        ball.candidate_error_upper(&-Q::ONE, &residual_square)
            .is_err()
    );
    assert!(scaled_ceiling(&q(1, 1_000_000)).unwrap() > 0);
    assert!(scaled_ceiling(&Q::from_integer(u64::MAX.into())).is_err());
}

#[test]
fn invariant_ball_handles_zero_residual_and_rejects_impossible_gains() {
    assert!(checked_radius(&Q::ZERO, &q(1, 2), &q(5, 1)).unwrap().0 > Q::ZERO);
    assert!(checked_radius(&q(1, 10), &q(1, 2), &Q::ZERO).is_ok());
    assert!(checked_radius(&Q::ONE, &q(1, 2), &Q::ONE).is_err());
    assert!(checked_radius(&Q::ZERO, &Q::ONE, &Q::ZERO).is_err());
    assert!(checked_radius(&-Q::ONE, &Q::ZERO, &Q::ZERO).is_err());
}

#[test]
fn power_widening_preserves_sign_and_certifies_zero_admitted_tail() {
    let exact = |n| ExactMean::from_parts([q(n, 1), Q::ZERO]);
    let mut power = ProjectionPower {
        moving_boundary_power: ExactMean::default(),
        omitted_signed_work: exact(-3),
        omitted_energy_mean_square: exact(4),
        omitted_normal_mean_square: exact(9),
        defect_square_upper: exact(36),
    };
    let root_two = I::integer(2).sqrt_nonnegative();
    assert!(admitted_power(&power).is_err());
    let root = projected_power(&power, &Q::ONE, &q(2, 1), &root_two).unwrap();
    assert_eq!(root.defect_watts.lower(), q(-6, 1));
    assert_eq!(root.defect_watts.upper(), q(12, 1));
    assert_eq!(root.perturbation_watts, q(9, 1));
    assert_eq!(root.rms_cap_watts, q(15, 1));
    power.omitted_signed_work = exact(3);
    let root = projected_power(&power, &Q::ONE, &q(2, 1), &root_two).unwrap();
    assert_eq!(root.defect_watts.lower(), q(-12, 1));
    assert_eq!(root.defect_watts.upper(), q(6, 1));
    power.omitted_signed_work = ExactMean::default();
    power.omitted_normal_mean_square = ExactMean::default();
    assert!(admitted_power(&power).unwrap().defect_watts.is_zero());
    power.omitted_energy_mean_square = exact(-1);
    assert!(projected_power(&power, &Q::ONE, &q(2, 1), &root_two).is_err());
}
