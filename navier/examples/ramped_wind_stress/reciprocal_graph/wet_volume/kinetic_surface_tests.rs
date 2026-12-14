use super::*;

fn ratio(numerator: i64, denominator: i64) -> Q {
    Q::new(numerator.into(), denominator.into())
}

fn rational_mean(numerator: i64, denominator: i64) -> ExactMean {
    ExactMean::from_parts([ratio(numerator, denominator), Q::ZERO])
}

#[test]
fn flat_solenoidal_control_requires_retaining_the_normal_wave() {
    let waves = [[1, 0], [2, 0]];
    let first_cosine = Spectrum::from_wave_phases(&waves[..1], &[[Q::ONE, Q::ZERO]]);
    let first_sine = Spectrum::from_wave_phases(&waves[..1], &[[Q::ZERO, Q::ONE]]);
    let transverse = Spectrum::from_wave_phases(&waves, &[[Q::ONE, Q::ZERO], [Q::ONE, Q::ZERO]]);
    // At H = rho = k0 = 1, these are the top values of (-2r psi_1,
    // r(phi_1 + phi_2), r^2 phi_1), whose horizontal and vertical divergence cancel.
    let energy = kinetic_density(
        &[
            first_sine.scaled(&ratio(-2, 1)),
            transverse,
            first_cosine.clone(),
        ],
        &Q::ONE,
    );
    let normal = first_cosine;
    let whole = SurfaceMoments::new(&energy, &normal);
    let physical = ExactMean::from_parts([Q::ZERO, ratio(1, 2)]);
    assert_eq!(whole.work, physical);

    let admitted = project(&energy, &normal, &waves, &whole).unwrap();
    assert_eq!(admitted.moving_boundary_power, physical);
    assert_eq!(admitted.omitted_signed_work, ExactMean::default());
    assert_eq!(admitted.omitted_energy_mean_square, rational_mean(103, 8));
    assert_eq!(admitted.omitted_normal_mean_square, ExactMean::default());
    assert_eq!(admitted.defect_square_upper, ExactMean::default());

    let truncated = project(&energy, &normal, &waves[1..], &whole).unwrap();
    assert_eq!(truncated.moving_boundary_power, ExactMean::default());
    assert_eq!(truncated.omitted_signed_work, physical);
    assert_eq!(truncated.omitted_energy_mean_square, rational_mean(107, 8));
    assert_eq!(truncated.omitted_normal_mean_square, rational_mean(1, 1));
    assert_eq!(truncated.defect_square_upper, rational_mean(107, 8));
}

#[test]
fn zero_normal_support_leaves_the_unrepresented_energy_mean() {
    let energy = Spectrum::one();
    let normal = Spectrum::default();
    let whole = SurfaceMoments::new(&energy, &normal);
    for waves in [&[][..], &WAVES[..]] {
        let power = project(&energy, &normal, waves, &whole).unwrap();
        assert_eq!(power.moving_boundary_power, ExactMean::default());
        assert_eq!(power.omitted_signed_work, ExactMean::default());
        assert_eq!(power.omitted_energy_mean_square, rational_mean(1, 1));
        assert_eq!(power.omitted_normal_mean_square, ExactMean::default());
        assert_eq!(power.defect_square_upper, ExactMean::default());
    }
}

#[test]
fn reciprocal_check_uses_signed_weights_and_normalized_sine_and_cosine() {
    let waves = [[1, 0], [3, 0]];
    let cosine = Spectrum::from_wave_phases(&waves[..1], &[[Q::ONE, Q::ZERO]]);
    let sine = Spectrum::from_wave_phases(&[[2, 0]], &[[Q::ZERO, Q::ONE]]);
    // -phi_1 + phi_1 psi_2 gives -1 in the first cosine and 1/sqrt(2)
    // in each sine. The first cosine trace interval has negative weight.
    let normal = cosine.product(&sine).subtract(cosine);
    let interval = |lower, upper| TraceInterval { lower, upper };
    let zero = interval(0.0, 0.0);
    let radical = interval(11.0 / 32.0, 12.0 / 32.0);
    let mut trace = vec![
        vec![interval(1.5, 2.5), zero],
        vec![zero, radical],
        vec![zero, zero],
        vec![zero, radical],
    ];
    let velocity = [ratio(-1, 2), ratio(2, 1)];
    verify_trace(&normal, &waves, &trace, &velocity).unwrap();

    trace.swap(0, 1);
    assert!(verify_trace(&normal, &waves, &trace, &velocity).is_err());
    trace.swap(0, 1);
    trace[0][0] = interval(2.25, 2.75);
    assert!(verify_trace(&normal, &waves, &trace, &velocity).is_err());
}
