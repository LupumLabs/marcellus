use super::*;

fn ratio(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn contains(interval: &I, value: Q) {
    let [lower, upper] = [interval.lower(), interval.upper()];
    assert!(
        lower <= value && value <= upper,
        "{lower} <= {value} <= {upper}"
    );
    assert!(upper - lower < ratio(1, 1_000_000_000_000));
}

fn shear(coefficients: &[i64]) -> [Vec<Spectrum>; 3] {
    let horizontal: Vec<_> = coefficients
        .iter()
        .map(|&c| Spectrum::one().scaled(&Q::from_integer(c.into())))
        .collect();
    let zero = vec![Spectrum::default(); horizontal.len()];
    [zero.clone(), horizontal, zero]
}

fn moving_graph() -> Spectrum {
    let mut phases = std::array::from_fn(|_| [Q::ZERO, Q::ZERO]);
    phases[0][0] = ratio(1, 2);
    Spectrum::from_split_phases(&Default::default(), &phases)
}

#[test]
fn manufactured_path_distinguishes_radau_excess_signs_and_equality() {
    let flat = Spectrum::default();
    let graph = moving_graph();
    let measure =
        |velocity: &[i64]| integrate(&flat, &graph, &shear(velocity), &Q::ONE, &Q::ONE).unwrap();

    let linear = measure(&[0, 1]);
    contains(&linear.swept, ratio(1, 16));
    assert!(linear.excess.is_zero());
    assert_eq!(linear.swept, linear.radau);

    let quadratic = measure(&[0, 0, 1]);
    contains(&quadratic.swept, ratio(35, 256));
    contains(&quadratic.radau, ratio(53, 384));
    contains(&quadratic.excess, ratio(1, 768));
    assert!(quadratic.excess.strictly_positive());

    let decreasing_shear = measure(&[0, -3, 1]);
    contains(&decreasing_shear.swept, ratio(61, 512));
    contains(&decreasing_shear.excess, ratio(-1, 1536));
    assert!(decreasing_shear.excess.upper() < Q::ZERO);

    for result in [linear, quadratic, decreasing_shear] {
        assert_eq!(result.path_depth_lower, ratio(1, 2));
        assert!(result.signed_volume.is_zero());
    }
}

#[test]
fn identical_charts_and_opposite_sweeps_keep_their_orientation() {
    let flat = Spectrum::default();
    let graph = moving_graph();
    let velocity = shear(&[0, 0, 1]);
    let depth = ratio(5, 3);
    let mass_per_area = ratio(5, 2);
    let measure = |old, new| integrate(old, new, &velocity, &depth, &mass_per_area).unwrap();

    let stationary = measure(&graph, &graph);
    assert!(stationary.swept.is_zero());
    assert!(stationary.radau.is_zero());
    assert!(stationary.excess.is_zero());
    assert!(stationary.signed_volume.is_zero());
    assert_eq!(stationary.path_depth_lower, ratio(5, 6));

    contains(&measure(&flat, &graph).swept, ratio(175, 512));
    contains(&measure(&graph, &flat).swept, ratio(-175, 512));
}

#[test]
fn high_signed_wave_in_the_full_endpoint_changes_the_swept_work() {
    let flat = Spectrum::default();
    let velocity = shear(&[0, 0, 1]);
    let waves = [WAVES[0], WAVES[1], WAVES[2], [7, -14]];
    let mut phases = std::array::from_fn::<_, 4, _>(|_| [Q::ZERO, Q::ZERO]);
    phases[3][1] = ratio(1, 4);
    let full = Spectrum::from_wave_phases(&waves, &phases);
    let truncated = Spectrum::from_wave_phases(&WAVES, &phases[..3]);
    let measure = |new| integrate(&flat, new, &velocity, &Q::ONE, &Q::ONE).unwrap();

    let full = measure(&full);
    assert_eq!(full.grid, [64, 128]);
    contains(&full.swept, ratio(67, 1024));
    contains(&full.excess, ratio(1, 3072));
    let truncated = measure(&truncated);
    assert!(truncated.signed_volume.is_zero());
    assert!(truncated.swept.is_zero());
    assert!(truncated.excess.is_zero());
}

#[test]
fn path_admission_needs_zero_dc_positive_depth_and_bounded_grid() {
    let flat = Spectrum::default();
    let velocity = shear(&[0, 0, 1]);
    let measure = |new: &Spectrum| integrate(&flat, new, &velocity, &Q::ONE, &Q::ONE);
    assert!(measure(&Spectrum::one()).is_err());
    assert!(measure(&moving_graph().scaled(&ratio(2, 1))).is_err());

    let outside_window = Spectrum::from_wave_phases(&[[30, 0]], &[[ratio(1, 4), Q::ZERO]]);
    assert!(measure(&outside_window).is_err());
}
