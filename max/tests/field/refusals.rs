use std::f64::consts::PI;

use max::Axis;
use max::field::{
    Domain, FieldError, Initial, Limits, Maxwell, Medium, Setup, StepError, TimeStep,
};

use crate::{bits, driven, fields, indices, noise, setup, uniform};

fn square() -> Setup<2> {
    setup(Domain::periodic([1.0, 1.0]), [8, 8])
}

fn refusal(setup: Setup<2>) -> Option<FieldError> {
    Maxwell::tm(&setup, uniform, driven(|_, _| 0.0)).err()
}

fn grid(lengths: [f64; 2], cells: [usize; 2], limit: usize) -> Result<Setup<2>, FieldError> {
    Setup::new(
        Domain::periodic(lengths),
        cells,
        TimeStep::Cfl(0.95),
        64.0,
        Limits::new(limit),
    )
}

#[test]
fn a_domain_needs_cells_and_finite_lengths() {
    assert_eq!(refusal(square()), None);
    for length in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        let refused = grid([1.0, length], [8, 8], 64);
        assert_eq!(
            refused,
            Err(FieldError::Length { axis: Axis::Y }),
            "{length}"
        );
    }
    assert_eq!(
        grid([1.0; 2], [8, 0], 64),
        Err(FieldError::Cells { axis: Axis::Y })
    );
}

#[test]
fn the_callers_limit_comes_before_any_allocation() {
    let capped = |cells, limit| grid([1.0; 2], cells, limit).err();
    assert_eq!(capped([1, 1], 0), Some(FieldError::Capacity { limit: 0 }));
    assert_eq!(capped([8, 8], 64), None);
    assert_eq!(capped([8, 8], 63), Some(FieldError::Capacity { limit: 63 }));
    // Too many for any memory, but not too many to address.
    let many = 1 << (usize::BITS - 14);
    assert_eq!(
        capped([many, 1], 1),
        Some(FieldError::Capacity { limit: 1 })
    );
    let limit = usize::MAX;
    let bytes = 1 << (usize::BITS - 3);
    for cells in [
        [usize::MAX, 2],
        [usize::MAX, 1],
        [1, usize::MAX - 1],
        [bytes, 1],
    ] {
        assert_eq!(capped(cells, limit), Some(FieldError::Capacity { limit }));
    }
}

#[test]
fn a_medium_needs_a_speed_of_light() {
    for (permittivity, permeability) in [
        (0.0, 1.0),
        (1.0, -1.0),
        (-1.0, -1.0),
        (f64::NAN, 1.0),
        (1.0, f64::INFINITY),
        (1e200, 1e200),
        (1e-200, 1e-200),
        // A subnormal product, of a speed that is not.
        (1e-160, 1e-160),
    ] {
        let medium = Medium::new(permittivity, permeability);
        assert_eq!(medium, Err(FieldError::Medium));
    }
    assert!((Medium::VACUUM.speed() / 299_792_458.0 - 1.0).abs() < 1e-15);
    assert!((Medium::VACUUM.permittivity() / 8.854_187_818_8e-12 - 1.0).abs() < 1e-11);
}

#[test]
fn a_time_step_stays_below_the_stability_limit() {
    // `1 / (c sqrt(2) / h)` with a speed of light of one half.
    let expected = 0.125 / (0.5 * 2_f64.sqrt());
    let limit = match refusal(square().with_step(TimeStep::Cfl(1.0))) {
        Some(FieldError::TimeStep { dt, limit }) if dt == limit => limit,
        other => panic!("{other:?}"),
    };
    // Lower by a margin for rounding.
    assert!(limit < expected && limit > expected * (1.0 - 1e-14));
    for step in [
        TimeStep::Fixed(limit),
        TimeStep::Fixed(f64::INFINITY),
        TimeStep::Fixed(0.0),
        TimeStep::Fixed(-0.01),
        TimeStep::Fixed(f64::NAN),
        TimeStep::Cfl(0.0),
        TimeStep::Cfl(-0.5),
        TimeStep::Cfl(1.5),
        TimeStep::Cfl(f64::NAN),
    ] {
        let refused = refusal(square().with_step(step));
        assert!(
            matches!(refused, Some(FieldError::TimeStep { .. })),
            "{step:?}"
        );
    }
    let below = [
        TimeStep::Fixed(limit.next_down()),
        TimeStep::Cfl(1.0_f64.next_down()),
    ];
    for step in below {
        assert_eq!(refusal(square().with_step(step)), None, "{step:?}");
    }
}

#[test]
fn a_heterogeneous_box_admits_the_last_step_below_the_lowered_limit() {
    // Spacings 1, 1/2, 1/2 give an inverse length of 3. Both speeds are 1,
    // but the fastest combination of permittivity and reluctivity gives 2.
    let setup = setup(Domain::periodic([2.0, 1.5, 2.0]), [2, 3, 4]);
    let media = [
        Medium::new(2.0, 0.5).unwrap(),
        Medium::new(8.0, 0.125).unwrap(),
    ];
    let solve = |step| {
        Maxwell::new(
            &setup.with_step(step),
            |[x, _, _]| media[usize::from(x > 1.0)],
            driven(|_, _| 0.0),
        )
        .map(|solver| solver.dt())
    };
    let limit = (1.0 / 6.0) * (1.0 - 2.0_f64.powi(-48));
    let last = limit.next_down();
    assert_eq!(solve(TimeStep::Fixed(last)), Ok(last));
    assert_eq!(solve(TimeStep::Cfl(1.0_f64.next_down())), Ok(last));
    for dt in [limit, limit.next_up(), 1.0 / 6.0] {
        assert_eq!(
            solve(TimeStep::Fixed(dt)),
            Err(FieldError::TimeStep { dt, limit })
        );
    }
}

#[test]
fn the_time_step_is_for_the_least_permittivity_and_permeability_of_all_cells() {
    // Two media with a speed of light of one half, but together of one.
    let media = [[1.0, 4.0], [4.0, 1.0]].map(|[e, m]| Medium::new(e, m).unwrap());
    let solver = |step, media: [Medium; 2]| {
        let setup = Setup::new(
            Domain::periodic([2.0; 2]),
            [2; 2],
            TimeStep::Fixed(step),
            square().max_induction(),
            square().limits(),
        )
        .unwrap();
        let still = driven(|_, _| 0.0);
        Maxwell::tm(&setup, |[x, _]| media[usize::from(x > 1.0)], still).err()
    };
    for medium in media {
        assert_eq!(solver(1.4, [medium; 2]), None);
    }
    assert_eq!(solver(0.7, media), None);
    for step in [0.71, 1.4] {
        let refused = solver(step, media);
        assert!(
            matches!(refused, Some(FieldError::TimeStep { limit, .. }) if (0.707..0.708).contains(&limit)),
            "{refused:?}"
        );
    }
}

#[test]
fn a_conductivity_is_finite_and_not_negative() {
    let medium = Medium::new(1.0, 1.0).unwrap();
    for conductivity in [-1.0, f64::NAN, f64::INFINITY] {
        let refused = medium.with_conductivity(conductivity);
        assert_eq!(refused, Err(FieldError::Medium), "{conductivity}");
    }
    // Below that a quarter of it could be zero, as in the mean over four cells.
    for none in [0.0, -0.0, f64::from_bits(2), 1e-307_f64.next_down()] {
        assert_eq!(medium.with_conductivity(none), Ok(medium), "{none:e}");
    }
    let least = medium.with_conductivity(1e-307).unwrap();
    assert_eq!(least.conductivity(), 1e-307);
}

#[test]
fn a_limit_that_would_round_up_admits_no_step_at_or_above_it() {
    // `7 / (sqrt(1 / 2) sqrt(2))` is 7 s, but `f64` makes it 7.000000000000002.
    let solver = |step| {
        let setup = Setup::new(
            Domain::periodic([14.0; 2]),
            [2; 2],
            step,
            square().max_induction(),
            square().limits(),
        )
        .unwrap();
        let medium = |_| Medium::new(2.0, 1.0).unwrap();
        Maxwell::tm(&setup, medium, driven(|_, _| 0.0))
    };
    for dt in [7.0, 7.000_000_000_000_001] {
        let refused = solver(TimeStep::Fixed(dt)).err();
        assert!(matches!(refused, Some(FieldError::TimeStep { .. })), "{dt}");
    }
    for step in [
        TimeStep::Fixed(6.999_999_999_999),
        TimeStep::Cfl(1.0_f64.next_down()),
    ] {
        let dt = solver(step).unwrap().dt();
        assert!(dt > 6.999_999 && dt < 7.0, "{dt}");
    }
}

#[test]
fn energy_balances_where_a_product_of_the_scales_would_be_subnormal() {
    // The permeability times the square of the area of a face is 2.5 times the least
    // number above zero, which would make the energy of the flux a quarter too large.
    let two = |power| 2.0_f64.powi(power);
    let setup = Setup::new(
        Domain::periodic([two(-39); 2]),
        [2; 2],
        TimeStep::Fixed(two(-41)),
        two(80),
        square().limits(),
    )
    .unwrap();
    let medium = |_| Medium::new(two(913), 1.25 * two(-913)).unwrap();
    let mut a = noise(two(36));
    let initial = Initial {
        electric: |_, _: [f64; 2]| 0.0,
        potential: |_, _: [f64; 2]| a(),
    };
    let mut solver = Maxwell::te(&setup, medium, initial).unwrap();
    for _ in 0..100 {
        let energy = solver.step().unwrap().energy();
        assert!(
            energy.residual().abs() < 1e-13 * energy.before(),
            "{energy:?}"
        );
    }
}

#[test]
fn a_standing_wave_can_need_a_larger_bound_than_its_induction() {
    // The only mode of a cavity with one edge that is not in a wall.
    let setup = setup(Domain::cavity([2.0, 2.0]), [2, 2]).with_step(TimeStep::Fixed(0.625));
    let medium = |_: [f64; 2]| Medium::new(1.0, 1.0).unwrap();
    // An impulse of 1.09 Wb/m, though no induction is above 0.875 T.
    let wave = || driven(|_, _: [f64; 2]| 1.75);
    let setup = setup.with_max_induction(1.0).unwrap();
    let error = Maxwell::tm(&setup, medium, wave()).err();
    assert_eq!(error, Some(FieldError::Electric { axis: Axis::Z }));
    let setup = setup.with_max_induction(1.1).unwrap();
    let mut solver = Maxwell::tm(&setup, medium, wave()).unwrap();
    for _ in 0..1000 {
        solver.step().unwrap();
        for cell in indices([2, 2]) {
            for axis in [Axis::X, Axis::Y] {
                assert!(solver.induction(axis, cell).unwrap().abs() < 0.876);
            }
        }
    }
}

#[test]
fn an_induction_just_above_the_bound_is_refused_from_the_start_and_by_a_step() {
    // The bound times the area of a face rounds up to the flux through it.
    let setup = setup(Domain::periodic([7.26, 1.0]), [2, 1]).with_step(TimeStep::Fixed(0.5));
    let medium = |_: [f64; 2]| Medium::new(1.0, 1.0).unwrap();
    let shown = 1.75 / 3.63;
    let below = 0.482_093_663_911_845_7;
    assert!(below < shown && below * 3.63 == 1.75);
    for (bound, admitted) in [(shown, true), (below, false)] {
        let setup = setup.with_max_induction(bound).unwrap();
        let still = Initial {
            electric: |_, _: [f64; 2]| 0.0,
            potential: |_, [x, _]: [f64; 2]| if x > 0.0 { 1.75 } else { 0.0 },
        };
        let error = Maxwell::tm(&setup, medium, still).err();
        let refused = Some(FieldError::Potential { axis: Axis::Y });
        assert_eq!(error, if admitted { None } else { refused });
        // Half a step takes the same flux out of an electric field.
        let turning = driven(|_, [x, _]: [f64; 2]| if x > 0.0 { 3.5 } else { -3.5 });
        let mut solver = Maxwell::tm(&setup, medium, turning).unwrap();
        let error = solver.step().err();
        let (axis, largest) = (Axis::Y, shown);
        let refused = Some(StepError::Induction { axis, largest });
        assert_eq!(error, if admitted { None } else { refused });
    }
}

#[test]
fn a_time_step_whose_half_loses_digits_is_refused() {
    // Every product with the whole step is a normal number here.
    let two = |exponent| 2_f64.powi(exponent);
    let side = two(120);
    let setup = setup(Domain::periodic([2.0 * side, side, side]), [2, 1, 1])
        .with_max_induction(two(-703))
        .unwrap();
    let medium = |_: [f64; 3]| Medium::new(two(-700), two(-300)).unwrap();
    let refusal = |dt| {
        let setup = setup.with_step(TimeStep::Fixed(dt));
        Maxwell::new(&setup, medium, driven(|_, _| 0.0)).err()
    };
    let least = 2.0 * f64::MIN_POSITIVE;
    assert_eq!(refusal(least), None);
    for dt in [0.75 * least, f64::MIN_POSITIVE, f64::from_bits(1)] {
        assert_eq!(refusal(dt), Some(FieldError::Range), "{dt:e}");
    }
}

#[test]
fn invalid_induction_bounds_cannot_enter_a_new_or_reused_grid() {
    let setup = square();
    for bound in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        let new = Setup::new(
            setup.domain(),
            setup.cells(),
            setup.step(),
            bound,
            setup.limits(),
        );
        assert_eq!(new, Err(FieldError::MaxInduction), "{bound}");
        assert_eq!(setup.with_max_induction(bound), new, "{bound}");
    }
    assert_eq!(refusal(setup), None);
}

#[test]
fn scales_that_f64_cannot_hold_are_refused() {
    for bound in [f64::MIN_POSITIVE, 1e-150, 1e155, f64::MAX] {
        let refused = refusal(square().with_max_induction(bound).unwrap());
        assert_eq!(refused, Some(FieldError::Range), "{bound}");
    }
    for lengths in [[1e-120; 2], [1e160; 2], [1e-300, 1.0]] {
        let refused = refusal(grid(lengths, [8, 8], 64).unwrap());
        assert_eq!(refused, Some(FieldError::Range), "{lengths:?}");
    }
}

#[test]
fn initial_fields_that_no_step_could_start_from_are_refused() {
    let electric = |value: f64| {
        let along_y = move |axis, _: [f64; 2]| if axis == Axis::Y { value } else { 0.0 };
        Maxwell::te(&square(), uniform, driven(along_y)).err()
    };
    assert_eq!(electric(1.0), None);
    for value in [f64::NAN, f64::INFINITY, -1e9] {
        assert_eq!(
            electric(value),
            Some(FieldError::Electric { axis: Axis::Y })
        );
    }
    let potential = |scale: f64| {
        let initial = Initial {
            electric: |_, _: [f64; 2]| 0.0,
            potential: move |axis, [x, _]: [f64; 2]| {
                if axis == Axis::Y {
                    scale * (2.0 * PI * x).sin()
                } else {
                    0.0
                }
            },
        };
        Maxwell::te(&square(), uniform, initial).err()
    };
    // The largest induction is `8 sin(pi / 4)` times the scale.
    assert_eq!(potential(11.3), None);
    assert_eq!(
        potential(11.4),
        Some(FieldError::Potential { axis: Axis::Z })
    );
    assert_eq!(
        potential(1e30),
        Some(FieldError::Potential { axis: Axis::Z })
    );
    assert_eq!(
        potential(1e300),
        Some(FieldError::Potential { axis: Axis::Z })
    );
    for scale in [f64::INFINITY, f64::NAN] {
        assert_eq!(
            potential(scale),
            Some(FieldError::Potential { axis: Axis::Y })
        );
    }
}

#[test]
fn a_gradient_too_large_for_an_exact_curl_is_told_from_a_large_curl() {
    // The differences of a scalar that is `scale` at one corner of four and zero at
    // the others. They have no curl, but it is taken from differences of them.
    let setup = setup(Domain::periodic([2.0, 2.0]), [2, 2])
        .with_max_induction(1.0)
        .unwrap();
    let gradient = |scale: f64| {
        let initial = Initial {
            electric: |_, _: [f64; 2]| 0.0,
            potential: move |axis: Axis, position: [f64; 2]| {
                if position[1 - axis.index()] == 0.0 {
                    0.0
                } else if position[axis.index()] < 1.0 {
                    scale
                } else {
                    -scale
                }
            },
        };
        Maxwell::te(&setup, uniform, initial)
    };
    let solver = gradient(24.0).unwrap();
    assert_eq!(solver.induction(Axis::Z, [0, 0]), Some(0.0));
    for scale in [32.0, 1e300] {
        let refused = gradient(scale).err();
        assert_eq!(
            refused,
            Some(FieldError::Gradient { axis: Axis::Z }),
            "{scale}"
        );
    }
}

#[test]
fn a_potential_whose_differences_overflow_is_too_large_and_no_gradient() {
    let setup = setup(Domain::periodic([2.0, 2.0]), [2, 2]);
    for size in [0.2 * f64::MAX, 0.9 * f64::MAX] {
        let initial = Initial {
            electric: |_, _: [f64; 2]| 0.0,
            potential: |axis, [x, _]: [f64; 2]| match axis {
                Axis::Y if x > 0.0 => size,
                Axis::Y => -size,
                _ => 0.0,
            },
        };
        let error = Maxwell::te(&setup, uniform, initial).err().unwrap();
        assert!(
            matches!(error, FieldError::Potential { .. }),
            "{size:e} {error:?}"
        );
    }
}

#[test]
fn a_curl_that_rounding_hides_is_neither_within_nor_above_the_bound() {
    let setup = setup(Domain::periodic([2.0, 2.0]), [2, 2])
        .with_max_induction(1.0)
        .unwrap();
    let two = |exponent| 2_f64.powi(exponent);
    // The potential on the four edges around the first face. Its curl there is 0.5 T
    // and comes out as 2 T, and is 2 T and comes out as zero.
    for around in [[two(54), 1.0, two(54), 1.5], [two(56), 0.0, two(56), 2.0]] {
        let initial = Initial {
            electric: |_, _: [f64; 2]| 0.0,
            potential: |axis: Axis, position: [f64; 2]| {
                let [right, left, upper, lower] = around;
                match (axis, position[1 - axis.index()] > 0.0) {
                    (Axis::Y, true) => right,
                    (Axis::Y, false) => left,
                    (_, true) => upper,
                    (_, false) => lower,
                }
            },
        };
        let refused = Maxwell::te(&setup, uniform, initial).err();
        assert_eq!(
            refused,
            Some(FieldError::Gradient { axis: Axis::Z }),
            "{around:?}"
        );
    }
}

#[test]
fn a_constant_in_the_potential_changes_the_curl_by_rounding_or_is_refused() {
    let make = |setup: &Setup<2>, constant: f64, small: [f64; 4]| {
        let initial = Initial {
            electric: |_, _: [f64; 2]| 0.0,
            potential: |axis: Axis, [x, y]: [f64; 2]| {
                let near = if axis == Axis::Y { x == 0.0 } else { y == 0.0 };
                constant + small[2 * axis.index() + usize::from(near)]
            },
        };
        Maxwell::te(setup, uniform, initial)
    };
    // An induction of 512 T, which the product with a spacing of 1.5 m rounds away.
    let coarse = setup(Domain::periodic([2.0, 1.5]), [2, 1])
        .with_max_induction(1.0)
        .unwrap();
    let refused = make(&coarse, 3.0 * 2_f64.powi(60), [0.0, 0.0, 1536.0, 1024.0]).err();
    assert_eq!(refused, Some(FieldError::Gradient { axis: Axis::Z }));

    // Here every sample of the potential is exact.
    let setup = setup(Domain::periodic([0.7, 1.1]), [2, 2]);
    let small = [0.25, -1.5, 1.75, -0.75];
    let plain = make(&setup, 0.0, small).unwrap();
    let mut refusals = 0;
    for exponent in 0..=50 {
        match make(&setup, 2_f64.powi(exponent), small) {
            Ok(solver) => {
                assert_eq!(solver.max_net_flux(), 0.0);
                for cell in indices([2, 2]) {
                    let [one, other] =
                        [&solver, &plain].map(|s| s.induction(Axis::Z, cell).unwrap());
                    let error = (one - other).abs();
                    assert!(error < 1e-6 * setup.max_induction(), "{exponent}: {error}");
                }
            }
            Err(error) => {
                assert_eq!(error, FieldError::Gradient { axis: Axis::Z });
                refusals += 1;
            }
        }
    }
    assert!((10..=20).contains(&refusals), "{refusals}");
}

#[test]
fn a_potential_far_larger_than_its_curl_still_gives_no_net_flux() {
    let mut a = noise(1.0);
    let initial = Initial {
        electric: |_, _: [f64; 3]| 0.0,
        potential: |axis: Axis, _: [f64; 3]| 1e9 * (axis.index() + 1) as f64 + a(),
    };
    let setup = setup(Domain::periodic([1.0; 3]), [5; 3]);
    let solver = Maxwell::new(&setup, uniform, initial).unwrap();
    assert!(solver.energy() > 0.0);
    assert_eq!(solver.max_net_flux(), 0.0);
}

/// Steps until a step is refused, which has to change nothing.
fn run_into_refusal<const D: usize>(solver: &mut Maxwell<D>) -> StepError {
    for _ in 0..1000 {
        let before = (bits(&fields(solver)), solver.energy(), solver.steps());
        if let Err(refused) = solver.step() {
            assert_eq!(solver.step(), Err(refused));
            let mut port = solver.resistive_port(1.0, |_, _| 0).unwrap();
            assert_eq!(port.step(solver), Err(refused));
            let after = (bits(&fields(solver)), solver.energy(), solver.steps());
            assert_eq!(before, after);
            assert_eq!(solver.max_net_flux(), 0.0);
            return refused;
        }
    }
    panic!("no step was refused");
}

#[test]
fn a_step_from_above_the_bound_on_induction_changes_nothing() {
    // The wave turns an electric field of 0.6 V/m into up to 1.2 T of induction.
    let setup = square().with_max_induction(1.0).unwrap();
    let wave = |_, [x, _]: [f64; 2]| 0.6 * (2.0 * PI * x).sin();
    let mut solver = Maxwell::tm(&setup, uniform, driven(wave)).unwrap();
    solver.step().unwrap();
    match run_into_refusal(&mut solver) {
        StepError::Induction {
            axis: Axis::Y,
            largest,
        } => assert!(largest > 1.0 && largest < 1.3),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_step_from_too_large_an_electric_field_changes_nothing() {
    // A uniform field that no flux surrounds, just below what a step may start
    // from, and a weak wave on top.
    let setup = square().with_max_induction(1.0).unwrap();
    let dt = Maxwell::tm(&setup, uniform, driven(|_, _| 0.0))
        .unwrap()
        .dt();
    let most = 0.125 / dt;
    let initial = Initial {
        electric: |_, _: [f64; 2]| 0.99 * most,
        potential: |_, [x, _]: [f64; 2]| 0.05 * (2.0 * PI * x).cos(),
    };
    let mut solver = Maxwell::tm(&setup, uniform, initial).unwrap();
    match run_into_refusal(&mut solver) {
        StepError::Electric {
            axis: Axis::Z,
            largest,
            limit,
        } => assert!(largest > limit && (limit / most - 1.0).abs() < 1e-15),
        other => panic!("{other:?}"),
    }
}

#[test]
fn only_cells_of_the_grid_and_three_axes_can_be_read() {
    let solver = Maxwell::tm(&square(), uniform, driven(|_, _| 1.0)).unwrap();
    assert_eq!(solver.electric(Axis::Z, [7, 7]), Some(1.0));
    assert_eq!(solver.electric(Axis::X, [7, 7]), Some(0.0));
    assert_eq!(solver.induction(Axis::X, [7, 7]), Some(0.0));
    assert_eq!(Axis::ALL, [Axis::X, Axis::Y, Axis::Z]);
    assert_eq!(Axis::ALL.map(Axis::index), [0, 1, 2]);
    for cell in [[8, 0], [0, 8], [0, usize::MAX]] {
        let axis = Axis::Z;
        assert_eq!(solver.electric(axis, cell), None);
        assert_eq!(solver.induction(axis, cell), None);
    }
}

#[test]
fn errors_say_what_was_wrong() {
    let refused = refusal(square().with_step(TimeStep::Fixed(1.0))).unwrap();
    assert!(
        refused
            .to_string()
            .starts_with("a time step of 1 s is not between")
    );
    let refused = StepError::Induction {
        axis: Axis::X,
        largest: 2.0,
    };
    assert_eq!(
        refused.to_string(),
        "the induction along axis 0 would reach 2 T within half a step, above the declared bound"
    );
}
