use num_rational::BigRational;
use proptest::prelude::*;

use super::*;
use crate::cartesian::{Grid3, GridLimits, Stokes3Cancellation};

fn operator(lengths: [f64; 3]) -> PeriodicStokes3 {
    let grid = Grid3::new(
        [3; 3],
        lengths,
        GridLimits {
            cells: 27,
            faces: 81,
        },
    )
    .unwrap();
    PeriodicStokes3::new(grid, 1.0).unwrap()
}

#[test]
fn differs_across_zero_min_normal_and_the_largest_finite_word() {
    let stokes = operator([3.0; 3]);
    let endpoint = stokes.velocity(vec![0.5; 81]).unwrap();
    let quantum = f64::from_bits(1);
    for direction in [-1.0, 1.0] {
        let mut old = vec![0.5; 81];
        old[0] = 0.5 - direction * 0.5;
        let old = stokes.velocity(old).unwrap();
        // The exact kinetic-plus-temporal term is +/- a quarter subnormal.
        for base in [0.0, f64::MIN_POSITIVE, f64::MAX] {
            let balance = stokes
                .energy_balance(
                    &old,
                    &endpoint,
                    1.0,
                    quantum,
                    &[base],
                    &mut Stokes3Budget::new(82),
                )
                .unwrap();
            let expected = if base == 0.0 {
                base.copysign(direction)
            } else {
                base
            };
            assert_eq!(balance.joules.to_bits(), expected.to_bits());
            let upper = if direction > 0.0 || base == 0.0 {
                base.next_up()
            } else {
                base
            };
            assert_eq!(balance.magnitude_ceiling, upper);
        }
    }

    for (added, nearest, ceiling) in [
        (vec![1.0, 2.0_f64.powi(-53)], 1.0, 1.0_f64.next_up()),
        (
            vec![1.0_f64.next_up(), 2.0_f64.powi(-53)],
            1.0_f64.next_up().next_up(),
            1.0_f64.next_up().next_up(),
        ),
        (vec![-1.0, -2.0_f64.powi(-53)], -1.0, 1.0_f64.next_up()),
        (vec![-f64::MAX, -f64::MAX], f64::NEG_INFINITY, f64::INFINITY),
        (vec![f64::MAX, f64::MAX, -f64::MAX, -f64::MAX], 0.0, 0.0),
    ] {
        let balance = stokes
            .energy_balance(
                &endpoint,
                &endpoint,
                1.0,
                1.0,
                &added,
                &mut Stokes3Budget::new(100),
            )
            .unwrap();
        assert_eq!(balance.joules, nearest);
        assert_eq!(balance.magnitude_ceiling, ceiling);
        assert_eq!(balance.additional_joules, nearest);
        assert_eq!(balance.viscous_joules, 0.0);
    }
}

// The 64 forward y differences on x faces are each +/- 1/8, so the
// sum of squared differences is exactly one. V and the spacings are one.
fn unit_shear_balance(
    rate: f64,
    dt: f64,
    density: f64,
    additional: &[f64],
) -> Stokes3EnergyBalance {
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    let values = grid
        .faces()
        .map(|face| match face.axis() {
            Axis3::X if grid.coordinates(face.tail()).unwrap()[1].is_multiple_of(2) => 1.0 / 16.0,
            Axis3::X => -1.0 / 16.0,
            _ => 0.0,
        })
        .collect();
    let model = PeriodicStokes3::new(grid, rate).unwrap();
    let u = model.velocity(values).unwrap();
    model
        .energy_balance(
            &u,
            &u,
            dt,
            density,
            additional,
            &mut Stokes3Budget::new(192 + additional.len() as u64),
        )
        .unwrap()
}

#[test]
fn viscous_projection_rounds_the_exact_normal_stencil_product_once() {
    // The exact product of the binary64 operands rounds to 0x1.89374bc6a7efap-8.
    // Multiplying in the old sequential order gives the next higher word.
    let balance = unit_shear_balance(0.1, 0.2, 0.3, &[]);
    assert_eq!(balance.viscous_joules.to_bits(), 0x3f78_9374_bc6a_7efa);
    assert_eq!(balance.joules, balance.viscous_joules);
}

#[test]
fn viscous_projection_recovers_from_intermediate_underflow_and_overflow() {
    let p = |exponent| 2.0_f64.powi(exponent);
    for (rate, dt, density, expected) in [
        (25.0 * p(-978), p(-100), p(1023), 25.0 * p(-55)),
        (p(-700), p(-600), p(900), p(-400)),
        (3.0 * p(700), p(400), p(-300), 3.0 * p(800)),
        (1.75, 0.8, f64::MAX / (0.8 * 1.75), f64::MAX),
    ] {
        let result = unit_shear_balance(rate, dt, density, &[]);
        assert_eq!(result.viscous_joules, expected);
        assert_eq!(result.joules, expected);
    }
}

#[test]
fn component_projections_handle_subnormal_ties_and_finite_balance_after_overflow() {
    let q = f64::from_bits(1);
    for (dt, units) in [(0.25, 0), (0.5, 0), (1.5, 2), (2.5, 2)] {
        assert_eq!(
            unit_shear_balance(q, dt, 1.0, &[]).viscous_joules.to_bits(),
            units
        );
    }
    let above_half = unit_shear_balance(
        2.0_f64.powi(-500).next_up(),
        1.0_f64.next_down(),
        2.0_f64.powi(-575),
        &[],
    );
    assert_eq!(above_half.viscous_joules, q);
    let normal = unit_shear_balance(q, 2.0_f64.powi(52).next_down(), 1.0, &[]);
    assert_eq!(normal.viscous_joules, f64::MIN_POSITIVE);
    let maximum = unit_shear_balance(2.0, 0.5, f64::MAX, &[]);
    assert_eq!(maximum.viscous_joules, f64::MAX);
    let overflow = unit_shear_balance(1.0_f64.next_up(), 0.5 * f64::MAX, 2.0_f64.next_down(), &[]);
    assert_eq!(overflow.viscous_joules, f64::INFINITY);
    let rescued = unit_shear_balance(2.0, 1.0, f64::MAX, &[-f64::MAX]);
    assert_eq!(rescued.viscous_joules, f64::INFINITY);
    assert_eq!(rescued.additional_joules, -f64::MAX);
    assert_eq!(rescued.joules, f64::MAX);
    assert_eq!(rescued.magnitude_ceiling, f64::MAX);
    let deposits = unit_shear_balance(1.0, 1.0, f64::MAX, &[-f64::MAX, -f64::MAX]);
    assert_eq!(deposits.viscous_joules, f64::MAX);
    assert_eq!(deposits.additional_joules, f64::NEG_INFINITY);
    assert_eq!(deposits.joules, -f64::MAX);
    assert_eq!(deposits.magnitude_ceiling, f64::MAX);
}

#[test]
fn checks_owners_time_density_deposits_work_and_cancellation() {
    let stokes = operator([3.0; 3]);
    let other = operator([3.0; 3]);
    let u = stokes.velocity(vec![0.0; 81]).unwrap();
    let foreign = other.velocity(vec![0.0; 81]).unwrap();
    let mut budget = Stokes3Budget::new(82);
    assert!(matches!(
        stokes.energy_balance(&u, &foreign, 1.0, 1.0, &[], &mut budget),
        Err(Stokes3Error::Owner)
    ));
    assert!(matches!(
        stokes.energy_balance(&u, &u, 0.0, 1.0, &[], &mut budget),
        Err(Stokes3Error::Time)
    ));
    for density in [-1.0, 0.0, f64::NAN, f64::INFINITY] {
        assert!(matches!(
            stokes.energy_balance(&u, &u, 1.0, density, &[], &mut budget),
            Err(Stokes3Error::Arithmetic(Stokes3Stage::Work))
        ));
    }
    assert_eq!(budget.remaining(), 82);
    assert!(matches!(
        stokes.energy_balance(&u, &u, 1.0, 1.0, &[f64::NAN], &mut budget),
        Err(Stokes3Error::Nonfinite { index: 0 })
    ));
    assert_eq!(budget.remaining(), 0);
    let mut budget = Stokes3Budget::new(81);
    assert!(matches!(
        stokes.energy_balance(&u, &u, 1.0, 1.0, &[0.0], &mut budget),
        Err(Stokes3Error::Work)
    ));
    assert_eq!(budget.remaining(), 0);
    let cancelled = Stokes3Cancellation::default();
    cancelled.cancel();
    let mut budget = Stokes3Budget::with_cancellation(82, cancelled);
    assert!(matches!(
        stokes.energy_balance(&u, &u, 1.0, 1.0, &[], &mut budget),
        Err(Stokes3Error::Cancelled)
    ));
    assert_eq!(budget.remaining(), 82);
}

fn rat(value: f64) -> BigRational {
    BigRational::from_float(value).unwrap()
}

// Independent rational expression for spacings (1,2,4) and viscosity 1.
// Separate squared endpoint energies and temporal loss, using explicit
// Cartesian periodic neighbors and no production arithmetic helpers.
fn rational_oracle(old: &[f64], u: &[f64], dt: f64, density: f64, added: &[f64]) -> BigRational {
    let mut twice_kinetic = rat(0.0);
    let mut viscous = rat(0.0);
    for component in 0..3 {
        for cell in 0..27 {
            let face = 27 * component + cell;
            let source = rat(old[face]);
            let end = rat(u[face]);
            let delta = &end - &source;
            twice_kinetic += &end * &end - &source * &source + &delta * &delta;
            for (stride, spacing) in [(1, 1.0), (3, 2.0), (9, 4.0)] {
                let next = if cell / stride % 3 == 2 {
                    face - 2 * stride
                } else {
                    face + stride
                };
                let gradient = (rat(u[next]) - &end) / rat(spacing);
                viscous += &gradient * &gradient;
            }
        }
    }
    rat(density) * rat(8.0) * (twice_kinetic / rat(2.0) + rat(dt) * viscous)
        + added.iter().map(|&x| rat(x)).sum::<BigRational>()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn binary64_limits_agree_with_the_exact_rational_energy(
        coefficients in any::<[i8; 8]>(),
        exponent in -600..600_i32,
        density_exponent in -990..990_i32,
        density_fraction in 0..1_u64 << 52,
        time_exponent in -850..850_i32,
    ) {
        let stokes = operator([3.0, 6.0, 12.0]);
        let scale = 2.0_f64.powi(exponent);
        let density = f64::from_bits(((density_exponent + 1023) as u64) << 52 | density_fraction);
        let dt = 2.0_f64.powi(time_exponent);
        let mut old = vec![0.0; 81];
        let mut u = vec![0.0; 81];
        for (slot, index) in [0, 1, 3, 9, 28, 33, 54, 65].into_iter().enumerate() {
            u[index] = f64::from(coefficients[slot]) * scale;
            old[index] = f64::from(coefficients[(slot + 3) % coefficients.len()]) * scale;
        }
        let added = [f64::MAX, dt, -density, -f64::MAX];
        let exact = rational_oracle(&old, &u, dt, density, &added);
        let negative = exact < rat(0.0);
        let magnitude = if negative { -exact } else { exact };
        let old = stokes.velocity(old).unwrap();
        let u = stokes.velocity(u).unwrap();
        let balance = stokes.energy_balance(&old, &u, dt, density, &added, &mut Stokes3Budget::new(85)).unwrap();
        // The two MAX words cancel in the exact signed deposit sum.
        prop_assert_eq!(balance.additional_joules, dt - density);
        prop_assert_eq!(balance.joules.is_sign_negative(), negative);
        let ceiling = balance.magnitude_ceiling;
        for limit in [0.0, f64::MAX, ceiling, ceiling.next_down(), balance.joules.abs()] {
            if limit.is_finite() && limit >= 0.0 {
                prop_assert_eq!(ceiling <= limit, magnitude <= rat(limit));
            }
        }
        if ceiling.is_finite() && ceiling > 0.0 {
            let low = ceiling.next_down();
            let midpoint = (rat(low) + rat(ceiling)) / rat(2.0);
            let nearest = if magnitude > midpoint || (magnitude == midpoint && ceiling.to_bits().is_multiple_of(2)) {
                ceiling
            } else { low };
            prop_assert_eq!(balance.joules.abs(), nearest);
        }
    }
}

#[test]
fn physical_work_survives_an_unrepresentable_native_energy_channel() {
    // One nonzero x face gives six nonzero forward stencil differences.
    // The divergence is +u at cell 0, -u at cell 1; the momentum row on
    // the moving face is u/2 + 6u + u + u/2 = 8u.
    let stokes = operator([3.0; 3]);
    let speed = 3.0 * 2.0_f64.powi(-539);
    let mut values = vec![0.0; 81];
    values[0] = speed / 2.0;
    let old = stokes.velocity(values.clone()).unwrap();
    values[0] = speed;
    let u = stokes.velocity(values.clone()).unwrap();
    values[0] = -speed / 2.0;
    let force = stokes.force(values).unwrap();
    let mut cells = vec![0.0; 27];
    cells[1] = speed;
    let p = stokes.pressure(cells).unwrap();

    // A nonzero native kinetic energy rounds all the way to zero. The
    // ordinary measurement retains its range refusal.
    assert!(matches!(
        stokes.measure(&old, &u, &p, &force, 1.0, &mut Stokes3Budget::new(108)),
        Err(Stokes3Error::Arithmetic(Stokes3Stage::Work))
    ));
    let mut budget = Stokes3Budget::new(109);
    let measured = stokes
        .measure_for_energy(&old, &u, &p, &force, 1.0, 2.0_f64.powi(1023), &mut budget)
        .unwrap();
    assert_eq!(budget.remaining(), 1);
    assert_eq!(measured.maximum_momentum, 8.0 * speed);
    assert_eq!(measured.maximum_divergence, speed);
    assert_eq!(measured.native_work_defect, 0.0);
    let unit = 9.0 * 2.0_f64.powi(-55);
    assert_eq!(measured.kinetic_before_joules(), unit / 8.0);
    assert_eq!(measured.kinetic_after_joules(), unit / 2.0);
    assert_eq!(measured.temporal_joules(), unit / 8.0);
    assert_eq!(measured.force_joules, -unit / 2.0);
    assert_eq!(measured.residual_joules, 8.0 * unit);
    assert_eq!(measured.pressure_joules, -unit);
    let balance = measured
        .energy_balance(&[-6.5 * unit], &mut budget)
        .unwrap();
    assert_eq!(balance.viscous_joules, 6.0 * unit);
    assert_eq!(balance.joules, 0.0);
    assert_eq!(balance.magnitude_ceiling, 0.0);
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn density_scaled_readouts_round_the_actual_measured_rows_to_nearest_even() {
    let stokes = operator([3.0, 6.0, 12.0]);
    let velocities = |k| {
        (0..81)
            .map(|i| f64::from((i * k + 1) % 23 - 11) / 19.0)
            .collect()
    };
    let old = stokes.velocity(velocities(5)).unwrap();
    let u = stokes.velocity(velocities(11)).unwrap();
    let force = stokes.force(velocities(13)).unwrap();
    let p = stokes
        .pressure((0..27).map(|i| f64::from(i % 7) / 13.0).collect())
        .unwrap();
    let dt = 0.7;
    let raw = stokes
        .measure(&old, &u, &p, &force, dt, &mut Stokes3Budget::new(108))
        .unwrap();
    let dot = |a: &[f64], b: &[f64]| -> BigRational {
        a.iter().zip(b).map(|(&a, &b)| rat(a) * rat(b)).sum()
    };
    let change_squared: BigRational = u
        .as_slice()
        .iter()
        .zip(old.as_slice())
        .map(|(&u, &w)| {
            let d = rat(u) - rat(w);
            &d * &d
        })
        .sum();
    for density in [0.3, 1.1, 2.0_f64.powi(-1010), 2.0_f64.powi(990)] {
        let measured = stokes
            .measure_for_energy(
                &old,
                &u,
                &p,
                &force,
                dt,
                density,
                &mut Stokes3Budget::new(108),
            )
            .unwrap();
        assert_eq!(measured.maximum_momentum, raw.maximum_momentum());
        assert_eq!(measured.maximum_divergence, raw.maximum_divergence());
        assert_eq!(measured.native_work_defect, raw.work().defect);
        let mass = rat(density) * rat(8.0);
        let half_mass = &mass / rat(2.0);
        let step_mass = &mass * rat(dt);
        let balance = measured
            .energy_balance(&[], &mut Stokes3Budget::new(0))
            .unwrap();
        for (reported, exact) in [
            (
                measured.kinetic_before_joules(),
                &half_mass * dot(old.as_slice(), old.as_slice()),
            ),
            (
                measured.kinetic_after_joules(),
                &half_mass * dot(u.as_slice(), u.as_slice()),
            ),
            (measured.temporal_joules(), &half_mass * &change_squared),
            (
                measured.force_joules,
                &step_mass * dot(u.as_slice(), force.as_slice()),
            ),
            (
                measured.residual_joules,
                &step_mass * dot(u.as_slice(), raw.momentum_residual()),
            ),
            (
                measured.pressure_joules,
                &step_mass * dot(p.as_slice(), raw.divergence()),
            ),
            (
                balance.joules,
                rational_oracle(old.as_slice(), u.as_slice(), dt, density, &[]),
            ),
        ] {
            let lower_midpoint = (rat(reported.next_down()) + rat(reported)) / rat(2.0);
            let upper_midpoint = (rat(reported.next_up()) + rat(reported)) / rat(2.0);
            assert!(lower_midpoint <= exact && exact <= upper_midpoint);
            if exact == lower_midpoint || exact == upper_midpoint {
                assert!(reported.to_bits().is_multiple_of(2));
            }
        }
    }
}
