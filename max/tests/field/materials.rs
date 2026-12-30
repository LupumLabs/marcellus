//! Media that vary from cell to cell, and conductors.
use std::f64::consts::PI;

use max::Axis;
use max::field::{Domain, Ends, Initial, Maxwell, Medium, TimeStep};

use crate::{
    driven, fields, medium, noise,
    physics::{assert_second_order, measured_frequency},
    setup, uniform,
};

fn conductor(conductivity: f64) -> Medium {
    medium().with_conductivity(conductivity).unwrap()
}

/// A root of `f`, which changes sign once between `low` and `high`.
fn root(f: impl Fn(f64) -> f64, mut low: f64, mut high: f64) -> f64 {
    assert!(f(low) * f(high) < 0.0);
    for _ in 0..100 {
        let middle = 0.5 * (low + high);
        if f(low) * f(middle) <= 0.0 {
            high = middle;
        } else {
            low = middle;
        }
    }
    0.5 * (low + high)
}

#[test]
fn heat_accounts_for_all_the_energy_that_conductors_take() {
    let (mut e, mut a, mut m) = (noise(1.0), noise(0.1), noise(1.0));
    let ends = [Ends::Conducting, Ends::Periodic, Ends::Conducting];
    let setup = setup(Domain::new([1.0, 1.1, 0.9], ends), [6, 7, 5]);
    let mut media = |_| {
        let [permittivity, permeability] = [1.5 + m(), 1.5 + m()];
        let conductivity = 10_f64.powf(3.0 * m());
        let medium = Medium::new(permittivity, permeability).unwrap();
        // Half of the cells are insulators.
        medium
            .with_conductivity(if m() < 0.0 { 0.0 } else { conductivity })
            .unwrap()
    };
    let initial = Initial {
        electric: |_, _: [f64; 3]| e(),
        potential: |_, _: [f64; 3]| a(),
    };
    let mut solver = Maxwell::new(&setup, &mut media, initial).unwrap();
    let start = solver.energy();
    let mut heat = 0.0;
    for _ in 0..2000 {
        let energy = solver.step().unwrap().energy();
        assert!(energy.heat() >= 0.0);
        assert!(energy.residual().abs() < 1e-13 * start, "{energy:?}");
        heat += energy.heat();
    }
    assert_eq!(solver.max_net_flux(), 0.0);
    assert!(solver.energy() < 0.5 * start);
    assert!((solver.energy() + heat - start).abs() < 1e-12 * start);
}

#[test]
fn heat_is_right_from_the_poorest_to_the_best_conductor() {
    // Without a curl `(1 + s) E' = (1 - s) E`, with `s = σ dt / 2 ε`. For a large `s` the
    // two nearly cancel, and what rounding leaves of their sum is no field to heat with.
    let setup = setup(Domain::periodic([1.0; 2]), [1; 2])
        .with_step(TimeStep::Fixed(0.5))
        .with_max_induction(1.0)
        .unwrap();
    for conductivity in [1e-307, 1e-100, 1e-3, 1.0, 4.0, 1e3, 1e10, 1e20, 1e40, 1e200] {
        let medium = Medium::new(1.0, 1.0).unwrap();
        let medium = |_| medium.with_conductivity(conductivity).unwrap();
        let mut solver = Maxwell::tm(&setup, medium, driven(|_, _| 0.7)).unwrap();
        let start = solver.energy();
        let energy = solver.step().unwrap().energy();
        let s = conductivity * 0.25;
        let heat = 4.0 * s / (1.0 + s) / (1.0 + s) * start;
        assert!(
            (energy.heat() / heat - 1.0).abs() < 1e-15,
            "{conductivity} {energy:?}"
        );
        assert!(
            energy.residual().abs() < 1e-15 * start,
            "{conductivity} {energy:?}"
        );
        let left = solver.electric(Axis::Z, [0, 0]).unwrap();
        assert!(
            (left - 0.7 * (1.0 - s) / (1.0 + s)).abs() < 1e-15,
            "{conductivity}"
        );
    }
}

#[test]
fn a_weak_field_decays_where_its_product_with_a_small_conductance_would_be_zero() {
    let two = |power| 2.0_f64.powi(power);
    let setup = setup(Domain::periodic([two(100); 3]), [1; 3])
        .with_step(TimeStep::Fixed(two(99)))
        .with_max_induction(two(50))
        .unwrap();
    let medium = Medium::new(two(-900), two(900)).unwrap();
    let medium = |_| medium.with_conductivity(two(-999)).unwrap();
    let field = driven(|axis, _| if axis == Axis::X { two(-100) } else { 0.0 });
    let mut solver = Maxwell::new(&setup, medium, field).unwrap();
    let start = solver.energy();
    let energy = solver.step().unwrap().energy();
    let left = solver.electric(Axis::X, [0; 3]).unwrap();
    assert!((left / (two(-100) / 3.0) - 1.0).abs() < 1e-15, "{left:e}");
    assert!(
        (energy.heat() / start - 8.0 / 9.0).abs() < 1e-15,
        "{energy:?}"
    );
    assert!(
        (energy.after() / start - 1.0 / 9.0).abs() < 1e-15,
        "{energy:?}"
    );
}

#[test]
fn heat_is_right_where_its_conductance_would_be_zero() {
    let two = |power| 2.0_f64.powi(power);
    let setup = setup(Domain::periodic([two(-200); 3]), [1; 3])
        .with_step(TimeStep::Fixed(two(-420)))
        .with_max_induction(two(200))
        .unwrap();
    let medium = Medium::new((1.0 + f64::EPSILON) * two(-421), two(421)).unwrap();
    let medium = |_| medium.with_conductivity(two(-53)).unwrap();
    let field = driven(|axis, _| if axis == Axis::X { two(400) } else { 0.0 });
    let mut solver = Maxwell::new(&setup, medium, field).unwrap();
    // `σ dt E²` times the volume, and `σ dt` times the volume is `2^-1073`.
    let heat = solver.step().unwrap().energy().heat();
    assert!((heat / two(-273) - 1.0).abs() < 1e-15, "{heat:e}");
}

#[test]
fn varied_media_that_differ_by_nothing_step_like_one() {
    let (mut e, mut a) = (noise(1.0), noise(0.1));
    let setup = setup(Domain::cavity([1.0, 1.1, 0.9]), [6, 7, 5]);
    let initial = Initial {
        electric: |_, _: [f64; 3]| e(),
        potential: |_, _: [f64; 3]| a(),
    };
    let mut one = Maxwell::new(&setup, uniform, initial).unwrap();
    let (mut e, mut a) = (noise(1.0), noise(0.1));
    let initial = Initial {
        electric: |_, _: [f64; 3]| e(),
        potential: |_, _: [f64; 3]| a(),
    };
    let mut other = Maxwell::new(&setup, |_| conductor(1e-100), initial).unwrap();
    for _ in 0..200 {
        let (one, other) = (one.step().unwrap(), other.step().unwrap());
        assert!((one.energy().after() / other.energy().after() - 1.0).abs() < 1e-12);
    }
    for (one, other) in fields(&one).iter().zip(fields(&other)) {
        assert!((one - other).abs() < 1e-11, "{one} {other}");
    }
}

#[test]
fn a_uniform_field_in_a_conductor_relaxes_with_permittivity_over_conductivity() {
    let setup = |step| setup(Domain::periodic([1.0; 2]), [2; 2]).with_step(TimeStep::Fixed(step));
    let rate = 1.7 / medium().permittivity();
    let errors = [0.2, 0.1, 0.05].map(|dt| {
        let field = driven(|_, _: [f64; 2]| 1.0);
        let mut solver = Maxwell::tm(&setup(dt), |_| conductor(1.7), field).unwrap();
        while solver.time() < 0.999 {
            solver.step().unwrap();
        }
        let left = solver.electric(Axis::Z, [1, 0]).unwrap();
        (left / (-rate * solver.time()).exp() - 1.0).abs()
    });
    assert_second_order(errors, 3e-3);
}

#[test]
fn induction_diffuses_out_of_a_conductor_at_second_order() {
    // With `E = 0` at the start, `s² + s σ / ε + (c k)² = 0`. The slow root is close to
    // `-k² / (μ σ)`, that of diffusion, and the fast one is soon gone.
    let sigma = 40.0;
    let k = 2.0 * PI;
    let (epsilon, mu) = (medium().permittivity(), medium().permeability());
    let half = 0.5 * sigma / epsilon;
    let wave = medium().speed() * k;
    let slow = wave * wave / (half + (half * half - wave * wave).sqrt());
    assert!((slow / (k * k / (mu * sigma)) - 1.0).abs() < 0.01);
    let errors = [8, 16, 32].map(|n| {
        let setup = setup(Domain::periodic([1.0; 2]), [n, 1]);
        let initial = Initial {
            electric: |_, _: [f64; 2]| 0.0,
            potential: |axis: Axis, x: [f64; 2]| {
                if axis == Axis::Z {
                    (k * x[0]).sin()
                } else {
                    0.0
                }
            },
        };
        let mut solver = Maxwell::tm(&setup, |_| conductor(sigma), initial).unwrap();
        let mut at = |time| {
            while solver.time() < time {
                solver.step().unwrap();
            }
            (solver.time(), solver.induction(Axis::Y, [0, 0]).unwrap())
        };
        let ((t0, b0), (t1, b1)) = (at(1.0), at(6.0));
        ((b0 / b1).ln() / (t1 - t0) / slow - 1.0).abs()
    });
    assert_second_order(errors, 1e-2);
}

#[test]
fn resonances_of_a_cavity_with_two_media_converge_at_second_order() {
    // Side by side along x, with walls all around: `a` wide and `b` wide.
    let (a, b, height) = (0.6, 0.4, 0.8);
    let media = [Medium::new(1.0, 1.0), Medium::new(3.0, 2.0)].map(Result::unwrap);
    let across = PI / height;
    // Along x in each medium, at a frequency.
    let along =
        move |omega: f64| media.map(|m| ((omega / m.speed()).powi(2) - across * across).sqrt());
    let choose = move |x: [f64; 2]| media[usize::from(x[0] > a)];
    let flat = |n: usize| setup(Domain::cavity([a + b, height]), [10 * n, 8 * n]);

    // `E_z` and `H_y = E_z' / μ` are continuous.
    let tm = |omega: f64| {
        let [k, q] = along(omega);
        let [left, right] = media.map(Medium::permeability);
        k / left / (k * a).tan() + q / right / (q * b).tan()
    };
    let omega = root(tm, 4.8, 5.1);
    let [k, q] = along(omega);
    let errors = [2, 4, 8].map(|n| {
        let mode = driven(|_, [x, y]: [f64; 2]| {
            let along = if x < a {
                (k * x).sin() / (k * a).sin()
            } else {
                (q * (a + b - x)).sin() / (q * b).sin()
            };
            along * (across * y).sin()
        });
        let solver = Maxwell::tm(&flat(n), choose, mode).unwrap();
        (measured_frequency(solver, 2.0 * PI / omega) / omega - 1.0).abs()
    });
    assert_second_order(errors, 5e-3);

    // `H_z` and `E_y = -H_z' / ε` are.
    let [left, right] = media.map(Medium::permittivity);
    let te = |omega: f64| {
        let [k, q] = along(omega);
        k / left * (k * a).tan() + q / right * (q * b).tan()
    };
    let omega = root(te, 4.75, 5.0);
    let [k, q] = along(omega);
    let errors = [2, 4, 8].map(|n| {
        let mode = driven(|axis, [x, y]: [f64; 2]| {
            let (field, slope) = if x < a {
                ((k * x).cos(), -k * (k * x).sin())
            } else {
                let turn = q * (a + b - x);
                (turn.cos(), q * turn.sin())
            };
            let scale = if x < a {
                left * (k * a).cos()
            } else {
                right * (q * b).cos()
            };
            match axis {
                Axis::X => -across * field * (across * y).sin() / scale,
                _ => -slope * (across * y).cos() / scale,
            }
        });
        let solver = Maxwell::te(&flat(n), choose, mode).unwrap();
        (measured_frequency(solver, 2.0 * PI / omega) / omega - 1.0).abs()
    });
    assert_second_order(errors, 5e-3);
}
