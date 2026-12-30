//! A standing wave whose shape the grid resolves exactly keeps that shape, and
//! oscillates at the frequency of the scheme, not at that of light. So the solver
//! has to agree with the closed form to rounding, at any resolution.
use std::{array::from_fn, f64::consts::PI};

use max::Axis;
use max::field::{Domain, Ends, Initial, Maxwell};

use crate::{indices, medium, setup, uniform};

const STEPS: usize = 3000;

/// A mode of the scheme between walls, of half `waves` along each axis.
struct Mode<const D: usize> {
    waves: [f64; D],
    lengths: [f64; D],
    spacing: [f64; D],
    amplitude: [f64; 3],
}

impl<const D: usize> Mode<D> {
    /// The discrete derivative of the wave along an axis, over the wave.
    fn wavenumber(&self, axis: usize) -> f64 {
        let (k, h) = (
            PI * self.waves[axis] / self.lengths[axis],
            self.spacing[axis],
        );
        2.0 / h * (0.5 * k * h).sin()
    }

    /// Zero along walls, and for a component along `axis` symmetric across them.
    fn shape(&self, axis: Axis, position: [f64; D]) -> f64 {
        let product = (0..D).map(|b| {
            let phase = PI * self.waves[b] / self.lengths[b] * position[b];
            if b == axis.index() {
                phase.cos()
            } else {
                phase.sin()
            }
        });
        self.amplitude[axis.index()] * product.product::<f64>()
    }

    /// `sin(omega dt / 2) = c dt |k| / 2`, with the wavenumber of the grid.
    fn frequency(&self, dt: f64) -> f64 {
        let square: f64 = (0..D).map(|b| self.wavenumber(b).powi(2)).sum();
        2.0 / dt * (0.5 * medium().speed() * dt * square.sqrt()).asin()
    }

    /// The largest error of the electric field over `STEPS`, relative to the largest
    /// amplitude, if it follows `scale(phase)` at the phase `omega t`.
    fn error(&self, solver: &mut Maxwell<D>, scale: impl Fn(f64) -> f64) -> f64 {
        let omega = self.frequency(solver.dt());
        let largest = self.amplitude.iter().fold(0.0_f64, |m, a| m.max(a.abs()));
        let mut worst = 0.0_f64;
        for step in 0..=STEPS {
            if step > 0 {
                solver.step().unwrap();
            }
            if step % 100 != 0 && step > 3 {
                continue;
            }
            let time = scale(omega * step as f64 * solver.dt());
            for cell in indices(solver.setup().cells()) {
                for axis in Axis::ALL {
                    let centre = |b| if b == axis.index() { 0.5 } else { 0.0 };
                    let position = from_fn(|b| (cell[b] as f64 + centre(b)) * self.spacing[b]);
                    let exact = time * self.shape(axis, position);
                    let found = solver.electric(axis, cell).unwrap();
                    worst = worst.max((found - exact).abs());
                }
            }
        }
        worst / largest
    }
}

fn mode<const D: usize>(lengths: [f64; D], cells: [usize; D], waves: [f64; D]) -> Mode<D> {
    Mode {
        waves,
        lengths,
        spacing: from_fn(|b| lengths[b] / cells[b] as f64),
        amplitude: [0.0; 3],
    }
}

#[test]
fn a_tm_mode_follows_the_scheme_to_rounding() {
    let (lengths, cells) = ([1.0, 1.7], [12, 9]);
    let mut mode = mode(lengths, cells, [2.0, 1.0]);
    mode.amplitude[2] = 1.0;
    let initial = crate::driven(|axis, x| mode.shape(axis, x));
    let setup = setup(Domain::cavity(lengths), cells)
        .with_max_induction(4.0)
        .unwrap();
    let mut solver = Maxwell::tm(&setup, uniform, initial).unwrap();
    let error = mode.error(&mut solver, f64::cos);
    assert!(error < 1e-11, "{error:e}");
}

#[test]
fn a_te_mode_follows_the_scheme_to_rounding() {
    let (lengths, cells) = ([1.0, 1.7], [12, 9]);
    let mut mode = mode(lengths, cells, [2.0, 1.0]);
    mode.amplitude = [mode.wavenumber(1), -mode.wavenumber(0), 0.0];
    let initial = crate::driven(|axis, x| mode.shape(axis, x));
    let setup = setup(Domain::cavity(lengths), cells);
    let mut solver = Maxwell::te(&setup, uniform, initial).unwrap();
    let error = mode.error(&mut solver, f64::cos);
    assert!(error < 1e-11, "{error:e}");
}

/// Free of charge: the amplitude is orthogonal to the wavenumber.
fn solid_mode() -> (Mode<3>, [usize; 3]) {
    let (lengths, cells) = ([1.0, 1.7, 0.9], [8, 9, 10]);
    let mut mode = mode(lengths, cells, [2.0, 1.0, 3.0]);
    let [k, l, m] = from_fn(|b| mode.wavenumber(b));
    mode.amplitude = [l * m, k * m, -2.0 * k * l];
    (mode, cells)
}

#[test]
fn a_mode_of_a_box_follows_the_scheme_to_rounding() {
    let (mode, cells) = solid_mode();
    let initial = crate::driven(|axis, x| mode.shape(axis, x));
    let setup = setup(Domain::cavity(mode.lengths), cells)
        .with_max_induction(1000.0)
        .unwrap();
    let mut solver = Maxwell::new(&setup, uniform, initial).unwrap();
    let error = mode.error(&mut solver, f64::cos);
    assert!(error < 1e-11, "{error:e}");
}

#[test]
fn a_mode_that_starts_from_its_potential_has_the_sign_of_minus_da_dt() {
    let (mode, cells) = solid_mode();
    let initial = Initial {
        electric: |_, _| 0.0,
        potential: |axis, x| 0.01 * mode.shape(axis, x),
    };
    let setup = setup(Domain::cavity(mode.lengths), cells)
        .with_max_induction(1000.0)
        .unwrap();
    let mut solver = Maxwell::new(&setup, uniform, initial).unwrap();
    // `A = a cos(omega t)` gives `E = a omega sin(omega t)`, with the frequency that
    // the scheme makes of a time derivative.
    let half = 0.5 * mode.frequency(solver.dt()) * solver.dt();
    let rate = 0.01 * 2.0 / solver.dt() * half.sin() / half.cos();
    let error = mode.error(&mut solver, |phase| rate * phase.sin());
    assert!(error < 1e-10, "{error:e}");
}

#[test]
fn both_fields_of_a_travelling_wave_are_read_at_one_time() {
    // Along x with E in y and B in z, which the solver keeps half a step apart.
    let n = 64;
    let setup = setup(Domain::new([1.0, 1.0], [Ends::Periodic; 2]), [n, 4])
        .with_max_induction(8.0)
        .unwrap();
    let (k, c) = (2.0 * PI, medium().speed());
    let wave = move |x: f64| (k * x).sin();
    let mut solver = Maxwell::te(
        &setup,
        uniform,
        Initial {
            electric: |axis, [x, _]: [f64; 2]| if axis == Axis::Y { wave(x) } else { 0.0 },
            // Its curl is `B = E / c`.
            potential: |axis, [x, _]: [f64; 2]| {
                if axis == Axis::Y {
                    -(k * x).cos() / (k * c)
                } else {
                    0.0
                }
            },
        },
    )
    .unwrap();
    for _ in 0..100 {
        solver.step().unwrap();
    }
    let time = solver.time();
    for i in 0..n {
        let x = i as f64 / n as f64;
        let electric = solver.electric(Axis::Y, [i, 2]).unwrap();
        let induction = solver.induction(Axis::Z, [i, 2]).unwrap();
        assert!((electric - wave(x - c * time)).abs() < 2e-3);
        let centre = x + 0.5 / n as f64;
        assert!((c * induction - wave(centre - c * time)).abs() < 2e-3);
    }
}
