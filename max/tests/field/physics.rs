//! Against Maxwell's equations and not the scheme: errors fall at second order.
//! And against the scheme over a hundred thousand steps.
use std::{array::from_fn, f64::consts::PI};

use max::Axis;
use max::field::{Domain, Initial, Maxwell, Medium, TimeStep};

use crate::{driven, fields, indices, medium, noise, setup, uniform};

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

/// The electric field alone, at every edge.
fn electric<const D: usize>(solver: &Maxwell<D>) -> Vec<f64> {
    let cells = indices(solver.setup().cells());
    cells
        .flat_map(|cell| {
            Axis::ALL
                .into_iter()
                .map(move |axis| solver.electric(axis, cell).unwrap())
        })
        .collect()
}

/// The angular frequency of a standing wave that starts at its crest, from the last
/// time within ten periods of about `period` at which its field passes through zero.
pub(crate) fn measured_frequency<const D: usize>(mut solver: Maxwell<D>, period: f64) -> f64 {
    let crest = electric(&solver);
    let (mut before, mut crossing, mut crossings) = (1.0, 0.0, 0);
    while solver.time() < 10.0 * period {
        solver.step().unwrap();
        let after = dot(&electric(&solver), &crest) / dot(&crest, &crest);
        if before * after < 0.0 {
            crossings += 1;
            crossing = solver.time() - solver.dt() * after / (after - before);
        }
        before = after;
    }
    assert_eq!(crossings, 20);
    PI * (f64::from(crossings) - 0.5) / crossing
}

/// A field that points along x, y and z with the given amplitudes, zero along walls.
fn standing<const D: usize>(
    waves: [f64; D],
    lengths: [f64; D],
    amplitude: [f64; 3],
) -> impl Fn(Axis, [f64; D]) -> f64 {
    move |axis, x| {
        let factors = (0..D).map(|b| {
            let phase = PI * waves[b] * x[b] / lengths[b];
            if b == axis.index() {
                phase.cos()
            } else {
                phase.sin()
            }
        });
        amplitude[axis.index()] * factors.product::<f64>()
    }
}

/// Asserts that relative errors over successively halved spacings are of second order
/// and that the last is at most `last`.
pub(crate) fn assert_second_order(errors: [f64; 3], last: f64) {
    for pair in errors.windows(2) {
        let order = (pair[0] / pair[1]).log2();
        assert!((1.9..2.1).contains(&order), "{errors:?} {order}");
    }
    assert!(errors[2] < last, "{errors:?}");
}

#[test]
fn cavity_resonances_converge_to_the_continuum_at_second_order() {
    let c = medium().speed();
    let exact = |k: &[f64]| c * dot(k, k).sqrt();

    // A rectangle, `TM_21` and `TE_21`.
    let (lengths, waves) = ([1.0, 0.8], [2.0, 1.0]);
    let k = [2.0 * PI / 1.0, PI / 0.8];
    let omega = exact(&k);
    let flat = |n: usize| setup(Domain::cavity(lengths), [5 * n, 4 * n]);
    let errors =
        |measure: &dyn Fn(usize) -> f64| [2, 4, 8].map(|n| (measure(n) / omega - 1.0).abs());
    let tm = errors(&|n| {
        let mode = standing(waves, lengths, [0.0, 0.0, 1.0]);
        let solver = Maxwell::tm(&flat(n), uniform, driven(mode)).unwrap();
        measured_frequency(solver, 2.0 * PI / omega)
    });
    assert_second_order(tm, 2e-3);
    let te = errors(&|n| {
        let mode = standing(waves, lengths, [k[1], -k[0], 0.0]);
        let solver = Maxwell::te(&flat(n), uniform, driven(mode)).unwrap();
        measured_frequency(solver, 2.0 * PI / omega)
    });
    assert_second_order(te, 2e-3);
}

#[test]
fn resonances_of_a_box_converge_to_the_continuum_at_second_order() {
    let (lengths, waves) = ([1.0, 0.8, 1.2], [1.0, 1.0, 2.0]);
    let k: [f64; 3] = from_fn(|b| PI * waves[b] / lengths[b]);
    let omega = medium().speed() * dot(&k, &k).sqrt();
    // Orthogonal to the wavenumber, so that there is no charge.
    let amplitude = [k[1] * k[2], k[0] * k[2], -2.0 * k[0] * k[1]].map(|a| 0.05 * a);
    let errors = [1, 2, 4].map(|n| {
        let setup = setup(Domain::cavity(lengths), [5 * n, 4 * n, 6 * n]);
        let mode = standing(waves, lengths, amplitude);
        let solver = Maxwell::new(&setup, uniform, driven(mode)).unwrap();
        (measured_frequency(solver, 2.0 * PI / omega) / omega - 1.0).abs()
    });
    assert_second_order(errors, 5e-3);
}

#[test]
fn oblique_plane_waves_travel_at_the_speed_of_the_scheme() {
    // Whole periods along each axis of a periodic box, and a polarisation.
    let cases = [
        ([1.0, 0.0, 0.0], [0.0, 1.0, 0.0]),
        ([1.0, 2.0, 0.0], [0.0, 0.0, 1.0]),
        ([1.0, 1.0, 1.0], [1.0, -1.0, 0.0]),
        ([-2.0, 1.0, 3.0], [1.0, 1.0, 1.0]),
    ];
    let (lengths, cells) = ([1.0, 1.3, 0.9], [8, 9, 10]);
    let spacing: [f64; 3] = from_fn(|b| lengths[b] / cells[b] as f64);
    let setup = setup(Domain::periodic(lengths), cells)
        .with_max_induction(8.0)
        .unwrap();
    let (c, dt) = (medium().speed(), {
        let still = Maxwell::new(&setup, uniform, driven(|_, _| 0.0)).unwrap();
        still.dt()
    });
    for (periods, direction) in cases {
        let k: [f64; 3] = from_fn(|b| 2.0 * PI * periods[b] / lengths[b]);
        // What the differences of the grid make of a derivative.
        let grid: [f64; 3] = from_fn(|b| 2.0 / spacing[b] * (0.5 * k[b] * spacing[b]).sin());
        let square = dot(&grid, &grid);
        // Across the wave, and so without charge.
        let along = dot(&direction, &grid) / square;
        let electric: [f64; 3] = from_fn(|b| direction[b] - along * grid[b]);
        let half = (0.5 * c * dt * square.sqrt()).asin();
        // `E = -dA/dt` for `A = a sin(k x - omega t)`, whose mean over the times half a
        // step before and after the start has the curl that the solver starts from.
        let potential = electric.map(|e| e * 0.5 * dt / half.tan());
        let phase = |x: [f64; 3]| dot(&k, &x);
        let initial = Initial {
            electric: |axis: Axis, x| electric[axis.index()] * phase(x).cos(),
            potential: |axis: Axis, x| potential[axis.index()] * phase(x).sin(),
        };
        let mut solver = Maxwell::new(&setup, uniform, initial).unwrap();
        for _ in 0..1000 {
            solver.step().unwrap();
        }
        let turned = 2.0 * half * 1000.0;
        for cell in indices(cells) {
            for (axis, electric) in electric.into_iter().enumerate() {
                let centre = |b| if b == axis { 0.5 } else { 0.0 };
                let x = from_fn(|b| (cell[b] as f64 + centre(b)) * spacing[b]);
                let exact = electric * (phase(x) - turned).cos();
                let error = (solver.electric(Axis::ALL[axis], cell).unwrap() - exact).abs();
                assert!(error < 1e-11, "{periods:?}: {error:e}");
            }
        }
    }
}

#[test]
fn a_hundred_thousand_steps_near_the_limit_leave_no_flux_and_no_drift() {
    let (mut e, mut a) = (noise(1.0), noise(0.1));
    let setup = setup(Domain::cavity([1.0, 1.1, 0.9]), [6; 3]).with_step(TimeStep::Cfl(0.999));
    let initial = Initial {
        electric: |_, _: [f64; 3]| e(),
        potential: |_, _: [f64; 3]| a(),
    };
    let mut solver = Maxwell::new(&setup, uniform, initial).unwrap();
    let start = solver.energy();
    let mut worst = 0.0_f64;
    for _ in 0..100_000 {
        let energy = solver.step().unwrap().energy();
        worst = worst.max((energy.after() / start - 1.0).abs());
    }
    assert_eq!(solver.max_net_flux(), 0.0);
    assert!(worst < 1e-10, "{worst:e}");
}

#[test]
fn charge_stays_where_the_initial_field_put_it() {
    let cells = [7, 8, 9];
    let setup = setup(Domain::periodic([1.0; 3]), cells);
    let alike: fn([usize; 3]) -> f64 = |_| 0.8;
    let varied: fn([usize; 3]) -> f64 = |[i, j, k]| 0.8 + ((5 * i + 3 * j + 7 * k) % 11) as f64;
    for permittivity in [alike, varied] {
        let media = |x: [f64; 3]| {
            let cell = from_fn(|b| (x[b] * cells[b] as f64) as usize);
            Medium::new(permittivity(cell), 5.0).unwrap()
        };
        let mut e = noise(1.0);
        let mut solver = Maxwell::new(&setup, media, driven(|_, _| e())).unwrap();
        let lower = |mut index: [usize; 3], axis: usize| {
            index[axis] = (index[axis] + cells[axis] - 1) % cells[axis];
            index
        };
        // In C/m^3, in the dual cell around every corner of the grid.
        let charge = |solver: &Maxwell<3>| -> Vec<f64> {
            let displacement = |axis: usize, edge: [usize; 3]| {
                let [p, q] = [(axis + 1) % 3, (axis + 2) % 3];
                let around = [
                    edge,
                    lower(edge, p),
                    lower(edge, q),
                    lower(lower(edge, p), q),
                ];
                let mean = around.map(permittivity).iter().sum::<f64>() / 4.0;
                mean * solver.electric(Axis::ALL[axis], edge).unwrap()
            };
            let at = |corner: [usize; 3]| {
                let parts = (0..3).map(|axis| {
                    let difference =
                        displacement(axis, corner) - displacement(axis, lower(corner, axis));
                    difference * cells[axis] as f64
                });
                parts.sum()
            };
            indices(cells).map(at).collect()
        };
        let before = charge(&solver);
        let start = fields(&solver);
        for _ in 0..1000 {
            solver.step().unwrap();
        }
        assert_ne!(fields(&solver), start);
        let largest = before.iter().fold(0.0_f64, |m, q| m.max(q.abs()));
        for (before, after) in before.iter().zip(charge(&solver)) {
            assert!((after - before).abs() < 1e-12 * largest, "{before} {after}");
        }
    }
}
