//! Openings against exact waves that go out through them.
use std::f64::consts::PI;

use max::Axis;
use max::field::{Domain, Ends, FieldError, Initial, Maxwell, Medium, TimeStep};

use crate::{driven, fields, indices, medium, noise, physics::assert_second_order, setup, uniform};

/// A complex number.
type Pair = [f64; 2];

fn times([a, b]: Pair, [c, d]: Pair) -> Pair {
    [a * c - b * d, a * d + b * c]
}

fn over(a: Pair, [c, d]: Pair) -> Pair {
    let [re, im] = times(a, [c, -d]);
    let square = c * c + d * d;
    [re / square, im / square]
}

fn exp([a, b]: Pair) -> Pair {
    [a.exp() * b.cos(), a.exp() * b.sin()]
}

/// `cosh` and `sinh`.
fn hyperbolic([a, b]: Pair) -> [Pair; 2] {
    [
        [a.cosh() * b.cos(), a.sinh() * b.sin()],
        [a.sinh() * b.cos(), a.cosh() * b.sin()],
    ]
}

/// `cosh(k x) cosh(k y) exp(s t)` solves the wave equation for `s² = 2 (c k)²`. It
/// passes a sheet at `x = a` if `k sinh(k a) = -s / c cosh(k a)`, and likewise at the
/// other three. So `s = -sqrt(2) c k` and `tanh(k a) = sqrt(2)`.
struct Leaving {
    half: f64,
    k: Pair,
    s: Pair,
}

impl Leaving {
    fn new(half: f64) -> Self {
        let root = 2_f64.sqrt();
        let k = [
            0.5 * ((root + 1.0) / (root - 1.0)).ln() / half,
            1.5 * PI / half,
        ];
        let c = medium().speed();
        Self {
            half,
            k,
            s: k.map(|k| -root * c * k),
        }
    }

    /// The wave, and its derivatives along x and y.
    fn wave(&self, [x, y]: [f64; 2], time: f64) -> [Pair; 3] {
        let [cx, sx] = hyperbolic(self.k.map(|k| k * (x - self.half)));
        let [cy, sy] = hyperbolic(self.k.map(|k| k * (y - self.half)));
        let grown = exp(self.s.map(|s| s * time));
        let slope = times(self.k, grown);
        [
            times(times(cx, cy), grown),
            times(times(sx, cy), slope),
            times(times(cx, sy), slope),
        ]
    }

    /// The electric field, and `-1 / s` times it, a vector potential for it.
    fn fields(&self, transverse: bool, axis: Axis, x: [f64; 2], time: f64) -> [f64; 2] {
        let [wave, dx, dy] = self.wave(x, time);
        let electric = match (transverse, axis) {
            (false, _) => wave,
            // From `H_z`, with `ε dE/dt = curl H`.
            (true, Axis::X) => over(dy, self.s),
            (true, _) => over(dx.map(|d| -d), self.s),
        };
        [electric[0], -over(electric, self.s)[0]]
    }
}

#[test]
fn waves_leave_an_open_square_at_second_order() {
    let mode = Leaving::new(0.5);
    for transverse in [false, true] {
        let errors = [40, 80, 160].map(|n| {
            let setup =
                setup(Domain::open([1.0; 2]), [n; 2]).with_step(TimeStep::Fixed(1.25 / n as f64));
            let initial = Initial {
                electric: |axis, x| mode.fields(transverse, axis, x, 0.0)[0],
                potential: |axis, x| mode.fields(transverse, axis, x, 0.0)[1],
            };
            let make = if transverse { Maxwell::te } else { Maxwell::tm };
            let mut solver = make(&setup, uniform, initial).unwrap();
            // Most of the energy is gone by then.
            let start = solver.energy();
            for _ in 0..2 * n / 5 {
                solver.step().unwrap();
            }
            assert!(solver.energy() < 0.4 * start);
            let axes = if transverse {
                &Axis::ALL[..2]
            } else {
                &Axis::ALL[2..]
            };
            let h = 1.0 / n as f64;
            let (mut worst, mut largest) = (0.0_f64, 0.0_f64);
            for &axis in axes {
                for [i, j] in indices([n + 1; 2]) {
                    let Some(found) = solver.electric(axis, [i, j]) else {
                        continue;
                    };
                    let centre = |b, i| (i as f64 + if axis.index() == b { 0.5 } else { 0.0 }) * h;
                    let x = [centre(0, i), centre(1, j)];
                    let exact = mode.fields(transverse, axis, x, solver.time())[0];
                    worst = worst.max((found - exact).abs());
                    largest = largest.max(exact.abs());
                }
            }
            worst / largest
        });
        assert_second_order(errors, 1e-3);
    }
}

#[test]
fn a_pulse_that_leaves_head_on_leaves_nothing() {
    // The error of an opening is of second order in the amplitude.
    let left = [64, 128, 256].map(|n| {
        let setup = setup(
            Domain::new([4.0, 1.0], [Ends::Open, Ends::Periodic]),
            [n, 1],
        );
        let pulse = driven(|_, [x, _]: [f64; 2]| (-16.0 * (x - 2.0).powi(2)).exp());
        let mut solver = Maxwell::tm(&setup, uniform, pulse).unwrap();
        let start = solver.energy();
        while solver.time() < 8.0 {
            solver.step().unwrap();
        }
        (solver.energy() / start).sqrt()
    });
    assert_second_order(left, 1e-4);
}

#[test]
fn outflow_and_heat_account_for_all_the_energy_that_leaves() {
    for conducts in [false, true] {
        let (mut e, mut a, mut m) = (noise(1.0), noise(0.1), noise(1.0));
        let y = if conducts {
            Ends::Conducting
        } else {
            Ends::Open
        };
        let setup = setup(
            Domain::new([1.0, 1.1, 0.9], [Ends::Open, y, Ends::Open]),
            [5, 4, 6],
        );
        let media = |_| {
            let medium = Medium::new(1.5 + m(), 1.5 + m()).unwrap();
            let conductivity = if conducts { 0.1 * (1.0 + m()) } else { 0.0 };
            medium.with_conductivity(conductivity).unwrap()
        };
        let initial = Initial {
            electric: |_, _: [f64; 3]| e(),
            potential: |_, _: [f64; 3]| a(),
        };
        let mut solver = Maxwell::new(&setup, media, initial).unwrap();
        let start = solver.energy();
        let (mut heat, mut outflow) = (0.0, 0.0);
        for _ in 0..2000 {
            let energy = solver.step().unwrap().energy();
            assert!(energy.outflow() >= 0.0);
            assert_eq!(energy.heat() > 0.0, conducts);
            assert!(energy.residual().abs() < 1e-13 * start, "{energy:?}");
            heat += energy.heat();
            outflow += energy.outflow();
        }
        assert_eq!(solver.max_net_flux(), 0.0);
        assert!(outflow > 0.1 * start);
        assert!((solver.energy() + heat + outflow - start).abs() < 1e-12 * start);
    }
}

#[test]
fn outflow_is_right_beside_the_best_conductor() {
    // One cell, whose four edges have a quarter of its volume each. Two sheets meet in
    // each, of half a siemens per metre each.
    let setup = setup(Domain::open([1.0; 2]), [1; 2]).with_step(TimeStep::Fixed(0.5));
    for conductivity in [0.0, 1.0, 1e5, 1e10, 1e15, 1e20, 1e100] {
        let medium = Medium::new(1.0, 1.0).unwrap();
        let medium = medium.with_conductivity(conductivity).unwrap();
        let mut solver = Maxwell::tm(&setup, |_| medium, driven(|_, _| 1.0)).unwrap();
        let energy = solver.step().unwrap().energy();
        // From `ε (E' - E) / dt = -σ (E' + E) / 2` for `E = 1`.
        let (store, loss) = (2.0 * 0.25 / 0.5, 0.25 * conductivity);
        let twice = 2.0 * store / (store + loss + 1.0);
        let lost = |conductivity: f64| 4.0 * 0.5 * conductivity * (0.5 * twice).powi(2);
        for (found, exact) in [(energy.outflow(), lost(1.0)), (energy.heat(), lost(loss))] {
            assert!(
                (found - exact).abs() <= 1e-14 * exact,
                "{conductivity:e}: {energy:?} {exact:e}"
            );
        }
    }
}

#[test]
fn an_opening_beside_the_least_impedance_takes_in_a_finite_energy() {
    let setup = setup(Domain::open([1.0; 2]), [1; 2])
        .with_step(TimeStep::Fixed(0.5))
        .with_max_induction(1.0)
        .unwrap();
    // `ε / μ` is just above the range of `f64`, and `ε` times `1 / μ` just within.
    let edge = 2.0_f64.powi(512);
    let media = |scale: f64| Medium::new(scale * edge, scale / edge).unwrap();
    let mut solver = Maxwell::tm(&setup, |_| media(1.27), driven(|_, _| 1.0)).unwrap();
    let energy = solver.step().unwrap().energy();
    assert!(energy.outflow() > 0.1 * energy.before(), "{energy:?}");
    assert!(
        energy.residual().abs() < 1e-14 * energy.before(),
        "{energy:?}"
    );
    let refused = Maxwell::tm(&setup, |_| media(1.28), driven(|_, _| 1.0)).err();
    assert_eq!(refused, Some(FieldError::Range));
}

#[test]
fn the_edges_in_openings_are_at_the_ends_of_the_domain_to_the_bit() {
    for length in [0.1, 0.7, 1.0, 3.3] {
        for cells in 1..100 {
            let setup = setup(Domain::open([length, 1.0]), [cells, 1]);
            let (mut centres, mut edges, mut currents) = (vec![], vec![], vec![]);
            let media = |[x, _]: [f64; 2]| {
                centres.push(x);
                medium()
            };
            let initial = driven(|_, [x, _]: [f64; 2]| {
                edges.push(x);
                0.0
            });
            let solver = Maxwell::tm(&setup, media, initial).unwrap();
            let density = |_, [x, _]: [f64; 2]| {
                currents.push(x);
                0.0
            };
            solver.antenna(density).unwrap();
            assert!(centres.iter().all(|&x| 0.0 < x && x < length));
            for positions in [edges, currents] {
                assert!(positions.iter().all(|&x| 0.0 <= x && x <= length));
                assert!(positions.contains(&0.0));
                assert!(positions.contains(&length), "{length} {cells}");
            }
        }
    }
}

#[test]
fn the_edges_in_an_opening_have_indices_of_their_own() {
    let ends = [Ends::Open, Ends::Conducting, Ends::Open];
    let setup = setup(Domain::new([1.0; 3], ends), [3, 4, 5]);
    let solver = Maxwell::new(&setup, uniform, driven(|_, _| 1.0)).unwrap();
    // Along x and beside the opening at the end of z. Along z there is no such edge.
    assert_eq!(solver.electric(Axis::X, [2, 1, 5]), Some(1.0));
    assert_eq!(solver.electric(Axis::Z, [2, 1, 5]), None);
    assert_eq!(solver.electric(Axis::X, [2, 1, 6]), None);
    assert_eq!(solver.electric(Axis::X, [3, 1, 5]), None);
    assert_eq!(solver.electric(Axis::X, [2, 4, 5]), None);
    // The faces in that opening are across z.
    assert!(solver.induction(Axis::Z, [2, 3, 5]).unwrap().abs() < 1e-12);
    assert_eq!(solver.induction(Axis::X, [2, 3, 5]), None);
    assert!(fields(&solver).iter().all(|field| field.is_finite()));
}

#[test]
fn one_cell_has_two_open_ends_one_periodic_seam_or_no_edge_between_walls() {
    for (ends, lower, upper, before, outflow) in [
        (Ends::Conducting, 0.0, None, 0.0, 0.0),
        (Ends::Periodic, 1.0, None, 0.5, 0.0),
        // Each endpoint stores half the volume and sees one full sheet.
        (Ends::Open, 0.5, Some(0.5), 0.5, 0.375),
    ] {
        let setup = setup(Domain::new([1.0; 2], [ends, Ends::Periodic]), [1, 1])
            .with_step(TimeStep::Fixed(1.0 / 3.0));
        let mut solver = Maxwell::tm(
            &setup,
            |_| Medium::new(1.0, 1.0).unwrap(),
            driven(|_, _| 1.0),
        )
        .unwrap();
        let report = solver.step().unwrap().energy();
        assert_eq!(solver.electric(Axis::Z, [0, 0]), Some(lower));
        assert_eq!(solver.electric(Axis::Z, [1, 0]), upper);
        assert_eq!(report.before(), before);
        assert_eq!(report.heat(), 0.0);
        assert_eq!(report.outflow(), outflow);
        assert_eq!(report.residual(), 0.0);
        assert_eq!(solver.max_net_flux(), 0.0);
    }
}
