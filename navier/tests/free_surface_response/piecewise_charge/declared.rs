//! The declared charge of the sharp lane (Lean `DeclaredCharge`): zero words
//! reproduce `evaluate_cell` word for word; nonzero words on every mode,
//! the crosswind mode included, against an independent rational
//! transcription of Lean `declaredI` on a synthetic packet and against
//! floating quadrature on a stepper packet; and the
//! effect it is for: a stepper cell re-solved under a known kinetic load is
//! charged near its unloaded baseline once the load is declared, and far
//! above it when it is not.
use super::port::BENCHMARK;
use super::port_allowance::{Solved, ratio_to_f64};
use super::sharp::f;
use super::sharp_radius::WATER;
use super::*;
use navier::free_surface::response::MODES;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::time::{Duration, Instant};

use super::sharp_allowance::benchmark_operator;
use navier::free_surface::response::piecewise_flow::PiecewiseOperator;

/// Runs `body` on a thread of 8 MiB: an unoptimized charge call takes more
/// stack than the runner's threads have.
pub(super) fn large(body: fn()) {
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

/// Deterministic dyadic words in `[-2^-scale, 2^-scale]`.
pub(super) struct Words(pub(super) u64);

impl Words {
    pub(super) fn next(&mut self, scale: i32) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let k = (self.0 >> 40) as i64 - (1 << 23);
        (k as f64 * 2f64.powi(-23 - scale)).to_bits()
    }
}

/// Dyadic declared words on every coordinate, phase, node and mode.
pub(super) fn declared_words(seed: u64, scale: i32) -> DeclaredLoadWordsV1 {
    let mut words = Words(seed);
    let mut out = DeclaredLoadWordsV1::ZERO;
    for node in out.values.iter_mut() {
        for mode in node.iter_mut() {
            for coordinate in mode.poloidal.iter_mut() {
                *coordinate = [words.next(scale), words.next(scale)];
            }
        }
    }
    for node in out.crosswind.iter_mut() {
        for coordinate in node.poloidal.iter_mut() {
            *coordinate = [words.next(scale), words.next(scale)];
        }
    }
    out
}

/// A packet of `[2, 3, 5, 7, 11, 1/2]` with dyadic state, dual and endpoint
/// load words on every mode, phase and node.
pub(super) fn synthetic(seed: u64) -> (PiecewiseCellWordsV1, DualNodeWords) {
    let mut packet = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    let mut dual = DualNodeWords::ZERO;
    let mut words = Words(seed);
    for mode in 0..MODES {
        for node in 0..3 {
            let state = if node == 0 {
                &mut packet.source[mode]
            } else {
                &mut packet.stages[node - 1][mode]
            };
            for i in 0..54 {
                state.poloidal[i] = [words.next(4), words.next(4)];
                state.transverse[i] = [words.next(5), words.next(5)];
            }
            state.height = [words.next(6), words.next(6)];
            let correction = &mut dual.values[node][mode];
            for i in 0..72 {
                correction.poloidal[i] = [words.next(3), words.next(3)];
                correction.transverse[i] = [words.next(4), words.next(4)];
            }
        }
        for endpoint in packet.endpoint_load.iter_mut() {
            for component in endpoint[mode].iter_mut() {
                *component = [words.next(2), words.next(2)];
            }
        }
    }
    (packet, dual)
}

/// `packet` with every mode but `mode` at rest.
fn only(packet: &PiecewiseCellWordsV1, dual: &DualNodeWords, mode: usize) -> Solved {
    let mut packet = packet.clone();
    let mut dual = dual.clone();
    for other in (0..MODES).filter(|m| *m != mode) {
        packet.source[other] = empty(BENCHMARK, 1.0).source[0];
        for stage in 0..2 {
            packet.stages[stage][other] = packet.source[other];
        }
        packet.endpoint_load[0][other] = [[0; 2]; 3];
        packet.endpoint_load[1][other] = [[0; 2]; 3];
        for node in dual.values.iter_mut() {
            node[other] = DualModeWords::ZERO;
        }
    }
    Solved { packet, dual }
}

/// Zero words: the per-mode charges add up to `evaluate_cell`'s momentum
/// numerator for numerator over its denominator, `K` is its own, and each
/// mode is the landed charge of the packet with the other modes at rest.
#[test]
fn zero_declared_words_reproduce_the_landed_charge_word_for_word() {
    large(zero_words);
}

fn zero_words() {
    let mut cells: Vec<Solved> = (0..2)
        .map(|seed| {
            let (packet, dual) = synthetic(seed);
            Solved { packet, dual }
        })
        .collect();
    cells.extend(WATER.iter().map(|s| Solved {
        packet: s.packet.clone(),
        dual: s.dual.clone(),
    }));
    for (n, cell) in cells.iter().enumerate() {
        let landed = evaluate_cell(&cell.packet, &cell.dual).unwrap();
        let declared =
            evaluate_declared_charge(&cell.packet, &cell.dual, &DeclaredLoadWordsV1::ZERO).unwrap();
        let sum: BigInt = declared
            .modes()
            .iter()
            .map(|m| natural(m.numerator()))
            .sum();
        assert_eq!(sum, natural(landed.momentum().numerator()), "cell {n}");
        for m in declared.modes() {
            assert_eq!(m.denominator(), landed.momentum().denominator(), "cell {n}");
        }
        assert_eq!(
            declared.kinematic().numerator(),
            landed.kinematic().numerator()
        );
        assert_eq!(
            declared.kinematic().denominator(),
            landed.kinematic().denominator()
        );
        assert_eq!(
            declared.statistics().fractional_bits,
            landed.statistics().fractional_bits
        );
        for mode in 0..MODES {
            let alone = only(&cell.packet, &cell.dual, mode);
            let own = evaluate_cell(&alone.packet, &alone.dual).unwrap();
            assert_eq!(ratio(&declared.modes()[mode]), ratio(own.momentum()));
        }
    }
}

/// Lean `declaredI` of block `(m, p)`, transcribed: the fluxes of
/// `BlockData` with `alpha_Lambda = alpha + (rho h / Q) Lambda + rho h tail
/// (forward Lambda)`, every load term included, squared by exact monomial
/// moments.
fn declared_block_oracle(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    declared: &PiecewiseCellWordsV1,
    m: usize,
    p: usize,
) -> Q {
    let [h, rho, mu, g, gamma, k0] = packet.parameters.map(word);
    let duration = word(packet.duration);
    let [nx, ny] = WAVES[m].map(|v| q(i64::from(v)));
    let q2 = &k0 * &k0 * (&nx * &nx + &ny * &ny);
    let relative = &q2 * &h * &h;
    let restoring = &rho * g + gamma * &q2;
    let load = |e: usize, c: usize, phase: usize| packet.endpoint_load[e][m][c][phase];
    let affine_curve = |a: u64, b: u64| [word(a), word(b) - word(a), q(0)];
    let normal = affine_curve(load(0, 0, p), load(1, 0, p));
    let sign = if p == 0 { q(-1) } else { q(1) };
    let longitudinal: [Q; 3] = std::array::from_fn(|t| {
        let x = &affine_curve(load(0, 1, 1 - p), load(1, 1, 1 - p))[t];
        let y = &affine_curve(load(0, 2, 1 - p), load(1, 2, 1 - p))[t];
        &sign * &k0 * (&nx * x + &ny * y) / (&q2 * &h)
    });
    let transverse: [Q; 3] = std::array::from_fn(|t| {
        let x = &affine_curve(load(0, 1, p), load(1, 1, p))[t];
        let y = &affine_curve(load(0, 2, p), load(1, 2, p))[t];
        &k0 * (-&ny * x + &nx * y)
    });
    let eta = curve([
        packet.source[m].height[p],
        packet.stages[0][m].height[p],
        packet.stages[1][m].height[p],
    ]);
    let mut slopes = Vec::new();
    let mut corrections = Vec::new();
    let (mut wp, mut iwp, mut zp, mut lwp, mut liwp) = Default::default();
    for e in 0..9 {
        let width = exact_width(e);
        let v = oracle_field(packet, dual, [m, p], e, [false, false]);
        let w = space_integral(&v, &width, &wp);
        wp = space_top(&w);
        let iw = space_integral(&w, &width, &iwp);
        iwp = space_top(&iw);
        let z = oracle_field(packet, dual, [m, p], e, [false, true]);
        let iz = space_integral(&z, &width, &zp);
        zp = space_top(&iz);
        let l = oracle_field(declared, &DualNodeWords::ZERO, [m, p], e, [false, false]);
        let lw = space_integral(&l, &width, &lwp);
        lwp = space_top(&lw);
        let liw = space_integral(&lw, &width, &liwp);
        liwp = space_top(&liw);
        slopes.push((v, w, iw, l, liw));
        corrections.push((z, iz));
    }
    let mut i = q(0);
    for e in 0..9 {
        let width = exact_width(e);
        let (v, w, iw, l, liw) = &slopes[e];
        let (z, iz) = &corrections[e];
        let b = oracle_field(packet, dual, [m, p], e, [true, false]);
        let zb = oracle_field(packet, dual, [m, p], e, [true, true]);
        let bed = Q::new(
            BigInt::from(DepthDescriptorV1::NODES_Q32[e]),
            BigInt::from(1_u64 << 32),
        );
        let one_minus_r = [q(1) - bed, -width.clone()];
        let mut alpha = zero_tensor();
        add_tensor(&mut alpha, &outer(&normal, &[q(1)]), q(1));
        add_tensor(&mut alpha, &outer(&eta, &[q(1)]), -&restoring);
        add_tensor(
            &mut alpha,
            &time_derivative(v, &duration),
            -&rho * &h / &relative,
        );
        add_tensor(&mut alpha, v, -q(4) * &mu / &h);
        let tail_w = tail_integral(iw, &iwp);
        add_tensor(&mut alpha, &time_derivative(&tail_w, &duration), -&rho * &h);
        add_tensor(&mut alpha, &outer(&longitudinal, &one_minus_r), -&relative);
        add_tensor(&mut alpha, &space_derivative(z, &width), q(1));
        add_tensor(&mut alpha, &tail_integral(iz, &zp), -&relative);
        add_tensor(&mut alpha, l, &rho * &h / &relative);
        add_tensor(&mut alpha, &tail_integral(liw, &liwp), &rho * &h);
        let mut beta = zero_tensor();
        add_tensor(&mut beta, &outer(&longitudinal, &[q(1)]), q(1));
        add_tensor(
            &mut beta,
            &space_derivative(v, &width),
            -&mu / (&h * &relative),
        );
        add_tensor(&mut beta, w, -&mu / &h);
        add_tensor(&mut beta, z, q(1));
        let mut a = zero_tensor();
        add_tensor(&mut a, &outer(&transverse, &[q(1)]), q(1));
        add_tensor(&mut a, &space_derivative(&b, &width), -&mu / &h * &q2);
        add_tensor(&mut a, &zb, q(1));
        let mut bb = zero_tensor();
        add_tensor(&mut bb, &time_derivative(&b, &duration), -&q2 * &rho * &h);
        add_tensor(&mut bb, &b, -&q2 * &mu / &h * &relative);
        add_tensor(&mut bb, &space_derivative(&zb, &width), q(1));
        i += &width
            * (&h / &mu * (tensor_square(&alpha) / q(4) + &relative * tensor_square(&beta))
                + &h / (&mu * &q2) * (tensor_square(&a) + tensor_square(&bb) / &relative));
    }
    duration * i
}

/// The declared words as the poloidal words of a packet, as the oracle
/// reads them.
pub(super) fn carrier(declared: &DeclaredLoadWordsV1) -> PiecewiseCellWordsV1 {
    let mut out = empty(BENCHMARK, 1.0);
    for node in 0..3 {
        let state = if node == 0 {
            &mut out.source
        } else {
            &mut out.stages[node - 1]
        };
        for (position, words) in declared.values[node].iter().enumerate() {
            state[SHARP_MODES[position]].poloidal = words.poloidal;
        }
        state[CROSSWIND].poloidal = declared.crosswind[node].poloidal;
    }
    out
}

/// Nonzero declared words on a synthetic packet: every mode, the crosswind
/// mode included, equals the transcribed Lean `modeDeclaredI` and differs
/// from the undeclared charge.
#[test]
fn declared_charge_matches_the_rational_transcription_of_lean() {
    large(rational_oracle);
}

fn rational_oracle() {
    let (packet, dual) = synthetic(11);
    let declared = declared_words(5, 1);
    let words = carrier(&declared);
    let started = Instant::now();
    let kernel = evaluate_declared_charge(&packet, &dual, &declared).unwrap();
    let elapsed = started.elapsed();
    let plain = evaluate_declared_charge(&packet, &dual, &DeclaredLoadWordsV1::ZERO).unwrap();
    for m in 0..MODES {
        let oracle: Q = (0..2)
            .map(|p| declared_block_oracle(&packet, &dual, &words, m, p))
            .sum();
        assert_eq!(ratio(&kernel.modes()[m]), oracle, "mode {m}");
        let undeclared: Q = (0..2)
            .map(|p| declared_block_oracle(&packet, &dual, &empty(BENCHMARK, 1.0), m, p))
            .sum();
        assert_eq!(ratio(&plain.modes()[m]), undeclared, "mode {m}");
        assert_ne!(oracle, undeclared, "mode {m}");
    }
    assert_eq!(ratio(kernel.kinematic()), ratio(plain.kinematic()));
    eprintln!(
        "declared oracle: kernel {elapsed:.2?}, bits {}, F {}",
        kernel.statistics().maximum_intermediate_bits,
        kernel.statistics().fractional_bits
    );
}

/// A floating space-time polynomial on one element: `[theta power][s power]`.
type Poly = [[f64; 10]; 3];

/// The declared charge of block `(m, p)` in binary64, transcribed from Lean
/// `declaredI` in physical form and integrated by Gauss quadrature (three
/// time and ten depth nodes per element, exact for the degrees here).
pub(super) fn float_block(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    declared: &PiecewiseCellWordsV1,
    m: usize,
    p: usize,
) -> f64 {
    let [h, rho, mu, g, gamma, k0] = packet.parameters.map(f);
    let d = f(packet.duration);
    let [nx, ny] = WAVES[m].map(f64::from);
    let q2 = k0 * k0 * (nx * nx + ny * ny);
    let big_q = q2 * h * h;
    let r = rho * g + gamma * q2;
    let curve_of = |words: [u64; 3]| {
        let y = words.map(f);
        let first = 3.0 * (y[1] - y[0]);
        let second = 1.5 * (y[2] - y[1]) - first;
        [y[0], first - second / 3.0, second]
    };
    let legendre: Vec<Vec<f64>> = (1..=7)
        .map(|j| integrated_legendre(j).iter().map(ratio_to_f64).collect())
        .collect();
    let field = |words: &PiecewiseCellWordsV1, dual: &DualNodeWords, e: usize, flags: [bool; 2]| {
        let mut out: Poly = [[0.0; 10]; 3];
        let word = |node: usize, i: usize| oracle_coordinate(words, dual, node, [m, p, i], flags);
        let mut put = |values: [f64; 3], shape: &[f64]| {
            for t in 0..3 {
                for (i, c) in shape.iter().enumerate() {
                    out[t][i] += values[t] * c;
                }
            }
        };
        for side in 0..2 {
            let node = e + side;
            if (flags[1] && node < 9) || (!flags[1] && node > 0) {
                let i = if flags[1] { node } else { node - 1 };
                let shape: &[f64] = if side == 0 { &[1.0, -1.0] } else { &[0.0, 1.0] };
                put(curve_of(std::array::from_fn(|t| word(t, i))), shape);
            }
        }
        let bubbles = if flags[1] { 7 } else { 5 };
        for (j, shape) in legendre.iter().take(bubbles).enumerate() {
            let values = curve_of(std::array::from_fn(|t| word(t, 9 + e * bubbles + j)));
            put(values, shape);
        }
        out
    };
    let width = |e: usize| {
        (DepthDescriptorV1::NODES_Q32[e + 1] - DepthDescriptorV1::NODES_Q32[e]) as f64
            / 4_294_967_296.0
    };
    let integral = |v: &Poly, w: f64, prefix: [f64; 3]| {
        let mut out: Poly = [[0.0; 10]; 3];
        for t in 0..3 {
            out[t][0] = prefix[t];
            for i in 0..9 {
                out[t][i + 1] = v[t][i] * w / (i + 1) as f64;
            }
        }
        out
    };
    let top = |v: &Poly| -> [f64; 3] { std::array::from_fn(|t| v[t].iter().sum()) };
    let tail = |v: &Poly, total: [f64; 3]| {
        let mut out = v.map(|row| row.map(|c| -c));
        for t in 0..3 {
            out[t][0] += total[t];
        }
        out
    };
    let ds = |v: &Poly, w: f64| {
        let mut out: Poly = [[0.0; 10]; 3];
        for t in 0..3 {
            for i in 1..10 {
                out[t][i - 1] = v[t][i] * i as f64 / w;
            }
        }
        out
    };
    let dt = |v: &Poly| {
        let mut out: Poly = [[0.0; 10]; 3];
        for t in 0..2 {
            for i in 0..10 {
                out[t][i] = v[t + 1][i] * (t + 1) as f64 / d;
            }
        }
        out
    };
    let add = |out: &mut Poly, v: &Poly, c: f64| {
        for t in 0..3 {
            for i in 0..10 {
                out[t][i] += c * v[t][i];
            }
        }
    };
    let outer = |values: [f64; 3], shape: &[f64]| {
        let mut out: Poly = [[0.0; 10]; 3];
        for t in 0..3 {
            for (i, c) in shape.iter().enumerate() {
                out[t][i] = values[t] * c;
            }
        }
        out
    };
    let (time, depth) = (
        super::sharp_allowance::gauss(3),
        super::sharp_allowance::gauss(10),
    );
    let square = |v: &Poly| -> f64 {
        let mut sum = 0.0;
        for &(theta, wt) in &time {
            for &(s, ws) in &depth {
                let value: f64 = (0..3)
                    .map(|t| {
                        theta.powi(t as i32)
                            * (0..10).map(|i| v[t][i] * s.powi(i as i32)).sum::<f64>()
                    })
                    .sum();
                sum += wt * ws * value * value;
            }
        }
        sum
    };
    let load = |c: usize, phase: usize| {
        let a = f(packet.endpoint_load[0][m][c][phase]);
        [a, f(packet.endpoint_load[1][m][c][phase]) - a, 0.0]
    };
    let normal = load(0, p);
    let sign = if p == 0 { -1.0 } else { 1.0 };
    let (x, y) = (load(1, 1 - p), load(2, 1 - p));
    let longitudinal: [f64; 3] =
        std::array::from_fn(|t| sign * k0 * (nx * x[t] + ny * y[t]) / (q2 * h));
    let (x, y) = (load(1, p), load(2, p));
    let transverse: [f64; 3] = std::array::from_fn(|t| k0 * (-ny * x[t] + nx * y[t]));
    let eta = curve_of([
        packet.source[m].height[p],
        packet.stages[0][m].height[p],
        packet.stages[1][m].height[p],
    ]);
    let none = DualNodeWords::ZERO;
    let (mut wp, mut iwp, mut zp, mut lwp, mut liwp) =
        ([0.0; 3], [0.0; 3], [0.0; 3], [0.0; 3], [0.0; 3]);
    let mut shapes = Vec::new();
    for e in 0..9 {
        let we = width(e);
        let v = field(packet, dual, e, [false, false]);
        let w = integral(&v, we, wp);
        wp = top(&w);
        let iw = integral(&w, we, iwp);
        iwp = top(&iw);
        let z = field(packet, dual, e, [false, true]);
        let iz = integral(&z, we, zp);
        zp = top(&iz);
        let l = field(declared, &none, e, [false, false]);
        let lw = integral(&l, we, lwp);
        lwp = top(&lw);
        let liw = integral(&lw, we, liwp);
        liwp = top(&liw);
        shapes.push((v, w, iw, z, iz, l, liw));
    }
    let mut total = 0.0;
    for (e, (v, w, iw, z, iz, l, liw)) in shapes.iter().enumerate() {
        let we = width(e);
        let bed = DepthDescriptorV1::NODES_Q32[e] as f64 / 4_294_967_296.0;
        let b = field(packet, dual, e, [true, false]);
        let zb = field(packet, dual, e, [true, true]);
        let mut alpha: Poly = [[0.0; 10]; 3];
        add(&mut alpha, &outer(normal, &[1.0]), 1.0);
        add(&mut alpha, &outer(eta, &[1.0]), -r);
        add(&mut alpha, &dt(v), -rho * h / big_q);
        add(&mut alpha, v, -4.0 * mu / h);
        add(&mut alpha, &dt(&tail(iw, iwp)), -rho * h);
        add(&mut alpha, &outer(longitudinal, &[1.0 - bed, -we]), -big_q);
        add(&mut alpha, &ds(z, we), 1.0);
        add(&mut alpha, &tail(iz, zp), -big_q);
        add(&mut alpha, l, rho * h / big_q);
        add(&mut alpha, &tail(liw, liwp), rho * h);
        let mut beta: Poly = [[0.0; 10]; 3];
        add(&mut beta, &outer(longitudinal, &[1.0]), 1.0);
        add(&mut beta, &ds(v, we), -mu / (h * big_q));
        add(&mut beta, w, -mu / h);
        add(&mut beta, z, 1.0);
        let mut a: Poly = [[0.0; 10]; 3];
        add(&mut a, &outer(transverse, &[1.0]), 1.0);
        add(&mut a, &ds(&b, we), -mu / h * q2);
        add(&mut a, &zb, 1.0);
        let mut bb: Poly = [[0.0; 10]; 3];
        add(&mut bb, &dt(&b), -q2 * rho * h);
        add(&mut bb, &b, -q2 * mu / h * big_q);
        add(&mut bb, &ds(&zb, we), 1.0);
        total += we
            * (h / mu * (square(&alpha) / 4.0 + big_q * square(&beta))
                + h / (mu * q2) * (square(&a) + square(&bb) / big_q));
    }
    d * total
}

/// A smooth kinetic load on both along-wind modes and phases, constant in
/// time: `Lambda = amplitude (r, 2 r)` at the free nodes `r` of phases 0 and
/// 1, no bubble.
pub(super) fn linear_load(amplitude: f64) -> DeclaredLoadWordsV1 {
    let mut out = DeclaredLoadWordsV1::ZERO;
    for node in out.values.iter_mut() {
        for mode in node.iter_mut() {
            for (i, coordinate) in mode.poloidal.iter_mut().take(9).enumerate() {
                let r = DepthDescriptorV1::NODES_Q32[i + 1] as f64 / 4_294_967_296.0;
                *coordinate = [(amplitude * r).to_bits(), (2.0 * amplitude * r).to_bits()];
            }
        }
    }
    out
}

/// A stepper packet with a declared load of the size of its own rate: the
/// kernel's `I_m` against the floating transcription of Lean `declaredI`.
#[test]
fn declared_charge_matches_floating_quadrature_on_a_stepper_packet() {
    large(floating);
}

fn floating() {
    let cell = &WATER[1];
    for (scale, declared) in [
        (1e-10, linear_load(3e-4)),
        (1e-10, DeclaredLoadWordsV1::ZERO),
    ] {
        let words = carrier(&declared);
        let kernel = evaluate_declared_charge(&cell.packet, &cell.dual, &declared).unwrap();
        for m in 0..MODES {
            let exact = ratio_to_f64(&ratio(&kernel.modes()[m]));
            let float: f64 = (0..2)
                .map(|p| float_block(&cell.packet, &cell.dual, &words, m, p))
                .sum();
            eprintln!("mode {m}: kernel {exact:.12e}, quadrature {float:.12e}");
            assert!(
                (exact - float).abs() <= scale * exact,
                "mode {m}: kernel {exact:e}, quadrature {float:e}"
            );
        }
    }
}

/// Dense `a x = b` by Gaussian elimination with partial pivoting.
fn solve(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for k in 0..n {
        let pivot = (k..n)
            .max_by(|&i, &j| a[i][k].abs().total_cmp(&a[j][k].abs()))
            .unwrap();
        a.swap(k, pivot);
        b.swap(k, pivot);
        for i in k + 1..n {
            let factor = a[i][k] / a[k][k];
            let (before, after) = a.split_at_mut(i);
            for (value, &pivot) in after[0][k..n].iter_mut().zip(&before[k][k..n]) {
                *value -= factor * pivot;
            }
            b[i] -= factor * b[k];
        }
    }
    let mut x = vec![0.0; n];
    for k in (0..n).rev() {
        let tail: f64 = (k + 1..n).map(|j| a[k][j] * x[j]).sum();
        x[k] = (b[k] - tail) / a[k][k];
    }
    x
}

/// The response of the stepper's two-stage Radau IIA system of mode `m`
/// from rest to the kinetic load `M lambda`, constant in time: for the
/// stages `theta = 1/3, 1`, `M c_s + D sum_u a_su (S c_u + R eta_u w) =
/// D sum_u a_su M lambda` and `eta_s = D sum_u a_su w . c_u`, `w` the top
/// trace of `W`, as the stepper's plan solves it. Returns `(c_s, eta_s)`.
fn loaded_response(
    operator: &PiecewiseOperator,
    duration: f64,
    m: usize,
    lambda: &[f64; 54],
) -> [(Vec<f64>, f64); 2] {
    const A: [[f64; 2]; 2] = [[5.0 / 12.0, -1.0 / 12.0], [3.0 / 4.0, 1.0 / 4.0]];
    let matrices = operator.matrices(m).unwrap();
    let (mass, strain, restoring) = (matrices.mass(), matrices.strain(), matrices.restoring());
    let top = operator.top_w_trace();
    let n = 54;
    let load: Vec<f64> = (0..n)
        .map(|i| (0..n).map(|j| mass[i * n + j] * lambda[j]).sum())
        .collect();
    let mut a = vec![vec![0.0; 2 * (n + 1)]; 2 * (n + 1)];
    let mut b = vec![0.0; 2 * (n + 1)];
    for (s, weights) in A.iter().enumerate() {
        let row = s * (n + 1);
        for i in 0..n {
            for j in 0..n {
                a[row + i][row + j] += mass[i * n + j];
            }
            for (u, weight) in weights.iter().enumerate() {
                let col = u * (n + 1);
                let k = duration * weight;
                for j in 0..n {
                    a[row + i][col + j] += k * strain[i * n + j];
                }
                a[row + i][col + n] += k * restoring * top[i];
                b[row + i] += k * load[i];
            }
        }
        a[row + n][row + n] = 1.0;
        for (u, weight) in weights.iter().enumerate() {
            let col = u * (n + 1);
            for j in 0..n {
                a[row + n][col + j] -= duration * weight * top[j];
            }
        }
    }
    let x = solve(a, b);
    std::array::from_fn(|s| {
        let row = s * (n + 1);
        (x[row..row + n].to_vec(), x[row + n])
    })
}

/// `packet` re-solved with the kinetic load of `declared` added: by
/// linearity the unloaded stages plus the response to the load alone.
fn loaded(
    operator: &PiecewiseOperator,
    packet: &PiecewiseCellWordsV1,
    declared: &DeclaredLoadWordsV1,
) -> PiecewiseCellWordsV1 {
    let mut out = packet.clone();
    for (position, m) in SHARP_MODES.into_iter().enumerate() {
        for p in 0..2 {
            let lambda = std::array::from_fn(|i| f(declared.values[0][position].poloidal[i][p]));
            let response = loaded_response(operator, f(packet.duration), m, &lambda);
            for (s, (c, eta)) in response.iter().enumerate() {
                let state = &mut out.stages[s][m];
                for (i, &coefficient) in c[..54].iter().enumerate() {
                    state.poloidal[i][p] = (f(state.poloidal[i][p]) + coefficient).to_bits();
                }
                state.height[p] = (f(state.height[p]) + eta).to_bits();
            }
        }
    }
    out
}

fn total(charge: &DeclaredCellCharge) -> Q {
    charge.modes().iter().map(ratio).sum()
}

/// The double count the declared load removes: a stepper cell re-solved
/// under a known smooth kinetic load (the stepper's own stage system, in
/// binary64) is charged near its unloaded baseline once the load is
/// declared, and far above it when it is not.
#[test]
fn declaring_the_kinetic_load_removes_the_double_count() {
    large(double_count);
}

fn double_count() {
    let operator = benchmark_operator();
    let cell = &WATER[1];
    let declared = linear_load(3e-4);
    let carried = loaded(&operator, &cell.packet, &declared);
    let started = Instant::now();
    let baseline = evaluate_cell(&cell.packet, &cell.dual).unwrap();
    let plain_time = started.elapsed();
    let undeclared = evaluate_cell(&carried, &cell.dual).unwrap();
    let started = Instant::now();
    let charged = evaluate_declared_charge(&carried, &cell.dual, &declared).unwrap();
    let declared_time = started.elapsed();
    let base = ratio(baseline.momentum());
    let without = ratio(undeclared.momentum());
    let with = total(&charged);
    eprintln!(
        "double count: baseline I {:.6e}, undeclared {:.6e} ({:.3e} x), declared {:.6e} ({:.6} x); K {:.6e} against {:.6e}",
        ratio_to_f64(&base),
        ratio_to_f64(&without),
        ratio_to_f64(&(&without / &base)),
        ratio_to_f64(&with),
        ratio_to_f64(&(&with / &base)),
        ratio_to_f64(&ratio(charged.kinematic())),
        ratio_to_f64(&ratio(baseline.kinematic())),
    );
    for m in 0..MODES {
        let alone = only(&cell.packet, &cell.dual, m);
        let own = ratio(
            evaluate_cell(&alone.packet, &alone.dual)
                .unwrap()
                .momentum(),
        );
        eprintln!(
            "mode {m}: baseline {:.6e}, declared {:.6e}",
            ratio_to_f64(&own),
            ratio_to_f64(&ratio(&charged.modes()[m])),
        );
    }
    eprintln!(
        "wall time: evaluate_cell {plain_time:.2?}, evaluate_declared_charge {declared_time:.2?}; bits {} against {}",
        charged.statistics().maximum_intermediate_bits,
        baseline.statistics().maximum_intermediate_bits,
    );
    assert!(without > q(1000) * &base);
    let excess = if with > base {
        &with - &base
    } else {
        &base - &with
    };
    assert!(excess * q(1000) < &without - &base);
    assert!(with < q(2) * &base);
}

/// The declared charge refuses where `evaluate_cell` refuses, and a declared
/// word nonfinite or beyond the admitted bits.
#[test]
fn declared_charge_refuses_as_the_charge_kernel_does() {
    large(refusals);
}

fn refusals() {
    let cell = &WATER[1];
    let zero = DeclaredLoadWordsV1::ZERO;
    let same = |packet: &PiecewiseCellWordsV1| {
        let landed = evaluate_cell(packet, &cell.dual).err().unwrap();
        let declared = evaluate_declared_charge(packet, &cell.dual, &zero)
            .err()
            .unwrap();
        assert_eq!(format!("{landed:?}"), format!("{declared:?}"));
        declared
    };
    let mut swapped = cell.packet.clone();
    swapped.integer_waves.swap(0, 2);
    assert!(matches!(same(&swapped), ChargeRefusal::Descriptor));
    let mut viscous = cell.packet.clone();
    viscous.parameters[2] = (-1e-3_f64).to_bits();
    assert!(matches!(same(&viscous), ChargeRefusal::Nonpositive));
    let mut instant = cell.packet.clone();
    instant.duration = 0;
    assert!(matches!(same(&instant), ChargeRefusal::Nonpositive));
    for slot in 0..4 {
        let mut nan = cell.packet.clone();
        match slot {
            0 => nan.stages[1][2].poloidal[30][1] = f64::NAN.to_bits(),
            1 => nan.source[0].height[1] = f64::INFINITY.to_bits(),
            2 => nan.endpoint_load[1][1][2][0] = f64::NAN.to_bits(),
            _ => nan.stage_times[0] = f64::NAN.to_bits(),
        }
        assert!(matches!(same(&nan), ChargeRefusal::Nonfinite));
    }
    let mut fine = cell.packet.clone();
    fine.source[1].transverse[3][0] = 5e-324_f64.to_bits();
    assert!(matches!(same(&fine), ChargeRefusal::InputCapacity));
    for (bad, refusal) in [
        (f64::NAN, "Nonfinite"),
        (f64::NEG_INFINITY, "Nonfinite"),
        (5e-324, "InputCapacity"),
    ] {
        let mut declared = linear_load(1e-6);
        declared.values[2][1].poloidal[44][0] = bad.to_bits();
        let refused = evaluate_declared_charge(&cell.packet, &cell.dual, &declared)
            .err()
            .unwrap();
        assert_eq!(format!("{refused:?}"), refusal);
        let mut declared = linear_load(1e-6);
        declared.crosswind[1].poloidal[3][1] = bad.to_bits();
        let refused = evaluate_declared_charge(&cell.packet, &cell.dual, &declared)
            .err()
            .unwrap();
        assert_eq!(format!("{refused:?}"), refusal);
    }
    // A declared word at the finest admitted scale is admitted and sets `F`.
    let mut finest = linear_load(1e-6);
    finest.values[0][0].poloidal[2][1] = 2f64.powi(-256).to_bits();
    let charge = evaluate_declared_charge(&cell.packet, &cell.dual, &finest).unwrap();
    assert_eq!(charge.statistics().fractional_bits, 256);
}

/// Wall time of the declared charge against the plain charge on the four
/// stepper packets, zero and nonzero declared words, and their bits.
#[test]
fn declared_charge_wall_time_against_the_plain_charge() {
    large(wall_time);
}

fn wall_time() {
    let declared = linear_load(3e-4);
    let mut times = [Duration::ZERO; 3];
    let mut bits = [0; 3];
    for cell in WATER.iter() {
        let started = Instant::now();
        let plain = evaluate_cell(&cell.packet, &cell.dual).unwrap();
        times[0] += started.elapsed();
        let started = Instant::now();
        let zero =
            evaluate_declared_charge(&cell.packet, &cell.dual, &DeclaredLoadWordsV1::ZERO).unwrap();
        times[1] += started.elapsed();
        let started = Instant::now();
        let loaded = evaluate_declared_charge(&cell.packet, &cell.dual, &declared).unwrap();
        times[2] += started.elapsed();
        for (k, b) in [
            plain.statistics().maximum_intermediate_bits,
            zero.statistics().maximum_intermediate_bits,
            loaded.statistics().maximum_intermediate_bits,
        ]
        .into_iter()
        .enumerate()
        {
            bits[k] = bits[k].max(b);
        }
    }
    let per = times.map(|t| t.as_secs_f64() * 1e3 / WATER.len() as f64);
    eprintln!(
        "wall time per call over {} stepper packets: evaluate_cell {:.1} ms, declared zero {:.1} ms ({:.2} x), declared {:.1} ms ({:.2} x); bits {:?}",
        WATER.len(),
        per[0],
        per[1],
        per[1] / per[0],
        per[2],
        per[2] / per[0],
        bits
    );
}
