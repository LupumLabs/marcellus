//! The declared time defect (Lean `DeclaredDefect`). The reference is a
//! two-stage Radau IIA collocation stored as the quadratic in time through
//! `theta = 0, 1/3, 1`, so its momentum residual on the T9 space is quadratic
//! in `theta` and vanishes at the collocation nodes. A floating proposer
//! declares on every mode a kinetic load `Lambda` (Lean `declaredLoad`) that
//! cancels what the kinetic space can represent of the residual: least
//! squares on the declared charge, jointly with the dual and with a kinetic
//! ridge `mu M`, power by power in time (the time Gram is common to the
//! charge and the price, so the powers decouple). It prices the declaration
//! at `D int ||lambda||^2`, the square of the Cauchy Schwarz bound of
//! `int ||lambda||` over the cell. The proposer grants nothing: its words
//! are checked by the exact declared charge, the exact price and the rows.
//!
//! Tests: the floating least squares against the proposer's dual; the exact
//! price against a rational transcription of Lean `declaredKinetic`; a
//! refusal control for every new row; the declared-defect chain over four
//! sharp cells; and two release runs over 8 s: the floating measurement of
//! what declaring does to the radius, and the exact chains with no wind and
//! with the true profile's layer words at 10 and 5 m/s.
use super::declared::{float_block, large};
use super::port_allowance::{Solved, ratio_to_f64, upper_root};
use super::sharp::f;
use super::sharp_allowance::{benchmark_operator, gauss};
use super::sharp_history::CELLS;
use super::sharp_radius::{Charges, DURATION, charges, water};
use super::*;
use navier::free_surface::response::MODES;
use navier::free_surface::response::piecewise_flow::PiecewiseOperator;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
};
use std::time::Instant;

const ELEMENTS: usize = 9;
pub(super) const PRIMAL: usize = 54;
const DUAL: usize = DUAL_DOF;
const UNKNOWNS: usize = PRIMAL + DUAL;
const COEFFICIENTS: usize = 12;

type Poly = [f64; COEFFICIENTS];
type Pieces = [Poly; ELEMENTS];

fn width(e: usize) -> f64 {
    (DepthDescriptorV1::NODES_Q32[e + 1] - DepthDescriptorV1::NODES_Q32[e]) as f64 / 4_294_967_296.0
}

fn bed(e: usize) -> f64 {
    DepthDescriptorV1::NODES_Q32[e] as f64 / 4_294_967_296.0
}

fn shapes() -> Vec<Poly> {
    (1..=7)
        .map(|j| {
            let mut out = [0.0; COEFFICIENTS];
            for (i, c) in integrated_legendre(j).iter().enumerate() {
                out[i] = ratio_to_f64(c);
            }
            out
        })
        .collect()
}

/// The T9 slope basis function `i`: hats at the free nodes 1..9, then five
/// bubbles per element.
fn primal(i: usize, shapes: &[Poly]) -> Pieces {
    let mut out = [[0.0; COEFFICIENTS]; ELEMENTS];
    if i < ELEMENTS {
        out[i][1] = 1.0;
        if i + 1 < ELEMENTS {
            out[i + 1][0] = 1.0;
            out[i + 1][1] = -1.0;
        }
    } else {
        let b = i - ELEMENTS;
        out[b / 5] = shapes[b % 5];
    }
    out
}

/// The p8 dual basis function `j`: hats at the nodes 0..8, then seven
/// bubbles per element.
fn dual(j: usize, shapes: &[Poly]) -> Pieces {
    let mut out = [[0.0; COEFFICIENTS]; ELEMENTS];
    if j < ELEMENTS {
        out[j][0] = 1.0;
        out[j][1] = -1.0;
        if j > 0 {
            out[j - 1][1] = 1.0;
        }
    } else {
        let b = j - ELEMENTS;
        out[b / 7] = shapes[b % 7];
    }
    out
}

/// `int_0^r` in physical depth, with inherited constants.
fn primitive(p: &Pieces) -> Pieces {
    let mut out = [[0.0; COEFFICIENTS]; ELEMENTS];
    let mut prefix = 0.0;
    for e in 0..ELEMENTS {
        out[e][0] = prefix;
        for k in 0..COEFFICIENTS - 1 {
            out[e][k + 1] = width(e) * p[e][k] / (k + 1) as f64;
        }
        assert_eq!(p[e][COEFFICIENTS - 1], 0.0);
        prefix = out[e].iter().sum();
    }
    out
}

fn eval(c: &Poly, s: f64) -> f64 {
    c.iter().rev().fold(0.0, |a, &v| a * s + v)
}

fn slope(c: &Poly, s: f64, w: f64) -> f64 {
    c.iter()
        .enumerate()
        .skip(1)
        .rev()
        .fold(0.0, |a, (i, &v)| a * s + i as f64 * v)
        / w
}

/// The basis at the Gauss points of every element: weight, depth, the slope
/// `V`, its primitive `W`, the tail `int_r^1 W`, `dV/dr`; the dual `z`,
/// `dz/dr` and `int_r^1 z`.
pub(super) struct Depth {
    weight: Vec<f64>,
    r: Vec<f64>,
    element: Vec<usize>,
    v: Vec<[f64; PRIMAL]>,
    w: Vec<[f64; PRIMAL]>,
    tail: Vec<[f64; PRIMAL]>,
    dv: Vec<[f64; PRIMAL]>,
    z: Vec<[f64; DUAL]>,
    dz: Vec<[f64; DUAL]>,
    tz: Vec<[f64; DUAL]>,
}

pub(super) fn depth() -> Depth {
    let shapes = shapes();
    let v: Vec<Pieces> = (0..PRIMAL).map(|i| primal(i, &shapes)).collect();
    let w: Vec<Pieces> = v.iter().map(primitive).collect();
    let iw: Vec<Pieces> = w.iter().map(primitive).collect();
    let z: Vec<Pieces> = (0..DUAL).map(|j| dual(j, &shapes)).collect();
    let iz: Vec<Pieces> = z.iter().map(primitive).collect();
    let top = |p: &Pieces| -> f64 { p[ELEMENTS - 1].iter().sum() };
    let mut out = Depth {
        weight: Vec::new(),
        r: Vec::new(),
        element: Vec::new(),
        v: Vec::new(),
        w: Vec::new(),
        tail: Vec::new(),
        dv: Vec::new(),
        z: Vec::new(),
        dz: Vec::new(),
        tz: Vec::new(),
    };
    let nodes = gauss(16);
    for e in 0..ELEMENTS {
        for &(s, weight) in &nodes {
            out.weight.push(weight * width(e));
            out.r.push(bed(e) + width(e) * s);
            out.element.push(e);
            out.v.push(std::array::from_fn(|i| eval(&v[i][e], s)));
            out.w.push(std::array::from_fn(|i| eval(&w[i][e], s)));
            out.tail
                .push(std::array::from_fn(|i| top(&iw[i]) - eval(&iw[i][e], s)));
            out.dv
                .push(std::array::from_fn(|i| slope(&v[i][e], s, width(e))));
            out.z.push(std::array::from_fn(|j| eval(&z[j][e], s)));
            out.dz
                .push(std::array::from_fn(|j| slope(&z[j][e], s, width(e))));
            out.tz
                .push(std::array::from_fn(|j| top(&iz[j]) - eval(&iz[j][e], s)));
        }
    }
    out
}

/// Physical constants of mode `m` at the packet's parameters.
#[derive(Clone, Copy)]
pub(super) struct Constants {
    h: f64,
    rho: f64,
    mu: f64,
    k0: f64,
    q2: f64,
    big_q: f64,
    restoring: f64,
    wave: [f64; 2],
}

pub(super) fn constants(packet: &PiecewiseCellWordsV1, m: usize) -> Constants {
    let [h, rho, mu, g, gamma, k0] = packet.parameters.map(f);
    let wave = WAVES[m].map(f64::from);
    let q2 = k0 * k0 * (wave[0] * wave[0] + wave[1] * wave[1]);
    Constants {
        h,
        rho,
        mu,
        k0,
        q2,
        big_q: q2 * h * h,
        restoring: rho * g + gamma * q2,
        wave,
    }
}

/// Dense symmetric positive definite factor.
pub(super) struct Cholesky {
    n: usize,
    l: Vec<f64>,
}

impl Cholesky {
    pub(super) fn new(a: &[f64], n: usize) -> Self {
        let mut l = vec![0.0; n * n];
        for i in 0..n {
            for j in 0..=i {
                let mut sum = a[i * n + j];
                for k in 0..j {
                    sum -= l[i * n + k] * l[j * n + k];
                }
                if i == j {
                    assert!(sum > 0.0, "not positive definite at {i}: {sum:e}");
                    l[i * n + i] = sum.sqrt();
                } else {
                    l[i * n + j] = sum / l[j * n + j];
                }
            }
        }
        Self { n, l }
    }

    pub(super) fn solve(&self, b: &[f64]) -> Vec<f64> {
        let n = self.n;
        let mut y = b.to_vec();
        for i in 0..n {
            for k in 0..i {
                y[i] -= self.l[i * n + k] * y[k];
            }
            y[i] /= self.l[i * n + i];
        }
        for i in (0..n).rev() {
            for k in i + 1..n {
                y[i] -= self.l[k * n + i] * y[k];
            }
            y[i] /= self.l[i * n + i];
        }
        y
    }
}

/// The least squares of one mode: the Gram `G` of the declared and dual
/// unknowns in the poloidal charge density, its dual block's factor, the
/// Schur complement `S` of the declared block (the dissipation-dual Gram of
/// declared loads), and the kinetic Gram `M` of the declared words.
pub(super) struct ModeSystem {
    constants: Constants,
    gram: Vec<f64>,
    dual: Cholesky,
    schur: Vec<f64>,
    mass: Vec<f64>,
}

fn flux_rows(depth: &Depth, k: usize, c: &Constants) -> ([f64; UNKNOWNS], [f64; UNKNOWNS]) {
    let mut a = [0.0; UNKNOWNS];
    let mut b = [0.0; UNKNOWNS];
    for (i, value) in a[..PRIMAL].iter_mut().enumerate() {
        *value = c.rho * c.h / c.big_q * depth.v[k][i] + c.rho * c.h * depth.tail[k][i];
    }
    for j in 0..DUAL {
        a[PRIMAL + j] = depth.dz[k][j] - c.big_q * depth.tz[k][j];
        b[PRIMAL + j] = depth.z[k][j];
    }
    (a, b)
}

impl ModeSystem {
    pub(super) fn new(depth: &Depth, constants: Constants) -> Self {
        let c = constants;
        let n = UNKNOWNS;
        let mut gram = vec![0.0; n * n];
        let mut mass = vec![0.0; PRIMAL * PRIMAL];
        for k in 0..depth.weight.len() {
            let (a, b) = flux_rows(depth, k, &c);
            let weight = depth.weight[k] * c.h / c.mu;
            for i in 0..n {
                for j in 0..n {
                    gram[i * n + j] += weight * (a[i] * a[j] / 4.0 + c.big_q * b[i] * b[j]);
                }
            }
            for i in 0..PRIMAL {
                for j in 0..PRIMAL {
                    mass[i * PRIMAL + j] += depth.weight[k]
                        * c.rho
                        * c.h
                        * (depth.w[k][i] * depth.w[k][j] + depth.v[k][i] * depth.v[k][j] / c.big_q);
                }
            }
        }
        let zz: Vec<f64> = (0..DUAL * DUAL)
            .map(|s| gram[(PRIMAL + s / DUAL) * n + PRIMAL + s % DUAL])
            .collect();
        let dual = Cholesky::new(&zz, DUAL);
        let mut schur = vec![0.0; PRIMAL * PRIMAL];
        for j in 0..PRIMAL {
            let column: Vec<f64> = (0..DUAL).map(|i| gram[(PRIMAL + i) * n + j]).collect();
            let solved = dual.solve(&column);
            for i in 0..PRIMAL {
                let coupling: f64 = (0..DUAL)
                    .map(|l| gram[i * n + PRIMAL + l] * solved[l])
                    .sum();
                schur[i * PRIMAL + j] = gram[i * n + j] - coupling;
            }
        }
        Self {
            constants,
            gram,
            dual,
            schur,
            mass,
        }
    }
}

/// The time powers of the node values at `theta = 0, 1/3, 1`.
pub(super) fn powers(y: [f64; 3]) -> [f64; 3] {
    let first = 3.0 * (y[1] - y[0]);
    let second = 1.5 * (y[2] - y[1]) - first;
    [y[0], first - second / 3.0, second]
}

/// The node values at `theta = 0, 1/3, 1` of time powers.
pub(super) fn nodes(p: [f64; 3]) -> [f64; 3] {
    [p[0], p[0] + p[1] / 3.0 + p[2] / 9.0, p[0] + p[1] + p[2]]
}

const HILBERT: [[f64; 3]; 3] = [
    [1.0, 1.0 / 2.0, 1.0 / 3.0],
    [1.0 / 2.0, 1.0 / 3.0, 1.0 / 4.0],
    [1.0 / 3.0, 1.0 / 4.0, 1.0 / 5.0],
];

/// The data of one block `(m, p)` with no dual: per time power the right
/// sides `-sum w (h/mu) (alpha a / 4 + Q beta b)` and the flux Gram
/// `F_tt' = sum w (h/mu) (alpha_t alpha_t' / 4 + Q beta_t beta_t')`; the
/// state's quadratic coefficient and the height's.
pub(super) struct Block {
    rhs: [Vec<f64>; 3],
    flux: [[f64; 3]; 3],
    duration: f64,
    pub(super) state: [[f64; PRIMAL]; 3],
    pub(super) height: [f64; 3],
}

fn state_powers(
    packet: &PiecewiseCellWordsV1,
    m: usize,
    p: usize,
) -> ([[f64; PRIMAL]; 3], [f64; 3]) {
    let states = [
        &packet.source[m],
        &packet.stages[0][m],
        &packet.stages[1][m],
    ];
    let mut c = [[0.0; PRIMAL]; 3];
    let [constant, linear, quadratic] = &mut c;
    for (i, ((constant, linear), quadratic)) in
        constant.iter_mut().zip(linear).zip(quadratic).enumerate()
    {
        let t = powers(states.map(|s| f(s.poloidal[i][p])));
        *constant = t[0];
        *linear = t[1];
        *quadratic = t[2];
    }
    (c, powers(states.map(|s| f(s.height[p]))))
}

pub(super) fn block(
    depth: &Depth,
    system: &ModeSystem,
    packet: &PiecewiseCellWordsV1,
    m: usize,
    p: usize,
) -> Block {
    let c = &system.constants;
    let d = f(packet.duration);
    let (state, height) = state_powers(packet, m, p);
    let load = |component: usize, phase: usize| {
        let a = f(packet.endpoint_load[0][m][component][phase]);
        [a, f(packet.endpoint_load[1][m][component][phase]) - a, 0.0]
    };
    let normal = load(0, p);
    let sign = if p == 0 { -1.0 } else { 1.0 };
    let (x, y) = (load(1, 1 - p), load(2, 1 - p));
    let longitudinal: [f64; 3] =
        std::array::from_fn(|t| sign * c.k0 * (c.wave[0] * x[t] + c.wave[1] * y[t]) / (c.q2 * c.h));
    let mut rhs: [Vec<f64>; 3] = std::array::from_fn(|_| vec![0.0; UNKNOWNS]);
    let mut flux = [[0.0; 3]; 3];
    let dot = |row: &[f64; PRIMAL], t: usize| -> f64 {
        row.iter().zip(&state[t]).map(|(a, b)| a * b).sum()
    };
    for k in 0..depth.weight.len() {
        let (a, b) = flux_rows(depth, k, c);
        let weight = depth.weight[k] * c.h / c.mu;
        let mut alpha = [0.0; 3];
        let mut beta = [0.0; 3];
        for t in 0..3 {
            let (vt, tt) = if t < 2 {
                let scale = (t + 1) as f64 / d;
                (
                    scale * dot(&depth.v[k], t + 1),
                    scale * dot(&depth.tail[k], t + 1),
                )
            } else {
                (0.0, 0.0)
            };
            alpha[t] = normal[t]
                - c.restoring * height[t]
                - c.rho * c.h / c.big_q * vt
                - 4.0 * c.mu / c.h * dot(&depth.v[k], t)
                - c.rho * c.h * tt
                - c.big_q * longitudinal[t] * (1.0 - depth.r[k]);
            beta[t] = longitudinal[t]
                - c.mu / (c.h * c.big_q) * dot(&depth.dv[k], t)
                - c.mu / c.h * dot(&depth.w[k], t);
        }
        for t in 0..3 {
            for i in 0..UNKNOWNS {
                rhs[t][i] -= weight * (alpha[t] * a[i] / 4.0 + c.big_q * beta[t] * b[i]);
            }
            for u in 0..3 {
                flux[t][u] += weight * (alpha[t] * alpha[u] / 4.0 + c.big_q * beta[t] * beta[u]);
            }
        }
    }
    Block {
        rhs,
        flux,
        duration: d,
        state,
        height,
    }
}

/// Declared and dual powers of one block.
#[derive(Clone)]
pub(super) struct Solution {
    pub(super) declared: [[f64; PRIMAL]; 3],
    pub(super) dual: [[f64; DUAL]; 3],
}

impl Solution {
    fn unknowns(&self, t: usize) -> Vec<f64> {
        let mut x = self.declared[t].to_vec();
        x.extend_from_slice(&self.dual[t]);
        x
    }
}

fn quadratic(a: &[f64], m: &[f64], b: &[f64]) -> f64 {
    let n = a.len();
    let mut sum = 0.0;
    for i in 0..n {
        let mut row = 0.0;
        for j in 0..n {
            row += m[i * n + j] * b[j];
        }
        sum += a[i] * row;
    }
    sum
}

impl Block {
    /// The floating poloidal charge `D int (h/mu)(|alpha|^2/4 + Q|beta|^2)`
    /// of the block at `x`.
    pub(super) fn charge(&self, system: &ModeSystem, x: &Solution) -> f64 {
        let mut sum = 0.0;
        for (t, hilbert) in HILBERT.iter().enumerate() {
            let xt = x.unknowns(t);
            for (u, &weight) in hilbert.iter().enumerate() {
                let xu = x.unknowns(u);
                let cross_t: f64 = self.rhs[t].iter().zip(&xu).map(|(a, b)| a * b).sum();
                let cross_u: f64 = self.rhs[u].iter().zip(&xt).map(|(a, b)| a * b).sum();
                let form = quadratic(&xt, &system.gram, &xu);
                sum += weight * (self.flux[t][u] - cross_t - cross_u + form);
            }
        }
        self.duration * sum
    }

    /// `D int_0^1 x^T K y`, `K` a Gram of the declared powers.
    pub(super) fn declared_form(&self, gram: &[f64], x: &Solution) -> f64 {
        let mut sum = 0.0;
        for (t, hilbert) in HILBERT.iter().enumerate() {
            for (u, &weight) in hilbert.iter().enumerate() {
                sum += weight * quadratic(&x.declared[t], gram, &x.declared[u]);
            }
        }
        self.duration * sum
    }

    /// The dual alone, per power, against the declared powers `declared`.
    pub(super) fn dual_for(&self, system: &ModeSystem, declared: [[f64; PRIMAL]; 3]) -> Solution {
        let n = UNKNOWNS;
        let dual = std::array::from_fn(|t| {
            let b: Vec<f64> = (0..DUAL)
                .map(|i| {
                    let coupling: f64 = (0..PRIMAL)
                        .map(|j| system.gram[(PRIMAL + i) * n + j] * declared[t][j])
                        .sum();
                    self.rhs[t][PRIMAL + i] - coupling
                })
                .collect();
            let solved = system.dual.solve(&b);
            std::array::from_fn(|i| solved[i])
        });
        Solution { declared, dual }
    }

    /// The general least squares per power with the kinetic ridge `mu M`:
    /// `(S + mu M) Lambda_t = b_t - G_Lz G_zz^-1 b_t^z`, then the dual.
    pub(super) fn ridge(&self, system: &ModeSystem, factor: &Cholesky) -> Solution {
        let n = UNKNOWNS;
        let declared = std::array::from_fn(|t| {
            let projected = system.dual.solve(&self.rhs[t][PRIMAL..]);
            let b: Vec<f64> = (0..PRIMAL)
                .map(|i| {
                    let coupling: f64 = (0..DUAL)
                        .map(|l| system.gram[i * n + PRIMAL + l] * projected[l])
                        .sum();
                    self.rhs[t][i] - coupling
                })
                .collect();
            let solved = factor.solve(&b);
            std::array::from_fn(|i| solved[i])
        });
        self.dual_for(system, declared)
    }

    /// The general least squares with the kinetic ridge `mu M` toward fixed
    /// declared powers `toward`: `(S + mu M) Lambda_t = b_t - G_Lz G_zz^-1
    /// b_t^z + mu M toward_t`, then the dual. It minimises the declared
    /// charge plus `mu ||Lambda - toward||_M^2` power by power; at `toward =
    /// 0` it is `ridge`.
    pub(super) fn ridge_toward(
        &self,
        system: &ModeSystem,
        factor: &Cholesky,
        mu: f64,
        toward: &[[f64; PRIMAL]; 3],
    ) -> Solution {
        let n = UNKNOWNS;
        let declared = std::array::from_fn(|t| {
            let projected = system.dual.solve(&self.rhs[t][PRIMAL..]);
            let b: Vec<f64> = (0..PRIMAL)
                .map(|i| {
                    let coupling: f64 = (0..DUAL)
                        .map(|l| system.gram[i * n + PRIMAL + l] * projected[l])
                        .sum();
                    let pull: f64 = (0..PRIMAL)
                        .map(|j| system.mass[i * PRIMAL + j] * toward[t][j])
                        .sum();
                    self.rhs[t][i] - coupling + mu * pull
                })
                .collect();
            let solved = factor.solve(&b);
            std::array::from_fn(|i| solved[i])
        });
        self.dual_for(system, declared)
    }

    /// The floating price `D int ||Lambda||^2` of declared powers.
    pub(super) fn price_of(&self, system: &ModeSystem, declared: &[[f64; PRIMAL]; 3]) -> f64 {
        let x = Solution {
            declared: *declared,
            dual: [[0.0; DUAL]; 3],
        };
        self.duration * self.declared_form(&system.mass, &x)
    }

    /// The least squares restricted to node values `(c, 0, 0)`: powers
    /// `kappa c`, `kappa = (1, -4, 3)`, with the ridge `mu M`.
    pub(super) fn restricted(&self, system: &ModeSystem, factor: &Cholesky) -> Solution {
        let n = UNKNOWNS;
        let kappa = [1.0, -4.0, 3.0];
        let norm: f64 = (0..3)
            .map(|t| {
                (0..3)
                    .map(|u| HILBERT[t][u] * kappa[t] * kappa[u])
                    .sum::<f64>()
            })
            .sum();
        let mut b = vec![0.0; PRIMAL];
        for (t, hilbert) in HILBERT.iter().enumerate() {
            let omega: f64 = (0..3).map(|u| hilbert[u] * kappa[u]).sum();
            let projected = system.dual.solve(&self.rhs[t][PRIMAL..]);
            for (i, value) in b.iter_mut().enumerate() {
                let coupling: f64 = (0..DUAL)
                    .map(|l| system.gram[i * n + PRIMAL + l] * projected[l])
                    .sum();
                *value += omega * (self.rhs[t][i] - coupling);
            }
        }
        let solved = factor.solve(&b.iter().map(|v| v / norm).collect::<Vec<_>>());
        let declared = std::array::from_fn(|t| std::array::from_fn(|i| kappa[t] * solved[i]));
        self.dual_for(system, declared)
    }
}

/// `S + mu M`, factored.
pub(super) fn ridge_factor(system: &ModeSystem, mu: f64) -> Cholesky {
    let a: Vec<f64> = system
        .schur
        .iter()
        .zip(&system.mass)
        .map(|(s, m)| s + mu * m)
        .collect();
    Cholesky::new(&a, PRIMAL)
}

/// The direct candidate: `Lambda = (theta - 1/3)(theta - 1) M^-1 (S c_2 +
/// R eta_2 w)`, the stepper's own quadratic coefficient of its residual on
/// the T9 space, with the dual for it.
pub(super) fn direct(
    operator: &PiecewiseOperator,
    system: &ModeSystem,
    block: &Block,
    m: usize,
    parts: [bool; 2],
) -> Solution {
    let matrices = operator.matrices(m).unwrap();
    let (strain, restoring) = (matrices.strain(), matrices.restoring());
    let top = operator.top_w_trace();
    let mass = Cholesky::new(matrices.mass(), PRIMAL);
    let rhs: Vec<f64> = (0..PRIMAL)
        .map(|i| {
            let viscous: f64 = (0..PRIMAL)
                .map(|j| strain[i * PRIMAL + j] * block.state[2][j])
                .sum();
            let surface = restoring * block.height[2] * top[i];
            (if parts[0] { viscous } else { 0.0 }) + if parts[1] { surface } else { 0.0 }
        })
        .collect();
    let tilde = mass.solve(&rhs);
    let shape = [1.0 / 3.0, -4.0 / 3.0, 1.0];
    let declared = std::array::from_fn(|t| std::array::from_fn(|i| shape[t] * tilde[i]));
    block.dual_for(system, declared)
}

/// The words of declared powers of the modes `modes`, the others zero.
pub(super) fn declared_words(
    solutions: &[[Solution; 2]; MODES],
    modes: &[usize],
) -> DeclaredLoadWordsV1 {
    let mut out = DeclaredLoadWordsV1::ZERO;
    for &m in modes {
        for (p, solution) in solutions[m].iter().enumerate() {
            for i in 0..PRIMAL {
                let values = nodes(std::array::from_fn(|t| solution.declared[t][i]));
                for (node, value) in values.into_iter().enumerate() {
                    let words = if m == CROSSWIND {
                        &mut out.crosswind[node]
                    } else {
                        let position = SHARP_MODES.iter().position(|&k| k == m).unwrap();
                        &mut out.values[node][position]
                    };
                    words.poloidal[i][p] = value.to_bits();
                }
            }
        }
    }
    out
}

/// The proposer's dual with the poloidal words of `modes` replaced.
pub(super) fn dual_words(
    base: &DualNodeWords,
    solutions: &[[Solution; 2]; MODES],
    modes: &[usize],
) -> DualNodeWords {
    let mut out = base.clone();
    for &m in modes {
        for (p, solution) in solutions[m].iter().enumerate() {
            for j in 0..DUAL {
                let values = nodes(std::array::from_fn(|t| solution.dual[t][j]));
                for (node, value) in values.into_iter().enumerate() {
                    out.values[node][m].poloidal[j][p] = value.to_bits();
                }
            }
        }
    }
    out
}

/// The proposer's dual powers of block `(m, p)`, with no declared load.
pub(super) fn proposed(dual: &DualNodeWords, m: usize, p: usize) -> Solution {
    let mut out = Solution {
        declared: [[0.0; PRIMAL]; 3],
        dual: [[0.0; DUAL]; 3],
    };
    for j in 0..DUAL {
        let t = powers(std::array::from_fn(|node| {
            f(dual.values[node][m].poloidal[j][p])
        }));
        for (k, value) in t.into_iter().enumerate() {
            out.dual[k][j] = value;
        }
    }
    out
}

/// One cell's menu entry: per mode the floating declared charge and the
/// squared price `D int ||Lambda||_M^2` summed over phases.
#[derive(Clone, Copy, Default, Debug)]
pub(super) struct Entry {
    pub(super) charge: [f64; MODES],
    pub(super) price: [f64; MODES],
    pub(super) dissipation: [f64; MODES],
}

/// The menu of one cell: the plain entry and one per ridge, both for the
/// general and the restricted least squares.
pub(super) struct Menu {
    pub(super) plain: [f64; MODES],
    pub(super) general: Vec<Entry>,
    pub(super) restricted: Vec<Entry>,
    pub(super) direct: [Entry; 3],
}

/// The ridges of the menu.
pub(super) fn ridges() -> Vec<f64> {
    let mut out = vec![0.0];
    let mut mu = 1e-6;
    while mu < 1e9 {
        out.push(mu);
        mu *= 10f64.sqrt();
    }
    out
}

pub(super) struct Systems {
    pub(super) depth: Depth,
    pub(super) modes: Vec<ModeSystem>,
    pub(super) factors: Vec<Vec<Cholesky>>,
    pub(super) ridges: Vec<f64>,
}

pub(super) fn systems(packet: &PiecewiseCellWordsV1) -> Systems {
    let depth = depth();
    let modes: Vec<ModeSystem> = (0..MODES)
        .map(|m| ModeSystem::new(&depth, constants(packet, m)))
        .collect();
    let ridges = ridges();
    let factors = modes
        .iter()
        .map(|s| ridges.iter().map(|&mu| ridge_factor(s, mu)).collect())
        .collect();
    Systems {
        depth,
        modes,
        factors,
        ridges,
    }
}

fn entry_of(
    blocks: &[[Block; 2]],
    systems: &Systems,
    solve: impl Fn(&Block, usize) -> Solution,
    plain: &[f64; MODES],
    proposed_charge: &[[f64; 2]; MODES],
) -> Entry {
    let mut out = Entry::default();
    for m in 0..MODES {
        let system = &systems.modes[m];
        out.charge[m] = plain[m];
        for p in 0..2 {
            let x = solve(&blocks[m][p], m);
            out.charge[m] += blocks[m][p].charge(system, &x) - proposed_charge[m][p];
            // `(int ||lambda||)^2 <= D int ||lambda||^2`, Cauchy Schwarz.
            out.price[m] += blocks[m][p].duration * blocks[m][p].declared_form(&system.mass, &x);
            out.dissipation[m] += blocks[m][p].declared_form(&system.schur, &x);
        }
    }
    out
}

/// The floating menu of one cell, `plain` its exact per-mode charges.
pub(super) fn menu(
    operator: &PiecewiseOperator,
    systems: &Systems,
    solved: &Solved,
    plain: [f64; MODES],
) -> Menu {
    let blocks: Vec<[Block; 2]> = (0..MODES)
        .map(|m| {
            std::array::from_fn(|p| block(&systems.depth, &systems.modes[m], &solved.packet, m, p))
        })
        .collect();
    let proposed_charge: [[f64; 2]; MODES] = std::array::from_fn(|m| {
        std::array::from_fn(|p| {
            blocks[m][p].charge(&systems.modes[m], &proposed(&solved.dual, m, p))
        })
    });
    let general = (0..systems.ridges.len())
        .map(|r| {
            entry_of(
                &blocks,
                systems,
                |b, m| b.ridge(&systems.modes[m], &systems.factors[m][r]),
                &plain,
                &proposed_charge,
            )
        })
        .collect();
    let restricted = (0..systems.ridges.len())
        .map(|r| {
            entry_of(
                &blocks,
                systems,
                |b, m| b.restricted(&systems.modes[m], &systems.factors[m][r]),
                &plain,
                &proposed_charge,
            )
        })
        .collect();
    let direct = [[true, true], [true, false], [false, true]].map(|parts| {
        entry_of(
            &blocks,
            systems,
            |b, m| direct(operator, &systems.modes[m], b, m, parts),
            &plain,
            &proposed_charge,
        )
    });
    Menu {
        plain,
        general,
        restricted,
        direct,
    }
}

/// The solutions of one cell at ridge index `r` of the general least
/// squares.
pub(super) fn solutions(systems: &Systems, solved: &Solved, r: usize) -> [[Solution; 2]; MODES] {
    std::array::from_fn(|m| {
        std::array::from_fn(|p| {
            let b = block(&systems.depth, &systems.modes[m], &solved.packet, m, p);
            b.ridge(&systems.modes[m], &systems.factors[m][r])
        })
    })
}

/// The radius recursion with zero allowance and no traction: `R' = sqrt(R^2
/// + I/2) + sqrt(D K/2) + sqrt(sum_m Z_m^2 / 2)`, `Z_m^2` the squared price
/// of mode `m` over the modes in `declaring`.
fn step(r: f64, charge: f64, kinematic: f64, price: f64) -> f64 {
    (r * r + charge / 2.0).sqrt() + (kinematic / 2.0).sqrt() + (price / 2.0).sqrt()
}

/// Greedy per cell over a menu: the choice that minimises the next radius
/// minimises the last (every step is monotone in its prior).
fn greedy(prior: f64, options: &[(f64, f64)], kinematic: f64) -> (usize, f64) {
    let mut best = (0, f64::INFINITY);
    for (k, &(charge, price)) in options.iter().enumerate() {
        let next = step(prior, charge, kinematic, price);
        if next < best.1 {
            best = (k, next);
        }
    }
    best
}

fn options(menu: &Menu, entries: &[Entry], declaring: &[usize]) -> Vec<(f64, f64)> {
    let mut out = vec![(menu.plain.iter().sum(), 0.0)];
    for e in entries {
        let charge: f64 = (0..MODES)
            .map(|m| {
                if declaring.contains(&m) {
                    e.charge[m]
                } else {
                    menu.plain[m]
                }
            })
            .sum();
        let price: f64 = declaring.iter().map(|&m| e.price[m]).sum();
        out.push((charge, price));
    }
    out
}

struct Chain {
    radius: f64,
    charge_roots: f64,
    charge_sum: f64,
    price_roots: f64,
    choices: Vec<usize>,
}

fn chain(menus: &[Menu], dk: &[f64], entries: fn(&Menu) -> &[Entry], declaring: &[usize]) -> Chain {
    let mut out = Chain {
        radius: 0.0,
        charge_roots: 0.0,
        charge_sum: 0.0,
        price_roots: 0.0,
        choices: Vec::new(),
    };
    for (n, menu) in menus.iter().enumerate() {
        let options = options(menu, entries(menu), declaring);
        let (k, next) = greedy(out.radius, &options, dk[n]);
        out.radius = next;
        out.charge_roots += (options[k].0 / 2.0).sqrt();
        out.charge_sum += options[k].0 / 2.0;
        out.price_roots += (options[k].1 / 2.0).sqrt();
        out.choices.push(k);
    }
    out
}

/// One fixed ridge index for every cell.
fn fixed(menus: &[Menu], dk: &[f64], declaring: &[usize], r: usize) -> Chain {
    let mut out = Chain {
        radius: 0.0,
        charge_roots: 0.0,
        charge_sum: 0.0,
        price_roots: 0.0,
        choices: Vec::new(),
    };
    for (n, menu) in menus.iter().enumerate() {
        let options = options(menu, &menu.general, declaring);
        let (charge, price) = options[r + 1];
        out.radius = step(out.radius, charge, dk[n], price);
        out.charge_roots += (charge / 2.0).sqrt();
        out.charge_sum += charge / 2.0;
        out.price_roots += (price / 2.0).sqrt();
        out.choices.push(r + 1);
    }
    out
}

/// Exact checks of the chosen words of every cell: the declared charge of
/// the kernel on the rounded words with the re-proposed dual.
fn exact_declared(cells: &[Solved], systems: &Systems, choices: &[usize]) -> Vec<[f64; MODES]> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    let jobs: Vec<(usize, &Solved)> = cells.iter().enumerate().collect();
    std::thread::scope(|s| {
        let handles: Vec<_> = jobs
            .chunks(jobs.len().div_ceil(threads))
            .map(|part| {
                std::thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn_scoped(s, move || {
                        part.iter()
                            .map(|&(n, solved)| {
                                if choices[n] == 0 {
                                    return None;
                                }
                                let sol = solutions(systems, solved, choices[n] - 1);
                                let declared = declared_words(&sol, &[0, 1, 2]);
                                let dual = dual_words(&solved.dual, &sol, &[0, 1, 2]);
                                let charge =
                                    evaluate_declared_charge(&solved.packet, &dual, &declared)
                                        .unwrap();
                                Some(charge.modes().each_ref().map(|m| ratio_to_f64(&ratio(m))))
                            })
                            .collect::<Vec<_>>()
                    })
                    .unwrap()
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .zip(cells)
            .map(|(value, solved)| {
                value.unwrap_or_else(|| {
                    let charge = evaluate_declared_charge(
                        &solved.packet,
                        &solved.dual,
                        &DeclaredLoadWordsV1::ZERO,
                    )
                    .unwrap();
                    charge.modes().each_ref().map(|m| ratio_to_f64(&ratio(m)))
                })
            })
            .collect()
    })
}

fn plain_modes(cells: &[Solved]) -> Vec<[f64; MODES]> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    std::thread::scope(|s| {
        let handles: Vec<_> = cells
            .chunks(cells.len().div_ceil(threads))
            .map(|part| {
                std::thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn_scoped(s, move || {
                        part.iter()
                            .map(|solved| {
                                let charge = evaluate_declared_charge(
                                    &solved.packet,
                                    &solved.dual,
                                    &DeclaredLoadWordsV1::ZERO,
                                )
                                .unwrap();
                                charge.modes().each_ref().map(|m| ratio_to_f64(&ratio(m)))
                            })
                            .collect::<Vec<_>>()
                    })
                    .unwrap()
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    })
}

/// The floating LS with no declared load reproduces the proposer's dual:
/// its charge is at most, and within a millionth of, the proposer's.
#[test]
fn the_floating_least_squares_reproduces_the_proposed_dual() {
    large(reproduce);
}

fn reproduce() {
    let cells = water(DURATION, 4);
    let systems = systems(&cells[0].packet);
    for solved in &cells {
        for m in 0..MODES {
            for p in 0..2 {
                let b = block(&systems.depth, &systems.modes[m], &solved.packet, m, p);
                let ours = b.dual_for(&systems.modes[m], [[0.0; PRIMAL]; 3]);
                let theirs = proposed(&solved.dual, m, p);
                let (a, c) = (
                    b.charge(&systems.modes[m], &ours),
                    b.charge(&systems.modes[m], &theirs),
                );
                assert!(
                    a <= c * (1.0 + 1e-9) && a >= c * (1.0 - 1e-6),
                    "{m} {p}: {a:e} {c:e}"
                );
            }
        }
        let plain = plain_modes(std::slice::from_ref(solved))[0];
        let float: [f64; MODES] = std::array::from_fn(|m| {
            (0..2)
                .map(|p| {
                    float_block(
                        &solved.packet,
                        &solved.dual,
                        &empty(super::port::BENCHMARK, 1.0),
                        m,
                        p,
                    )
                })
                .sum()
        });
        for m in 0..MODES {
            assert!((plain[m] - float[m]).abs() <= 1e-9 * plain[m]);
        }
    }
}

/// What declaring the defect does to the radius over the 8 s benchmark
/// history at radius cells of 1/8 to 1/256 s (or `DEFECT_REFINEMENTS`), with
/// no wind and growth word one, in floats on the exact plain charges: per
/// refinement the plain recursion; the declared one on the along-wind modes
/// and on every mode, greedy per cell over the ridges, at fixed ridges, and
/// for the direct candidate `M^-1` of the quadratic coefficient of the
/// residual, whole and split into its viscous and restoring parts; the
/// fraction of the along-wind charge left at ridge zero and the ratio of the
/// dissipation-dual to the kinetic norm of the declared load; and the exact
/// declared charge of the greedy words of every mode.
#[test]
#[ignore = "measurement; run in release"]
fn declared_defect_measurement_over_eight_seconds() {
    large(measurement);
}

fn measurement() {
    let started = Instant::now();
    let operator = benchmark_operator();
    let per_list: Vec<usize> = std::env::var("DEFECT_REFINEMENTS")
        .map(|v| v.split(',').map(|x| x.parse().unwrap()).collect())
        .unwrap_or_else(|_| vec![1, 4, 16, 32]);
    for per in per_list {
        let duration = DURATION / per as f64;
        let steps = CELLS * per;
        let clock = Instant::now();
        let cells = water(duration, steps);
        let plain_charges: Vec<Charges> = cells.iter().map(charges).collect();
        let plain = plain_modes(&cells);
        let systems = systems(&cells[0].packet);
        let menus: Vec<Menu> = cells
            .iter()
            .zip(&plain)
            .map(|(solved, p)| menu(&operator, &systems, solved, *p))
            .collect();
        let dk: Vec<f64> = plain_charges
            .iter()
            .map(|c| ratio_to_f64(&(&c.duration * &c.kinematic)))
            .collect();
        let largest = plain_charges
            .iter()
            .map(|c| ratio_to_f64(&c.energy).sqrt())
            .fold(0.0, f64::max);
        let label = format!("1/{} s", 8 * per);
        let base: Vec<f64> = plain.iter().map(|p| p.iter().sum()).collect();
        let mut r = 0.0;
        for n in 0..steps {
            r = step(r, base[n], dk[n], 0.0);
        }
        let roots: f64 = base.iter().map(|i| (i / 2.0).sqrt()).sum();
        let quadrature = (base.iter().sum::<f64>() / 2.0).sqrt();
        let kin: f64 = dk.iter().map(|x| (x / 2.0).sqrt()).sum();
        let per_mode: [f64; MODES] =
            std::array::from_fn(|m| plain.iter().map(|p| p[m]).sum::<f64>());
        eprintln!(
            "{label}: plain: sum sqrt(I/2) {roots:.4e}, sqrt(sum I/2) {quadrature:.4e}, sum sqrt(DK/2) {kin:.4e}, R_N {r:.4e} = {:.4e} largest; sum I per mode {:.3e} {:.3e} {:.3e}",
            r / largest,
            per_mode[0],
            per_mode[1],
            per_mode[2]
        );
        for (name, declaring) in [
            ("along-wind", &SHARP_MODES[..]),
            ("all modes", &[0, 1, 2][..]),
        ] {
            for (kind, entries) in [
                (
                    "general",
                    (|m: &Menu| &m.general[..]) as fn(&Menu) -> &[Entry],
                ),
                ("restricted", |m: &Menu| &m.restricted[..]),
            ] {
                let c = chain(&menus, &dk, entries, declaring);
                let chosen: Vec<usize> = c.choices.clone();
                let used = chosen.iter().filter(|&&k| k > 0).count();
                eprintln!(
                    "{label}: declared {name}, {kind}, greedy: sum sqrt(I/2) {:.4e}, sqrt(sum I/2) {:.4e}, sum price {:.4e}, R_N {:.4e} = {:.4e} largest ({:.2} x lower), {used} of {steps} cells declare",
                    c.charge_roots,
                    c.charge_sum.sqrt(),
                    c.price_roots,
                    c.radius,
                    c.radius / largest,
                    r / c.radius
                );
            }
            for (k, mu) in systems.ridges.iter().enumerate().step_by(6) {
                let c = fixed(&menus, &dk, declaring, k);
                eprintln!(
                    "{label}: declared {name}, ridge {mu:.1e}: sqrt(sum I/2) {:.4e}, sum price {:.4e}, R_N {:.4e} = {:.4e} largest",
                    c.charge_sum.sqrt(),
                    c.price_roots,
                    c.radius,
                    c.radius / largest
                );
            }
        }
        for (d, name) in ["full", "viscous only", "restoring only"]
            .iter()
            .enumerate()
        {
            let charge: f64 = menus
                .iter()
                .map(|m| {
                    SHARP_MODES
                        .iter()
                        .map(|&k| m.direct[d].charge[k])
                        .sum::<f64>()
                        + m.plain[1]
                })
                .sum();
            let price: f64 = menus
                .iter()
                .map(|m| {
                    (SHARP_MODES
                        .iter()
                        .map(|&k| m.direct[d].price[k])
                        .sum::<f64>()
                        / 2.0)
                        .sqrt()
                })
                .sum();
            let mut rr = 0.0;
            for (n, m) in menus.iter().enumerate() {
                let i = SHARP_MODES
                    .iter()
                    .map(|&k| m.direct[d].charge[k])
                    .sum::<f64>()
                    + m.plain[1];
                let z = SHARP_MODES
                    .iter()
                    .map(|&k| m.direct[d].price[k])
                    .sum::<f64>();
                rr = step(rr, i, dk[n], z);
            }
            eprintln!(
                "{label}: direct {name}: sqrt(sum I/2) {:.4e}, sum price {price:.4e}, R_N {rr:.4e} = {:.4e} largest",
                (charge / 2.0).sqrt(),
                rr / largest
            );
        }
        // Ratios at ridge zero of the general least squares, along-wind.
        let mut kinetic = 0.0;
        let mut dissipation = 0.0;
        let mut removed = 0.0;
        let mut total = 0.0;
        for m in &menus {
            for &k in &SHARP_MODES {
                kinetic += m.general[0].price[k];
                dissipation += m.general[0].dissipation[k];
                removed += m.plain[k] - m.general[0].charge[k];
                total += m.plain[k];
            }
        }
        eprintln!(
            "{label}: ridge 0 along-wind: left {:.3e} of I, dissipation-dual / kinetic norm of the declared load {:.4e} s^1/2",
            1.0 - removed / total,
            (dissipation / kinetic).sqrt()
        );
        // Exact charge of the greedy general choice on every mode, with the
        // floating price.
        let c = chain(&menus, &dk, |m| &m.general[..], &[0, 1, 2]);
        let exact = exact_declared(&cells, &systems, &c.choices);
        let mut re = 0.0;
        let mut worst: f64 = 0.0;
        for (n, menu) in menus.iter().enumerate() {
            let k = c.choices[n];
            let entry = if k == 0 {
                None
            } else {
                Some(&menu.general[k - 1])
            };
            let price: f64 = entry.map_or(0.0, |e| e.price.iter().sum());
            let i: f64 = exact[n].iter().sum();
            if let Some(e) = entry {
                let float: f64 = e.charge.iter().sum();
                worst = worst.max(((i - float) / i).abs());
            }
            re = step(re, i, dk[n], price);
        }
        eprintln!(
            "{label}: exact declared charge on the greedy words: R_N {re:.4e} = {:.4e} largest ({:.2} x lower than plain); worst relative float-exact charge gap {worst:.2e}; {:.1?}",
            re / largest,
            r / re,
            clock.elapsed()
        );
    }
    eprintln!("total {:?}", started.elapsed());
}

/// Lean `D * declaredKinetic c m (words m)`, transcribed: `D^2 sum_p rho h
/// (T(W, W) + T(Lambda, Lambda) / Q)` by exact monomial moments.
fn price_oracle(packet: &PiecewiseCellWordsV1, declared: &DeclaredLoadWordsV1, m: usize) -> Q {
    let [h, rho, _, _, _, k0] = packet.parameters.map(word);
    let d = word(packet.duration);
    let [nx, ny] = WAVES[m].map(|v| q(i64::from(v)));
    let big_q = &k0 * &k0 * (&nx * &nx + &ny * &ny) * &h * &h;
    let words = super::declared::carrier(declared);
    let mut sum = q(0);
    for p in 0..2 {
        let mut prefix: [Q; 3] = std::array::from_fn(|_| q(0));
        for e in 0..9 {
            let width = exact_width(e);
            let v = oracle_field(&words, &DualNodeWords::ZERO, [m, p], e, [false, false]);
            let w = space_integral(&v, &width, &prefix);
            prefix = space_top(&w);
            sum += &width * (tensor_square(&w) + tensor_square(&v) / &big_q);
        }
    }
    &d * &d * &rho * &h * sum
}

/// One cell's declared words of every mode and its re-proposed dual, with
/// the exact declared charge and price.
pub(super) struct Declared {
    pub(super) declared: DeclaredLoadWordsV1,
    pub(super) dual: DualNodeWords,
    pub(super) charge: DeclaredCellCharge,
    pub(super) price: DeclaredPrice,
}

/// The proposer's words of `solved` at ridge index `r` of the general least
/// squares, `None` for no declared load.
pub(super) fn declare(systems: &Systems, solved: &Solved, r: Option<usize>) -> Declared {
    let (declared, dual) = match r {
        Some(r) => {
            let sol = solutions(systems, solved, r);
            (
                declared_words(&sol, &[0, 1, 2]),
                dual_words(&solved.dual, &sol, &[0, 1, 2]),
            )
        }
        None => (DeclaredLoadWordsV1::ZERO, solved.dual.clone()),
    };
    let charge = evaluate_declared_charge(&solved.packet, &dual, &declared).unwrap();
    let price = evaluate_declared_price(&solved.packet, &declared).unwrap();
    Declared {
        declared,
        dual,
        charge,
        price,
    }
}

/// `price` of every mode, as the least words of its roots.
pub(super) fn price_roots(price: &DeclaredPrice) -> [RadiusWordsV1; MODES] {
    price.modes().each_ref().map(|m| upper_root(&ratio(m)))
}

/// The exact price against the transcription of Lean `declaredKinetic`, on
/// dyadic words of every mode at a synthetic medium and on the proposer's
/// words of a stepper cell, where it also matches the proposer's floating
/// price; zero words price zero; the admission refuses as the charge's.
#[test]
fn declared_price_matches_the_rational_transcription_of_lean() {
    large(price_cases);
}

fn price_cases() {
    let synthetic = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    let dyadic = super::declared::declared_words(5, 1);
    let cells = water(DURATION, 2);
    let solved = &cells[1];
    let systems = systems(&solved.packet);
    let sol = solutions(&systems, solved, 0);
    let proposed = declared_words(&sol, &[0, 1, 2]);
    for (packet, declared) in [(&synthetic, &dyadic), (&solved.packet, &proposed)] {
        let started = Instant::now();
        let price = evaluate_declared_price(packet, declared).unwrap();
        let elapsed = started.elapsed();
        for m in 0..MODES {
            let exact = ratio(&price.modes()[m]);
            assert_eq!(exact, price_oracle(packet, declared, m), "mode {m}");
            assert!(exact > q(0), "mode {m}");
        }
        eprintln!(
            "price: {elapsed:.2?}, bits {}, F {}",
            price.statistics().maximum_intermediate_bits,
            price.statistics().fractional_bits
        );
    }
    let price = evaluate_declared_price(&solved.packet, &proposed).unwrap();
    for (m, solutions) in sol.iter().enumerate() {
        let float: f64 = (0..2)
            .map(|p| {
                let b = block(&systems.depth, &systems.modes[m], &solved.packet, m, p);
                b.duration * b.declared_form(&systems.modes[m].mass, &solutions[p])
            })
            .sum();
        let exact = ratio_to_f64(&ratio(&price.modes()[m]));
        assert!(
            (exact - float).abs() <= 1e-6 * exact,
            "mode {m}: {exact:e} {float:e}"
        );
    }
    let zero = evaluate_declared_price(&solved.packet, &DeclaredLoadWordsV1::ZERO).unwrap();
    assert!(zero.modes().iter().all(|m| ratio(m) == q(0)));
    let mut nan = proposed.clone();
    nan.crosswind[2].poloidal[11][0] = f64::NAN.to_bits();
    assert!(matches!(
        evaluate_declared_price(&solved.packet, &nan),
        Err(ChargeRefusal::Nonfinite)
    ));
    let mut fine = proposed.clone();
    fine.values[1][1].poloidal[2][1] = 5e-324_f64.to_bits();
    assert!(matches!(
        evaluate_declared_price(&solved.packet, &fine),
        Err(ChargeRefusal::InputCapacity)
    ));
    let mut swapped = solved.packet.clone();
    swapped.integer_waves.swap(0, 2);
    assert!(matches!(
        evaluate_declared_price(&swapped, &proposed),
        Err(ChargeRefusal::Descriptor)
    ));
    let mut instant = solved.packet.clone();
    instant.duration = 0;
    assert!(matches!(
        evaluate_declared_price(&instant, &proposed),
        Err(ChargeRefusal::Nonpositive)
    ));
}

/// The checked remainder, the crosswind row and the step's quadrature of the
/// declared defect at the first stepper cell of 1/8 s: each new refusal
/// once, the zero-word cases, and the assumed route unchanged.
#[test]
fn declared_defect_rows_refuse_each_failing_check() {
    large(defect_controls);
}

fn defect_controls() {
    use super::declared_step::{allowance_candidates, entry, quiet, step_candidates};
    use super::port_allowance::below;
    use super::sharp::raised;
    use super::sharp_radius::{WATER, history};
    use DeclaredAllowanceRefusal as A;
    let history = history();
    let prior = entry(&history);
    let solved = &WATER[0];
    let packet = &solved.packet;
    let systems = systems(packet);
    let cell = declare(&systems, solved, Some(0));
    let roots = price_roots(&cell.price);
    let rho = [roots[0], roots[2]];
    assert!(roots.iter().all(|w| w.significand != 0));
    let checked =
        ProjectionRemainderPremise::checked_without_surrogate(0, packet, &cell.declared, rho)
            .unwrap();
    assert_eq!(checked.route(), RemainderRoute::WithoutSurrogate);
    // The remainder rows.
    for (k, mode) in SHARP_MODES.into_iter().enumerate() {
        let mut low = rho;
        low[k] = below(low[k]);
        assert!(matches!(
            ProjectionRemainderPremise::checked_without_surrogate(0, packet, &cell.declared, low),
            Err(A::RemainderPrice { mode: m }) if m == mode
        ));
    }
    assert!(matches!(
        ProjectionRemainderPremise::checked_without_surrogate(
            0,
            packet,
            &DeclaredLoadWordsV1::ZERO,
            rho
        ),
        Err(A::Allowance(DriftAllowanceRefusal::Radius(
            RadiusRefusal::NonzeroForZero
        )))
    ));
    let zero = ProjectionRemainderPremise::checked_without_surrogate(
        0,
        packet,
        &DeclaredLoadWordsV1::ZERO,
        [RadiusWordsV1::ZERO; 2],
    );
    assert!(zero.is_ok());
    let mut nan = cell.declared.clone();
    nan.values[0][1].poloidal[3][0] = f64::NAN.to_bits();
    assert!(matches!(
        ProjectionRemainderPremise::checked_without_surrogate(0, packet, &nan, rho),
        Err(A::Price(ChargeRefusal::Nonfinite))
    ));
    let odd = RadiusWordsV1 {
        significand: 3,
        exponent: 0,
    };
    assert!(matches!(
        ProjectionRemainderPremise::checked_without_surrogate(
            0,
            packet,
            &cell.declared,
            [odd, rho[1]]
        ),
        Err(A::Allowance(DriftAllowanceRefusal::Radius(
            RadiusRefusal::Noncanonical
        )))
    ));
    // The allowance: the crosswind row, and the binding of a checked
    // remainder to its packet.
    let words = quiet();
    let candidates = allowance_candidates(packet, &words, rho, roots[1]);
    let allowed = |remainder: &ProjectionRemainderPremise,
                   declared: &DeclaredLoadWordsV1,
                   candidates: &DeclaredAllowanceCandidatesV1| {
        evaluate_declared_allowance(&history, 0, packet, declared, &words, remainder, candidates)
    };
    let allowance = allowed(&checked, &cell.declared, &candidates).unwrap();
    assert_eq!(allowance.route(), RemainderRoute::WithoutSurrogate);
    assert_eq!(allowance.crosswind(), roots[1]);
    assert_eq!(allowance.traction(), [RadiusWordsV1::ZERO; 2]);
    assert_eq!(allowance.mismatch(), rho);
    let mut low = candidates;
    low.crosswind = below(low.crosswind);
    assert!(matches!(
        allowed(&checked, &cell.declared, &low),
        Err(A::CrosswindMismatch)
    ));
    let mut along = cell.declared.clone();
    along.crosswind = DeclaredLoadWordsV1::ZERO.crosswind;
    let along_remainder =
        ProjectionRemainderPremise::checked_without_surrogate(0, packet, &along, rho).unwrap();
    assert!(matches!(
        allowed(&along_remainder, &along, &candidates),
        Err(A::Allowance(DriftAllowanceRefusal::Radius(
            RadiusRefusal::NonzeroForZero
        )))
    ));
    let mut quiet_crosswind = candidates;
    quiet_crosswind.crosswind = RadiusWordsV1::ZERO;
    assert!(allowed(&along_remainder, &along, &quiet_crosswind).is_ok());
    for changed in [0, 1] {
        let mut other = packet.clone();
        if changed == 0 {
            other.duration = raised(other.duration);
        } else {
            other.parameters[2] = raised(other.parameters[2]);
        }
        let r = price_roots(&evaluate_declared_price(&other, &cell.declared).unwrap());
        let theirs = ProjectionRemainderPremise::checked_without_surrogate(
            0,
            &other,
            &cell.declared,
            [r[0], r[2]],
        )
        .unwrap();
        assert!(matches!(
            allowed(&theirs, &cell.declared, &candidates),
            Err(A::RemainderPacket)
        ));
    }
    let mut other = cell.declared.clone();
    other.crosswind[1].poloidal[2][0] += 1;
    assert!(matches!(
        allowed(&checked, &other, &candidates),
        Err(A::Declaration)
    ));
    let assumed =
        ProjectionRemainderPremise::assumed(0, packet.start, &cell.declared, rho).unwrap();
    assert_eq!(assumed.route(), RemainderRoute::Assumed);
    let held = allowed(&assumed, &cell.declared, &candidates).unwrap();
    assert_eq!(held.route(), RemainderRoute::Assumed);
    // The step: the mismatch quadrature holds the crosswind word.
    let step = step_candidates(prior.words(), packet, &cell.charge, &allowance);
    let next = evaluate_declared_step(
        &prior,
        packet,
        &cell.dual,
        &cell.declared,
        &allowance,
        &step,
    );
    assert!(next.is_ok());
    let mut short = step;
    let along_only = (value_of(rho[0]).pow(2) + value_of(rho[1]).pow(2)) / q(2);
    short.mismatch_root = upper_root(&along_only);
    assert!(
        short.mismatch_root.significand < step.mismatch_root.significand
            || short.mismatch_root.exponent < step.mismatch_root.exponent
    );
    assert!(matches!(
        evaluate_declared_step(
            &prior,
            packet,
            &cell.dual,
            &cell.declared,
            &allowance,
            &short
        ),
        Err(DeclaredStepRefusal::InsufficientMismatchRoot { step: 0 })
    ));
}

fn value_of(w: RadiusWordsV1) -> Q {
    super::port::exact(w)
}

/// `f` of every item on up to eight threads of 8 MiB, in order.
pub(super) fn parallel<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    let f = &f;
    std::thread::scope(|s| {
        let handles: Vec<_> = items
            .chunks(items.len().div_ceil(threads).max(1))
            .map(|part| {
                std::thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn_scoped(s, move || part.iter().map(f).collect::<Vec<R>>())
                    .unwrap()
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    })
}

/// The floating general entries of one cell at every ridge.
fn general_entries(systems: &Systems, solved: &Solved, plain: [f64; MODES]) -> Menu {
    let blocks: Vec<[Block; 2]> = (0..MODES)
        .map(|m| {
            std::array::from_fn(|p| block(&systems.depth, &systems.modes[m], &solved.packet, m, p))
        })
        .collect();
    let proposed_charge: [[f64; 2]; MODES] = std::array::from_fn(|m| {
        std::array::from_fn(|p| {
            blocks[m][p].charge(&systems.modes[m], &proposed(&solved.dual, m, p))
        })
    });
    let general = (0..systems.ridges.len())
        .map(|r| {
            entry_of(
                &blocks,
                systems,
                |b, m| b.ridge(&systems.modes[m], &systems.factors[m][r]),
                &plain,
                &proposed_charge,
            )
        })
        .collect();
    Menu {
        plain,
        general,
        restricted: Vec::new(),
        direct: [Entry::default(); 3],
    }
}

/// The declared words of every cell: per cell the ridge of the general least
/// squares that the greedy floating recursion with no wind takes (or no
/// declaration), with the exact charge and price of its words.
pub(super) fn declared_history(cells: &[Solved]) -> Vec<Declared> {
    let systems = systems(&cells[0].packet);
    let plain = parallel(cells, |solved| {
        let charge =
            evaluate_declared_charge(&solved.packet, &solved.dual, &DeclaredLoadWordsV1::ZERO)
                .unwrap();
        let modes = charge.modes().each_ref().map(|m| ratio_to_f64(&ratio(m)));
        let dk = f(solved.packet.duration) * ratio_to_f64(&ratio(charge.kinematic()));
        (modes, dk)
    });
    let indexed: Vec<(usize, &Solved)> = cells.iter().enumerate().collect();
    let menus = parallel(&indexed, |&(n, solved)| {
        general_entries(&systems, solved, plain[n].0)
    });
    let dk: Vec<f64> = plain.iter().map(|p| p.1).collect();
    let choices = chain(&menus, &dk, |m| &m.general[..], &[0, 1, 2]).choices;
    parallel(&indexed, |&(n, solved)| {
        declare(&systems, solved, choices[n].checked_sub(1))
    })
}

/// One declared-defect chain: the radius and its readout, the growth word,
/// the summed roots `S`, `Za`, `Ta`, `B` of the steps, and the kernel's wall
/// time over the allowance and step calls.
pub(super) struct DefectChain {
    pub(super) radius: RadiusWordsV1,
    pub(super) height: f64,
    pub(super) growth: f64,
    pub(super) sums: [f64; 4],
    pub(super) elapsed: std::time::Duration,
}

/// The layer words of the true profile of `model` on the sharp cell at
/// `position`: the difference of the zero surrogate.
fn truth(
    history: &SharpHistoryAssessment,
    model: &super::sharp_support::Model,
    position: usize,
) -> [DeclaredLayer<'static>; 2] {
    use super::sharp_allowance::{NODE, layer_words};
    let cell = *history.cell(position).unwrap().words();
    std::array::from_fn(|i| {
        let full = layer_words(model, i, &cell, NODE);
        DeclaredLayer {
            difference: DriftLayer::Assumed(full),
            surface: full.surface,
        }
    })
}

/// The declared-defect chain over `cells` from the exact start, with the
/// checked remainder of no surrogate and the layer words `words` of the
/// true profile per sharp cell.
pub(super) fn defect_chain(
    history: &SharpHistoryAssessment,
    cells: &[Solved],
    declared: &[Declared],
    words: &dyn Fn(usize) -> [DeclaredLayer<'static>; 2],
) -> DefectChain {
    use super::declared_step::{allowance_candidates, entry, step_candidates};
    use super::port::{approximate, upper};
    let mut radius = entry(history);
    let mut sums = [0.0; 4];
    let mut elapsed = std::time::Duration::ZERO;
    for (solved, d) in cells.iter().zip(declared) {
        let position = radius.cell();
        let packet = &solved.packet;
        let layer = words(position);
        let roots = price_roots(&d.price);
        let rho = [roots[0], roots[2]];
        let candidates = allowance_candidates(packet, &layer, rho, roots[1]);
        let started = Instant::now();
        let remainder = ProjectionRemainderPremise::checked_without_surrogate(
            position,
            packet,
            &d.declared,
            rho,
        )
        .unwrap();
        let allowance = evaluate_declared_allowance(
            history,
            position,
            packet,
            &d.declared,
            &layer,
            &remainder,
            &candidates,
        )
        .unwrap();
        elapsed += started.elapsed();
        let step = step_candidates(radius.words(), packet, &d.charge, &allowance);
        sums[0] += approximate(step.charge_root);
        sums[1] += approximate(step.mismatch_root);
        sums[2] += approximate(step.traction_root);
        sums[3] += approximate(step.kinematic_root);
        let started = Instant::now();
        radius = evaluate_declared_step(&radius, packet, &d.dual, &d.declared, &allowance, &step)
            .unwrap();
        elapsed += started.elapsed();
    }
    assert_eq!(radius.cell(), history.cells());
    let target = word(history.growth()) * value_of(radius.words());
    let read = evaluate_declared_readout(&radius, upper(&target, ratio_to_f64(&target))).unwrap();
    DefectChain {
        radius: radius.words(),
        height: approximate(read.words()),
        growth: f(history.growth()),
        sums,
        elapsed,
    }
}

/// The declared defect over the four sharp cells of 1/8 s at 10 m/s, one
/// stepper cell each: with no wind and with the true profile's layer words,
/// every step admits its checked remainder, crosswind word and rows, and the
/// radius with no wind is far below the landed radius with zero allowance.
#[test]
fn declared_defect_chains_through_four_sharp_cells() {
    large(four_cells);
}

fn four_cells() {
    use super::port::approximate;
    use super::sharp_radius::{CHARGES, WATER, chain as landed, history};
    use super::sharp_support::MODEL_10;
    let history = history();
    let declared = declared_history(&WATER);
    let quiet = defect_chain(&history, &WATER, &declared, &|_| {
        super::declared_step::quiet()
    });
    let windy = defect_chain(&history, &WATER, &declared, &|position| {
        truth(&history, &MODEL_10, position)
    });
    let zero = landed(&history, &WATER, &CHARGES, &[RadiusWordsV1::ZERO; 4]);
    let base = approximate(zero[4].words());
    let (r0, r1) = (approximate(quiet.radius), approximate(windy.radius));
    eprintln!(
        "four sharp cells: landed zero-allowance R_4 {base:.4e}; declared defect R_4 {r0:.4e} ({:.1} x lower), with the 10 m/s profile {r1:.4e}; sums S {:.3e}, Za {:.3e}, Ta {:.3e}, B {:.3e}",
        base / r0,
        windy.sums[0],
        windy.sums[1],
        windy.sums[2],
        windy.sums[3]
    );
    assert!(r0 * 10.0 < base);
    assert!(r1 > r0);
    assert_eq!(quiet.sums[2], 0.0);
}

/// The declared defect end to end over 8 s inside the 64 sharp cells of 1/8
/// s at 10 and 5 m/s, at radius cells of 1/32, 1/128 and 1/256 s (or the
/// steps per sharp cell in `DEFECT_REFINEMENTS`): per refinement the
/// stepper's history, the proposer's declared words and re-proposed duals,
/// and per wind two chains with checked remainders, one with no wind (layer
/// words zero) and one with the true profile's layer words. Printed per
/// chain: `G`, `R_N` and `G R_N` against the reference's largest joint root,
/// the summed roots `S`, `Za`, `Ta`, `B`, and the kernel's wall time per
/// step; per refinement the preparation time.
#[test]
#[ignore = "four declared-defect chains of 256 to 2048 steps per refinement, about sixteen minutes; run in release"]
fn declared_defect_over_eight_seconds_at_ten_and_five_meters_per_second() {
    large(eight_seconds);
}

fn eight_seconds() {
    use super::sharp_history::{MODEL_5, joint_sum, reserve, words_above};
    use super::sharp_support::{MODEL_10, Searched, search};
    let started = Instant::now();
    let models = [&*MODEL_10, &*MODEL_5];
    let searched: [Vec<Searched>; 2] = models.map(|m| (0..CELLS).map(|c| search(m, c)).collect());
    let assessed: [[SharpCellAssessment; CELLS]; 2] =
        std::array::from_fn(|w| std::array::from_fn(|c| searched[w][c].assessment));
    let histories: [SharpHistoryAssessment; 2] = std::array::from_fn(|w| {
        let candidates = words_above(&joint_sum(&assessed[w]));
        evaluate_sharp_history(&models[w].basis, &assessed[w], reserve(), &candidates).unwrap()
    });
    eprintln!("sharp histories: {:.1?}", started.elapsed());
    let per_list: Vec<usize> = std::env::var("DEFECT_REFINEMENTS")
        .map(|v| v.split(',').map(|x| x.parse().unwrap()).collect())
        .unwrap_or_else(|_| vec![4, 16, 32]);
    for per in per_list {
        let duration = DURATION / per as f64;
        let steps = CELLS * per;
        let clock = Instant::now();
        let cells = water(duration, steps);
        let roots = parallel(&cells, |s| {
            let charge = evaluate_cell(&s.packet, &s.dual).unwrap();
            ratio_to_f64(&ratio(charge.endpoint_energy())).sqrt()
        });
        let largest = roots.iter().copied().fold(0.0, f64::max);
        let declared = declared_history(&cells);
        let declaring = declared
            .iter()
            .filter(|d| d.price.modes().iter().any(|m| ratio(m) > q(0)))
            .count();
        let prepared = clock.elapsed();
        let runs = [(0, false), (0, true), (1, false), (1, true)];
        let chains: Vec<DefectChain> = std::thread::scope(|s| {
            let handles: Vec<_> = runs
                .iter()
                .map(|&(w, windy)| {
                    let (history, model, cells, declared) =
                        (&histories[w], models[w], &cells, &declared);
                    std::thread::Builder::new()
                        .stack_size(8 << 20)
                        .spawn_scoped(s, move || {
                            let words = |position: usize| {
                                if windy {
                                    truth(history, model, position)
                                } else {
                                    super::declared_step::quiet()
                                }
                            };
                            defect_chain(history, cells, declared, &words)
                        })
                        .unwrap()
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert_eq!(chains[0].radius, chains[2].radius);
        let label = format!("1/{} s", 8 * per);
        for (&(w, windy), chain) in runs.iter().zip(&chains) {
            let wind = ["10 m/s", "5 m/s"][w];
            let kind = if windy { "true profile" } else { "no wind" };
            let r = super::port::approximate(chain.radius);
            eprintln!(
                "{label}, {wind}, {kind}: G {:.6}, R_N {r:.4e} = {:.4e} largest, G R_N {:.4e} = {:.4e} largest; sums S {:.3e}, Za {:.3e}, Ta {:.3e}, B {:.3e}; kernel {:.1} ms per step",
                chain.growth,
                r / largest,
                chain.height,
                chain.height / largest,
                chain.sums[0],
                chain.sums[1],
                chain.sums[2],
                chain.sums[3],
                chain.elapsed.as_secs_f64() * 1e3 / steps as f64,
            );
        }
        eprintln!(
            "{label}: N {steps}, {declaring} cells declare; largest joint root {largest:.4e}; preparation {prepared:.1?}, refinement {:.1?}",
            clock.elapsed()
        );
    }
    eprintln!("total {:.1?}", started.elapsed());
}
