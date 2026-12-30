//! Float estimates of the drift-aware route at the benchmark. Every number
//! here is a float estimate: the exact declared kernel has not run.
//!
//! * The charge `I` (with or without the declared shift of Lean
//!   `declaredAlpha`) and `K` by Gauss quadrature of the landed charge's
//!   fluxes, exact up to rounding for these polynomials: checked against the
//!   exact kernel `evaluate_cell` on stepper cells, and the declared dual
//!   checked stationary for the declared charge by central differences.
//! * Dual norms in `H*` on a fine slope space: discontinuous Legendre
//!   pieces of degree seven on a refinement of the T9 mesh graded to `2 um`
//!   at the surface, Gram `rho h <K a, K b> + omega <a, b>`, so
//!   `||l||^2 = |L^-1 b|^2`. Exact on the T9 subspace (checked) and stable
//!   under a finer grading (`fine_dual_norms_are_resolved`, ignored).
//! * The time integrals by three-point Gauss in `theta`.
//!
//! The route over 8 s (tables (a) to (d) of the work order) and the layer
//! words of the surrogate's error are ignored tests; run them in release.
use super::super::dual;
use super::super::profile::StepProfile;
use super::super::surrogate::{LEAN_KERNELS, combine};
use super::*;
use crate::free_surface::response::basis::GAUSS;
use crate::free_surface::response::piecewise_flow::charge::{
    DUAL_DOF, DualNodeWords, ExactChargeRatio, PiecewiseChargeLimits, PiecewiseDualPlan,
    kernel::evaluate_cell,
};
use std::time::Instant;

const TIME: [(f64, f64); 3] = [
    (0.1127016653792583, 5.0 / 18.0),
    (0.5, 4.0 / 9.0),
    (0.8872983346207417, 5.0 / 18.0),
];
/// The split level `s0 = 1 - 2^-6` of the layer words (the allowance proposer's).
const LEVEL: f64 = 1.0 - 1.0 / 64.0;
/// Growth words of the landed sharp histories (64 cells of 1/8 s).
const GROWTH: [f64; 2] = [1.038210, 1.002338];
const ALONG: [usize; 2] = [0, 2];

fn lagrange(theta: f64) -> [f64; 3] {
    [
        3.0 * theta * theta - 4.0 * theta + 1.0,
        4.5 * theta * (1.0 - theta),
        1.5 * theta * theta - 0.5 * theta,
    ]
}

fn lagrange_rate(theta: f64, d: f64) -> [f64; 3] {
    [
        (6.0 * theta - 4.0) / d,
        (4.5 - 9.0 * theta) / d,
        (3.0 * theta - 0.5) / d,
    ]
}

fn word(bits: u64) -> f64 {
    f64::from_bits(bits)
}

/// An exact charge as a float: the two leading limbs of each register.
fn ratio(value: &ExactChargeRatio) -> f64 {
    let leading = |limbs: &[u64]| -> (f64, i32) {
        let Some(top) = limbs.iter().rposition(|l| *l != 0) else {
            return (0.0, 0);
        };
        let next = if top > 0 { limbs[top - 1] as f64 } else { 0.0 };
        (
            limbs[top] as f64 + next / 18_446_744_073_709_551_616.0,
            64 * top as i32,
        )
    };
    let (n, a) = leading(value.numerator().limbs());
    let (d, b) = leading(value.denominator().register().limbs());
    n / d * 2.0_f64.powi(a - b)
}

/// One cell's float view.
struct View<'a> {
    duration: f64,
    start: f64,
    nodes: [&'a PiecewiseCoefficients; 3],
    loads: [&'a Loads; 2],
    declared: Option<&'a [[[Phase; T9_DOF]; MODES]; 3]>,
    surrogate: Option<[[ModeSurrogate; MODES]; 3]>,
}

impl View<'_> {
    fn mode(&self, m: usize, theta: f64) -> PiecewiseModeCoefficients {
        let l = lagrange(theta);
        let mut out = PiecewiseModeCoefficients::ZERO;
        for p in 0..2 {
            out.height[p] = (0..3).map(|n| l[n] * self.nodes[n][m].height[p]).sum();
            for i in 0..T9_DOF {
                out.poloidal[i][p] = (0..3).map(|n| l[n] * self.nodes[n][m].poloidal[i][p]).sum();
                out.transverse[i][p] = (0..3)
                    .map(|n| l[n] * self.nodes[n][m].transverse[i][p])
                    .sum();
            }
        }
        out
    }
    fn rate(&self, m: usize, theta: f64) -> PiecewiseModeCoefficients {
        let l = lagrange_rate(theta, self.duration);
        let mut out = PiecewiseModeCoefficients::ZERO;
        for p in 0..2 {
            out.height[p] = (0..3).map(|n| l[n] * self.nodes[n][m].height[p]).sum();
            for i in 0..T9_DOF {
                out.poloidal[i][p] = (0..3).map(|n| l[n] * self.nodes[n][m].poloidal[i][p]).sum();
                out.transverse[i][p] = (0..3)
                    .map(|n| l[n] * self.nodes[n][m].transverse[i][p])
                    .sum();
            }
        }
        out
    }
    fn lambda(&self, m: usize, theta: f64) -> Option<PiecewiseModeCoefficients> {
        let declared = self.declared?;
        let l = lagrange(theta);
        let mut out = PiecewiseModeCoefficients::ZERO;
        for (p, _) in declared[0][m][0].iter().enumerate() {
            for (i, slot) in out.poloidal.iter_mut().enumerate() {
                slot[p] = (0..3).map(|n| l[n] * declared[n][m][i][p]).sum();
            }
        }
        Some(out)
    }
}

fn dot(a: &[f64], c: &[Phase], p: usize) -> f64 {
    a.iter().zip(c).map(|(x, y)| x * y[p]).sum()
}

/// `(I, K)` of one cell by quadrature of the landed fluxes with the dual
/// `dual`; with `declared`, the rate is `C' - Lambda` (Lean `declaredAlpha`).
fn float_charge(
    op: &PiecewiseOperator,
    points: &[dual::Point],
    view: &View<'_>,
    dual: &DualNodeWords,
    declared: bool,
) -> (f64, f64) {
    let [h, rho, mu, ..] = op.parameters.values();
    let mut momentum = 0.0;
    let mut kinematic = 0.0;
    for m in 0..MODES {
        let mat = &op.matrices[m];
        let q = mat.relative;
        for (theta, tw) in TIME {
            let l = lagrange(theta);
            let value = view.mode(m, theta);
            let rate = view.rate(m, theta);
            let lambda = if declared {
                view.lambda(m, theta)
            } else {
                None
            };
            let load: Traction = {
                let (a, b) = (&view.loads[0][m], &view.loads[1][m]);
                let mix = |x: f64, y: f64| (1.0 - theta) * x + theta * y;
                Traction {
                    normal: std::array::from_fn(|p| mix(a.normal[p], b.normal[p])),
                    shear: std::array::from_fn(|j| {
                        std::array::from_fn(|p| mix(a.shear[j][p], b.shear[j][p]))
                    }),
                }
            };
            for p in 0..2 {
                let f = super::super::super::super::operator::loads(mat, load, p, h);
                let z: [f64; DUAL_DOF] = std::array::from_fn(|i| {
                    (0..3)
                        .map(|n| l[n] * word(dual.values[n][m].poloidal[i][p]))
                        .sum()
                });
                let zb: [f64; DUAL_DOF] = std::array::from_fn(|i| {
                    (0..3)
                        .map(|n| l[n] * word(dual.values[n][m].transverse[i][p]))
                        .sum()
                });
                let w_top = dot(&op.geometry.top_w, &value.poloidal, p);
                let kappa = w_top - rate.height[p];
                kinematic += mat.restoring * view.duration * tw * kappa * kappa;
                for (point, original) in points.iter().zip(&op.geometry.points) {
                    let v = dot(&original.v, &value.poloidal, p);
                    let w = dot(&original.w, &value.poloidal, p);
                    let dv = dot(&original.dv, &value.poloidal, p);
                    let b = dot(&original.v, &value.transverse, p);
                    let db = dot(&original.dv, &value.transverse, p);
                    let mut vt = dot(&original.v, &rate.poloidal, p);
                    let mut tail_wt = dot(&point.tail_w, &rate.poloidal, p);
                    if let Some(lambda) = &lambda {
                        vt -= dot(&original.v, &lambda.poloidal, p);
                        tail_wt -= dot(&point.tail_w, &lambda.poloidal, p);
                    }
                    let bt = dot(&original.v, &rate.transverse, p);
                    let r = surrogate::left(original.element)
                        + basis::width(original.element) * original.s;
                    let mut alpha = f[0]
                        - mat.restoring * value.height[p]
                        - rho * h / q * vt
                        - 4.0 * mu / h * v
                        - rho * h * tail_wt
                        - q * f[1] * (1.0 - r);
                    let mut beta = f[1] - mu / (h * q) * (dv + q * w);
                    let mut a = f[2] - mu / h * mat.square * db;
                    let mut bflux = -mat.square * (rho * h * bt + mu / h * q * b);
                    for i in 0..DUAL_DOF {
                        alpha += z[i] * (point.dz[i] - q * point.tail[i]);
                        beta += z[i] * point.z[i];
                        a += zb[i] * point.z[i];
                        bflux += zb[i] * point.dz[i];
                    }
                    momentum += view.duration
                        * tw
                        * original.weight
                        * (h / mu * (alpha * alpha / 4.0 + q * beta * beta)
                            + h / (mu * mat.square) * (a * a + bflux * bflux / q));
                }
            }
        }
    }
    (momentum, kinematic)
}

/// One sub-element of the fine slope space.
struct Sub {
    width: f64,
}

/// A quadrature point of the fine space.
struct FinePoint {
    sub: usize,
    element: usize,
    /// T9 local coordinate.
    sigma: f64,
    s: f64,
    weight: f64,
    /// `P_j(2 tau - 1)` and `width int_0^tau P_j(2u - 1) du`, `j < 8`.
    legendre: [f64; FINE],
    primitive: [f64; FINE],
    /// Index of the point inside its sub-element.
    node: usize,
}

const FINE: usize = 8;
const PROJECTION: usize = 16;

struct Fine {
    subs: Vec<Sub>,
    points: Vec<FinePoint>,
    /// `x_q`, `w_q` on `[-1, 1]` and `P_j(x_q)`, `j <= 17`.
    nodes: [(f64, f64); PROJECTION],
    projection: [[f64; PROJECTION + 2]; PROJECTION],
}

fn legendre_to(x: f64, n: usize) -> Vec<f64> {
    let mut p = vec![0.0; n + 1];
    p[0] = 1.0;
    if n > 0 {
        p[1] = x;
    }
    for j in 1..n {
        p[j + 1] = ((2 * j + 1) as f64 * x * p[j] - j as f64 * p[j - 1]) / (j + 1) as f64;
    }
    p
}

/// Lower Cholesky factor of a dense row-major SPD matrix.
fn cholesky(a: &[f64], n: usize) -> Vec<f64> {
    let mut l = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..=i {
            let mut v = a[i * n + j];
            for k in 0..j {
                v -= l[i * n + k] * l[j * n + k];
            }
            l[i * n + j] = if i == j {
                assert!(v > 0.0, "fine Gram pivot {i}");
                v.sqrt()
            } else {
                v / l[j * n + j]
            };
        }
    }
    l
}

/// The fine Gram factor of one mode.
struct Gram {
    factor: Vec<f64>,
    n: usize,
}

impl Gram {
    /// `|L^-1 b|`, the `H*` norm of the functional with values `b`.
    fn norm(&self, b: &[f64]) -> f64 {
        let n = self.n;
        let mut y = vec![0.0; n];
        let mut sum = 0.0;
        for i in 0..n {
            let mut v = b[i];
            for (k, &solved) in y[..i].iter().enumerate() {
                v -= self.factor[i * n + k] * solved;
            }
            y[i] = v / self.factor[i * n + i];
            sum += y[i] * y[i];
        }
        sum.sqrt()
    }
}

impl Fine {
    /// The measurement's space: first edge `2 um` below the surface, ratio 1.2.
    fn new() -> Self {
        Self::graded(2e-6, 1.2)
    }

    /// Edges at the T9 nodes and at depths `y0 r^k` below the surface.
    fn graded(y0: f64, ratio: f64) -> Self {
        let [h, ..] = BENCHMARK;
        let mut edges: Vec<f64> = (0..=T9_ELEMENTS).map(surrogate::left).collect();
        edges[T9_ELEMENTS] = 1.0;
        let mut y = y0;
        while y < h {
            edges.push(1.0 - y / h);
            y *= ratio;
        }
        edges.sort_by(f64::total_cmp);
        edges.dedup_by(|a, b| (*a - *b).abs() < 1e-14);
        let mut nodes = [(0.0, 0.0); PROJECTION];
        for (k, &(x, w)) in GAUSS.iter().enumerate() {
            nodes[7 - k] = (-x, w);
            nodes[8 + k] = (x, w);
        }
        let projection = std::array::from_fn(|q| {
            let p = legendre_to(nodes[q].0, PROJECTION + 1);
            std::array::from_fn(|j| p[j])
        });
        let mut subs = Vec::new();
        let mut points = Vec::new();
        for pair in edges.windows(2) {
            let (a, b) = (pair[0], pair[1]);
            let element = (0..T9_ELEMENTS)
                .rev()
                .find(|&e| surrogate::left(e) <= a + 1e-15)
                .unwrap();
            let width = b - a;
            let sub = subs.len();
            subs.push(Sub { width });
            for (node, &(x, w)) in nodes.iter().enumerate() {
                let tau = 0.5 * (1.0 + x);
                let s = a + width * tau;
                let p = legendre_to(x, FINE);
                points.push(FinePoint {
                    sub,
                    element,
                    sigma: (s - surrogate::left(element)) / basis::width(element),
                    s,
                    weight: 0.5 * width * w,
                    legendre: std::array::from_fn(|j| p[j]),
                    primitive: std::array::from_fn(|j| {
                        width
                            * if j == 0 {
                                tau
                            } else {
                                (p[j + 1] - p[j - 1]) / (2 * (2 * j + 1)) as f64
                            }
                    }),
                    node,
                });
            }
        }
        Self {
            subs,
            points,
            nodes,
            projection,
        }
    }

    fn size(&self) -> usize {
        FINE * self.subs.len()
    }

    fn gram(&self, mass: f64, omega: f64) -> Gram {
        let n = self.size();
        let mut a = vec![0.0; n * n];
        for point in &self.points {
            let mut values: Vec<(usize, f64)> = (0..point.sub)
                .map(|l| (FINE * l, self.subs[l].width))
                .collect();
            values.extend((0..FINE).map(|j| (FINE * point.sub + j, point.primitive[j])));
            for &(i, x) in &values {
                for &(j, y) in &values {
                    a[i * n + j] += point.weight * mass * x * y;
                }
            }
            for i in 0..FINE {
                for j in 0..FINE {
                    a[(FINE * point.sub + i) * n + FINE * point.sub + j] +=
                        point.weight * omega * point.legendre[i] * point.legendre[j];
                }
            }
        }
        Gram {
            factor: cholesky(&a, n),
            n,
        }
    }

    /// The functional `a -> int S a + V K a` on the fine basis.
    fn functional(&self, slope: &[f64], value: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0; self.size()];
        let mut above = vec![0.0; self.subs.len() + 1];
        for (point, v) in self.points.iter().zip(value) {
            above[point.sub] += point.weight * v;
        }
        for k in (0..self.subs.len()).rev() {
            above[k] += above[k + 1];
        }
        for ((point, s), v) in self.points.iter().zip(slope).zip(value) {
            for j in 0..FINE {
                out[FINE * point.sub + j] +=
                    point.weight * (s * point.legendre[j] + v * point.primitive[j]);
            }
        }
        for (k, sub) in self.subs.iter().enumerate() {
            out[FINE * k] += sub.width * above[k + 1];
        }
        out
    }

    /// `int_s^1 f` at every point, by a degree-15 Legendre projection per
    /// sub-element and the sums above it.
    fn tail(&self, f: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0; f.len()];
        let mut above = 0.0;
        for k in (0..self.subs.len()).rev() {
            let range = k * PROJECTION..(k + 1) * PROJECTION;
            let values = &f[range.clone()];
            let coefficients: [f64; PROJECTION] = std::array::from_fn(|j| {
                (2 * j + 1) as f64 / 2.0
                    * (0..PROJECTION)
                        .map(|q| self.nodes[q].1 * values[q] * self.projection[q][j])
                        .sum::<f64>()
            });
            let width = self.subs[k].width;
            for (index, point) in self.points[range.clone()].iter().enumerate() {
                let p = &self.projection[point.node];
                let x = self.nodes[point.node].0;
                let mut within = coefficients[0] * (1.0 - x);
                for j in 1..PROJECTION {
                    within += coefficients[j] * (p[j - 1] - p[j + 1]) / (2 * j + 1) as f64;
                }
                out[k * PROJECTION + index] = 0.5 * width * within + above;
            }
            above += self.points[range]
                .iter()
                .zip(values)
                .map(|(point, v)| point.weight * v)
                .sum::<f64>();
        }
        out
    }
}

struct ModeConstants {
    alpha: f64,
    square: f64,
    mass: f64,
    omega: f64,
    slope: f64,
}

fn constants(op: &PiecewiseOperator, m: usize) -> ModeConstants {
    let [h, rho, ..] = op.parameters.values();
    let mat = &op.matrices[m];
    ModeConstants {
        alpha: mat.wave[0],
        square: mat.square,
        mass: rho * h,
        omega: rho * h / mat.relative,
        slope: rho / mat.square,
    }
}

/// The densities `(S_p, V_p)` against the test slope and value of Lean
/// `driftVolume` (without `alpha`) at one point: kernels `k`, state slopes
/// `f`, values `F`, top values `z`, height `eta`.
fn densities(
    k: &[f64; LEAN_KERNELS],
    f: [f64; 2],
    value: [f64; 2],
    z: [f64; 2],
    eta: Phase,
    c: &ModeConstants,
) -> [[f64; 2]; 2] {
    let [u, g, jet, carry, lr, li, vr, vi] = *k;
    let tail = [z[0] - value[0], z[1] - value[1]];
    [
        [
            -c.omega * u * f[1] - c.slope * g * tail[1] - c.slope * jet * z[1]
                + c.slope * (-lr * eta[1] + li * eta[0]),
            -c.mass * u * value[1] - c.mass * carry * z[1] + c.mass * (vr * eta[0] + vi * eta[1]),
        ],
        [
            c.omega * u * f[0]
                + c.slope * g * tail[0]
                + c.slope * jet * z[0]
                + c.slope * (lr * eta[0] + li * eta[1]),
            c.mass * u * value[0] + c.mass * carry * z[0] + c.mass * (vr * eta[1] - vi * eta[0]),
        ],
    ]
}

/// Readers of a T9 mode state at the fine points: slope, value per phase,
/// top values.
fn readers(fine: &Fine, value: &PiecewiseModeCoefficients) -> (Vec<[[f64; 2]; 2]>, [f64; 2]) {
    let fields = [0, 1].map(|p| basis::Field::new(value, p));
    let top = [0, 1].map(|p| fields[p].at(T9_ELEMENTS - 1, 1.0)[0]);
    let values = fine
        .points
        .iter()
        .map(|point| {
            let a = fields.each_ref().map(|f| f.at(point.element, point.sigma));
            [[a[0][1], a[1][1]], [a[0][0], a[1][0]]]
        })
        .collect();
    (values, top)
}

/// Per along-wind mode over one cell: the channel `int ||l_c||`, the
/// mismatch `int ||l_c - lambda||`, its surrogate part `int ||l_{c - c~}||`,
/// its remainder `int ||l_c~ - lambda||` and the traction root.
#[derive(Clone, Copy, Debug, Default)]
struct Allowance {
    channel: f64,
    mismatch: f64,
    surrogate: f64,
    remainder: f64,
    traction: f64,
}

fn allowance(
    op: &PiecewiseOperator,
    fine: &Fine,
    grams: &[Gram; 2],
    view: &View<'_>,
    shear: f64,
) -> [Allowance; 2] {
    let [h, rho, mu, ..] = op.parameters.values();
    let nu = mu / rho;
    std::array::from_fn(|position| {
        let m = ALONG[position];
        let c = constants(op, m);
        let gram = &grams[position];
        let mut out = Allowance::default();
        let mut traction = 0.0;
        for (theta, tw) in TIME {
            let t = view.start + theta * view.duration;
            let profile = StepProfile::new(shear, nu, h, t);
            let value = view.mode(m, theta);
            let (state, top) = readers(fine, &value);
            let declared = view.lambda(m, theta).map(|lambda| readers(fine, &lambda).0);
            let l = lagrange(theta);
            let n = fine.points.len();
            // [functional][phase][S or V][point]
            let mut density = vec![[[vec![0.0; n], vec![0.0; n]], [vec![0.0; n], vec![0.0; n]]]; 3];
            for (index, point) in fine.points.iter().enumerate() {
                let truth = combine(
                    profile.at(point.s).to_array(),
                    c.alpha,
                    c.square,
                    nu,
                    DriftTerms::KINETIC,
                );
                let [slopes, values] = state[index];
                let d = densities(&truth, slopes, values, top, value.height, &c);
                for p in 0..2 {
                    for k in 0..2 {
                        density[0][p][k][index] = c.alpha * d[p][k];
                    }
                }
                if let Some(nodes) = &view.surrogate {
                    let at = nodes
                        .each_ref()
                        .map(|node| node[m].at(point.element, point.sigma));
                    let k: [f64; LEAN_KERNELS] =
                        std::array::from_fn(|j| (0..3).map(|i| l[i] * at[i][j]).sum());
                    let d = densities(&k, slopes, values, top, value.height, &c);
                    for p in 0..2 {
                        for k in 0..2 {
                            density[1][p][k][index] = c.alpha * d[p][k];
                        }
                    }
                }
                if let Some(declared) = &declared {
                    let [lambda, primitive] = declared[index];
                    for p in 0..2 {
                        density[2][p][0][index] = c.omega * lambda[p];
                        density[2][p][1][index] = c.mass * primitive[p];
                    }
                }
            }
            let functionals: Vec<[Vec<f64>; 2]> = density
                .iter()
                .map(|d| [0, 1].map(|p| fine.functional(&d[p][0], &d[p][1])))
                .collect();
            let norm = |a: usize, b: Option<usize>| -> f64 {
                (0..2)
                    .map(|p| {
                        let v: Vec<f64> = match b {
                            Some(b) => functionals[a][p]
                                .iter()
                                .zip(&functionals[b][p])
                                .map(|(x, y)| x - y)
                                .collect(),
                            None => functionals[a][p].clone(),
                        };
                        gram.norm(&v).powi(2)
                    })
                    .sum::<f64>()
                    .sqrt()
            };
            let weight = view.duration * tw;
            out.channel += weight * norm(0, None);
            if view.declared.is_some() {
                out.mismatch += weight * norm(0, Some(2));
                out.surrogate += weight * norm(0, Some(1));
                out.remainder += weight * norm(1, Some(2));
            }
            let eta = value.height[0].hypot(value.height[1]);
            let surface = (c.alpha.abs() * (mu * c.square.sqrt() / 2.0).sqrt())
                * profile.surface_speed()
                * eta;
            traction += weight * surface * surface;
        }
        out.traction = traction.sqrt();
        out
    })
}

/// The declared dual is a stationary point of the declared charge, assembled
/// here pointwise and independently of the proposer's Gram forms: central
/// differences of `I_Lambda` in its along-wind poloidal node words vanish
/// against those of the landed dual, which is stationary for `I` only.
fn stationary(
    op: &PiecewiseOperator,
    points: &[dual::Point],
    view: &View<'_>,
    declared: &DualNodeWords,
    landed: &DualNodeWords,
) {
    let gradient = |words: &DualNodeWords, node: usize, m: usize, i: usize, p: usize| {
        let value = word(words.values[node][m].poloidal[i][p]);
        let step = 1e-3 * value.abs().max(1e-6);
        let mut charge = [0.0; 2];
        for (k, sign) in [1.0, -1.0].into_iter().enumerate() {
            let mut moved = words.clone();
            moved.values[node][m].poloidal[i][p] = (value + sign * step).to_bits();
            charge[k] = float_charge(op, points, view, &moved, true).0;
        }
        (charge[0] - charge[1]) / (2.0 * step)
    };
    let mut largest: [f64; 2] = [0.0; 2];
    for m in ALONG {
        for p in 0..2 {
            for i in [0, 4, 8, 9, 40, 70] {
                for node in 0..3 {
                    largest[0] = largest[0].max(gradient(declared, node, m, i, p).abs());
                    largest[1] = largest[1].max(gradient(landed, node, m, i, p).abs());
                }
            }
        }
    }
    eprintln!(
        "largest dI_Lambda / dZ: declared dual {:.3e}, landed dual {:.3e}",
        largest[0], largest[1]
    );
    assert!(largest[0] <= 1e-4 * largest[1], "{largest:?}");
}

#[test]
fn float_machinery_matches_the_exact_charge_and_the_t9_norm() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let charge_limits = PiecewiseChargeLimits::default();
    let mut budget = Budget::new(1 << 60);
    let duration = 1.0 / 32.0;
    let drift = plan(&op, duration, WIND_10, DriftTerms::KINETIC);
    let dual_plan = DriftDualPlan::new(&op, charge_limits, &mut budget).unwrap();
    let landed = PiecewiseDualPlan::new(&op, charge_limits, &mut budget).unwrap();
    let points = dual::geometry(&op);
    let mut s = op.rest(0.0).unwrap();
    for n in 0..3 {
        let start = n as f64 * duration;
        let cell = op
            .traction_cell(start, duration, forcing(start), forcing(start + duration))
            .unwrap();
        let receipt = drift
            .prepare(&mut s, &cell, limits, &mut budget)
            .unwrap()
            .commit();
        let base = landed
            .propose(&receipt.inner, charge_limits, &mut budget)
            .unwrap();
        let declared = dual_plan
            .propose(&receipt, charge_limits, &mut budget)
            .unwrap();
        let view = View {
            duration,
            start,
            nodes: [receipt.source(), &receipt.stages()[0], &receipt.stages()[1]],
            loads: [&receipt.inner.start_load, &receipt.inner.end_load],
            declared: Some(&receipt.declared),
            surrogate: None,
        };
        let exact = evaluate_cell(&receipt.capture().packet, &base).unwrap();
        let (i, k) = float_charge(&op, &points, &view, &base, false);
        let (ei, ek) = (ratio(exact.momentum()), ratio(exact.kinematic()));
        let (li, _) = float_charge(&op, &points, &view, &declared, true);
        let (base_declared, _) = float_charge(&op, &points, &view, &base, true);
        eprintln!(
            "cell {n}: I exact {ei:.6e} float {i:.6e}; K exact {ek:.6e} float {k:.6e}; I_Lambda {li:.4e} (landed dual {base_declared:.4e})"
        );
        assert!((i - ei).abs() <= 1e-9 * ei, "I {i} {ei}");
        assert!((k - ek).abs() <= 1e-9 * ek.max(1e-30), "K {k} {ek}");
        assert!(li < base_declared && li < i);
        if n == 2 {
            stationary(&op, &points, &view, &declared, &base);
        }
    }
    // The fine dual norm of a T9 load is its H norm.
    let fine = Fine::new();
    let receipt = {
        let start = 3.0 * duration;
        let cell = op
            .traction_cell(start, duration, forcing(start), forcing(start + duration))
            .unwrap();
        drift
            .prepare(&mut s, &cell, limits, &mut budget)
            .unwrap()
            .commit()
    };
    for (position, m) in ALONG.into_iter().enumerate() {
        let c = constants(&op, m);
        let gram = fine.gram(c.mass, c.omega);
        let mat = &op.matrices[m];
        let lambda = receipt.declared(2).unwrap()[m];
        let mut value = PiecewiseModeCoefficients::ZERO;
        value.poloidal = lambda;
        let (r, _) = readers(&fine, &value);
        let mut squared = 0.0;
        let mut exact = 0.0;
        for p in 0..2 {
            let slope: Vec<f64> = r.iter().map(|x| c.omega * x[0][p]).collect();
            let primitive: Vec<f64> = r.iter().map(|x| c.mass * x[1][p]).collect();
            squared += gram.norm(&fine.functional(&slope, &primitive)).powi(2);
            for i in 0..T9_DOF {
                for j in 0..T9_DOF {
                    exact += lambda[i][p] * mat.mass[i * T9_DOF + j] * lambda[j][p];
                }
            }
        }
        eprintln!(
            "mode {m}: fine norm {:.9e}, T9 norm {:.9e}",
            squared.sqrt(),
            exact.sqrt()
        );
        assert!(
            (squared.sqrt() - exact.sqrt()).abs() <= 1e-8 * exact.sqrt(),
            "{position}"
        );
        // The fine densities on T9 tests are the Galerkin load.
        let op_drift = DriftOperator::assemble(&op, m, receipt.surrogate(2, m).unwrap());
        let load = op_drift.load(
            &receipt.endpoint()[m].poloidal,
            receipt.endpoint()[m].height,
        );
        let (state, top) = readers(&fine, &receipt.endpoint()[m]);
        let mut unit = PiecewiseModeCoefficients::ZERO;
        unit.poloidal[50][1] = 1.0;
        let (test, _) = readers(&fine, &unit);
        let mut galerkin = 0.0;
        for (index, point) in fine.points.iter().enumerate() {
            let k = receipt
                .surrogate(2, m)
                .unwrap()
                .at(point.element, point.sigma);
            let [slopes, values] = state[index];
            let d = densities(&k, slopes, values, top, receipt.endpoint()[m].height, &c);
            galerkin += point.weight
                * c.alpha
                * (d[1][0] * test[index][0][1] + d[1][1] * test[index][1][1]);
        }
        assert!(
            (galerkin - load[1][50]).abs() <= 1e-9 * load[1][50].abs(),
            "{galerkin} {}",
            load[1][50]
        );
    }
}

/// Per-cell float quantities of both references.
#[derive(Clone, Copy, Debug, Default)]
struct CellRecord {
    /// Drift-free reference: `I`, `K`, endpoint energy, allowance.
    free: [f64; 3],
    free_allowance: [Allowance; 2],
    /// Drift-aware reference: `I` against the drift-free load, `I_Lambda`,
    /// `K`, endpoint energy, allowance.
    plain: f64,
    aware: [f64; 3],
    aware_allowance: [Allowance; 2],
}

struct Run {
    duration: f64,
    cells: Vec<CellRecord>,
    heights: [[Phase; 2]; 2],
    wall: f64,
}

fn run(
    op: &PiecewiseOperator,
    fine: &Fine,
    grams: &[Gram; 2],
    points: &[dual::Point],
    duration: f64,
    shear: f64,
    terms: DriftTerms,
) -> Run {
    let clock = Instant::now();
    let limits = PiecewiseFlowLimits::default();
    let charge_limits = PiecewiseChargeLimits::default();
    let mut budget = Budget::new(u64::MAX);
    let landed_plan = PiecewiseRadauPlan::new(op, duration, limits, &mut budget).unwrap();
    let drift = plan(op, duration, shear, terms);
    let landed = PiecewiseDualPlan::new(op, charge_limits, &mut budget).unwrap();
    let declared = DriftDualPlan::new(op, charge_limits, &mut budget).unwrap();
    let mut free = op.rest(0.0).unwrap();
    let mut aware = op.rest(0.0).unwrap();
    let steps = (8.0 / duration).round() as usize;
    let mut cells = Vec::with_capacity(steps);
    for n in 0..steps {
        let start = n as f64 * duration;
        let cell = op
            .traction_cell(start, duration, forcing(start), forcing(start + duration))
            .unwrap();
        let mut record = CellRecord::default();
        {
            let receipt = free
                .prepare(&landed_plan, &cell, limits, &mut budget)
                .unwrap()
                .commit();
            let dual = landed
                .propose(&receipt, charge_limits, &mut budget)
                .unwrap();
            let view = View {
                duration,
                start,
                nodes: [receipt.source(), &receipt.stages()[0], &receipt.stages()[1]],
                loads: [receipt.start_load(), receipt.end_load()],
                declared: None,
                surrogate: None,
            };
            let (i, k) = float_charge(op, points, &view, &dual, false);
            record.free = [i, k, op.energy(receipt.endpoint()).unwrap().total()];
            record.free_allowance = allowance(op, fine, grams, &view, shear);
        }
        {
            let receipt = drift
                .prepare(&mut aware, &cell, limits, &mut budget)
                .unwrap()
                .commit();
            let base = landed
                .propose(&receipt.inner, charge_limits, &mut budget)
                .unwrap();
            let dual = declared
                .propose(&receipt, charge_limits, &mut budget)
                .unwrap();
            let view = View {
                duration,
                start,
                nodes: [receipt.source(), &receipt.stages()[0], &receipt.stages()[1]],
                loads: [&receipt.inner.start_load, &receipt.inner.end_load],
                declared: Some(&receipt.declared),
                surrogate: Some(receipt.surrogates.map(|node| node.modes)),
            };
            let (plain, k) = float_charge(op, points, &view, &base, false);
            let (i, _) = float_charge(op, points, &view, &dual, true);
            record.plain = plain;
            record.aware = [i, k, op.energy(receipt.endpoint()).unwrap().total()];
            record.aware_allowance = allowance(op, fine, grams, &view, shear);
        }
        cells.push(record);
    }
    let heights = ALONG.map(|m| [free.values()[m].height, aware.values()[m].height]);
    Run {
        duration,
        cells,
        heights,
        wall: clock.elapsed().as_secs_f64(),
    }
}

/// `G R_N / max_n sqrt(E_n)` of three recursions: zero allowance and the
/// landed allowance on the drift-free reference (traction and channel
/// outside), and the declared root form on the drift-aware reference.
fn radii(run: &Run, growth: f64) -> [f64; 4] {
    let d = run.duration;
    let joint =
        |f: &dyn Fn(&CellRecord) -> f64| run.cells.iter().map(f).fold(0.0_f64, f64::max).sqrt();
    let largest_free = joint(&|c| c.free[2]);
    let largest_aware = joint(&|c| c.aware[2]);
    let quadrature = |a: &[Allowance; 2], f: &dyn Fn(&Allowance) -> f64| {
        (a.iter().map(|x| f(x).powi(2)).sum::<f64>() / 2.0).sqrt()
    };
    let (mut zero, mut landed, mut root, mut outside) = (0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64);
    for c in &run.cells {
        let free_kinematic = (d * c.free[1] / 2.0).sqrt();
        zero = (zero * zero + c.free[0] / 2.0).sqrt() + free_kinematic;
        landed = (landed * landed + c.free[0] / 2.0).sqrt()
            + free_kinematic
            + quadrature(&c.free_allowance, &|a| a.traction + a.channel);
        let kinematic = (d * c.aware[1] / 2.0).sqrt();
        let traction = quadrature(&c.aware_allowance, &|a| a.traction);
        let mismatch = quadrature(&c.aware_allowance, &|a| a.mismatch);
        root = (root * root + ((c.aware[0] / 2.0).sqrt() + traction).powi(2)).sqrt()
            + kinematic
            + mismatch;
        outside = (outside * outside + c.aware[0] / 2.0).sqrt()
            + kinematic
            + quadrature(&c.aware_allowance, &|a| a.traction + a.mismatch);
    }
    [
        growth * zero / largest_free,
        growth * landed / largest_free,
        growth * root / largest_aware,
        growth * outside / largest_aware,
    ]
}

/// The ratios the route test asserts: declared over drift-free
/// `sqrt(sum I / 2)`, mismatch over channel per mode, and the four radii.
struct Summary {
    declared: f64,
    mismatch: [f64; 2],
    radii: [f64; 4],
}

fn report(label: &str, run: &Run, growth: f64) -> Summary {
    let largest =
        |f: &dyn Fn(&CellRecord) -> f64| run.cells.iter().map(f).fold(0.0_f64, f64::max).sqrt();
    let (free_root, aware_root) = (largest(&|c| c.free[2]), largest(&|c| c.aware[2]));
    eprintln!(
        "{label}: {} cells, wall {:.1} s; largest joint root: drift-free {free_root:.5e}, drift-aware {aware_root:.5e}",
        run.cells.len(),
        run.wall
    );
    for (position, [free, aware]) in run.heights.iter().enumerate() {
        // eta(x) = Re[(eta_0 - i eta_1) e^{i alpha x}].
        let (fr, fi) = (free[0], -free[1]);
        let (ar, ai) = (aware[0], -aware[1]);
        let norm = fr.hypot(fi);
        let difference = (ar - fr).hypot(ai - fi) / norm;
        let quotient_r = (ar * fr + ai * fi) / (norm * norm);
        let quotient_i = (ai * fr - ar * fi) / (norm * norm);
        eprintln!(
            "{label} (a) mode {}: height at 8 s drift-free ({:.5e}, {:.5e}), drift-aware ({:.5e}, {:.5e}); |difference| / |drift-free| {difference:.4e}, phase {:.4e} rad, amplitude ratio - 1 {:.4e}",
            ALONG[position],
            free[0],
            free[1],
            aware[0],
            aware[1],
            quotient_i.atan2(quotient_r),
            quotient_r.hypot(quotient_i) - 1.0,
        );
    }
    let sum = |f: &dyn Fn(&CellRecord) -> f64| run.cells.iter().map(f).sum::<f64>();
    let free_i = (sum(&|c| c.free[0]) / 2.0).sqrt();
    let plain_i = (sum(&|c| c.plain) / 2.0).sqrt();
    let aware_i = (sum(&|c| c.aware[0]) / 2.0).sqrt();
    eprintln!(
        "{label} (b) sqrt(sum I / 2): drift-free {free_i:.5e} = {:.4e} root; drift-aware against the drift-free load {plain_i:.5e} = {:.4e} root; declared {aware_i:.5e} = {:.4e} root; declared / drift-free {:.5}",
        free_i / free_root,
        plain_i / aware_root,
        aware_i / aware_root,
        aware_i / free_i,
    );
    eprintln!(
        "{label} (b) sum sqrt(I / 2): drift-free {:.5e}, declared {:.5e}; sum sqrt(D K / 2): drift-free {:.5e}, drift-aware {:.5e}",
        sum(&|c| (c.free[0] / 2.0).sqrt()),
        sum(&|c| (c.aware[0] / 2.0).sqrt()),
        sum(&|c| (run.duration * c.free[1] / 2.0).sqrt()),
        sum(&|c| (run.duration * c.aware[1] / 2.0).sqrt()),
    );
    for (position, mode) in ALONG.iter().enumerate() {
        let free = |f: &dyn Fn(&Allowance) -> f64| sum(&|c| f(&c.free_allowance[position]));
        let aware = |f: &dyn Fn(&Allowance) -> f64| sum(&|c| f(&c.aware_allowance[position]));
        let traction = |f: &dyn Fn(&CellRecord) -> f64| sum(&|c| f(c).powi(2)).sqrt();
        eprintln!(
            "{label} (c) mode {}: sum over cells / largest joint root: drift-free channel {:.4e}; declared mismatch {:.4e} = surrogate <= {:.4e} + remainder <= {:.4e}; traction roots, quadrature over cells: drift-free {:.4e}, drift-aware {:.4e}",
            mode,
            free(&|a| a.channel) / free_root,
            aware(&|a| a.mismatch) / aware_root,
            aware(&|a| a.surrogate) / aware_root,
            aware(&|a| a.remainder) / aware_root,
            traction(&|c| c.free_allowance[position].traction) / free_root,
            traction(&|c| c.aware_allowance[position].traction) / aware_root,
        );
    }
    let mismatch = [0, 1].map(|position| {
        sum(&|c| c.aware_allowance[position].mismatch)
            / sum(&|c| c.free_allowance[position].channel)
    });
    let [zero, landed, root, outside] = radii(run, growth);
    eprintln!(
        "{label} (d) G R_N / largest joint root, G {growth}: zero allowance {:.4}%, landed allowance {:.4}%, declared root form {:.4}% (outside form {:.4}%)",
        100.0 * zero,
        100.0 * landed,
        100.0 * root,
        100.0 * outside,
    );
    Summary {
        declared: aware_i / free_i,
        mismatch,
        radii: [zero, landed, root, outside],
    }
}

/// The benchmark route: the drift-aware reference against the drift-free
/// one at 10 and 5 m/s over 8 s, radius cells of 1/32, 1/128 and 1/256 s,
/// the whole kinetic channel declared; and at 1/128 s, 10 m/s, advection
/// and shear only. Tables (a) to (d) of the work order, float estimates.
#[test]
#[ignore = "seven runs over 8 s, up to 2048 cells each, in eight minutes; run with --ignored"]
fn drift_aware_route_over_eight_seconds_at_ten_and_five_meters_per_second() {
    let started = Instant::now();
    let op = operator();
    let fine = Fine::new();
    let grams = ALONG.map(|m| {
        let c = constants(&op, m);
        fine.gram(c.mass, c.omega)
    });
    let points = dual::geometry(&op);
    eprintln!(
        "fine slope space: {} sub-elements, {} dofs, {} points; setup {:.1?}",
        fine.subs.len(),
        fine.size(),
        fine.points.len(),
        started.elapsed()
    );
    let configurations: Vec<(usize, f64, DriftTerms)> = [1.0 / 32.0, 1.0 / 128.0, 1.0 / 256.0]
        .into_iter()
        .flat_map(|d| [(0, d, DriftTerms::KINETIC), (1, d, DriftTerms::KINETIC)])
        .chain([(0, 1.0 / 128.0, DriftTerms::TRANSPORT)])
        .collect();
    let runs: Vec<Run> = std::thread::scope(|s| {
        let handles: Vec<_> = configurations
            .iter()
            .map(|&(wind, d, terms)| {
                let (op, fine, grams, points) = (&op, &fine, &grams, &points);
                std::thread::Builder::new()
                    .stack_size(64 << 20)
                    .spawn_scoped(s, move || {
                        run(op, fine, grams, points, d, [WIND_10, WIND_5][wind], terms)
                    })
                    .unwrap()
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for ((wind, d, terms), run) in configurations.iter().zip(&runs) {
        let label = format!(
            "{} m/s, 1/{} s{}",
            [10, 5][*wind],
            (1.0 / d).round(),
            if *terms == DriftTerms::KINETIC {
                ""
            } else {
                ", advection and shear only"
            }
        );
        let summary = report(&label, run, GROWTH[*wind]);
        // No double counting: the declared charge is the drift-free one.
        assert!((summary.declared - 1.0).abs() < 1e-3, "{label}");
        let [zero, landed, root, _] = summary.radii;
        assert!(root < landed, "{label}");
        if *terms == DriftTerms::KINETIC {
            assert!(summary.mismatch.iter().all(|r| *r < 2e-3), "{label}");
            assert!(root < 1.01 * zero, "{label}");
        }
    }
    eprintln!("total {:.1?}", started.elapsed());
}

/// The fine dual norms against a finer space (first edge `1 um`, ratio 1.1)
/// on drift-aware cells of 1/32 s at 10 m/s: the channel and the mismatch
/// move by less than a percent, so the measurement's space resolves them.
#[test]
#[ignore = "two fine spaces on 64 cells, in minutes; run with --ignored"]
fn fine_dual_norms_are_resolved() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(u64::MAX);
    let spaces = [Fine::new(), Fine::graded(1e-6, 1.1)];
    let grams: Vec<[Gram; 2]> = spaces
        .iter()
        .map(|fine| {
            ALONG.map(|m| {
                let c = constants(&op, m);
                fine.gram(c.mass, c.omega)
            })
        })
        .collect();
    let duration = 1.0 / 32.0;
    let drift = plan(&op, duration, WIND_10, DriftTerms::KINETIC);
    let mut s = op.rest(0.0).unwrap();
    for n in 0..64 {
        let start = n as f64 * duration;
        let cell = op
            .traction_cell(start, duration, forcing(start), forcing(start + duration))
            .unwrap();
        let receipt = drift
            .prepare(&mut s, &cell, limits, &mut budget)
            .unwrap()
            .commit();
        if ![1, 8, 32, 63].contains(&n) {
            continue;
        }
        let view = View {
            duration,
            start,
            nodes: [receipt.source(), &receipt.stages()[0], &receipt.stages()[1]],
            loads: [&receipt.inner.start_load, &receipt.inner.end_load],
            declared: Some(&receipt.declared),
            surrogate: Some(receipt.surrogates.map(|node| node.modes)),
        };
        let [coarse, refined] =
            [0, 1].map(|k| allowance(&op, &spaces[k], &grams[k], &view, WIND_10));
        for position in 0..2 {
            let (a, b) = (coarse[position], refined[position]);
            let change = |x: f64, y: f64| (x - y).abs() / y;
            eprintln!(
                "cell {n}, mode {}: {} and {} dofs: channel {:.6e} / {:.6e}, mismatch {:.6e} / {:.6e}, remainder {:.6e} / {:.6e}",
                ALONG[position],
                spaces[0].size(),
                spaces[1].size(),
                a.channel,
                b.channel,
                a.mismatch,
                b.mismatch,
                a.remainder,
                b.remainder,
            );
            assert!(change(a.channel, b.channel) < 1e-2);
            assert!(change(a.mismatch, b.mismatch) < 1e-2);
        }
    }
}

/// The layer words of `c - c~` (Lean `LayerAt` at `s0 = 1 - 2^-6`) and of
/// `c`, per along-wind mode at the node times of radius cells of 1/256 s in
/// the first certificate cell and of 1/32 s after it, maxima per range.
#[test]
#[ignore = "about 800 node times, in minutes; run with --ignored"]
fn surrogate_layer_words_of_the_difference() {
    let op = operator();
    let fine = Fine::new();
    let [h, rho, mu, ..] = BENCHMARK;
    let nu = mu / rho;
    let names = [
        "weight", "carry", "cross", "speed", "speedFar", "shear", "shearFar", "mass", "lift",
    ];
    let times: Vec<f64> = (1..=96)
        .map(|k| k as f64 / 768.0)
        .chain((13..=768).map(|k| k as f64 / 96.0))
        .collect();
    let ranges = [(0.0, 0.125), (0.125, 1.0), (1.0, 8.0)];
    for (wind, shear) in [(10, WIND_10), (5, WIND_5)] {
        for m in ALONG {
            let c = constants(&op, m);
            let mut maxima = [[[0.0_f64; 9]; 3]; 2];
            for &t in &times {
                let profile = StepProfile::new(shear, nu, h, t);
                let fit = surrogate::fit(&profile);
                let sur = surrogate::mode_kernels(&fit, c.alpha, c.square, nu, DriftTerms::KINETIC);
                let n = fine.points.len();
                let mut truth = vec![[0.0; LEAN_KERNELS]; n];
                let mut difference = vec![[0.0; LEAN_KERNELS]; n];
                for (index, point) in fine.points.iter().enumerate() {
                    truth[index] = combine(
                        profile.at(point.s).to_array(),
                        c.alpha,
                        c.square,
                        nu,
                        DriftTerms::KINETIC,
                    );
                    let approximate = sur.at(point.element, point.sigma);
                    difference[index] = std::array::from_fn(|k| truth[index][k] - approximate[k]);
                }
                let range = ranges.iter().position(|&(a, b)| a < t && t <= b).unwrap();
                for (kind, kernels) in [&difference, &truth].into_iter().enumerate() {
                    let words = layer_words(&fine, kernels, h, c.square);
                    for (slot, w) in maxima[kind][range].iter_mut().zip(words) {
                        *slot = slot.max(w);
                    }
                }
            }
            for (range, &(a, b)) in ranges.iter().enumerate() {
                let row: Vec<String> = names
                    .iter()
                    .enumerate()
                    .map(|(k, name)| {
                        format!(
                            "{name} {:.3e} (of {:.3e})",
                            maxima[0][range][k], maxima[1][range][k]
                        )
                    })
                    .collect();
                eprintln!("{wind} m/s, mode {m}, t in ({a}, {b}]: {}", row.join(", "));
            }
        }
    }
}

/// `weight, carry, cross, speed, speedFar, shear, shearFar, mass, lift` of
/// kernels given at the fine points (Lean `LayerAt`, native norms).
fn layer_words(fine: &Fine, k: &[[f64; LEAN_KERNELS]], h: f64, square: f64) -> [f64; 9] {
    use super::super::surrogate::kernel::*;
    let column = |j: usize| -> Vec<f64> { k.iter().map(|x| x[j]).collect() };
    let tail = |j: usize| fine.tail(&column(j));
    let (speed_tail, carry_tail) = (tail(SPEED), tail(JET_CARRY));
    let (vertical_real, vertical_imag) = (tail(VERTICAL_REAL), tail(VERTICAL_IMAG));
    let mut out = [0.0; 9];
    for (index, point) in fine.points.iter().enumerate() {
        let x = &k[index];
        let depth = 1.0 - point.s;
        let weight = x[SPEED] + h * depth * x[SHEAR];
        let carry = speed_tail[index] + carry_tail[index] + x[JET] / (square * h);
        let real = x[LIFT_REAL] - square * h * vertical_imag[index];
        let imag = x[LIFT_IMAG] + square * h * vertical_real[index];
        let far = point.s <= LEVEL;
        let w = point.weight;
        out[0] += w * weight * weight;
        out[1] += w * carry * carry;
        out[2] += w * weight * carry;
        out[3] += w * depth * x[SPEED] * x[SPEED];
        out[4] += if far {
            w * depth * x[SPEED] * x[SPEED]
        } else {
            0.0
        };
        out[5] += w * depth.powi(3) * x[SHEAR] * x[SHEAR];
        out[6] += if far {
            w * depth.powi(3) * x[SHEAR] * x[SHEAR]
        } else {
            0.0
        };
        out[7] += w * x[SPEED].abs() * depth.sqrt();
        out[8] += w * (real * real + imag * imag);
    }
    out[2] = out[2].abs();
    out[8] = out[8].sqrt();
    out
}
