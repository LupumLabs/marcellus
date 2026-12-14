//! Float proposals of the premise words of a drift-aware cell. Nothing here
//! is a bound or a check: the words are premises of the declared allowance
//! (`DeclaredLayer`, `ProjectionRemainderPremise::split`), and the
//! caller rounds them outward.
//!
//! The surrogate of the cell as a function of time is `c~(theta)`, the
//! quadratic through its three node surrogates at `theta = 0, 1/3, 1`, with
//! the true surface speed: the kinetic channel does not read the surface
//! speed, so the difference `c - c~` has none and its traction is zero.
//!
//! * Difference: the layer functionals of Lean `PhysicalLayerAt` of the
//!   physical difference `c - c~` (`weight, carry, cross, speed, speedFar,
//!   shear, shearFar, mass, lift`), maxima over sample times of the cell;
//!   those of the true profile beside them. The true profile carries every
//!   volume term whatever terms the reference solves: a term left out of
//!   the surrogate is all difference. Sampled, not a supremum.
//! * Samples: the three nodes and five Gauss times; a cell whose start is
//!   less than one duration after the onset adds the profile ages
//!   `tau_1 (4/5)^k` above its start's age and above `eps D`, `eps =
//!   2^-20`. Ages in `(0, eps D)`, the onset piece, are not sampled: there
//!   each functional (a seminorm `N`, the root of a quadratic word) is
//!   bounded by `N(c(eps D)) + sum_i sup |l_i| N(c~_i)`, the time weights
//!   `l_i` over the piece; the cross word by `N_W N_V`. The first term rests
//!   on the lane's premise that the true words grow with time (Lean
//!   `layer_ae_of_monotone`); nothing is assumed of the difference. Ages
//!   are formed as `(start - onset) + theta D`, never through an absolute
//!   time, whose ulp may exceed them.
//! * Mesh: first spacing `delta / 4`, `delta` the thinnest layer read (a
//!   sample or the onset piece's end), graded by `6/5` to the bottom, so
//!   every layer read holds at least 8 sub-elements (128 points) within its
//!   thickness of the surface, and at most 140 sub-elements in all. A layer
//!   thinner than `2^-32 h` is refused: the native depth places points to
//!   `2^-54 h`.
//! * Remainder: the slope majorant of Lean `remainder_norm_le` integrated by
//!   `projection_le_of_witness` at `A = 0`: `sqrt(D int (q^2 h / rho) ||g||^2)`
//!   over the cell, `g = alpha Q(c~, C) - l(lambda_d)` the slope density of
//!   the remainder (`remainder_inner`), `lambda_d` the declared drift load
//!   and `C` the reference. Exact in depth for the polynomial `g` on the
//!   fine mesh and in time by five Gauss points (`||g||^2` is of degree
//!   eight in `theta`); the majorant exceeds the true remainder by at most
//!   `sqrt(1 + 4 Q / pi^2)`, `Q = q^2 h^2`, since `||K||^2 <= 4 / pi^2` on
//!   the unit depth. Beside it, `int sqrt(q^2 h / rho) ||g||` without the
//!   Cauchy Schwarz step in time.
//!
//! Invariant: every time read is resolved in depth as above, or the
//! proposer refuses. Not claimed: the supremum between samples, and the
//! mass word's `|U|` integrated by Gauss points; the words stay float
//! proposals for the caller to pad.
use super::super::super::{PiecewiseCoefficients, PiecewiseModeCoefficients, T9_ELEMENTS, basis};
use super::super::interpolate;
use super::profile::StepProfile;
use super::surrogate::{DriftTerms, LEAN_KERNELS, combine, kernel, left};
use super::{DriftReceipt, NODES, along_wind};
use crate::free_surface::response::basis::GAUSS;
use crate::free_surface::response::{MODES, Phase};

/// Catalogue indices of the along-wind modes, in the order of the kernels'
/// `SHARP_MODES`.
const ALONG: [usize; 2] = [0, 2];

/// Gauss-Legendre nodes and weights on `[0, 1]`, five points.
const TIME: [(f64, f64); 5] = [
    (0.046_910_077_030_668, 0.118_463_442_528_095),
    (0.230_765_344_947_158, 0.239_314_335_249_683),
    (0.5, 0.284_444_444_444_444),
    (0.769_234_655_052_842, 0.239_314_335_249_683),
    (0.953_089_922_969_332, 0.118_463_442_528_095),
];

/// Points per sub-element of the fine mesh (16-point Gauss).
const POINTS: usize = 16;

/// First spacing of the fine mesh per thickness of the thinnest layer read.
const FIRST_SPACING: f64 = 0.25;
/// Grading ratio of the fine mesh below the surface.
const GRADING: f64 = 1.2;
/// Thinnest layer the fine mesh resolves, per depth: `2^-32`.
const THINNEST: f64 = 1.0 / 4_294_967_296.0;
/// Onset piece per duration, `eps = 2^-20`: ages below `eps D` are bounded.
const ONSET_PIECE: f64 = 1.0 / 1_048_576.0;
/// Ratio of the added sample ages of a cell that starts near the onset, and
/// their number at most: `(5/4)^66 > 2 / eps`, the ratio of `tau_1 < 2 D` to
/// `eps D`.
const AGE_RATIO: f64 = 1.25;
const AGES: usize = 66;

/// Why the proposer makes no proposal.
#[derive(Clone, Copy, Debug, PartialEq, thiserror::Error)]
pub enum DriftPremiseRefusal {
    /// The thinnest layer the cell's samples read, `delta` m, is below
    /// `floor = 2^-32 h`, where native depths no longer resolve it.
    #[error("drift layer of {delta} m is thinner than the resolved {floor} m")]
    Unresolved { delta: f64, floor: f64 },
}

/// The fine depth mesh: edges at the T9 nodes and at depths `y0 r^k` below
/// the surface, 16 Gauss points per sub-element, tails by a degree-15
/// Legendre projection per sub-element. Every split level of the far words
/// is a T9 node ([`DepthNode`]), so a mesh boundary by construction.
struct Fine {
    widths: Vec<f64>,
    points: Vec<FinePoint>,
    nodes: [(f64, f64); POINTS],
    legendre: [[f64; POINTS + 2]; POINTS],
}

struct FinePoint {
    element: usize,
    sigma: f64,
    s: f64,
    /// The upper edge of the point's sub-element: the point is far of a
    /// split level when its sub-element lies below it.
    upper: f64,
    weight: f64,
    node: usize,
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

impl Fine {
    /// The mesh resolving `thinnest`, the thinnest layer read (`None`: no
    /// layer, the T9 mesh refined by nothing).
    fn layered(depth: f64, thinnest: Option<f64>) -> Result<Self, DriftPremiseRefusal> {
        let Some(delta) = thinnest else {
            return Ok(Self::graded(depth, depth, GRADING));
        };
        let floor = THINNEST * depth;
        if delta.is_nan() || delta < floor {
            return Err(DriftPremiseRefusal::Unresolved { delta, floor });
        }
        Ok(Self::graded(depth, FIRST_SPACING * delta, GRADING))
    }

    fn graded(depth: f64, y0: f64, ratio: f64) -> Self {
        // The T9 boundaries, the domain's ends among them, are kept; a
        // graded edge closer than `1e-14` to a kept or an earlier edge is
        // dropped, so no merge removes a T9 boundary or an end.
        let mut edges: Vec<f64> = (0..=T9_ELEMENTS).map(left).collect();
        edges[T9_ELEMENTS] = 1.0;
        let mut y = y0;
        while y < depth {
            let edge = 1.0 - y / depth;
            if edges.iter().all(|kept| (kept - edge).abs() >= 1e-14) {
                edges.push(edge);
            }
            y *= ratio;
        }
        edges.sort_by(f64::total_cmp);
        edges.dedup();
        let mut nodes = [(0.0, 0.0); POINTS];
        for (k, &(x, w)) in GAUSS.iter().enumerate() {
            nodes[7 - k] = (-x, w);
            nodes[8 + k] = (x, w);
        }
        let legendre = std::array::from_fn(|q| {
            let p = legendre_to(nodes[q].0, POINTS + 1);
            std::array::from_fn(|j| p[j])
        });
        let mut widths = Vec::new();
        let mut points = Vec::new();
        for pair in edges.windows(2) {
            let (a, b) = (pair[0], pair[1]);
            let element = (0..T9_ELEMENTS)
                .rev()
                .find(|&e| left(e) <= a + 1e-15)
                .unwrap_or(0);
            let width = b - a;
            widths.push(width);
            for (node, &(x, w)) in nodes.iter().enumerate() {
                let s = a + width * 0.5 * (1.0 + x);
                points.push(FinePoint {
                    element,
                    sigma: (s - left(element)) / basis::width(element),
                    s,
                    upper: b,
                    weight: 0.5 * width * w,
                    node,
                });
            }
        }
        Self {
            widths,
            points,
            nodes,
            legendre,
        }
    }

    /// `int_s^1 f` at every point.
    fn tail(&self, f: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0; f.len()];
        let mut above = 0.0;
        for k in (0..self.widths.len()).rev() {
            let range = k * POINTS..(k + 1) * POINTS;
            let values = &f[range.clone()];
            let coefficients: [f64; POINTS] = std::array::from_fn(|j| {
                (2 * j + 1) as f64 / 2.0
                    * (0..POINTS)
                        .map(|q| self.nodes[q].1 * values[q] * self.legendre[q][j])
                        .sum::<f64>()
            });
            for (index, point) in self.points[range.clone()].iter().enumerate() {
                let p = &self.legendre[point.node];
                let x = self.nodes[point.node].0;
                let mut within = coefficients[0] * (1.0 - x);
                for j in 1..POINTS {
                    within += coefficients[j] * (p[j - 1] - p[j + 1]) / (2 * j + 1) as f64;
                }
                out[k * POINTS + index] = 0.5 * self.widths[k] * within + above;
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

/// The weights `(3 t^2 - 4 t + 1, 9/2 t (1 - t), 3/2 t^2 - t/2)` of the node
/// values at `theta = 0, 1/3, 1`.
fn lagrange(theta: f64) -> [f64; NODES] {
    [
        3.0 * theta * theta - 4.0 * theta + 1.0,
        4.5 * theta * (1.0 - theta),
        1.5 * theta * theta - 0.5 * theta,
    ]
}

/// `sup |l_i|` over `[a, b]`: at the ends and at each weight's vertex.
fn lagrange_sup([a, b]: [f64; 2]) -> [f64; NODES] {
    const VERTEX: [f64; NODES] = [2.0 / 3.0, 0.5, 1.0 / 6.0];
    let (left, right) = (lagrange(a), lagrange(b));
    std::array::from_fn(|i| {
        let inner = if a < VERTEX[i] && VERTEX[i] < b {
            lagrange(VERTEX[i])[i].abs()
        } else {
            0.0
        };
        left[i].abs().max(right[i].abs()).max(inner)
    })
}

/// Slots of the layer words: the cross word and the two linear words; the
/// others are quadratic.
const CROSS: usize = 2;
const LINEAR: [usize; 2] = [7, 8];

/// The seminorm of each functional from its word (the root of a quadratic
/// word); the cross slot is unused.
fn seminorms(words: [f64; 9]) -> [f64; 9] {
    let mut out = words.map(f64::sqrt);
    for k in LINEAR {
        out[k] = words[k];
    }
    out[CROSS] = 0.0;
    out
}

/// Words of `c - c~` over the onset piece from the true words at its end
/// and the node surrogates' words: per functional `N(c) + sum_i L_i
/// N(c~_i)`, `L_i = sup |l_i|`, squared for a quadratic word; the cross
/// word `N_W N_V` (Cauchy Schwarz).
fn onset_words(truth: [f64; 9], nodes: [[f64; 9]; NODES], sup: [f64; NODES]) -> [f64; 9] {
    let truth = seminorms(truth);
    let nodes = nodes.map(seminorms);
    let norm: [f64; 9] =
        std::array::from_fn(|k| truth[k] + (0..NODES).map(|i| sup[i] * nodes[i][k]).sum::<f64>());
    let mut out = norm.map(|v| v * v);
    for k in LINEAR {
        out[k] = norm[k];
    }
    out[CROSS] = norm[0] * norm[1];
    out
}

fn raise(words: &mut [f64; 9], by: [f64; 9]) {
    for (word, value) in words.iter_mut().zip(by) {
        *word = word.max(value);
    }
}

/// A time a proposal reads: `theta` in the cell, for the surrogate, and the
/// profile age there, for the profile, held apart so that no age is formed
/// through an absolute time.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Sample {
    theta: f64,
    age: f64,
}

/// The onset piece `[a, b]` of a cell in `theta` (profile ages in `(0, eps
/// D)`), and `anchor`, of age exactly `eps D`, at or after `b`.
#[derive(Clone, Copy, Debug)]
struct OnsetPiece {
    piece: [f64; 2],
    anchor: Sample,
}

/// The times a proposal reads: samples with `theta` in `[0, 1]` and no layer
/// or a layer at least as thick as at the onset anchor, the onset piece, and
/// the thinnest layer read.
#[derive(Clone, Debug)]
struct SamplePlan {
    samples: Vec<Sample>,
    onset: Option<OnsetPiece>,
    thinnest: Option<f64>,
}

/// Mode constants in physical units.
struct Constants {
    alpha: f64,
    square: f64,
    mass: f64,
    omega: f64,
    slope: f64,
}

/// `(P_p, R_p)`, the slope and value densities against the test slope and
/// value of phase `p` of Lean `driftVolume` without `alpha`, at kernels `k`,
/// state slopes `f`, values `value`, top values `z`, height `eta`.
fn densities(
    k: &[f64; LEAN_KERNELS],
    f: [f64; 2],
    value: [f64; 2],
    z: [f64; 2],
    eta: Phase,
    c: &Constants,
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

/// Slopes, values and top values of a mode state at the fine points.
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

/// The nine layer functionals of kernels at the fine points, split at
/// `level` (Lean `PhysicalLayerAt`, physical units).
fn layer_words(
    fine: &Fine,
    k: &[[f64; LEAN_KERNELS]],
    h: f64,
    square: f64,
    level: f64,
) -> [f64; 9] {
    use kernel::*;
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
        let far = if point.upper <= level { 1.0 } else { 0.0 };
        let w = point.weight;
        out[0] += w * weight * weight;
        out[1] += w * carry * carry;
        out[2] += w * weight * carry;
        out[3] += w * depth * x[SPEED] * x[SPEED];
        out[4] += far * w * depth * x[SPEED] * x[SPEED];
        out[5] += w * depth.powi(3) * x[SHEAR] * x[SHEAR];
        out[6] += far * w * depth.powi(3) * x[SHEAR] * x[SHEAR];
        out[7] += w * x[SPEED].abs() * depth.sqrt();
        out[8] += w * (real * real + imag * imag);
    }
    out[2] = out[2].abs();
    out[8] = out[8].sqrt();
    out
}

/// A node of the depth mesh, `0..=T9_ELEMENTS`: the split level of the
/// layer words, which the allowance kernel admits only at a node (the level
/// word of `DriftLayerWordsV1`). Every split level is a boundary of the
/// proposer's mesh by construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepthNode(usize);

impl DepthNode {
    /// The node `index`, refused past `T9_ELEMENTS`.
    pub const fn new(index: usize) -> Option<Self> {
        if index <= T9_ELEMENTS {
            Some(Self(index))
        } else {
            None
        }
    }

    pub const fn index(self) -> usize {
        self.0
    }

    /// Its native depth: the descriptor's exact Q32 fraction, the edge of
    /// the mesh at this node.
    pub fn level(self) -> f64 {
        left(self.0)
    }
}

/// Float proposals of one drift-aware cell's premise words, per along-wind
/// mode in the order of `SHARP_MODES`.
#[derive(Clone, Copy, Debug)]
pub struct DriftPremiseProposal {
    /// `weight, carry, cross, speed, speedFar, shear, shearFar, mass, lift`
    /// of `c - c~`, maxima over the samples and the onset piece's bound
    /// (physical units of `DriftLayerWordsV1`; no surface word: it is zero).
    pub difference: [[f64; 9]; 2],
    /// The same functionals of the true profile `c`, maxima over the
    /// samples and the onset anchor.
    pub truth: [[f64; 9]; 2],
    /// `sqrt(D int (q^2 h / rho) ||g||^2)`, the remainder row's root.
    pub remainder: [f64; 2],
    /// `int sqrt(q^2 h / rho) ||g||`, the majorant before Cauchy Schwarz.
    pub integrated: [f64; 2],
    /// The true surface speed `|U_s|` at the cell's end, its largest on the
    /// cell, m/s.
    pub surface: f64,
}

impl DriftReceipt<'_> {
    /// Proposes the premise words of this cell: the layer functionals of
    /// `c - c~` split at the depth node `level`, an edge of the mesh, at the sample
    /// times of the module doc, with the onset piece bounded, and the slope
    /// majorant of the remainder of the declared drift load. A crosswind or
    /// zero-wind cell proposes zeros. Proposals only: no supremum. The far
    /// words are quadratures of the sub-elements below the node. Refuses a
    /// cell whose thinnest layer read is below `2^-32 h`.
    pub fn propose_premise(
        &self,
        level: DepthNode,
    ) -> Result<DriftPremiseProposal, DriftPremiseRefusal> {
        let plan = self.sample_plan();
        let fine = Fine::layered(self.operator().parameters.values()[0], plan.thinnest)?;
        Ok(self.propose_on(&fine, &plan, level.level()))
    }

    /// Profile age at `theta`, `(start - onset) + theta D`: the difference
    /// of the two words is exact when they are close (Sterbenz), so an age
    /// below the start's ulp is not rounded away through an absolute time.
    fn age(&self, theta: f64) -> f64 {
        (self.start() - self.layer.onset()) + theta * self.duration()
    }

    fn sample(&self, theta: f64) -> Sample {
        Sample {
            theta,
            age: self.age(theta),
        }
    }

    fn sample_plan(&self) -> SamplePlan {
        let [_, rho, mu, ..] = self.operator().parameters.values();
        let duration = self.duration();
        let mut samples: Vec<Sample> = [0.0, 1.0 / 3.0, 1.0]
            .into_iter()
            .chain(TIME.iter().map(|&(theta, _)| theta))
            .map(|theta| self.sample(theta))
            .collect();
        let (first, last) = (self.age(0.0), self.age(1.0));
        let mut onset = None;
        if self.layer.shear() > 0.0 && last > 0.0 {
            let floor = ONSET_PIECE * duration;
            if first < floor {
                let anchor = Sample {
                    theta: (floor - first) / duration,
                    age: floor,
                };
                onset = Some(OnsetPiece {
                    piece: [(-first / duration).max(0.0), anchor.theta.min(1.0)],
                    anchor,
                });
            }
            if first < duration {
                let mut tau = last;
                for _ in 0..AGES {
                    tau /= AGE_RATIO;
                    if tau <= first.max(floor) {
                        break;
                    }
                    samples.push(Sample {
                        theta: (tau - first) / duration,
                        age: tau,
                    });
                }
            }
        }
        if let Some(piece) = onset {
            samples.retain(|sample| sample.age <= 0.0 || sample.age >= piece.anchor.age);
            if piece.anchor.theta <= 1.0 {
                samples.push(piece.anchor);
            }
        }
        let thinnest = samples
            .iter()
            .chain(onset.as_ref().map(|piece| &piece.anchor))
            .filter(|sample| sample.age > 0.0 && self.layer.shear() > 0.0)
            .map(|sample| (mu / rho * sample.age).sqrt())
            .reduce(f64::min);
        SamplePlan {
            samples,
            onset,
            thinnest,
        }
    }

    fn propose_on(&self, fine: &Fine, plan: &SamplePlan, level: f64) -> DriftPremiseProposal {
        let operator = self.operator();
        let [h, rho, mu, ..] = operator.parameters.values();
        let nu = mu / rho;
        let n = fine.points.len();
        let profile = |age: f64| StepProfile::new(self.layer.shear(), nu, h, age);
        let mut out = DriftPremiseProposal {
            difference: [[0.0; 9]; 2],
            truth: [[0.0; 9]; 2],
            remainder: [0.0; 2],
            integrated: [0.0; 2],
            surface: profile(self.age(1.0)).surface_speed().abs(),
        };
        for (position, &m) in ALONG.iter().enumerate() {
            let mat = &operator.matrices[m];
            if !along_wind(mat) {
                continue;
            }
            let c = Constants {
                alpha: mat.wave[0],
                square: mat.square,
                mass: rho * h,
                omega: rho * h / mat.relative,
                slope: rho / mat.square,
            };
            let nodes = self.surrogates.each_ref().map(|node| node.modes[m]);
            let interpolated = |theta: f64, element: usize, sigma: f64| -> [f64; LEAN_KERNELS] {
                let l = lagrange(theta);
                let at = nodes.each_ref().map(|node| node.at(element, sigma));
                std::array::from_fn(|j| (0..NODES).map(|i| l[i] * at[i][j]).sum())
            };
            let words = |k: &[[f64; LEAN_KERNELS]]| layer_words(fine, k, h, c.square, level);
            let truth = |age: f64| -> Vec<[f64; LEAN_KERNELS]> {
                let profile = profile(age);
                let kinetic = DriftTerms::KINETIC;
                let at = |s: f64| combine(profile.at(s).to_array(), c.alpha, c.square, nu, kinetic);
                fine.points.iter().map(|point| at(point.s)).collect()
            };
            for &Sample { theta, age } in &plan.samples {
                let truth = truth(age);
                let difference: Vec<[f64; LEAN_KERNELS]> = truth
                    .iter()
                    .zip(&fine.points)
                    .map(|(t, point)| {
                        let approximate = interpolated(theta, point.element, point.sigma);
                        std::array::from_fn(|k| t[k] - approximate[k])
                    })
                    .collect();
                raise(&mut out.difference[position], words(&difference));
                raise(&mut out.truth[position], words(&truth));
            }
            if let Some(onset) = plan.onset {
                let anchor = words(&truth(onset.anchor.age));
                let surrogate = nodes.each_ref().map(|node| {
                    let kernels: Vec<[f64; LEAN_KERNELS]> = fine
                        .points
                        .iter()
                        .map(|point| node.at(point.element, point.sigma))
                        .collect();
                    words(&kernels)
                });
                let bound = onset_words(anchor, surrogate, lagrange_sup(onset.piece));
                raise(&mut out.difference[position], bound);
                raise(&mut out.truth[position], anchor);
            }
            let mut square = 0.0;
            let mut integrated = 0.0;
            for (theta, weight) in TIME {
                let value: PiecewiseCoefficients =
                    interpolate(self.source(), self.stages(), theta, self.duration(), false);
                let (state, top) = readers(fine, &value[m]);
                let l = lagrange(theta);
                let mut lambda = PiecewiseModeCoefficients::ZERO;
                for (i, slot) in lambda.poloidal.iter_mut().enumerate() {
                    for (p, component) in slot.iter_mut().enumerate() {
                        *component = (0..NODES).map(|k| l[k] * self.declared[k][m][i][p]).sum();
                    }
                }
                let (declared, _) = readers(fine, &lambda);
                let mut slope = [vec![0.0; n], vec![0.0; n]];
                let mut carried = [vec![0.0; n], vec![0.0; n]];
                for (index, point) in fine.points.iter().enumerate() {
                    let k = interpolated(theta, point.element, point.sigma);
                    let [slopes, values] = state[index];
                    let d = densities(&k, slopes, values, top, value[m].height, &c);
                    let [lambda_slope, lambda_value] = declared[index];
                    for p in 0..2 {
                        slope[p][index] = c.alpha * d[p][0] - c.omega * lambda_slope[p];
                        carried[p][index] = c.alpha * d[p][1] - c.mass * lambda_value[p];
                    }
                }
                let mut norm = 0.0;
                for p in 0..2 {
                    let tail = fine.tail(&carried[p]);
                    for (index, point) in fine.points.iter().enumerate() {
                        let g = slope[p][index] + tail[index];
                        norm += point.weight * g * g;
                    }
                }
                square += weight * norm / c.omega;
                integrated += weight * (norm / c.omega).sqrt();
            }
            out.remainder[position] = self.duration() * square.sqrt();
            out.integrated[position] = self.duration() * integrated;
        }
        out
    }
}

const _: () = assert!(MODES == 3 && ALONG[0] != ALONG[1]);

#[cfg(test)]
mod tests;
