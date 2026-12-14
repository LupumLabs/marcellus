//! Drift allowance of the sharp lane's radius steps, checked on exact reader
//! moments. The moments against an independent rational oracle on a
//! synthetic packet and against floating quadrature of the stepper's own
//! basis on actual packets; the rows against Lean `AllowanceRows`
//! transcribed at the model point on media with `h != 1` and `k0 != 1`, with
//! two unit traps; a refusal control for every variant; the checked
//! allowance in the refined chain of four sharp cells, on layer words
//! checked against the step profile (`evaluate_step_layer`, sharp_layer.rs)
//! and, on the first step of each sharp cell, the same words assumed, with
//! the same allowance; and the full 8 s at 10 and 5 m/s (ignored; run in
//! release).
//!
//! The layer words come from the proposer here, outside the kernel: closed
//! forms of the half-space step profile `U = 2 S d ierfc(y / 2d)`,
//! `g = S erfc(y / 2d)`, `d = sqrt(nu t1)`, `y = h (1 - s)`, at the end `t1`
//! of each sharp cell, in native norms (`||f||^2 = (1/h) int_0^h f^2 dy`),
//! integrated to `y = inf` and bounded above in exact rationals with the
//! basis words (`pi_lo <= pi <= pi_hi`, `psi >= pi^(-1/2)`, the cell's
//! `sigma >= (nu t1)^(1/4)`), then rounded up to binary64:
//!
//! ```text
//! weight     4 S^2 d^3 / (h sqrt(2 pi))           <= 4 S^2 d^2 sigma^2 psi r / h,  r >= 2^(-1/2)
//! speed      (4 - pi) S^2 d^4 / (pi h^2)          <= (4 / pi_lo - 1) S^2 d^4 / h^2
//! shear      (3 - 8 / pi) S^2 d^4 / h^4           <= (3 - 8 / pi_hi) S^2 d^4 / h^4
//! speedFar   S^2 d^4 e^(-2 x0^2) / (pi x0^4 h^2)   ierfc(x) <= e^(-x^2) / (2 sqrt(pi) x^2)
//! shearFar   4 S^2 d^4 e^(-2 x0^2) / (pi h^4)      erfc(x) <= e^(-x^2) / (sqrt(pi) x)
//! mass       2^(9/2) Gamma(7/4) S d^(5/2) / (15 sqrt(pi) h^(3/2)),  Gamma(7/4) <= 1
//! surface    U_s = 2 S d / sqrt(pi)
//! carry      (2 S d^2 / h + J / (q^2 h))^2         J = Jp / sqrt(h), the jet word
//! cross      (2 + 4 / pi) S^2 d^4 / h^2 + sqrt(weight) J / (q^2 h)
//! lift       Cp / sqrt(h), the lift word
//! ```
//!
//! with `x0 = h (1 - s0) / (2 d)`, `e^(-z) <= 1 / (1 + z + z^2/2 + z^3/6)`,
//! the far words capped by the whole ones, and `q^2 = k0^2 |n|^2`. The carry
//! and cross words use `physicalCarry = Kstar U + trace(U chi) +
//! jetKernel / (q^2 h)` with `0 <= Kstar U, trace(U chi) <= S d^2 / h`, and
//! `<W, Kstar U> = 4 S^2 d^4 / (pi h^2)`. `Jp` and `Cp` are the sharp lane's
//! majorants (`ports`), bounds of Lean `StepAt` there.
use super::definite::above;
use super::port::{approximate, upper, words};
use super::port_allowance::{Solved, below, ratio_to_f64, upper_root};
use super::sharp::f;
use super::sharp_history::{CELLS, MODEL_5, joint_sum, reserve, words_above};
use super::sharp_radius::{
    Charges, DURATION, FINE, FINE_CHARGES, STEPS, charged, exact_start, height, history, propose,
    root, water,
};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
};
use navier::free_surface::response::piecewise_flow::{
    PiecewiseCoefficients, PiecewiseFlowLimits, PiecewiseModeCoefficients, PiecewiseOperator,
};
use navier::free_surface::response::{Budget, MODES};
use std::time::{Duration, Instant};

/// The split node of every proposal: `s0 = 1 - 2^-6`, the top 15.6 mm.
pub(super) const NODE: usize = 5;

fn radius_value(w: RadiusWordsV1) -> Q {
    super::port::exact(w)
}

/// `s0` of a node as its binary64 word.
pub(super) fn level(node: usize) -> u64 {
    (DepthDescriptorV1::NODES_Q32[node] as f64 / 4_294_967_296.0).to_bits()
}

/// Least binary64 `r` with `r^2 >= x`, exactly.
fn root_above(x: &Q) -> f64 {
    least(ratio_to_f64(x).sqrt().max(f64::MIN_POSITIVE), |r| {
        r * r >= *x
    })
}

/// `e^(-z) <= 1 / (1 + z + z^2/2 + z^3/6)` for `z >= 0`.
fn decay(z: &Q) -> Q {
    q(1) / (q(1) + z + z * z / q(2) + z * z * z / q(6))
}

/// The proposer's physical layer words of the mode at `position` of
/// `SHARP_MODES` on the sharp cell `cell` of `model`'s wind, split at `node`
/// (module documentation).
pub(super) fn layer_words(
    model: &Model,
    position: usize,
    cell: &SharpCellWordsV1,
    node: usize,
) -> DriftLayerWordsV1 {
    step_words(model, position, cell, node).0
}

/// The proposer's layer words with the root words and far branches of Lean
/// `LayerClosedRows` they were built on: each root the least binary64 word
/// of its row, each far word the smaller of the far and whole forms, the
/// branch the one it took.
pub(super) fn step_words(
    model: &Model,
    position: usize,
    cell: &SharpCellWordsV1,
    node: usize,
) -> (DriftLayerWordsV1, StepLayerCandidatesV1) {
    let (h, s, psi) = (&model.h, &model.shear, &model.psi);
    let t1 = value(cell.end);
    let sigma = value(cell.root);
    let d2 = &model.nu * &t1;
    let d4 = &d2 * &d2;
    let s2 = s * s;
    let sigma2 = &sigma * &sigma;
    let half_word = least(0.5_f64.sqrt(), |r| q(2) * r * r >= q(1));
    let two_word = least(2_f64.sqrt(), |r| r * r >= q(2));
    let inverse_word = least(1.0 / ratio_to_f64(h).sqrt(), |r| r * r * h >= q(1));
    let (half, two, inverse) = (exact(half_word), exact(two_word), exact(inverse_word));
    let weight = q(4) * &s2 * &d2 * &sigma2 * psi * &half / h;
    let speed = (q(4) / &model.pi_lo - q(1)) * &s2 * &d4 / (h * h);
    let shear = (q(3) - q(8) / &model.pi_hi) * &s2 * &d4 / h.pow(4);
    let s0 = Q::new(
        BigInt::from(DepthDescriptorV1::NODES_Q32[node]),
        BigInt::from(1_u64 << 32),
    );
    let smaller = |far: Q, whole: &Q| {
        if far < *whole {
            (far, FarBranch::Far)
        } else {
            (whole.clone(), FarBranch::Whole)
        }
    };
    let ((speed_far, speed_branch), (shear_far, shear_branch)) = if node == 0 {
        ((q(0), FarBranch::Empty), (q(0), FarBranch::Empty))
    } else if node == 9 {
        (
            (speed.clone(), FarBranch::Whole),
            (shear.clone(), FarBranch::Whole),
        )
    } else {
        let y0 = h * (q(1) - &s0);
        let x2 = &y0 * &y0 / (q(4) * &d2);
        let e = decay(&(q(2) * &x2));
        let tail = &s2 * &d4 * &e / (&model.pi_lo * &x2 * &x2 * h * h);
        let deep = q(4) * &s2 * &d4 * &e / (&model.pi_lo * h.pow(4));
        (smaller(tail, &speed), smaller(deep, &shear))
    };
    let mass = q(16) * &two / q(15) * psi * s * &d2 * &sigma * &inverse / h;
    let surface = q(2) * s * &sigma2 * psi;
    let ports = ports(model, position, &t1, &sigma);
    let (jet, lift) = (&ports.jet * &inverse, &ports.lift * &inverse);
    let spread = &jet / (&model.modes[position].q2 * h);
    let carry = (q(2) * s * &d2 / h + &spread).pow(2);
    let weight_word = above(&weight);
    let weight_root = root_above(&value(weight_word));
    let cross = (q(2) + q(4) / &model.pi_lo) * &s2 * &d4 / (h * h) + exact(weight_root) * &spread;
    let words = DriftLayerWordsV1 {
        level: level(node),
        weight: weight_word,
        carry: above(&carry),
        cross: above(&cross),
        speed: above(&speed),
        speed_far: above(&speed_far),
        shear: above(&shear),
        shear_far: above(&shear_far),
        mass: above(&mass),
        lift: above(&lift),
        surface: above(&surface),
    };
    let candidates = StepLayerCandidatesV1 {
        half: half_word.to_bits(),
        two: two_word.to_bits(),
        inverse: inverse_word.to_bits(),
        weight: weight_root.to_bits(),
        speed_far: speed_branch,
        shear_far: shear_branch,
    };
    (words, candidates)
}

/// The words of both modes on one sharp cell.
pub(super) fn layer_pair(
    model: &Model,
    cell: &SharpCellWordsV1,
    node: usize,
) -> [DriftLayerWordsV1; 2] {
    [0, 1].map(|position| layer_words(model, position, cell, node))
}

/// The words of both modes held as the caller's premise.
pub(super) fn assumed_layers(layer: &[DriftLayerWordsV1; 2]) -> [DriftLayer<'static>; 2] {
    layer.map(DriftLayer::Assumed)
}

/// The layers of both modes on the sharp cell at `position` of `history`,
/// checked against the step profile from the proposer's words.
pub(super) fn step_pair<'b>(
    history: &SharpHistoryAssessment<'b>,
    model: &Model,
    position: usize,
    node: usize,
) -> [StepLayer<'b>; 2] {
    let cell = *history.words(position).unwrap();
    std::array::from_fn(|i| {
        let (words, candidates) = step_words(model, i, &cell, node);
        evaluate_step_layer(history, position, SHARP_MODES[i], &words, &candidates).unwrap()
    })
}

/// The six moments of one mode in the order slope, value, upper, curvature,
/// slopes, height.
pub(super) type Six = [Q; 6];

fn six(m: &DriftReaderMoments) -> Six {
    [
        m.slope(),
        m.value(),
        m.upper(),
        m.curvature(),
        m.slopes(),
        m.height(),
    ]
    .map(ratio)
}

pub(super) fn readers(packet: &PiecewiseCellWordsV1, node: usize) -> [Six; 2] {
    evaluate_drift_readers(packet, [level(node); 2])
        .unwrap()
        .each_ref()
        .map(six)
}

/// A unit trap of the transcription: the physical words at the model point
/// (`modelWords` skipped), or the rows at the physical point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Trap {
    None,
    Unscaled,
    Physical,
}

/// Lean's point of one mode: depth, density, viscosity, `waveSquare` and the
/// cell's duration; `|windWave| = 1`.
pub(super) struct LeanPoint {
    depth: Q,
    density: Q,
    viscosity: Q,
    wave_square: Q,
    duration: Q,
}

pub(super) fn lean_point(packet: &PiecewiseCellWordsV1, position: usize, trap: Trap) -> LeanPoint {
    let [h, rho, mu, _, _, k0] = packet.parameters.map(word);
    let n = WAVES[SHARP_MODES[position]];
    let count = q(i64::from(n[0] * n[0] + n[1] * n[1]));
    let duration = word(packet.duration);
    if trap == Trap::Physical {
        return LeanPoint {
            depth: h,
            density: rho,
            viscosity: mu,
            wave_square: &k0 * &k0 * count,
            duration,
        };
    }
    LeanPoint {
        depth: &k0 * h,
        density: rho / &k0,
        viscosity: &k0 * mu,
        wave_square: count,
        duration,
    }
}

/// Lean `modelWords k0`, transcribed, in field order: weight, carry, cross,
/// speed, speedFar, shear, shearFar, mass, lift, surface.
pub(super) fn lean_words(
    packet: &PiecewiseCellWordsV1,
    w: &DriftLayerWordsV1,
    trap: Trap,
) -> [Q; 10] {
    let k0 = word(packet.parameters[5]);
    let (k1, k2) = if trap == Trap::Unscaled {
        (q(1), q(1))
    } else {
        (k0.clone(), &k0 * &k0)
    };
    [
        &k2 * word(w.weight),
        &k2 * word(w.carry),
        &k2 * word(w.cross),
        &k2 * word(w.speed),
        &k2 * word(w.speed_far),
        word(w.shear),
        word(w.shear_far),
        &k1 * word(w.mass),
        word(w.lift),
        &k1 * word(w.surface),
    ]
}

/// A row of `AllowanceRows`, in the kernel's refusal order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Row {
    Duration,
    Scale,
    Traction,
    Slope,
    Value,
    Slopes,
    Height,
    Lead,
    Speed,
    Shear,
    Total,
}

const ROWS: [Row; 11] = [
    Row::Duration,
    Row::Scale,
    Row::Traction,
    Row::Slope,
    Row::Value,
    Row::Slopes,
    Row::Height,
    Row::Lead,
    Row::Speed,
    Row::Shear,
    Row::Total,
];

fn field(c: &mut DriftModeAllowanceV1, row: Row) -> &mut RadiusWordsV1 {
    match row {
        Row::Duration => &mut c.duration,
        Row::Scale => &mut c.scale,
        Row::Traction => &mut c.traction,
        Row::Slope => &mut c.slope,
        Row::Value => &mut c.value,
        Row::Slopes => &mut c.slopes,
        Row::Height => &mut c.height,
        Row::Lead => &mut c.lead,
        Row::Speed => &mut c.speed,
        Row::Shear => &mut c.shear,
        Row::Total => &mut c.allowance,
    }
}

/// `omega = rho / (waveSquare depth)` and `m = rho depth`.
fn omega_mass(p: &LeanPoint) -> (Q, Q) {
    (
        &p.density / (&p.wave_square * &p.depth),
        &p.density * &p.depth,
    )
}

fn gram(p: &LeanPoint, w: &[Q; 10], m: &Six, slope: &Q, value: &Q) -> Q {
    let (omega, mass) = omega_mass(p);
    &omega * &omega * &w[0] * &m[0]
        + q(2) * (&omega * &mass) * &w[2] * (slope * value)
        + &mass * &mass * &w[1] * &m[1]
}

fn total(p: &LeanPoint, w: &[Q; 10], r: &DriftModeAllowanceV1) -> Q {
    let (omega, mass) = omega_mass(p);
    let x = |w: RadiusWordsV1| radius_value(w);
    x(r.traction) * &w[9] * x(r.height)
        + x(r.scale)
            * x(r.duration)
            * (x(r.lead)
                + &omega * (x(r.speed) + &p.depth * x(r.shear))
                + &mass * (&w[7] * x(r.slopes))
                + &p.density / &p.wave_square * (&w[8] * x(r.height)))
}

/// The first row of Lean `AllowanceRows` that fails at the candidates, in
/// the kernel's order, or none.
fn lean_rows(p: &LeanPoint, w: &[Q; 10], m: &Six, r: &DriftModeAllowanceV1) -> Option<Row> {
    let x = |w: RadiusWordsV1| radius_value(w);
    let holds = [
        p.duration <= x(r.duration).pow(2),
        &p.wave_square * &p.depth <= &p.density * x(r.scale).pow(2),
        &p.viscosity * &p.viscosity * &p.wave_square <= q(4) * x(r.traction).pow(4),
        m[0] <= x(r.slope).pow(2),
        m[1] <= x(r.value).pow(2),
        m[4] <= x(r.slopes).pow(2),
        m[5] <= x(r.height).pow(2),
        gram(p, w, m, &x(r.slope), &x(r.value)) <= x(r.lead).pow(2),
        &w[3] * &m[2] + &w[4] * &m[3] <= x(r.speed).pow(2),
        &w[5] * &m[2] + &w[6] * &m[3] <= q(2) * x(r.shear).pow(2),
        total(p, w, r) <= x(r.allowance),
    ];
    ROWS.into_iter()
        .zip(holds)
        .find(|(_, ok)| !ok)
        .map(|(row, _)| row)
}

/// The least binary64 words that pass the transcribed rows of one mode.
pub(super) fn lean_least(p: &LeanPoint, w: &[Q; 10], m: &Six) -> DriftModeAllowanceV1 {
    let fourth = &p.viscosity * &p.viscosity * &p.wave_square;
    let traction = words(least(ratio_to_f64(&fourth).powf(0.25), |r| {
        q(4) * r.pow(4) >= fourth
    }));
    let slope = upper_root(&m[0]);
    let value = upper_root(&m[1]);
    let mut out = DriftModeAllowanceV1 {
        duration: upper_root(&p.duration),
        scale: upper_root(&(&p.wave_square * &p.depth / &p.density)),
        traction,
        slope,
        value,
        slopes: upper_root(&m[4]),
        height: upper_root(&m[5]),
        lead: upper_root(&gram(p, w, m, &radius_value(slope), &radius_value(value))),
        speed: upper_root(&(&w[3] * &m[2] + &w[4] * &m[3])),
        shear: upper_root(&((&w[5] * &m[2] + &w[6] * &m[3]) / q(2))),
        allowance: RadiusWordsV1::ZERO,
    };
    let sum = total(p, w, &out);
    out.allowance = upper(&sum, ratio_to_f64(&sum));
    out
}

/// The least candidates of the transcribed rows of both modes and the joint
/// row `a_0^2 + a_2^2 <= 2 B^2`.
pub(super) fn least_candidates(
    packet: &PiecewiseCellWordsV1,
    layer: &[DriftLayerWordsV1; 2],
    moments: &[Six; 2],
    trap: Trap,
) -> DriftAllowanceCandidatesV1 {
    let modes: [DriftModeAllowanceV1; 2] = std::array::from_fn(|position| {
        let p = lean_point(packet, position, trap);
        let w = lean_words(packet, &layer[position], trap);
        lean_least(&p, &w, &moments[position])
    });
    let joint =
        (radius_value(modes[0].allowance).pow(2) + radius_value(modes[1].allowance).pow(2)) / q(2);
    DriftAllowanceCandidatesV1 {
        modes,
        joint: upper_root(&joint),
    }
}

/// Deterministic dyadic words in `[-2^-scale, 2^-scale]`.
struct Words(u64);

impl Words {
    fn advance(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 40
    }

    fn next(&mut self, scale: i32) -> u64 {
        let k = self.advance() as i64 - (1 << 23);
        (k as f64 * 2f64.powi(-23 - scale)).to_bits()
    }

    /// A step in `-2..=2`.
    fn offset(&mut self) -> i64 {
        (self.advance() % 5) as i64 - 2
    }
}

/// A packet of `medium` whose poloidal and height words are dyadic and
/// nonzero in every mode, phase and node.
fn synthetic(medium: [f64; 6], duration: f64, seed: u64) -> PiecewiseCellWordsV1 {
    let mut packet = super::empty(medium, duration);
    let mut words = Words(seed);
    for mode in 0..MODES {
        for node in 0..3 {
            let state = if node == 0 {
                &mut packet.source[mode]
            } else {
                &mut packet.stages[node - 1][mode]
            };
            for coordinate in state.poloidal.iter_mut() {
                *coordinate = [words.next(6), words.next(6)];
            }
            state.height = [words.next(10), words.next(10)];
        }
    }
    packet
}

fn time_square(a: &[Q; 3]) -> Q {
    (0..3)
        .map(|t| {
            (0..3)
                .map(|u| &a[t] * &a[u] / q((t + u + 1) as i64))
                .sum::<Q>()
        })
        .sum()
}

/// The moments by the root module's rational oracle: Newton interpolation
/// in time, integrated Legendre bubbles, exact space-time monomial moments.
fn oracle_readers(packet: &PiecewiseCellWordsV1, nodes: [usize; 2]) -> [Six; 2] {
    let duration = word(packet.duration);
    std::array::from_fn(|position| {
        let m = SHARP_MODES[position];
        let mut out: Six = std::array::from_fn(|_| q(0));
        for p in 0..2 {
            let mut prefix: [Q; 3] = std::array::from_fn(|_| q(0));
            let mut top = prefix.clone();
            for e in 0..9 {
                let width = exact_width(e);
                let v = oracle_field(packet, &DualNodeWords::ZERO, [m, p], e, [false, false]);
                let c = space_derivative(&v, &width);
                let curvature = &width * tensor_square(&c);
                if e >= nodes[position] {
                    out[2] += &curvature;
                }
                out[3] += curvature;
                out[4] += &width * tensor_square(&v);
                prefix = space_top(&space_integral(&v, &width, &prefix));
                top = space_top(&v);
            }
            let eta = curve([
                packet.source[m].height[p],
                packet.stages[0][m].height[p],
                packet.stages[1][m].height[p],
            ]);
            out[0] += time_square(&top);
            out[1] += time_square(&prefix);
            out[5] += time_square(&eta);
        }
        out.map(|x| x * &duration)
    })
}

#[test]
fn reader_moments_match_the_rational_oracle_on_a_synthetic_packet() {
    let packet = synthetic(BENCHMARK, 0.0625, 7);
    for nodes in [[5, 5], [0, 9], [4, 7]] {
        let kernel = evaluate_drift_readers(&packet, nodes.map(level)).unwrap();
        let oracle = oracle_readers(&packet, nodes);
        for position in 0..2 {
            assert_eq!(six(&kernel[position]), oracle[position], "{nodes:?}");
            assert!(
                oracle[position]
                    .iter()
                    .all(|m| *m > q(0) || nodes[position] == 9)
            );
        }
        // The split reads whole elements: all of them at the bed node, none
        // at the top node.
        if nodes == [0, 9] {
            assert_eq!(oracle[0][2], oracle[0][3]);
            assert_eq!(oracle[1][2], q(0));
        }
    }
    // Twice the duration doubles every moment: `dt = D dtheta`.
    let mut longer = packet.clone();
    longer.duration = 0.125_f64.to_bits();
    let short = readers(&packet, NODE);
    let long = readers(&longer, NODE);
    for position in 0..2 {
        for k in 0..6 {
            assert_eq!(&long[position][k], &(q(2) * &short[position][k]));
        }
    }
}

/// Gauss-Legendre nodes and weights on `[0, 1]`.
pub(super) fn gauss(n: usize) -> Vec<(f64, f64)> {
    (0..n)
        .map(|i| {
            let mut x = (std::f64::consts::PI * (i as f64 + 0.75) / (n as f64 + 0.5)).cos();
            let mut slope = 1.0;
            for _ in 0..100 {
                let (mut p0, mut p1) = (1.0, x);
                for k in 2..=n {
                    let p2 = ((2 * k - 1) as f64 * x * p1 - (k - 1) as f64 * p0) / k as f64;
                    p0 = p1;
                    p1 = p2;
                }
                slope = n as f64 * (x * p1 - p0) / (x * x - 1.0);
                let dx = p1 / slope;
                x -= dx;
                if dx.abs() < 1e-17 {
                    break;
                }
            }
            ((1.0 - x) / 2.0, 1.0 / ((1.0 - x * x) * slope * slope))
        })
        .collect()
}

fn coefficients(states: [&[PiecewiseModeWords; MODES]; 3], theta: f64) -> PiecewiseCoefficients {
    let l = [
        3.0 * theta * theta - 4.0 * theta + 1.0,
        4.5 * (theta - theta * theta),
        1.5 * theta * theta - 0.5 * theta,
    ];
    std::array::from_fn(|m| {
        let mut out = PiecewiseModeCoefficients::ZERO;
        for (k, state) in states.iter().enumerate() {
            for i in 0..54 {
                for p in 0..2 {
                    out.poloidal[i][p] += l[k] * f(state[m].poloidal[i][p]);
                    out.transverse[i][p] += l[k] * f(state[m].transverse[i][p]);
                }
            }
            for p in 0..2 {
                out.height[p] += l[k] * f(state[m].height[p]);
            }
        }
        out
    })
}

/// The moments by floating Gauss quadrature of the stepper's own basis.
fn float_readers(operator: &PiecewiseOperator, packet: &PiecewiseCellWordsV1) -> [[f64; 6]; 2] {
    let states = [&packet.source, &packet.stages[0], &packet.stages[1]];
    let mut out = [[0.0; 6]; 2];
    for (theta, wt) in gauss(4) {
        let values = coefficients(states, theta);
        for (position, mode) in SHARP_MODES.into_iter().enumerate() {
            let o = &mut out[position];
            for p in 0..2 {
                for e in 0..9 {
                    let width = (DepthDescriptorV1::NODES_Q32[e + 1]
                        - DepthDescriptorV1::NODES_Q32[e]) as f64
                        / 4_294_967_296.0;
                    for (x, wx) in gauss(8) {
                        let r = operator.field(&values, mode, p, e, x).unwrap();
                        let weight = wt * wx * width;
                        if e >= NODE {
                            o[2] += weight * r.w_second * r.w_second;
                        }
                        o[3] += weight * r.w_second * r.w_second;
                        o[4] += weight * r.v * r.v;
                    }
                }
                let top = operator.field(&values, mode, p, 8, 1.0).unwrap();
                o[0] += wt * top.v * top.v;
                o[1] += wt * top.w * top.w;
                o[5] += wt * values[mode].height[p] * values[mode].height[p];
            }
        }
    }
    let duration = f(packet.duration);
    out.map(|m| m.map(|x| x * duration))
}

pub(super) fn benchmark_operator() -> PiecewiseOperator {
    let mut budget = Budget::new(1 << 60);
    PiecewiseOperator::new(
        Parameters::new(BENCHMARK).unwrap(),
        PiecewiseFlowLimits::default(),
        &mut budget,
    )
    .unwrap()
}

#[test]
fn reader_moments_match_floating_quadrature_on_stepper_packets() {
    let operator = benchmark_operator();
    for solved in FINE.iter().step_by(5) {
        let exact = readers(&solved.packet, NODE);
        let float = float_readers(&operator, &solved.packet);
        for position in 0..2 {
            for k in 0..6 {
                let a = ratio_to_f64(&exact[position][k]);
                let b = float[position][k];
                assert!(
                    (a - b).abs() <= 1e-9 * a.abs().max(1e-300),
                    "moment {k} of mode {position}: exact {a:e}, quadrature {b:e}"
                );
            }
        }
    }
}

/// `h, rho, mu, g, gamma, k0` of two media with `h != 1`, `k0 != 1`.
pub(super) const DEEP: [f64; 6] = [2.5, 1000.0, 0.001, 9.81, 0.072, 1.3];
pub(super) const SHALLOW: [f64; 6] = [0.75, 1000.0, 0.001, 9.81, 0.072, 0.7];

/// The refusal a kernel row gives, by catalogue mode.
fn refusal_of(row: Row, mode: usize) -> DriftAllowanceRefusal {
    use DriftAllowanceRefusal as R;
    match row {
        Row::Duration => R::Duration { mode },
        Row::Scale => R::Scale { mode },
        Row::Traction => R::Traction { mode },
        Row::Slope => R::Slope { mode },
        Row::Value => R::Value { mode },
        Row::Slopes => R::Slopes { mode },
        Row::Height => R::Height { mode },
        Row::Lead => R::Lead { mode },
        Row::Speed => R::Speed { mode },
        Row::Shear => R::Shear { mode },
        Row::Total => R::Total { mode },
    }
}

fn same(a: &DriftAllowanceRefusal, b: &DriftAllowanceRefusal) -> bool {
    format!("{a:?}") == format!("{b:?}")
}

/// One ulp steps of a binary64 word, at least zero.
fn stepped(w: RadiusWordsV1, delta: i64) -> RadiusWordsV1 {
    if w.significand == 0 {
        return words(f64::from_bits(delta.max(0) as u64 * (1 << 52)));
    }
    words(f64::from_bits(
        (approximate(w).to_bits() as i64 + delta).max(0) as u64,
    ))
}

/// The kernel's verdict and the transcription's on one candidate set.
fn verdicts(
    history: &SharpHistoryAssessment,
    packet: &PiecewiseCellWordsV1,
    layer: &[DriftLayerWordsV1; 2],
    moments: &[Six; 2],
    candidates: &DriftAllowanceCandidatesV1,
) -> (Option<DriftAllowanceRefusal>, Option<DriftAllowanceRefusal>) {
    let kernel =
        evaluate_drift_allowance(history, 0, packet, &assumed_layers(layer), candidates).err();
    let mut lean = None;
    for position in 0..2 {
        let p = lean_point(packet, position, Trap::None);
        let w = lean_words(packet, &layer[position], Trap::None);
        if let Some(row) = lean_rows(&p, &w, &moments[position], &candidates.modes[position]) {
            lean = Some(refusal_of(row, SHARP_MODES[position]));
            break;
        }
    }
    if lean.is_none() {
        let sum: Q = candidates
            .modes
            .iter()
            .map(|m| radius_value(m.allowance).pow(2))
            .sum();
        if sum > q(2) * radius_value(candidates.joint).pow(2) {
            lean = Some(DriftAllowanceRefusal::Joint);
        }
    }
    (kernel, lean)
}

/// Each row the kernel checks is its Lean row at the model point: on media
/// with `h != 1`, `k0 != 1` the least words of the transcribed rows are the
/// least words the kernel accepts, each one ulp low is refused with its
/// row's variant, 24 candidate sets within two ulps of the least agree with
/// the transcription, and each unit trap moves the least allowance word.
#[test]
fn allowance_rows_are_the_lean_rows_at_the_model_point() {
    large(lean_rows_at_the_model_point);
}

fn lean_rows_at_the_model_point() {
    for medium in [DEEP, SHALLOW] {
        let model = model_with(medium, WIND_10);
        let cells = [search(&model, 0).assessment];
        let candidates = words_above(&joint_sum(&cells));
        let history = evaluate_sharp_history(&model.basis, &cells, reserve(), &candidates).unwrap();
        let packet = synthetic(medium, 0.0625, 11);
        let layer = layer_pair(&model, cells[0].words(), NODE);
        let moments = readers(&packet, NODE);
        let least = least_candidates(&packet, &layer, &moments, Trap::None);
        let accepted =
            evaluate_drift_allowance(&history, 0, &packet, &assumed_layers(&layer), &least)
                .unwrap();
        assert_eq!(accepted.words(), least.joint);
        for position in 0..2 {
            assert_eq!(accepted.modes()[position], least.modes[position].allowance);
            assert_eq!(six(&accepted.readers()[position]), moments[position]);
            for row in ROWS {
                let mut low = least;
                let w = field(&mut low.modes[position], row);
                *w = below(*w);
                let refused =
                    evaluate_drift_allowance(&history, 0, &packet, &assumed_layers(&layer), &low)
                        .err()
                        .unwrap();
                let expected = refusal_of(row, SHARP_MODES[position]);
                assert!(same(&refused, &expected), "{medium:?} {row:?}: {refused:?}");
            }
            for trap in [Trap::Unscaled, Trap::Physical] {
                let moved = least_candidates(&packet, &layer, &moments, trap);
                assert_ne!(
                    moved.modes[position].allowance, least.modes[position].allowance,
                    "{trap:?}"
                );
            }
        }
        let mut low = least;
        low.joint = below(low.joint);
        assert!(matches!(
            evaluate_drift_allowance(&history, 0, &packet, &assumed_layers(&layer), &low),
            Err(DriftAllowanceRefusal::Joint)
        ));
        let mut seed = Words(29);
        for case in 0..24 {
            let mut c = least;
            for mode in c.modes.iter_mut() {
                for row in ROWS {
                    let w = field(mode, row);
                    *w = stepped(*w, seed.offset());
                }
            }
            c.joint = stepped(c.joint, seed.offset());
            let (kernel, lean) = verdicts(&history, &packet, &layer, &moments, &c);
            match (&kernel, &lean) {
                (None, None) => {}
                (Some(a), Some(b)) => assert!(same(a, b), "case {case}: {a:?} against {b:?}"),
                _ => panic!("case {case}: kernel {kernel:?}, Lean {lean:?}"),
            }
        }
        eprintln!(
            "h {}, k0 {}: a {:.6e}, {:.6e}, B {:.6e}; bits {}",
            medium[0],
            medium[5],
            approximate(least.modes[0].allowance),
            approximate(least.modes[1].allowance),
            approximate(least.joint),
            accepted.statistics().maximum_intermediate_bits
        );
    }
}

fn slot(w: &mut DriftLayerWordsV1, name: DriftLayerWord) -> &mut u64 {
    use DriftLayerWord as W;
    match name {
        W::Weight => &mut w.weight,
        W::Carry => &mut w.carry,
        W::Cross => &mut w.cross,
        W::Speed => &mut w.speed,
        W::SpeedFar => &mut w.speed_far,
        W::Shear => &mut w.shear,
        W::ShearFar => &mut w.shear_far,
        W::Mass => &mut w.mass,
        W::Lift => &mut w.lift,
        W::Surface => &mut w.surface,
    }
}

/// The checked allowance of one step: the proposer's least words, the
/// kernel's result and its wall time.
pub(super) fn checked(
    history: &SharpHistoryAssessment,
    position: usize,
    packet: &PiecewiseCellWordsV1,
    layers: &[DriftLayer<'_>; 2],
    moments: &[Six; 2],
) -> (DriftAllowance, Duration) {
    let words = layers.map(|layer| *layer.words());
    let candidates = least_candidates(packet, &words, moments, Trap::None);
    let started = Instant::now();
    let allowance =
        evaluate_drift_allowance(history, position, packet, layers, &candidates).unwrap();
    (allowance, started.elapsed())
}

/// Runs `body` on a thread of 8 MiB: an unoptimized charge or allowance
/// call takes more stack than the runner's threads have.
pub(super) fn large(body: fn()) {
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

/// Controls: every refusal variant once, on the stepper's cells of 1/32 s
/// in the four sharp cells at 10 m/s.
#[test]
fn drift_allowance_refuses_each_failing_check() {
    large(refusal_controls);
}

fn refusal_controls() {
    use DriftAllowanceRefusal as R;
    let history = history();
    let (cells, charges) = (&FINE[..], &FINE_CHARGES[..]);
    let model = &*MODEL_10;
    let n = 5;
    let position = n / STEPS;
    let packet = &cells[n].packet;
    let layer = layer_pair(model, history.cell(position).unwrap().words(), NODE);
    let moments = readers(packet, NODE);
    let least = least_candidates(packet, &layer, &moments, Trap::None);
    let run = |packet: &PiecewiseCellWordsV1,
               layer: &[DriftLayerWordsV1; 2],
               candidates: &DriftAllowanceCandidatesV1| {
        evaluate_drift_allowance(
            &history,
            position,
            packet,
            &assumed_layers(layer),
            candidates,
        )
    };
    let mine = run(packet, &layer, &least).unwrap();
    // No such cell; another medium; another mode set; a noncanonical word.
    assert!(matches!(
        evaluate_drift_allowance(&history, 4, packet, &assumed_layers(&layer), &least),
        Err(R::Cell { position: 4 })
    ));
    let mut foreign = packet.clone();
    foreign.parameters[2] = super::sharp::raised(foreign.parameters[2]);
    assert!(matches!(run(&foreign, &layer, &least), Err(R::Foreign)));
    let mut swapped = packet.clone();
    swapped.integer_waves.swap(0, 2);
    assert!(matches!(run(&swapped, &layer, &least), Err(R::Waves)));
    assert!(matches!(
        evaluate_drift_readers(&swapped, [level(NODE); 2]),
        Err(R::Waves)
    ));
    let mut odd = least;
    odd.modes[1].slopes = RadiusWordsV1 {
        significand: 1,
        exponent: 0,
    };
    assert!(matches!(
        run(packet, &layer, &odd),
        Err(R::Radius(RadiusRefusal::Noncanonical))
    ));
    // The split level off a node: between nodes, and one ulp off one.
    for (position, mode) in SHARP_MODES.into_iter().enumerate() {
        for off in [
            0.5_f64.to_bits(),
            super::sharp::raised(level(NODE)),
            (-0.25_f64).to_bits(),
        ] {
            let mut moved = layer;
            moved[position].level = off;
            assert!(
                matches!(run(packet, &moved, &least), Err(R::Level { mode: m }) if m == mode),
                "{off:x}"
            );
        }
    }
    // A layer word nonfinite or negative.
    use DriftLayerWord as W;
    let names = [
        W::Weight,
        W::Carry,
        W::Cross,
        W::Speed,
        W::SpeedFar,
        W::Shear,
        W::ShearFar,
        W::Mass,
        W::Lift,
        W::Surface,
    ];
    for (position, mode) in SHARP_MODES.into_iter().enumerate() {
        for (k, name) in names.into_iter().enumerate() {
            let bad = if k % 2 == 0 { f64::NAN } else { -1e-3 };
            let mut moved = layer;
            *slot(&mut moved[position], name) = bad.to_bits();
            let refused = run(packet, &moved, &least).err().unwrap();
            assert!(
                matches!(refused, R::Layer { mode: m, word } if m == mode && word == name),
                "{refused:?}"
            );
            // A layer word lowered: the least words proposed with half of it
            // are refused under the word, at the row that reads it.
            let mut halved = layer;
            let target = slot(&mut halved[position], name);
            *target = (f(*target) / 2.0).to_bits();
            let under = least_candidates(packet, &halved, &moments, Trap::None);
            let row = match name {
                W::Weight | W::Carry | W::Cross => Row::Lead,
                W::Speed | W::SpeedFar => Row::Speed,
                W::Shear | W::ShearFar => Row::Shear,
                W::Mass | W::Lift | W::Surface => Row::Total,
            };
            let refused = run(packet, &layer, &under).err().unwrap();
            assert!(
                same(&refused, &refusal_of(row, mode)),
                "{name:?}: {refused:?}"
            );
        }
    }
    // The reference: a nonfinite word, a word beyond the admitted bits, a
    // nonpositive duration.
    let mut nan = packet.clone();
    nan.stages[0][2].poloidal[40][1] = f64::NAN.to_bits();
    assert!(matches!(
        run(&nan, &layer, &least),
        Err(R::Reference(ChargeRefusal::Nonfinite))
    ));
    let mut fine = packet.clone();
    fine.source[0].height[0] = 5e-324_f64.to_bits();
    assert!(matches!(
        run(&fine, &layer, &least),
        Err(R::Reference(ChargeRefusal::InputCapacity))
    ));
    let mut backward = packet.clone();
    backward.duration = (-0.03125_f64).to_bits();
    assert!(matches!(
        run(&backward, &layer, &least),
        Err(R::Radius(RadiusRefusal::NonpositiveDuration))
    ));
    // Each row one ulp low, on the stepper packet, and the joint row.
    for (position, mode) in SHARP_MODES.into_iter().enumerate() {
        for row in ROWS {
            let mut low = least;
            let w = field(&mut low.modes[position], row);
            *w = below(*w);
            let refused = run(packet, &layer, &low).err().unwrap();
            assert!(
                same(&refused, &refusal_of(row, mode)),
                "{row:?}: {refused:?}"
            );
        }
    }
    let mut low = least;
    low.joint = below(low.joint);
    assert!(matches!(run(packet, &layer, &low), Err(R::Joint)));
    // A reference at rest: every moment and the allowance vanish, and a zero
    // target admits only the zero word.
    let rest = super::empty(BENCHMARK, f(packet.duration));
    let still = readers(&rest, NODE);
    assert!(still.iter().flatten().all(|m| *m == q(0)));
    let zero = least_candidates(&rest, &layer, &still, Trap::None);
    let quiet = run(&rest, &layer, &zero).unwrap();
    assert_eq!(quiet.words(), RadiusWordsV1::ZERO);
    let mut loud = zero;
    loud.modes[1].allowance = words(1e-30);
    assert!(matches!(
        run(&rest, &layer, &loud),
        Err(R::Radius(RadiusRefusal::NonzeroForZero))
    ));
    let mut loud = zero;
    loud.joint = words(1e-30);
    assert!(matches!(
        run(&rest, &layer, &loud),
        Err(R::Radius(RadiusRefusal::NonzeroForZero))
    ));

    // The step: the checked allowance of this packet, cell and start only.
    let radii = super::sharp_radius::chain(
        &history,
        &cells[..n],
        &charges[..n],
        &[RadiusWordsV1::ZERO; 5],
    );
    let prior = &radii[n];
    let step = |packet: &PiecewiseCellWordsV1, allowance: &DriftAllowance| {
        let candidates = propose(prior.words(), &charges[n], allowance.words());
        evaluate_drift_step(
            prior,
            packet,
            &cells[n].dual,
            DriftStepAllowance::Checked(allowance),
            &candidates,
        )
    };
    let next = step(packet, &mine).unwrap();
    let assumed = DriftAllowancePremise::assumed(position, packet.start, mine.words()).unwrap();
    let candidates = propose(prior.words(), &charges[n], mine.words());
    let same_words = evaluate_drift_step(
        prior,
        packet,
        &cells[n].dual,
        DriftStepAllowance::Assumed(assumed),
        &candidates,
    )
    .unwrap();
    assert_eq!(next.words(), same_words.words());
    // Another packet with the same start: one stage word one unit off.
    let mut other = packet.clone();
    other.stages[0][0].poloidal[8][0] += 1;
    let theirs = checked(
        &history,
        position,
        &other,
        &assumed_layers(&layer),
        &readers(&other, NODE),
    )
    .0;
    assert!(matches!(
        step(packet, &theirs),
        Err(DriftRadiusRefusal::Packet { step: 5 })
    ));
    assert!(matches!(
        step(&other, &mine),
        Err(DriftRadiusRefusal::Packet { step: 5 })
    ));
    // Another sharp cell, another start.
    let elsewhere = checked(
        &history,
        position + 1,
        packet,
        &assumed_layers(&layer),
        &moments,
    )
    .0;
    assert!(matches!(
        step(packet, &elsewhere),
        Err(DriftRadiusRefusal::Allowance { step: 5 })
    ));
    let earlier = &cells[n - 1].packet;
    let before = checked(
        &history,
        position,
        earlier,
        &assumed_layers(&layer),
        &readers(earlier, NODE),
    )
    .0;
    assert!(matches!(
        step(packet, &before),
        Err(DriftRadiusRefusal::Allowance { step: 5 })
    ));
}

/// One chain with checked allowances.
pub(super) struct Checked {
    pub(super) radius: RadiusWordsV1,
    pub(super) height: f64,
    /// `sum_n a_m(n)` per mode of `SHARP_MODES`, and `sum_n B(n)`.
    pub(super) sums: [f64; 3],
    /// Wall time of the allowance kernel calls alone.
    pub(super) elapsed: Duration,
    pub(super) bits: u32,
}

pub(super) fn checked_chain(
    history: &SharpHistoryAssessment,
    model: &Model,
    cells: &[Solved],
    charges: &[Charges],
    moments: &[[Six; 2]],
) -> Checked {
    let steps: Vec<[StepLayer; 2]> = (0..history.cells())
        .map(|c| step_pair(history, model, c, NODE))
        .collect();
    let layers: Vec<[DriftLayer; 2]> = steps
        .iter()
        .map(|[first, second]| [DriftLayer::Step(first), DriftLayer::Step(second)])
        .collect();
    let mut radius = exact_start(history);
    let mut sums = [0.0; 3];
    let mut elapsed = Duration::ZERO;
    let mut bits = 0;
    let mut entered = None;
    for (n, solved) in cells.iter().enumerate() {
        let position = radius.cell();
        let (allowance, spent) = checked(
            history,
            position,
            &solved.packet,
            &layers[position],
            &moments[n],
        );
        assert_eq!(allowance.layers(), [LayerRoute::Step; 2]);
        // The checked layer costs nothing: on the first step of each sharp
        // cell the same words assumed give the same allowance, word for word.
        if entered != Some(position) {
            entered = Some(position);
            let words = layers[position].map(|layer| *layer.words());
            let (same, _) = checked(
                history,
                position,
                &solved.packet,
                &assumed_layers(&words),
                &moments[n],
            );
            assert_eq!(same.layers(), [LayerRoute::Assumed; 2]);
            assert_eq!(same.words(), allowance.words());
            assert_eq!(same.modes(), allowance.modes());
        }
        elapsed += spent;
        bits = bits.max(allowance.statistics().maximum_intermediate_bits);
        let [a, b] = allowance.modes();
        sums[0] += approximate(a);
        sums[1] += approximate(b);
        sums[2] += approximate(allowance.words());
        let candidates = propose(radius.words(), &charges[n], allowance.words());
        radius = evaluate_drift_step(
            &radius,
            &solved.packet,
            &solved.dual,
            DriftStepAllowance::Checked(&allowance),
            &candidates,
        )
        .unwrap();
    }
    assert_eq!(radius.cell(), history.cells());
    let read = evaluate_drift_readout(&radius, height(&radius)).unwrap();
    Checked {
        radius: radius.words(),
        height: approximate(read.words()),
        sums,
        elapsed,
        bits,
    }
}

/// The four sharp cells at 10 m/s in steps of 1/32 s with checked
/// allowances: every step admits its allowance, the radius is above the
/// zero-allowance radius by at most the sum of the joint words.
#[test]
fn checked_allowances_chain_through_four_sharp_cells() {
    large(four_sharp_cells);
}

fn four_sharp_cells() {
    let history = history();
    let (cells, charges) = (&FINE[..], &FINE_CHARGES[..]);
    let moments: Vec<[Six; 2]> = cells.iter().map(|s| readers(&s.packet, NODE)).collect();
    let started = Instant::now();
    let with = checked_chain(&history, &MODEL_10, cells, charges, &moments);
    let total = started.elapsed();
    let zero = super::sharp_radius::chain(&history, cells, charges, &[RadiusWordsV1::ZERO; 16]);
    let base = radius_value(zero[16].words());
    let ours = radius_value(with.radius);
    let ulps = Q::new(BigInt::from(1), BigInt::from(1_u64 << 40));
    assert!(ours > base);
    assert!(ours <= (base.clone() + exact(with.sums[2])) * (q(1) + &ulps));
    eprintln!(
        "four sharp cells at 1/32 s: sum a {:.4e} (1,0), {:.4e} (1,2), sum B {:.4e}; R_N {:.4e} against {:.4e}; allowance kernel {:.1} ms per call, chain {:.2?}; bits {}",
        with.sums[0],
        with.sums[1],
        with.sums[2],
        approximate(with.radius),
        approximate(zero[16].words()),
        with.elapsed.as_secs_f64() * 1e3 / 16.0,
        total,
        with.bits,
    );
}

/// The joint root of one mode at the end of a cell, `sqrt(E_m)`, in floats.
fn mode_roots(operator: &PiecewiseOperator, packet: &PiecewiseCellWordsV1) -> [f64; MODES] {
    std::array::from_fn(|m| {
        let mut values = [PiecewiseModeCoefficients::ZERO; MODES];
        let state = &packet.stages[1][m];
        for i in 0..54 {
            for p in 0..2 {
                values[m].poloidal[i][p] = f(state.poloidal[i][p]);
                values[m].transverse[i][p] = f(state.transverse[i][p]);
            }
        }
        values[m].height = state.height.map(f);
        operator.energy(&values).unwrap().total().sqrt()
    })
}

/// The refined chain over 8 s at 10 and 5 m/s with checked allowances, in
/// radius cells of 1/32, 1/128 and 1/256 s inside the 64 sharp cells of 1/8
/// s. Printed per refinement and wind: the summed allowance per mode
/// relative to `sqrt 2` times the reference's joint root at 8 s, its largest
/// joint root, and the mode's own root `sqrt(2 E_m)` at 8 s; `R_N` and
/// `G R_N` against the largest joint root with checked allowances and with
/// none; the allowance kernel's wall time per call and its bits.
#[test]
#[ignore = "3328 checked steps per wind, about fifteen minutes; run in release"]
fn checked_allowances_over_eight_seconds_at_ten_and_five_meters_per_second() {
    let started = Instant::now();
    let models = [&*MODEL_10, &*MODEL_5];
    let searched: [Vec<Searched>; 2] = models.map(|m| (0..CELLS).map(|c| search(m, c)).collect());
    let assessed: [[SharpCellAssessment; CELLS]; 2] =
        std::array::from_fn(|w| std::array::from_fn(|c| searched[w][c].assessment));
    let histories: [SharpHistoryAssessment; 2] = std::array::from_fn(|w| {
        let candidates = words_above(&joint_sum(&assessed[w]));
        evaluate_sharp_history(&models[w].basis, &assessed[w], reserve(), &candidates).unwrap()
    });
    let operator = benchmark_operator();
    for per in [4, 16, 32] {
        let duration = DURATION / per as f64;
        let steps = CELLS * per;
        let cells = water(duration, steps);
        let (charges, _) = charged(&cells);
        let moments: Vec<[Six; 2]> = std::thread::scope(|s| {
            let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
            let handles: Vec<_> = cells
                .chunks(cells.len().div_ceil(threads))
                .map(|part| {
                    s.spawn(move || {
                        part.iter()
                            .map(|c| readers(&c.packet, NODE))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect()
        });
        let joint = root(&charges[steps - 1].energy);
        let largest = charges.iter().map(|c| root(&c.energy)).fold(0.0, f64::max);
        let own = mode_roots(&operator, &cells[steps - 1].packet);
        let results: [(Checked, RadiusWordsV1, f64); 2] = std::thread::scope(|s| {
            let handles: [_; 2] = std::array::from_fn(|w| {
                let (history, model) = (&histories[w], models[w]);
                let (cells, charges, moments) = (&cells, &charges, &moments);
                std::thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn_scoped(s, move || {
                        let with = checked_chain(history, model, cells, charges, moments);
                        let zero = super::sharp_radius::chain(
                            history,
                            cells,
                            charges,
                            &vec![RadiusWordsV1::ZERO; cells.len()],
                        );
                        let last = &zero[cells.len()];
                        let read = evaluate_drift_readout(last, height(last)).unwrap();
                        (with, last.words(), approximate(read.words()))
                    })
                    .unwrap()
            });
            handles.map(|h| h.join().unwrap())
        });
        let label = format!("1/{} s", 8 * per);
        for (w, wind) in ["10 m/s", "5 m/s"].into_iter().enumerate() {
            let (with, zero, zero_height) = &results[w];
            let s2 = std::f64::consts::SQRT_2;
            eprintln!(
                "{label}, {wind}: sum a / (sqrt 2 joint at 8 s) {:.4e} (1,0), {:.4e} (1,2); / (sqrt 2 largest joint) {:.4e}, {:.4e}; sum a / sqrt(2 E_m) at 8 s {:.4e}, {:.4e}",
                with.sums[0] / (s2 * joint),
                with.sums[1] / (s2 * joint),
                with.sums[0] / (s2 * largest),
                with.sums[1] / (s2 * largest),
                with.sums[0] / (s2 * own[0]),
                with.sums[1] / (s2 * own[2]),
            );
            eprintln!(
                "{label}, {wind}: G {:.6}; checked R_N {:.4e}, G R_N {:.4e} = {:.4e} largest; zero allowance R_N {:.4e}, G R_N {:.4e} = {:.4e} largest; allowance kernel {:.2} ms per call, bits {}",
                f(histories[w].growth()),
                approximate(with.radius),
                with.height,
                with.height / largest,
                approximate(*zero),
                zero_height,
                zero_height / largest,
                with.elapsed.as_secs_f64() * 1e3 / steps as f64,
                with.bits,
            );
            assert!(radius_value(with.radius) > radius_value(*zero));
        }
        eprintln!(
            "{label}: joint root at 8 s {joint:.4e}, largest {largest:.4e}, mode roots at 8 s {:.4e} (1,0), {:.4e} (0,2), {:.4e} (1,2); elapsed {:?}",
            own[0],
            own[1],
            own[2],
            started.elapsed()
        );
    }
}
