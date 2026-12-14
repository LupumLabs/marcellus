//! Checks of the drift-aware producer against independent constructions:
//! `erfc` against tabulated values, the Galerkin load against Lean's slope
//! form in exact piecewise polynomial algebra, the coupled step against a
//! dense solve of the unnormalized Radau system, the zero-drift step against
//! the landed stepper, the declared identity, and convergence in the cell
//! duration. Float estimates of the route are in `measure.rs`.
use super::super::super::operator::RADAU;
use super::super::super::{
    PiecewiseCoefficients, PiecewiseFlowLimits, PiecewiseModeCoefficients, PiecewiseOperator,
    PiecewiseRadauPlan, T9_DOF, T9_ELEMENTS, basis,
};
use super::coupled;
use super::galerkin::{DriftOperator, NormalizedDrift};
use super::profile::{StepProfile, erfc_pair};
use super::surrogate::{self, DriftTerms, ModeSurrogate, kernel, left};
use super::*;
use crate::free_surface::response::{Budget, Loads, MODES, Parameters, Traction};

mod measure;

/// The benchmark medium `h, rho, mu, g, gamma, k0`.
pub(super) const BENCHMARK: [f64; 6] = [1.0, 1000.0, 0.001, 9.81, 0.072, 0.7];
/// `S = 1.47 U10^2` at 10 and 5 m/s.
pub(super) const WIND_10: f64 = 147.0;
pub(super) const WIND_5: f64 = 36.75;

pub(super) fn operator() -> PiecewiseOperator {
    let mut budget = Budget::new(1 << 60);
    PiecewiseOperator::new(
        Parameters::new(BENCHMARK).unwrap(),
        PiecewiseFlowLimits::default(),
        &mut budget,
    )
    .unwrap()
}

/// The forcing of the landed water history: a triangle over the first
/// second on every mode, normal and tangential (`sharp_radius.rs`).
pub(super) fn forcing(time: f64) -> Loads {
    let triangle = if time <= 0.5 {
        2.0 * time
    } else if time <= 1.0 {
        2.0 * (1.0 - time)
    } else {
        0.0
    };
    let mut loads = [Traction::ZERO; MODES];
    for (m, load) in loads.iter_mut().enumerate() {
        let mode = (m + 1) as f64;
        load.normal = [10.0 * triangle / mode, -3.0 * triangle / mode];
        load.shear = [
            [0.002 * triangle * mode, -0.001 * triangle],
            [-0.0015 * triangle, 0.0007 * triangle * mode],
        ];
    }
    loads
}

pub(super) fn plan<'o>(
    operator: &'o PiecewiseOperator,
    duration: f64,
    shear: f64,
    terms: DriftTerms,
) -> DriftRadauPlan<'o> {
    let mut budget = Budget::new(1 << 60);
    DriftRadauPlan::new(
        operator,
        duration,
        DriftLayer::new(shear, 0.0).unwrap(),
        terms,
        CertificateCells::new(0.0, 0.125, 64).unwrap(),
        PiecewiseFlowLimits::default(),
        &mut budget,
    )
    .unwrap()
}

/// Deterministic values in `[-1, 1]`.
fn noise(seed: u64, i: usize) -> f64 {
    let mut x = seed ^ (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    (x >> 11) as f64 / (1_u64 << 52) as f64 - 1.0
}

fn state(seed: u64) -> PiecewiseCoefficients {
    let mut out = [PiecewiseModeCoefficients::ZERO; MODES];
    for (m, mode) in out.iter_mut().enumerate() {
        for p in 0..2 {
            mode.height[p] = 0.01 * noise(seed, 1000 * m + p);
            for i in 0..T9_DOF {
                mode.poloidal[i][p] = 0.05 * noise(seed, 1000 * m + 10 * i + p + 7);
                mode.transverse[i][p] = 0.001 * noise(seed, 1000 * m + 10 * i + p + 503);
            }
        }
    }
    out
}

#[test]
fn erfc_matches_tabulated_values() {
    // Python `math.erfc`, an independent implementation.
    let table = [
        (0.1, 0.8875370839817152),
        (0.5, 0.4795001221869535),
        (1.0, 0.15729920705028516),
        (1.5, 0.033894853524689274),
        (1.999, 0.004698443348629487),
        (2.0, 0.0046777349810472645),
        (2.5, 0.000406952017444959),
        (3.0, 2.2090496998585438e-05),
        (5.0, 1.537459794428035e-12),
        (10.0, 2.0884875837625446e-45),
    ];
    for (x, expected) in table {
        let (erfc, _) = erfc_pair(x);
        assert!(((erfc - expected) / expected).abs() < 3e-15, "erfc({x})");
    }
    // ierfc' = -erfc, across the switch at 1.5, and ierfc(0) = pi^(-1/2).
    assert!((erfc_pair(0.0).1 - 1.0 / std::f64::consts::PI.sqrt()).abs() < 1e-16);
    for x in [0.3, 1.2, 1.5, 2.2, 4.0] {
        let step = 1e-5;
        let derivative = (erfc_pair(x + step).1 - erfc_pair(x - step).1) / (2.0 * step);
        assert!((derivative + erfc_pair(x).0).abs() < 1e-9 * erfc_pair(x).0.max(1e-3));
    }
}

#[test]
fn surrogate_is_the_projection_of_the_profile() {
    let [h, rho, mu, ..] = BENCHMARK;
    for t in [1.0 / 128.0, 0.125, 1.0, 8.0] {
        let profile = StepProfile::new(WIND_10, mu / rho, h, t);
        let fit = surrogate::fit(&profile);
        eprintln!(
            "relative fit errors at {t} s: {:?}",
            fit.relative_error.map(|v| format!("{v:.1e}"))
        );
        // Speed and shear: within the design's 1e-3 at 1/8 s to 8 s.
        assert!(
            fit.relative_error[0] < 2e-3,
            "speed at {t}: {:?}",
            fit.relative_error
        );
        assert!(
            fit.relative_error[1] < 2e-2,
            "shear at {t}: {:?}",
            fit.relative_error
        );
        // The rounded pieces are the projection: the residual against the
        // profile is orthogonal to every monomial of the element, the
        // profile's moments by quadrature, the pieces' exactly.
        for e in 0..T9_ELEMENTS {
            let width = basis::width(e);
            let nodes = surrogate::element_nodes(&profile, e);
            for (k, pieces) in fit.pieces.iter().enumerate() {
                for degree in 0..=6_usize {
                    let mut moment = 0.0;
                    let mut scale = 0.0;
                    for &(sigma, weight) in &nodes {
                        let exact = profile.at(left(e) + width * sigma).to_array()[k];
                        moment += weight / width * exact * sigma.powi(degree as i32);
                        scale += weight / width * exact.abs();
                    }
                    let polynomial: f64 = pieces[e]
                        .iter()
                        .enumerate()
                        .map(|(i, c)| c / (i + degree + 1) as f64)
                        .sum();
                    let bound = 1e-11 * scale.max(pieces[e].iter().map(|c| c.abs()).sum());
                    assert!(
                        (moment - polynomial).abs() <= bound,
                        "t {t} e {e} kernel {k} degree {degree}: {moment:e} {polynomial:e}"
                    );
                }
            }
        }
    }
}

/// Exact piecewise polynomial algebra in the local coordinates of the
/// mesh, for an evaluation of Lean's slope form independent of the
/// Galerkin quadrature.
#[derive(Clone, Debug)]
struct Pieces(Vec<Vec<f64>>);

impl Pieces {
    fn from(pieces: &[[f64; 7]; T9_ELEMENTS]) -> Self {
        Self(pieces.iter().map(|p| p.to_vec()).collect())
    }
    fn of<const N: usize>(pieces: &[[f64; N]; T9_ELEMENTS]) -> Self {
        Self(pieces.iter().map(|p| p.to_vec()).collect())
    }
    fn constant(c: f64) -> Self {
        Self(vec![vec![c]; T9_ELEMENTS])
    }
    /// `1 - s`.
    fn depth() -> Self {
        Self(
            (0..T9_ELEMENTS)
                .map(|e| vec![1.0 - left(e), -basis::width(e)])
                .collect(),
        )
    }
    fn add(&self, other: &Self, c: f64) -> Self {
        Self(
            self.0
                .iter()
                .zip(&other.0)
                .map(|(a, b)| {
                    (0..a.len().max(b.len()))
                        .map(|i| a.get(i).unwrap_or(&0.0) + c * b.get(i).unwrap_or(&0.0))
                        .collect()
                })
                .collect(),
        )
    }
    fn scale(&self, c: f64) -> Self {
        Self(
            self.0
                .iter()
                .map(|a| a.iter().map(|v| c * v).collect())
                .collect(),
        )
    }
    fn mul(&self, other: &Self) -> Self {
        Self(
            self.0
                .iter()
                .zip(&other.0)
                .map(|(a, b)| {
                    let mut out = vec![0.0; a.len() + b.len() - 1];
                    for (i, x) in a.iter().enumerate() {
                        for (j, y) in b.iter().enumerate() {
                            out[i + j] += x * y;
                        }
                    }
                    out
                })
                .collect(),
        )
    }
    /// `d/ds`.
    fn derivative(&self) -> Self {
        Self(
            self.0
                .iter()
                .enumerate()
                .map(|(e, a)| {
                    let mut out: Vec<f64> = a
                        .iter()
                        .enumerate()
                        .skip(1)
                        .map(|(i, v)| i as f64 * v / basis::width(e))
                        .collect();
                    if out.is_empty() {
                        out.push(0.0);
                    }
                    out
                })
                .collect(),
        )
    }
    /// `K f = int_0^s f`.
    fn primitive(&self) -> Self {
        let mut prefix = 0.0;
        Self(
            self.0
                .iter()
                .enumerate()
                .map(|(e, a)| {
                    let mut out = vec![prefix];
                    out.extend(
                        a.iter()
                            .enumerate()
                            .map(|(i, v)| basis::width(e) * v / (i + 1) as f64),
                    );
                    prefix = out.iter().sum();
                    out
                })
                .collect(),
        )
    }
    /// `Kstar f = int_s^1 f`.
    fn tail(&self) -> Self {
        let k = self.primitive();
        let top = k.top();
        Self::constant(top).add(&k, -1.0)
    }
    fn top(&self) -> f64 {
        self.0[T9_ELEMENTS - 1].iter().sum()
    }
    /// `int_0^1 f g ds`.
    fn inner(&self, other: &Self) -> f64 {
        self.mul(other)
            .0
            .iter()
            .enumerate()
            .map(|(e, a)| {
                basis::width(e)
                    * a.iter()
                        .enumerate()
                        .map(|(i, v)| v / (i + 1) as f64)
                        .sum::<f64>()
            })
            .sum()
    }
}

/// Lean `slopeDensity` of the surrogate on the state, tested on every
/// coordinate: `alpha <Q_p, v_i>` (DriftAllowanceBound, `driftVolume_slope_form`).
fn slope_form(
    op: &PiecewiseOperator,
    m: usize,
    c: &ModeSurrogate,
    value: &PiecewiseModeCoefficients,
) -> [[f64; T9_DOF]; 2] {
    let [h, rho, ..] = BENCHMARK;
    let mat = op.matrices(m).unwrap();
    let alpha = mat.wave()[0];
    let q2 = mat.wave_square();
    let omega = rho / (q2 * h);
    let mass = rho * h;
    let k = |index: usize| Pieces::from(&c.kernels[index]);
    let (u, g) = (k(kernel::SPEED), k(kernel::SHEAR));
    let weight = u.add(&Pieces::depth().mul(&g), h);
    let carry = u
        .tail()
        .add(&k(kernel::JET_CARRY).tail(), 1.0)
        .add(&k(kernel::JET), 1.0 / (q2 * h));
    let lift_real = k(kernel::LIFT_REAL).add(&k(kernel::VERTICAL_IMAG).tail(), -q2 * h);
    let lift_imag = k(kernel::LIFT_IMAG).add(&k(kernel::VERTICAL_REAL).tail(), q2 * h);
    let slopes: [Pieces; 2] = std::array::from_fn(|p| Pieces::of(&basis::Field::new(value, p).v));
    let curvature = slopes.each_ref().map(Pieces::derivative);
    let top_slope = slopes
        .each_ref()
        .map(|f| f.0[T9_ELEMENTS - 1].iter().sum::<f64>());
    let top_value = slopes.each_ref().map(|f| f.primitive().top());
    let remainder: [Pieces; 2] = std::array::from_fn(|p| {
        let slope = u
            .mul(&curvature[p].tail())
            .add(&g.mul(&curvature[p].tail().tail()), h);
        let value = u.mul(&slopes[p].tail()).tail();
        slope.scale(omega).add(&value, mass)
    });
    let eta = value.height;
    // Q = outer(omega W, -J a) + outer(rho h V, -J z) + J R + (rho/q^2)(outer(Lr, -J eta) + outer(Li, eta)),
    // -J w = (-w_1, w_0), J P = (P_1, -P_0).
    let q = [
        weight
            .scale(-omega * top_slope[1])
            .add(&carry, -mass * top_value[1])
            .add(&remainder[1], 1.0)
            .add(&lift_real, -rho / q2 * eta[1])
            .add(&lift_imag, rho / q2 * eta[0]),
        weight
            .scale(omega * top_slope[0])
            .add(&carry, mass * top_value[0])
            .add(&remainder[0], -1.0)
            .add(&lift_real, rho / q2 * eta[0])
            .add(&lift_imag, rho / q2 * eta[1]),
    ];
    let mut out = [[0.0; T9_DOF]; 2];
    let [real, imaginary] = &mut out;
    for (i, (real, imaginary)) in real.iter_mut().zip(imaginary).enumerate() {
        let mut unit = PiecewiseModeCoefficients::ZERO;
        unit.poloidal[i][0] = 1.0;
        let test = Pieces::of(&basis::Field::new(&unit, 0).v);
        *real = alpha * q[0].inner(&test);
        *imaginary = alpha * q[1].inner(&test);
    }
    out
}

fn surrogate_at(op: &PiecewiseOperator, m: usize, t: f64, terms: DriftTerms) -> ModeSurrogate {
    let [h, rho, mu, ..] = BENCHMARK;
    let fit = surrogate::fit(&StepProfile::new(WIND_10, mu / rho, h, t));
    let mat = op.matrices(m).unwrap();
    surrogate::mode_kernels(&fit, mat.wave()[0], mat.wave_square(), mu / rho, terms)
}

#[test]
fn galerkin_load_is_the_slope_form_of_the_five_volume_terms() {
    let op = operator();
    let value = state(3);
    for m in [0, 2] {
        for t in [0.2, 6.0] {
            let c = surrogate_at(&op, m, t, DriftTerms::KINETIC);
            let five =
                DriftOperator::assemble(&op, m, &c).load(&value[m].poloidal, value[m].height);
            let slope = slope_form(&op, m, &c, &value[m]);
            let scale = slope.iter().flatten().fold(0.0_f64, |a, v| a.max(v.abs()));
            let gap = five
                .iter()
                .flatten()
                .zip(slope.iter().flatten())
                .fold(0.0_f64, |a, (x, y)| a.max((x - y).abs()));
            eprintln!("mode {m}, {t} s: largest load {scale:.3e}, largest gap {gap:.3e}");
            assert!(scale > 0.0);
            for p in 0..2 {
                for i in 0..T9_DOF {
                    let difference = (five[p][i] - slope[p][i]).abs();
                    assert!(
                        difference <= 1e-10 * scale,
                        "m {m} t {t} p {p} i {i}: {difference:e} of {scale:e}"
                    );
                }
            }
        }
    }
}

#[test]
fn crosswind_and_zero_wind_keep_the_landed_step_and_declare_nothing() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    let duration = 1.0 / 32.0;
    let landed = PiecewiseRadauPlan::new(&op, duration, limits, &mut budget).unwrap();
    for shear in [0.0, WIND_10] {
        let drift = plan(&op, duration, shear, DriftTerms::KINETIC);
        let mut a = op.state(state(5), 0.25).unwrap();
        let mut b = op.state(state(5), 0.25).unwrap();
        for n in 0..3 {
            let start = 0.25 + n as f64 * duration;
            let cell = op
                .traction_cell(start, duration, forcing(start), forcing(start + duration))
                .unwrap();
            let free = a
                .prepare(&landed, &cell, limits, &mut budget)
                .unwrap()
                .commit();
            let words = drift
                .prepare(&mut b, &cell, limits, &mut budget)
                .unwrap()
                .commit()
                .capture();
            let packet = free.capture();
            if shear == 0.0 {
                assert_eq!(words.packet, packet);
                assert_eq!(words.declared, DeclaredLoadWordsV1::ZERO);
            } else {
                assert_eq!(words.packet.source[1], packet.source[1]);
                assert_eq!(words.packet.stages[0][1], packet.stages[0][1]);
                assert_eq!(words.packet.stages[1][1], packet.stages[1][1]);
                assert_ne!(words.packet.stages[1][0], packet.stages[1][0]);
                for n in 0..NODES {
                    assert!(
                        declared_mode(&words.declared, n, 1)
                            .iter()
                            .flatten()
                            .all(|w| *w == 0)
                    );
                    assert!(
                        declared_mode(&words.declared, n, 0)
                            .iter()
                            .flatten()
                            .any(|w| *w != 0)
                    );
                }
                for node in &words.surrogate.kernels {
                    assert!(node[1].iter().flatten().flatten().all(|w| *w == 0));
                }
            }
        }
    }
}

#[test]
fn coupled_step_without_drift_is_the_landed_step_to_rounding() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    let duration = 1.0 / 16.0;
    let landed = PiecewiseRadauPlan::new(&op, duration, limits, &mut budget).unwrap();
    let drift = plan(&op, duration, WIND_10, DriftTerms::KINETIC);
    let source = state(11);
    let loads = [forcing(0.3), forcing(0.3 + duration)];
    let free = super::super::proposal(&landed, &source, &loads, &mut budget).unwrap();
    let zero = NormalizedDrift::zero();
    for m in [0, 2] {
        let strain = drift.strain[m].as_ref().unwrap();
        let blocks = coupled::stages(
            &landed,
            strain,
            m,
            &source[m],
            &loads,
            [&zero, &zero],
            &mut budget,
        )
        .unwrap();
        for s in 0..2 {
            let scale = free[s][m]
                .poloidal
                .iter()
                .flatten()
                .fold(0.0_f64, |a, v| a.max(v.abs()));
            for i in 0..T9_DOF {
                for p in 0..2 {
                    assert!((blocks[s].0[i][p] - free[s][m].poloidal[i][p]).abs() <= 1e-11 * scale);
                }
            }
            for p in 0..2 {
                let eta = free[s][m].height[p];
                assert!((blocks[s].1[p] - eta).abs() <= 1e-11 * eta.abs().max(1e-12));
            }
        }
    }
}

/// Gaussian elimination with partial pivoting on a dense row-major system.
fn dense_solve(mut a: Vec<f64>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for k in 0..n {
        let pivot = (k..n)
            .max_by(|&i, &j| a[i * n + k].abs().total_cmp(&a[j * n + k].abs()))
            .unwrap();
        if pivot != k {
            for j in 0..n {
                a.swap(k * n + j, pivot * n + j);
            }
            b.swap(k, pivot);
        }
        for i in k + 1..n {
            let f = a[i * n + k] / a[k * n + k];
            for j in k..n {
                a[i * n + j] -= f * a[k * n + j];
            }
            b[i] -= f * b[k];
        }
    }
    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let s: f64 = (i + 1..n).map(|j| a[i * n + j] * x[j]).sum();
        x[i] = (b[i] - s) / a[i * n + i];
    }
    x
}

#[test]
#[allow(clippy::needless_range_loop, reason = "dense linear algebra by index")]
fn coupled_step_solves_the_unnormalized_radau_system() {
    let op = operator();
    let [h, ..] = BENCHMARK;
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    let duration = 0.125;
    let landed = PiecewiseRadauPlan::new(&op, duration, limits, &mut budget).unwrap();
    let drift = plan(&op, duration, WIND_10, DriftTerms::KINETIC);
    let source = state(17);
    let start = 1.5;
    let loads = [forcing(0.3), forcing(0.4)];
    for m in [0, 2] {
        let mat = op.matrices(m).unwrap();
        let ops = [start + duration / 3.0, start + duration].map(|t| {
            DriftOperator::assemble(&op, m, &surrogate_at(&op, m, t, DriftTerms::KINETIC))
        });
        let normalized = ops
            .each_ref()
            .map(|d| d.normalized(&mat.mass_cholesky, mat.restoring));
        let strain = drift.strain[m].as_ref().unwrap();
        let blocks = coupled::stages(
            &landed,
            strain,
            m,
            &source[m],
            &loads,
            [&normalized[0], &normalized[1]],
            &mut budget,
        )
        .unwrap();
        // Unknowns (stage, phase): 54 slopes then eta; physical form
        // M (C_s - C_0) = D sum_u a_su (-A C_u - R eta_u w(1) + f_u + b_u),
        // eta_s - eta_0 = D sum_u a_su w(1)^T C_u.
        let n = T9_DOF;
        let block = n + 1;
        let size = 4 * block;
        let index = |s: usize, p: usize| (2 * s + p) * block;
        let mut a = vec![0.0; size * size];
        let mut b = vec![0.0; size];
        let top = op.top_w_trace();
        for s in 0..2 {
            for p in 0..2 {
                let row = index(s, p);
                for i in 0..n {
                    for j in 0..n {
                        a[(row + i) * size + row + j] += mat.mass()[i * n + j];
                        b[row + i] += mat.mass()[i * n + j] * source[m].poloidal[j][p];
                    }
                }
                a[(row + n) * size + row + n] += 1.0;
                b[row + n] += source[m].height[p];
                for u in 0..2 {
                    let c = duration * RADAU[s][u];
                    let f = super::super::super::operator::loads(mat, loads[u][m], p, h);
                    let column = index(u, p);
                    for i in 0..n {
                        for j in 0..n {
                            a[(row + i) * size + column + j] += c * mat.strain()[i * n + j];
                        }
                        a[(row + i) * size + column + n] += c * mat.restoring() * top[i];
                        b[row + i] += c * (f[0] * top[i] + f[1] * op.top_v_trace()[i]);
                        a[(row + n) * size + column + i] -= c * top[i];
                    }
                    // Minus the drift load of stage u on row p, by unit columns.
                    for q in 0..2 {
                        for j in 0..=n {
                            let mut unit = [[0.0; 2]; T9_DOF];
                            let mut eta = [0.0; 2];
                            if j < n {
                                unit[j][q] = 1.0;
                            } else {
                                eta[q] = 1.0;
                            }
                            let load = ops[u].load(&unit, eta);
                            for i in 0..n {
                                a[(row + i) * size + index(u, q) + j] -= c * load[p][i];
                            }
                        }
                    }
                }
            }
        }
        let x = dense_solve(a, b);
        for s in 0..2 {
            for p in 0..2 {
                let row = index(s, p);
                let scale = (0..n).fold(0.0_f64, |v, i| v.max(x[row + i].abs()));
                for i in 0..n {
                    let d = (blocks[s].0[i][p] - x[row + i]).abs();
                    assert!(
                        d <= 1e-9 * scale,
                        "m {m} s {s} p {p} i {i}: {d:e} of {scale:e}"
                    );
                }
                let eta = x[row + n];
                assert!((blocks[s].1[p] - eta).abs() <= 1e-9 * eta.abs().max(1e-9));
            }
        }
    }
}

#[test]
#[allow(clippy::needless_range_loop, reason = "dense linear algebra by index")]
fn declared_load_solves_its_mass_identity_at_the_three_nodes() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    let duration = 1.0 / 32.0;
    let drift = plan(&op, duration, WIND_10, DriftTerms::KINETIC);
    let mut s = op.state(state(23), 2.0).unwrap();
    let cell = op
        .traction_cell(2.0, duration, forcing(2.0), forcing(2.0 + duration))
        .unwrap();
    let receipt = drift
        .prepare(&mut s, &cell, limits, &mut budget)
        .unwrap()
        .commit();
    assert!(receipt.diagnostics().declared_identity < 1e-12);
    assert!(receipt.diagnostics().maximum_scaled_residual < 1e-12);
    let values = [receipt.source(), &receipt.stages()[0], &receipt.stages()[1]];
    for (n, value) in values.iter().enumerate() {
        for m in [0, 2] {
            let mat = op.matrices(m).unwrap();
            let b = DriftOperator::assemble(&op, m, receipt.surrogate(n, m).unwrap())
                .load(&value[m].poloidal, value[m].height);
            let lambda = receipt.declared(n).unwrap()[m];
            for p in 0..2 {
                let scale = b[p].iter().fold(0.0_f64, |a, v| a.max(v.abs()));
                for i in 0..T9_DOF {
                    let row: f64 = (0..T9_DOF)
                        .map(|j| mat.mass()[i * T9_DOF + j] * lambda[j][p])
                        .sum();
                    assert!(
                        (row - b[p][i]).abs() <= 1e-11 * scale,
                        "node {n} mode {m} phase {p} row {i}"
                    );
                }
            }
        }
    }
    let words = receipt.capture();
    assert_eq!(
        words.declared.values[2][0].poloidal[3][1],
        receipt.declared(2).unwrap()[0][3][1].to_bits()
    );
    assert_eq!(
        words.surrogate.kernels[1][2][kernel::SHEAR][8][0],
        receipt.surrogate(1, 2).unwrap().kernels[kernel::SHEAR][8][0].to_bits()
    );
}

/// The kernel's declared words of catalogue mode `m` at node `n`.
fn declared_mode(words: &DeclaredLoadWordsV1, n: usize, m: usize) -> &[[u64; 2]; T9_DOF] {
    match SHARP_MODES.iter().position(|&k| k == m) {
        Some(position) => &words.values[n][position].poloidal,
        None => &words.crosswind[n].poloidal,
    }
}

#[test]
fn capture_declares_the_kernel_words_word_for_word() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    let duration = 1.0 / 32.0;
    let drift = plan(&op, duration, WIND_10, DriftTerms::KINETIC);
    let mut s = op.state(state(29), 1.5).unwrap();
    let cell = op
        .traction_cell(1.5, duration, forcing(1.5), forcing(1.5 + duration))
        .unwrap();
    let receipt = drift
        .prepare(&mut s, &cell, limits, &mut budget)
        .unwrap()
        .commit();
    let words = receipt.capture();
    let mut nonzero = 0;
    for n in 0..NODES {
        let declared = receipt.declared(n).unwrap();
        for (m, values) in declared.iter().enumerate() {
            let row = declared_mode(&words.declared, n, m);
            for (i, (words, values)) in row.iter().zip(values).enumerate() {
                for p in 0..2 {
                    assert_eq!(words[p], values[p].to_bits(), "{n} {m} {i} {p}");
                    nonzero += usize::from(words[p] != 0);
                }
            }
        }
        assert_eq!(words.declared.crosswind[n].poloidal, [[0; 2]; T9_DOF]);
    }
    assert!(nonzero > 0);
    assert!(receipt.declared(NODES).is_none());
}

#[test]
fn premise_proposal_is_zero_without_wind_and_small_beside_the_profile() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    let duration = 1.0 / 32.0;
    // The node `1 - 1/64`.
    let level = DepthNode::new(5).unwrap();
    assert_eq!(level.level(), 1.0 - 1.0 / 64.0);
    for shear in [0.0, WIND_10] {
        let drift = plan(&op, duration, shear, DriftTerms::KINETIC);
        let mut s = op.state(state(31), 2.0).unwrap();
        let cell = op
            .traction_cell(2.0, duration, forcing(2.0), forcing(2.0 + duration))
            .unwrap();
        let receipt = drift
            .prepare(&mut s, &cell, limits, &mut budget)
            .unwrap()
            .commit();
        let premise = receipt.propose_premise(level).unwrap();
        if shear == 0.0 {
            let words = premise.difference.iter().chain(&premise.truth).flatten();
            assert!(words.copied().all(|w| w == 0.0));
            assert_eq!(premise.remainder, [0.0; 2]);
            assert_eq!(premise.surface, 0.0);
            continue;
        }
        for i in 0..2 {
            // The surrogate leaves a small part of the quadratic weight and
            // of the linear lift; the remainder is positive and Cauchy
            // Schwarz in time does not lower it.
            assert!(premise.difference[i][0] < 1e-4 * premise.truth[i][0]);
            assert!(premise.difference[i][8] < 1e-2 * premise.truth[i][8]);
            assert!(premise.remainder[i] > 0.0 && premise.remainder[i].is_finite());
            assert!(premise.integrated[i] <= premise.remainder[i] * (1.0 + 1e-12));
        }
        assert!(premise.surface > 0.0);
    }
    // A reference that leaves the jet and the lift out: the truth is the
    // whole profile, and the lift it omits is all difference.
    let mut proposal = |terms: DriftTerms| {
        let drift = plan(&op, duration, WIND_10, terms);
        let mut s = op.state(state(31), 2.0).unwrap();
        let cell = op
            .traction_cell(2.0, duration, forcing(2.0), forcing(2.0 + duration))
            .unwrap();
        let receipt = drift
            .prepare(&mut s, &cell, limits, &mut budget)
            .unwrap()
            .commit();
        receipt.propose_premise(level).unwrap()
    };
    let (kinetic, transport) = (
        proposal(DriftTerms::KINETIC),
        proposal(DriftTerms::TRANSPORT),
    );
    assert_eq!(transport.truth, kinetic.truth);
    for i in 0..2 {
        assert!(transport.truth[i][8] > 0.0);
        assert_eq!(transport.difference[i][8], transport.truth[i][8]);
        assert!(transport.difference[i][8] > 1e2 * kinetic.difference[i][8]);
    }
}

#[test]
fn drift_aware_reference_converges_in_the_cell_duration() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let horizon = 0.125;
    let run = |duration: f64| -> PiecewiseCoefficients {
        let drift = plan(&op, duration, WIND_10, DriftTerms::KINETIC);
        let mut s = op.rest(0.0).unwrap();
        let mut budget = Budget::new(1 << 60);
        let steps = (horizon / duration).round() as usize;
        for n in 0..steps {
            let start = n as f64 * duration;
            let cell = op
                .traction_cell(start, duration, forcing(start), forcing(start + duration))
                .unwrap();
            drift
                .prepare(&mut s, &cell, limits, &mut budget)
                .unwrap()
                .commit();
        }
        *s.values()
    };
    let reference = run(1.0 / 256.0);
    let error = |value: &PiecewiseCoefficients| -> f64 {
        let mut difference = *value;
        for m in 0..MODES {
            for p in 0..2 {
                difference[m].height[p] -= reference[m].height[p];
                for i in 0..T9_DOF {
                    difference[m].poloidal[i][p] -= reference[m].poloidal[i][p];
                    difference[m].transverse[i][p] -= reference[m].transverse[i][p];
                }
            }
        }
        op.energy(&difference).unwrap().total().sqrt()
    };
    let errors: Vec<f64> = [1.0 / 16.0, 1.0 / 32.0, 1.0 / 64.0]
        .map(|d| error(&run(d)))
        .to_vec();
    eprintln!(
        "energy-norm errors at 1/16, 1/32, 1/64 s against 1/256 s: {:?}",
        errors
            .iter()
            .map(|v| format!("{v:.3e}"))
            .collect::<Vec<_>>()
    );
    for k in 1..errors.len() {
        let order = (errors[k - 1] / errors[k]).log2();
        assert!(order > 2.0, "errors {errors:?}");
    }
}

#[test]
fn certificate_cells_are_read_at_their_rounded_ends() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    // floor((1.2 - 1) / 0.1) = 1, but [1.2, 1.225] is in cell 2 = [1 + 0.2, 1 + 0.3].
    let certificate = CertificateCells::new(1.0, 0.1, 4).unwrap();
    assert_eq!(certificate.containing(1.2, 1.225), Some(2));
    assert_eq!(certificate.containing(1.0, 1.1), Some(0));
    assert_eq!(certificate.containing(1.3, 1.4), Some(3));
    assert_eq!(certificate.containing(1.25, 1.35), None);
    assert_eq!(certificate.containing(0.95, 1.0), None);
    assert_eq!(certificate.containing(1.4, 1.45), None);
    // The largest grid: a lookup beyond it refuses without overflow.
    let widest = CertificateCells::new(0.0, 1.0, usize::MAX).unwrap();
    let far = 2.0_f64.powi(64);
    assert_eq!(widest.containing(far, far + 4096.0), None);
    assert_eq!(widest.containing(3.0, 3.5), Some(3));
    // Rounded ends that repeat: cell `2^54 - 1` reads [0, 0], and [-1, -0.5]
    // lies in cell `2^54 - 2`, two cells below the quotient's estimate.
    let coarse = CertificateCells::new(-(2.0_f64.powi(54)), 1.0, 1 << 54).unwrap();
    assert_eq!(coarse.containing(-1.0, -0.5), Some((1 << 54) - 2));
    assert_eq!(coarse.containing(-0.5, 0.0), Some((1 << 54) - 2));
    assert_eq!(coarse.containing(-0.5, 0.5), None);
    let drift = DriftRadauPlan::new(
        &op,
        0.025,
        DriftLayer::new(WIND_10, 0.5).unwrap(),
        DriftTerms::KINETIC,
        certificate,
        limits,
        &mut budget,
    )
    .unwrap();
    let mut s = op.state(state(29), 1.2).unwrap();
    let cell = op
        .traction_cell(1.2, 0.025, forcing(1.2), forcing(1.225))
        .unwrap();
    let receipt = drift
        .prepare(&mut s, &cell, limits, &mut budget)
        .unwrap()
        .commit();
    assert_eq!(receipt.diagnostics().certificate_cell, 2);
    assert!(receipt.declared(3).is_none() && receipt.surrogate(0, 3).is_none());
    assert!(receipt.surface_speed(2).is_some_and(|u| u > 0.0));
}

#[test]
fn transverse_stage_rows_bound_the_admission() {
    let op = operator();
    let mut budget = Budget::new(1 << 60);
    let drift = plan(&op, 1.0 / 32.0, WIND_10, DriftTerms::KINETIC);
    let mut transverse = [PiecewiseModeCoefficients::ZERO; MODES];
    for (m, mode) in transverse.iter_mut().enumerate() {
        mode.transverse = state(31)[m].transverse;
    }
    let zero = [Traction::ZERO; MODES];
    let cell = op.traction_cell(0.25, 1.0 / 32.0, zero, zero).unwrap();
    let tight = PiecewiseFlowLimits {
        relative_stage_residual: 0.0,
        ..PiecewiseFlowLimits::default()
    };
    let mut s = op.state(transverse, 0.25).unwrap();
    assert!(matches!(
        drift.prepare(&mut s, &cell, tight, &mut budget),
        Err(DriftReferenceError::Flow(
            PiecewiseFlowError::Diagnostic { .. }
        ))
    ));
    let receipt = drift
        .prepare(&mut s, &cell, PiecewiseFlowLimits::default(), &mut budget)
        .unwrap()
        .commit();
    assert!(receipt.diagnostics().maximum_scaled_residual > 0.0);
}

#[test]
fn declared_dual_is_the_landed_dual_without_a_declared_load() {
    use super::super::super::charge::{PiecewiseChargeLimits, PiecewiseDualPlan};
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let charge_limits = PiecewiseChargeLimits::default();
    let mut budget = Budget::new(1 << 60);
    let landed = PiecewiseDualPlan::new(&op, charge_limits, &mut budget).unwrap();
    let declared = DriftDualPlan::new(&op, charge_limits, &mut budget).unwrap();
    for shear in [0.0, WIND_10] {
        let drift = plan(&op, 1.0 / 32.0, shear, DriftTerms::KINETIC);
        let mut s = op.state(state(37), 0.5).unwrap();
        let cell = op
            .traction_cell(0.5, 1.0 / 32.0, forcing(0.5), forcing(0.5 + 1.0 / 32.0))
            .unwrap();
        let receipt = drift
            .prepare(&mut s, &cell, limits, &mut budget)
            .unwrap()
            .commit();
        let base = landed
            .propose(&receipt.inner, charge_limits, &mut budget)
            .unwrap();
        let words = declared
            .propose(&receipt, charge_limits, &mut budget)
            .unwrap();
        if shear == 0.0 {
            assert_eq!(words, base);
        } else {
            // The crosswind mode and every transverse word keep the landed
            // proposal; the along-wind poloidal words move.
            for node in 0..3 {
                assert_eq!(words.values[node][1], base.values[node][1]);
                for m in [0, 2] {
                    assert_eq!(
                        words.values[node][m].transverse,
                        base.values[node][m].transverse
                    );
                    assert_ne!(
                        words.values[node][m].poloidal,
                        base.values[node][m].poloidal
                    );
                }
            }
        }
    }
}

#[test]
fn an_extreme_finite_shear_emits_no_nonfinite_word() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    let duration = 1.0 / 32.0;
    let cell = op
        .traction_cell(0.25, duration, forcing(0.25), forcing(0.25 + duration))
        .unwrap();
    // Before the onset the layer is inactive: a finite receipt.
    let quiet = DriftRadauPlan::new(
        &op,
        duration,
        DriftLayer::new(f64::MAX, 4.0).unwrap(),
        DriftTerms::KINETIC,
        CertificateCells::new(0.0, 0.125, 64).unwrap(),
        limits,
        &mut budget,
    )
    .unwrap();
    let mut s = op.state(state(41), 0.25).unwrap();
    let words = quiet
        .prepare(&mut s, &cell, limits, &mut budget)
        .unwrap()
        .commit()
        .capture();
    assert!(words.surrogate.surface.iter().all(|w| *w == 0));
    // Active, its kernels overflow: refused, the source kept.
    let loud = plan(&op, duration, f64::MAX, DriftTerms::KINETIC);
    let mut s = op.state(state(41), 0.25).unwrap();
    assert!(matches!(
        loud.prepare(&mut s, &cell, limits, &mut budget),
        Err(DriftReferenceError::Flow(PiecewiseFlowError::Range(_)))
    ));
    assert_eq!(s.steps(), 0);
}

#[test]
fn certificate_cells_and_layer_refuse_bad_words() {
    let op = operator();
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    assert!(matches!(
        DriftLayer::new(-1.0, 0.0),
        Err(DriftReferenceError::Layer)
    ));
    assert!(matches!(
        DriftLayer::new(1.0, f64::NAN),
        Err(DriftReferenceError::Layer)
    ));
    assert!(matches!(
        CertificateCells::new(0.0, 0.0, 4),
        Err(DriftReferenceError::Certificate)
    ));
    let drift = plan(&op, 0.1, WIND_10, DriftTerms::KINETIC);
    let mut s = op.rest(0.1).unwrap();
    let cell = op
        .traction_cell(0.1, 0.1, forcing(0.1), forcing(0.2))
        .unwrap();
    assert!(matches!(
        drift.prepare(&mut s, &cell, limits, &mut budget),
        Err(DriftReferenceError::Outside { .. })
    ));
    assert_eq!(s.steps(), 0);
}
