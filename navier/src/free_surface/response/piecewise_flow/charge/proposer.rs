//! Untrusted, cached p8 correction proposal. Actual returned node words are
//! assessed by the separate exact kernel; these rounded solves grant no bound.
use super::*;
use crate::free_surface::response::piecewise_flow::{
    PiecewiseCoefficients, PiecewiseModeCoefficients, PiecewiseOperator, PiecewiseReceipt, T9_DOF,
    basis, charge as spend, finite, linalg, positive, validate_values,
};
use crate::free_surface::response::{Budget, Loads};

type RightSide = [[f64; DUAL_DOF]; 3];

#[derive(Debug)]
struct Point {
    z: [f64; DUAL_DOF],
    dz: [f64; DUAL_DOF],
    tail: [f64; DUAL_DOF],
    tail_w: [f64; T9_DOF],
}

#[derive(Debug)]
struct Sector {
    factor: linalg::Factor,
    diagonal: [f64; DUAL_DOF],
}

impl Sector {
    fn new(mut gram: Vec<f64>, budget: &mut Budget) -> Result<Self, PiecewiseChargeError> {
        let diagonal = std::array::from_fn(|i| gram[i * DUAL_DOF + i].sqrt());
        for i in 0..DUAL_DOF {
            positive(diagonal[i], "dual Gram diagonal")?;
            for j in 0..DUAL_DOF {
                gram[i * DUAL_DOF + j] = finite(
                    gram[i * DUAL_DOF + j] / diagonal[i] / diagonal[j],
                    "scaled dual Gram",
                )?;
            }
        }
        Ok(Self {
            factor: linalg::Factor::new(gram, DUAL_DOF, budget)?,
            diagonal,
        })
    }

    fn solve(
        &self,
        rhs: &[[f64; DUAL_DOF]; 3],
        budget: &mut Budget,
    ) -> Result<[[f64; DUAL_DOF]; 3], PiecewiseChargeError> {
        let mut powers = [[0.0; DUAL_DOF]; 3];
        for t in 0..3 {
            if rhs[t].iter().any(|v| *v != 0.0) {
                let scaled: Vec<_> = rhs[t]
                    .iter()
                    .zip(&self.diagonal)
                    .map(|(v, d)| v / d)
                    .collect();
                let solved = self.factor.solve(&scaled, budget)?;
                for i in 0..DUAL_DOF {
                    powers[t][i] = finite(solved[i] / self.diagonal[i], "dual coefficient")?;
                }
            }
        }
        Ok(powers)
    }
}

/// Cached numerical p8 Gram factors for every existing wave and both sectors.
/// Both phases reuse each factor; no rounded factor defines an exact charge.
#[derive(Debug)]
pub struct PiecewiseDualPlan<'o> {
    operator: &'o PiecewiseOperator,
    points: Vec<Point>,
    modes: Vec<[Sector; 2]>,
}

fn legendre(s: f64) -> [f64; 10] {
    let x = 2.0 * s - 1.0;
    let mut p = [0.0; 10];
    p[0] = 1.0;
    p[1] = x;
    for j in 1..9 {
        p[j + 1] = ((2 * j + 1) as f64 * x * p[j] - j as f64 * p[j - 1]) / (j + 1) as f64;
    }
    p
}

fn integrated(p: &[f64; 10], s: f64, j: usize) -> f64 {
    if j == 0 {
        s
    } else {
        (p[j + 1] - p[j - 1]) / (2 * (2 * j + 1)) as f64
    }
}

fn dual_local(i: usize, e: usize, s: f64) -> [f64; 3] {
    let ell = basis::width(e);
    if i < 9 {
        if i == e {
            [1.0 - s, -1.0 / ell, ell * (s - s * s / 2.0)]
        } else if i == e + 1 {
            [s, 1.0 / ell, ell * s * s / 2.0]
        } else {
            [0.0; 3]
        }
    } else {
        let bubble = i - 9;
        if bubble / 7 == e {
            let j = bubble % 7 + 1;
            let p = legendre(s);
            [
                integrated(&p, s, j),
                p[j] / ell,
                ell * (integrated(&p, s, j + 1) - integrated(&p, s, j - 1))
                    / (2 * (2 * j + 1)) as f64,
            ]
        } else {
            [0.0; 3]
        }
    }
}

fn dual_full_integral(i: usize, e: usize) -> f64 {
    if i < 9 {
        if i == e || i == e + 1 {
            basis::width(e) / 2.0
        } else {
            0.0
        }
    } else if (i - 9) / 7 == e && (i - 9).is_multiple_of(7) {
        -basis::width(e) / 6.0
    } else {
        0.0
    }
}

fn primitive(c: &[f64], prefix: f64, ell: f64) -> Vec<f64> {
    let mut out = Vec::with_capacity(c.len() + 1);
    out.push(prefix);
    out.extend(c.iter().enumerate().map(|(i, v)| ell * v / (i + 1) as f64));
    out
}

fn geometry(operator: &PiecewiseOperator) -> Vec<Point> {
    let total: [f64; DUAL_DOF] =
        std::array::from_fn(|i| (0..9).map(|e| dual_full_integral(i, e)).sum());
    let mut prefix = [0.0; DUAL_DOF];
    let mut wp = [0.0; T9_DOF];
    let mut iwp = [0.0; T9_DOF];
    let mut second = Vec::with_capacity(9);
    for e in 0..9 {
        let mut row = Vec::with_capacity(T9_DOF);
        for i in 0..T9_DOF {
            let v = basis::local(i, e);
            let w = primitive(&v, wp[i], basis::width(e));
            wp[i] = basis::evaluate(&w, 1.0);
            let iw = primitive(&w, iwp[i], basis::width(e));
            iwp[i] = basis::evaluate(&iw, 1.0);
            row.push(iw);
        }
        second.push(row);
    }
    let mut points = Vec::with_capacity(operator.geometry.points.len());
    for (e, second_row) in second.iter().enumerate() {
        for source in operator.geometry.points.iter().filter(|p| p.element == e) {
            let local: [_; DUAL_DOF] = std::array::from_fn(|i| dual_local(i, e, source.s));
            points.push(Point {
                z: local.map(|v| v[0]),
                dz: local.map(|v| v[1]),
                tail: std::array::from_fn(|i| total[i] - prefix[i] - local[i][2]),
                tail_w: std::array::from_fn(|i| iwp[i] - basis::evaluate(&second_row[i], source.s)),
            });
        }
        for (i, value) in prefix.iter_mut().enumerate() {
            *value += dual_full_integral(i, e);
        }
    }
    points
}

impl<'o> PiecewiseDualPlan<'o> {
    pub fn new(
        operator: &'o PiecewiseOperator,
        limits: PiecewiseChargeLimits,
        budget: &mut Budget,
    ) -> Result<Self, PiecewiseChargeError> {
        admit_limits(limits)?;
        spend(budget, PIECEWISE_DUAL_SETUP_WORK)?;
        let points = geometry(operator);
        let mut modes = Vec::with_capacity(3);
        for mode in &operator.matrices {
            let q = mode.relative;
            let mut poloidal = vec![0.0; DUAL_DOF * DUAL_DOF];
            let mut transverse = vec![0.0; DUAL_DOF * DUAL_DOF];
            for (point, original) in points.iter().zip(&operator.geometry.points) {
                spend(budget, 0)?;
                for i in 0..DUAL_DOF {
                    let pi = point.dz[i] - q * point.tail[i];
                    for j in 0..DUAL_DOF {
                        let pj = point.dz[j] - q * point.tail[j];
                        poloidal[i * DUAL_DOF + j] +=
                            original.weight * (pi * pj / 4.0 + q * point.z[i] * point.z[j]);
                        transverse[i * DUAL_DOF + j] += original.weight
                            * (point.z[i] * point.z[j] + point.dz[i] * point.dz[j] / q);
                    }
                }
            }
            modes.push([
                Sector::new(poloidal, budget)?,
                Sector::new(transverse, budget)?,
            ]);
        }
        spend(budget, 0)?;
        Ok(Self {
            operator,
            points,
            modes,
        })
    }

    /// Rounded dual VALUES at exact rational theta nodes 0,1/3,1.
    pub fn propose(
        &self,
        receipt: &PiecewiseReceipt<'o>,
        limits: PiecewiseChargeLimits,
        budget: &mut Budget,
    ) -> Result<DualNodeWords, PiecewiseChargeError> {
        if !std::ptr::eq(self.operator, receipt.operator()) {
            return Err(super::super::PiecewiseFlowError::Owner.into());
        }
        admit_limits(limits)?;
        spend(budget, PIECEWISE_DUAL_PROPOSAL_WORK)?;
        let powers = curve(receipt)?;
        let mut words = DualNodeWords::ZERO;
        for m in 0..3 {
            for phase in 0..2 {
                spend(budget, 0)?;
                let (pol, trans) = self.right_sides(receipt, &powers, m, phase)?;
                let pol = self.modes[m][0].solve(&pol, budget)?;
                let trans = self.modes[m][1].solve(&trans, budget)?;
                for i in 0..DUAL_DOF {
                    for (node, values) in words.values.iter_mut().enumerate() {
                        values[m].poloidal[i][phase] = node_value(&pol, i, node)?.to_bits();
                        values[m].transverse[i][phase] = node_value(&trans, i, node)?.to_bits();
                    }
                }
            }
        }
        spend(budget, 0)?;
        Ok(words)
    }

    fn right_sides(
        &self,
        receipt: &PiecewiseReceipt<'_>,
        powers: &[PiecewiseCoefficients; 3],
        m: usize,
        phase: usize,
    ) -> Result<(RightSide, RightSide), PiecewiseChargeError> {
        let [h, rho, mu, ..] = self.operator.parameters.values();
        let mode = &self.operator.matrices[m];
        let q = mode.relative;
        let dt = receipt.duration();
        let normal = affine_load(receipt.start_load(), receipt.end_load(), m, phase, 0);
        let shear_x = affine_load(receipt.start_load(), receipt.end_load(), m, 1 - phase, 1);
        let shear_y = affine_load(receipt.start_load(), receipt.end_load(), m, 1 - phase, 2);
        let trans_x = affine_load(receipt.start_load(), receipt.end_load(), m, phase, 1);
        let trans_y = affine_load(receipt.start_load(), receipt.end_load(), m, phase, 2);
        let mut pol = [[0.0; DUAL_DOF]; 3];
        let mut trans = [[0.0; DUAL_DOF]; 3];
        for (point, original) in self.points.iter().zip(&self.operator.geometry.points) {
            let r = DepthDescriptorV1::NODES_Q32[original.element] as f64 / 4_294_967_296.0
                + basis::width(original.element) * original.s;
            for t in 0..3 {
                let c = &powers[t][m];
                let v = dot(&original.v, &c.poloidal, phase);
                let w = dot(&original.w, &c.poloidal, phase);
                let dv = dot(&original.dv, &c.poloidal, phase);
                let b = dot(&original.v, &c.transverse, phase);
                let db = dot(&original.dv, &c.transverse, phase);
                let (vt, tail_wt, bt) = if t < 2 {
                    let next = &powers[t + 1][m];
                    let scale = (t + 1) as f64 / dt;
                    (
                        scale * dot(&original.v, &next.poloidal, phase),
                        scale * dot(&point.tail_w, &next.poloidal, phase),
                        scale * dot(&original.v, &next.transverse, phase),
                    )
                } else {
                    (0.0, 0.0, 0.0)
                };
                let sign = if phase == 0 { -1.0 } else { 1.0 };
                let s = sign * (mode.wave[0] * shear_x[t] + mode.wave[1] * shear_y[t])
                    / (mode.square * h);
                let g = -mode.wave[1] * trans_x[t] + mode.wave[0] * trans_y[t];
                let alpha = normal[t]
                    - mode.restoring * c.height[phase]
                    - rho * h / q * vt
                    - 4.0 * mu / h * v
                    - rho * h * tail_wt
                    - q * s * (1.0 - r);
                let beta = s - mu / (h * q) * (dv + q * w);
                let a = g - mu / h * mode.square * db;
                let bflux = -mode.square * (rho * h * bt + mu / h * q * b);
                for i in 0..DUAL_DOF {
                    let p = point.dz[i] - q * point.tail[i];
                    pol[t][i] -= original.weight * (alpha * p / 4.0 + q * beta * point.z[i]);
                    trans[t][i] -= original.weight * (a * point.z[i] + bflux * point.dz[i] / q);
                }
            }
        }
        Ok((pol, trans))
    }
}

fn dot(row: &[f64; T9_DOF], values: &[[f64; 2]; T9_DOF], phase: usize) -> f64 {
    row.iter().zip(values).map(|(a, b)| a * b[phase]).sum()
}

fn affine_load(a: &Loads, b: &Loads, m: usize, phase: usize, component: usize) -> [f64; 3] {
    let value = |v: &Loads| match component {
        0 => v[m].normal[phase],
        1 => v[m].shear[0][phase],
        _ => v[m].shear[1][phase],
    };
    [value(a), value(b) - value(a), 0.0]
}

fn curve(
    receipt: &PiecewiseReceipt<'_>,
) -> Result<[PiecewiseCoefficients; 3], PiecewiseChargeError> {
    let mut out = [[PiecewiseModeCoefficients::ZERO; 3]; 3];
    out[0] = *receipt.source();
    let linear = |a, b, c| -4.0 * a + 4.5 * b - 0.5 * c;
    let quadratic = |a, b, c| 3.0 * a - 4.5 * b + 1.5 * c;
    for (m, a) in receipt.source().iter().enumerate() {
        let b = &receipt.stages()[0][m];
        let c = &receipt.stages()[1][m];
        for p in 0..2 {
            out[1][m].height[p] = linear(a.height[p], b.height[p], c.height[p]);
            out[2][m].height[p] = quadratic(a.height[p], b.height[p], c.height[p]);
            for i in 0..T9_DOF {
                out[1][m].poloidal[i][p] =
                    linear(a.poloidal[i][p], b.poloidal[i][p], c.poloidal[i][p]);
                out[2][m].poloidal[i][p] =
                    quadratic(a.poloidal[i][p], b.poloidal[i][p], c.poloidal[i][p]);
                out[1][m].transverse[i][p] =
                    linear(a.transverse[i][p], b.transverse[i][p], c.transverse[i][p]);
                out[2][m].transverse[i][p] =
                    quadratic(a.transverse[i][p], b.transverse[i][p], c.transverse[i][p]);
            }
        }
    }
    validate_values(&out[1])?;
    validate_values(&out[2])?;
    Ok(out)
}

fn node_value(
    powers: &[[f64; DUAL_DOF]; 3],
    i: usize,
    node: usize,
) -> Result<f64, PiecewiseChargeError> {
    let value = match node {
        0 => powers[0][i],
        1 => powers[0][i] + powers[1][i] / 3.0 + powers[2][i] / 9.0,
        _ => powers[0][i] + powers[1][i] + powers[2][i],
    };
    Ok(finite(value, "dual node value")?)
}

mod mixed;
