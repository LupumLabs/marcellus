//! Dual words for the residual against the load plus the declared load.
//!
//! Lean `declaredAlpha`: the declared poloidal flux is
//! `alpha_Lambda = alpha + (rho h / Q) Lambda + rho h tail(K Lambda)`; `beta`
//! and the transverse fluxes do not change. The correction of the landed
//! proposer minimizes `int (alpha + Z' - Q tail Z)^2 / 4 + Q (beta + Z)^2`
//! per time power; it is linear in `alpha`, so the declared correction is the
//! landed proposal plus the correction of the shift alone. The p8 dual basis,
//! its tails and the Gram form are re-derived here from `charge/proposer.rs`
//! (a pinned file whose items are private); they denote the same words.
use super::super::super::charge::{
    DUAL_DOF, DualNodeWords, PiecewiseChargeError, PiecewiseChargeLimits, PiecewiseDualPlan,
};
use super::super::super::{
    PiecewiseOperator, T9_DOF, basis, charge as spend, finite, linalg, positive,
};
use super::{DriftReceipt, DriftReferenceError};
use crate::free_surface::response::{Budget, MODES};

/// Dual basis values at one quadrature point of the operator's geometry:
/// value `z`, derivative `z'`, tail `int_s^1 z` and the T9 tail
/// `int_s^1 W_i` of each primal coordinate.
#[derive(Debug)]
pub(super) struct Point {
    pub z: [f64; DUAL_DOF],
    pub dz: [f64; DUAL_DOF],
    pub tail: [f64; DUAL_DOF],
    pub tail_w: [f64; T9_DOF],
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

/// `(z, z', int_0^s z)` of dual coordinate `i` on element `e` at local `s`:
/// free nodes `0..9` (top implicit zero), then element-major bubbles
/// `int_0^s P_j(2t - 1) dt`, `j = 1..7`.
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

/// The dual basis at every point of the operator's geometry, in its order.
pub(super) fn geometry(operator: &PiecewiseOperator) -> Vec<Point> {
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

/// Diagonally scaled LU of one poloidal Gram form.
#[derive(Debug)]
struct Gram {
    factor: linalg::Factor,
    diagonal: [f64; DUAL_DOF],
}

impl Gram {
    fn new(mut gram: Vec<f64>, budget: &mut Budget) -> Result<Self, PiecewiseChargeError> {
        let diagonal = std::array::from_fn(|i| gram[i * DUAL_DOF + i].sqrt());
        for i in 0..DUAL_DOF {
            positive(diagonal[i], "declared dual Gram diagonal")?;
            for j in 0..DUAL_DOF {
                gram[i * DUAL_DOF + j] = finite(
                    gram[i * DUAL_DOF + j] / diagonal[i] / diagonal[j],
                    "scaled declared dual Gram",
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
        rhs: &[f64; DUAL_DOF],
        budget: &mut Budget,
    ) -> Result<[f64; DUAL_DOF], PiecewiseChargeError> {
        if rhs.iter().all(|v| *v == 0.0) {
            return Ok([0.0; DUAL_DOF]);
        }
        let scaled: Vec<_> = rhs.iter().zip(&self.diagonal).map(|(v, d)| v / d).collect();
        let solved = self.factor.solve(&scaled, budget)?;
        let mut out = [0.0; DUAL_DOF];
        for i in 0..DUAL_DOF {
            out[i] = finite(solved[i] / self.diagonal[i], "declared dual coefficient")?;
        }
        Ok(out)
    }
}

/// The landed dual proposer and the correction of the declared shift.
#[derive(Debug)]
pub struct DriftDualPlan<'o> {
    base: PiecewiseDualPlan<'o>,
    operator: &'o PiecewiseOperator,
    points: Vec<Point>,
    grams: Vec<Gram>,
}

impl<'o> DriftDualPlan<'o> {
    pub fn new(
        operator: &'o PiecewiseOperator,
        limits: PiecewiseChargeLimits,
        budget: &mut Budget,
    ) -> Result<Self, DriftReferenceError> {
        let base = PiecewiseDualPlan::new(operator, limits, budget)?;
        let points = geometry(operator);
        let mut grams = Vec::with_capacity(MODES);
        for mode in &operator.matrices {
            let q = mode.relative;
            let mut gram = vec![0.0; DUAL_DOF * DUAL_DOF];
            for (point, original) in points.iter().zip(&operator.geometry.points) {
                spend(budget, 0)?;
                for i in 0..DUAL_DOF {
                    let pi = point.dz[i] - q * point.tail[i];
                    for j in 0..DUAL_DOF {
                        let pj = point.dz[j] - q * point.tail[j];
                        gram[i * DUAL_DOF + j] +=
                            original.weight * (pi * pj / 4.0 + q * point.z[i] * point.z[j]);
                    }
                }
            }
            grams.push(Gram::new(gram, budget)?);
        }
        Ok(Self {
            base,
            operator,
            points,
            grams,
        })
    }

    /// Dual VALUES at `theta = 0, 1/3, 1` for the residual of the receipt's
    /// reference against its load plus its declared load: the landed
    /// proposal plus the correction of the shift. Proposals only.
    pub fn propose(
        &self,
        receipt: &DriftReceipt<'o>,
        limits: PiecewiseChargeLimits,
        budget: &mut Budget,
    ) -> Result<DualNodeWords, DriftReferenceError> {
        if !std::ptr::eq(self.operator, receipt.inner.operator()) {
            return Err(super::super::super::PiecewiseFlowError::Owner.into());
        }
        let mut words = self.base.propose(&receipt.inner, limits, budget)?;
        let [h, rho, ..] = self.operator.parameters.values();
        for m in 0..MODES {
            let declared = &receipt.declared;
            if declared
                .iter()
                .all(|node| node[m].iter().flatten().all(|v| *v == 0.0))
            {
                continue;
            }
            let q = self.operator.matrices[m].relative;
            for phase in 0..2 {
                spend(budget, 0)?;
                // Time powers of Lambda through theta = 0, 1/3, 1.
                let powers: [[f64; T9_DOF]; 3] = {
                    let [a, b, c] = [0, 1, 2].map(|n| declared[n][m].map(|v| v[phase]));
                    [
                        a,
                        std::array::from_fn(|i| -4.0 * a[i] + 4.5 * b[i] - 0.5 * c[i]),
                        std::array::from_fn(|i| 3.0 * a[i] - 4.5 * b[i] + 1.5 * c[i]),
                    ]
                };
                let mut shift = [[0.0; DUAL_DOF]; 3];
                for (point, original) in self.points.iter().zip(&self.operator.geometry.points) {
                    for (t, lambda) in powers.iter().enumerate() {
                        let slope: f64 = original.v.iter().zip(lambda).map(|(v, l)| v * l).sum();
                        let tail: f64 = point.tail_w.iter().zip(lambda).map(|(v, l)| v * l).sum();
                        let alpha = rho * h / q * slope + rho * h * tail;
                        for (i, value) in shift[t].iter_mut().enumerate() {
                            let p = point.dz[i] - q * point.tail[i];
                            *value -= original.weight * alpha * p / 4.0;
                        }
                    }
                }
                let solved: [[f64; DUAL_DOF]; 3] = [
                    self.grams[m].solve(&shift[0], budget)?,
                    self.grams[m].solve(&shift[1], budget)?,
                    self.grams[m].solve(&shift[2], budget)?,
                ];
                for i in 0..DUAL_DOF {
                    for (node, values) in words.values.iter_mut().enumerate() {
                        let p = &solved;
                        let correction = match node {
                            0 => p[0][i],
                            1 => p[0][i] + p[1][i] / 3.0 + p[2][i] / 9.0,
                            _ => p[0][i] + p[1][i] + p[2][i],
                        };
                        let word = &mut values[m].poloidal[i][phase];
                        let value = f64::from_bits(*word) + correction;
                        *word = finite(value, "declared dual node value")?.to_bits();
                    }
                }
            }
        }
        Ok(words)
    }
}
