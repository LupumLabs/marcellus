//! The two-stage Radau IIA step of one along-wind mode's poloidal-height
//! block with the drift: the phase turn of the drift couples the cosine and
//! sine phases, so both are solved at once.
//!
//! Unknowns per stage `s`, in the plan's normalized coordinates, ordered
//! `(y_0, zeta_0, y_1, zeta_1)` (`y = L^T c`, `zeta = sqrt(R) eta`). With
//! `N`, `n_a`, `n_b` the normalized drift at the stage time `t_u`,
//!
//! ```text
//! y_0' = -H y_0 - sqrt(R) n zeta_0 - N y_1 + n_a zeta_0 - n_b zeta_1 + f_0
//! y_1' = -H y_1 - sqrt(R) n zeta_1 + N y_0 + n_b zeta_0 + n_a zeta_1 + f_1
//! zeta_p' = sqrt(R) n^T y_p
//! ```
//!
//! and `Y_s - D sum_u a_su F(t_u, Y_u) = Y_0 + D sum_u a_su f(t_u)`.
use super::super::super::operator::{RADAU, loads};
use super::super::super::{
    PiecewiseFlowError, PiecewiseModeCoefficients, PiecewiseRadauPlan, T9_DOF, linalg,
};
use super::galerkin::NormalizedDrift;
use crate::free_surface::response::{Budget, Loads, Phase};

/// Unknowns of one phase (`y`, `zeta`), of one stage, of the system.
const PHASE: usize = T9_DOF + 1;
const STAGE: usize = 2 * PHASE;
pub(super) const SYSTEM: usize = 2 * STAGE;

/// Poloidal slopes and height of one mode at one stage.
pub(super) type Block = ([Phase; T9_DOF], Phase);

/// The Radau matrix of mode `m` at duration `D`, with `strain` the
/// normalized strain `H = L^-1 A L^-T` and `drift[u]` the normalized drift
/// at stage time `u`: row-major `SYSTEM x SYSTEM`.
pub(super) fn matrix(
    plan: &PiecewiseRadauPlan<'_>,
    strain: &[f64],
    m: usize,
    drift: [&NormalizedDrift; 2],
) -> Vec<f64> {
    let mat = &plan.operator.matrices[m];
    let normal = &plan.modes[m].normal;
    let root = mat.restoring.sqrt();
    let n = T9_DOF;
    let mut a = vec![0.0; SYSTEM * SYSTEM];
    let mut set = |row: usize, column: usize, value: f64| a[row * SYSTEM + column] += value;
    for (s, tableau) in RADAU.iter().enumerate() {
        for (u, &weight) in tableau.iter().enumerate() {
            let c = plan.duration * weight;
            let d = drift[u];
            for p in 0..2 {
                let other = 1 - p;
                let sign = if p == 0 { -1.0 } else { 1.0 };
                let row = s * STAGE + p * PHASE;
                let column = u * STAGE + p * PHASE;
                let cross = u * STAGE + other * PHASE;
                for i in 0..n {
                    for j in 0..n {
                        set(row + i, column + j, c * strain[i * n + j]);
                        // -c * (sign N) moves y_other into row p.
                        set(row + i, cross + j, -c * sign * d.kinetic[i * n + j]);
                    }
                    // Own height: -c (-sqrt(R) n_i + n_a_i).
                    set(row + i, column + n, c * (root * normal[i] - d.in_phase[i]));
                    // Other height: -c (sign n_b_i), sign -1 for p = 0.
                    set(row + i, cross + n, -c * sign * d.turned[i]);
                    set(row + n, column + i, -c * root * normal[i]);
                }
            }
        }
    }
    for i in 0..SYSTEM {
        a[i * SYSTEM + i] += 1.0;
    }
    a
}

/// The stages of mode `m` from `source` under `stage_loads`, with the drift
/// `drift[u]` at stage time `u`.
pub(super) fn stages(
    plan: &PiecewiseRadauPlan<'_>,
    strain: &[f64],
    m: usize,
    source: &PiecewiseModeCoefficients,
    stage_loads: &[Loads; 2],
    drift: [&NormalizedDrift; 2],
    budget: &mut Budget,
) -> Result<[Block; 2], PiecewiseFlowError> {
    let mat = &plan.operator.matrices[m];
    let mode = &plan.modes[m];
    let h = plan.operator.parameters.values()[0];
    let root = mat.restoring.sqrt();
    let mut rhs = vec![0.0; SYSTEM];
    for p in 0..2 {
        let f = [
            loads(mat, stage_loads[0][m], p, h),
            loads(mat, stage_loads[1][m], p, h),
        ];
        let z = linalg::encode(&mat.mass_cholesky, &source.poloidal, p);
        for (s, tableau) in RADAU.iter().enumerate() {
            let row = s * STAGE + p * PHASE;
            for i in 0..T9_DOF {
                rhs[row + i] = z[i]
                    + plan.duration
                        * tableau
                            .iter()
                            .enumerate()
                            .map(|(u, a)| a * (mode.normal[i] * f[u][0] + mode.shear[i] * f[u][1]))
                            .sum::<f64>();
            }
            rhs[row + T9_DOF] = root * source.height[p];
        }
    }
    let factor = linalg::Factor::new(matrix(plan, strain, m, drift), SYSTEM, budget)?;
    let x = factor.solve(&rhs, budget)?;
    Ok(std::array::from_fn(|s| {
        let mut slopes = [[0.0; 2]; T9_DOF];
        let mut height = [0.0; 2];
        for p in 0..2 {
            let row = s * STAGE + p * PHASE;
            let y = std::array::from_fn(|i| x[row + i]);
            for (i, v) in linalg::upper(&mat.mass_cholesky, &y).iter().enumerate() {
                slopes[i][p] = *v;
            }
            height[p] = x[row + T9_DOF] / root;
        }
        (slopes, height)
    }))
}
