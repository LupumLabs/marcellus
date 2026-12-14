//! Safe Tier-1 boundary API for the frontier verifiers:
//! - Full symmetric `2 x 2` gyroscopic KYP lifting `C = [[c1, g], [g, c2]]` at fixed signed skew
//!   `omega` beating the zero-skew optimum `t_op(0) = 4 / 3` toward `(37 + sqrt(601)) / 48`
//!   (`24 t^2 - 37 t + 8 = 0`), contrasted against the quantitative symmetric-interval
//!   `[-omega, +omega]` commutator pinning law `4 omega^2 ((c1 - c2)^2 + 4 g^2) <=
//!   (4 alpha^2 kappa^2 - 1)^2`.
//! - Exact sharp Peano-kernel `W^{4,inf}` derivative-ceiling constants `(1/1920, 1/120, 1/10, 1/2)`
//!   tightening `(S22)` by `18x / 4.75x / 1.625x` with simultaneous degree-4 polynomial
//!   attainment and exact `(S23)-(S24)` spatial Lipschitz remainder speedup.
//! - Exact 5-piece piecewise-constant zero-integral `j = 2` compact endpoint repair spline
//!   satisfying all five moments `int_0^1 t^k u = delta_{k,1}` (eliminating the `+7920 |b| delta^3`
//!   compensating bump while beating `||r^{(4)}||_inf = 120` and the degree-8 zero-integral
//!   polynomial `300`) paired with an exact quartic dual `L^1` lower bound.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    GyroscopicKypAudit, GyroscopicKypParams, GyroscopicKypPeanoSplineReject, MAX_GYRO_KYP_ENTRY,
    MAX_PEANO_PARAM, MAX_REPAIR_BOUND_PARAM, MAX_REPAIR_HEIGHT_DEN, MAX_REPAIR_HEIGHT_NUM,
    MAX_REPAIR_KNOT_DEN, SharpPeanoCompactnessAudit, SharpPeanoCompactnessParams,
    SymmetricIntervalCollapseAudit, SymmetricIntervalCollapseParams, ZeroIntegralRepairAudit,
    ZeroIntegralRepairParams,
};

/// Typed domain error returned by `gyroscopic_kyp_peano_spline_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GyroscopicKypPeanoSplineError {
    /// Positivity, ordering, symmetry, SPD, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, identity, moment, or Sylvester minor check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<GyroscopicKypPeanoSplineReject> for GyroscopicKypPeanoSplineError {
    fn from(reason: GyroscopicKypPeanoSplineReject) -> Self {
        match reason {
            GyroscopicKypPeanoSplineReject::Domain => Self::Domain,
            GyroscopicKypPeanoSplineReject::MarginFailed => Self::MarginFailed,
            GyroscopicKypPeanoSplineReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for GyroscopicKypPeanoSplineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, ordering, symmetry, SPD, or cap check failed"),
            Self::MarginFailed => {
                f.write_str("certificate inequality, identity, moment, or minor check failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for GyroscopicKypPeanoSplineError {}

/// Verify full symmetric `2 x 2` gyroscopic KYP lifting `L(C, t_op, +omega) > 0` via exact `6 x 6`
/// Sylvester leading minors, report opposite-sign endpoint SPD status, and compare `t_op` against
/// a caller-supplied benchmark fraction `t_bench` and against the canonical (`alpha = 1, kappa^2 = 1,
/// E_p = diag(2, 1/2), E_d = diag(0, -1)`) strong-skew algebraic limit `(37 + sqrt(601)) / 48`
///.
///
/// Here `J = [[0, -1], [1, 0]]`, `[C, J] = C J - J C = [[2 g, c2 - c1], [c2 - c1, -2 g]]`, and
/// `L(C, t_op, omega)` is the `6 x 6` symmetric KYP epigraph matrix
/// `[[4 alpha C + 2 omega [C, J] - I_2, -C, E_p], [-C, kappa^2 I_2, E_d], [E_p^T, E_d^T, t_op I_2]]`.
///
/// **Caller premises**: `Ok(audit)` certifies strict positivity `L(C, t_op, +omega) > 0` at the
/// declared signed skew `+omega` under the `J = [[0, -1], [1, 0]]`, `[C, J] = C J - J C` sign
/// convention; `below_supplied_benchmark`, `opposite_sign_endpoint_spd`, and
/// `strictly_above_canonical_strong_skew_limit` (which always compares `t_op` against the
/// canonical `alpha = 1, kappa^2 = 1, E_p = diag(2, 1/2), E_d = diag(0, -1)` benchmark limit
/// `(37 + sqrt(601)) / 48`) are reported as audit booleans. Interpreting `below_supplied_benchmark`
/// as a genuine zero-skew improvement requires `t_bench` to be an independently established
/// zero-skew lower bound for the same `(alpha, kappa^2, E_p, E_d)` system (for the canonical
/// `alpha = 1, kappa^2 = 1, E_p = diag(2, 1/2), E_d = diag(0, -1)` system, `t_op(0) = 4 / 3` is
/// mechanized in `GyroscopicKypPeanoSplineFrontiers.lean`). The dynamics-to-KYP reduction remains
/// an explicit caller premise.
pub fn verify_gyroscopic_strong_skew_kyp(
    params: GyroscopicKypParams,
) -> Result<GyroscopicKypAudit, GyroscopicKypPeanoSplineError> {
    Ok(kernel::verify_gyroscopic_strong_skew_kyp(params)?)
}

/// Audit symmetric-interval `[-omega, +omega]` Schur upper-left block PSD feasibility
/// (`S(+-omega) = 4 alpha C - I - kappa^{-2} C^2 +- 2 omega [C, J]`, with `J = [[0, -1], [1, 0]]`
/// and `[C, J] = C J - J C`) and the exact commutator pinning bound
/// `4 omega^2 ((c1 - c2)^2 + 4 g^2) <= (4 alpha^2 kappa^2 - 1)^2` forcing
/// `||C - ((c1 + c2)/2) I||_2 = O(1 / omega)`.
///
/// **Caller premises**: `Ok(audit)` reports the classification; callers inspect
/// `both_schur_endpoints_psd` and `commutator_pinning_bound_holds`.
pub fn verify_symmetric_interval_collapse_bound(
    params: SymmetricIntervalCollapseParams,
) -> Result<SymmetricIntervalCollapseAudit, GyroscopicKypPeanoSplineError> {
    Ok(kernel::verify_symmetric_interval_collapse_bound(params)?)
}

/// Compute the two exact rational Peano-sharp `(S23)-(S24)` shifted profile ceilings
/// returned in [`SharpPeanoCompactnessAudit`] (`B_1_sharp = 6 + M / 120` and
/// `E_2_sharp = 12 + M / 10`, attained by the unit-integral profile `w_*(t) = 6 t (1 - t) - q_*(t)`),
/// separately verify simultaneous attainment of all four perturbation bounds
/// (`||q_*||_inf = M / 1920`, `||q_*'||_inf = M / 120`, `||q_*''||_inf = M / 10`,
/// `||q_*'''||_inf = M / 2`) on the zero-integral quartic `q_*` via
/// `degree_4_simultaneous_attainment_verified` (without exposing `q_inf` or `q3_inf` as separate
/// ratio fields), and compare exact `(S23)-(S24)` remainders against the baseline.
///
/// **Caller premises**: Applies only to the reference width-4 conducting-box solenoidal tensor-product
/// reconstruction built from a profile `w in W^{4,inf}[0, 1]` satisfying all four `(S22)` class
/// premises: zero endpoint values `w(0) = w(1) = 0`, midpoint symmetry `w(1 - t) = w(t)`, unit
/// integral `int_0^1 w(t) dt = 1`, and `||w^{(4)}||_inf <= M`. The sampling remainders apply
/// strictly to that conducting-box reconstruction under the `(S23)-(S24)` spatial Lipschitz
/// estimate (not to arbitrary divergence-free fields with bounded face flux, e.g. compactly
/// supported interior-cell fields), assuming unit face-flux normalization `|f_e| <= 1` (scaling
/// linearly by `F` when `|f_e| <= F`) on a finite sample net of `ell_inf` covering radius
/// `delta in (0, 1]` in reference-cell `[0, 1]^3` coordinates (physical derivatives require grid
/// scaling, and cross-cell use across seams requires matching Jacobian traces). `Ok(audit)`
/// certifies exact algebraic attainment and strict remainder tightening (`rem_sharp < rem_baseline`);
/// the global `W^{4,inf}` Peano kernel inequalities on `[0, 1]` are proved in
/// `GyroscopicKypPeanoSplineFrontiers.lean`. Callers inspect `audit.speedup_claim_verified` for
/// their `min_speedup` threshold.
pub fn verify_sharp_peano_compactness(
    params: SharpPeanoCompactnessParams,
) -> Result<SharpPeanoCompactnessAudit, GyroscopicKypPeanoSplineError> {
    Ok(kernel::verify_sharp_peano_compactness(params)?)
}

/// Verify an exact 5-piece piecewise-constant zero-integral `j = 2` compact endpoint repair
/// spline on 4 ordered rational knots together with the exact quartic dual `L^1` lower bound
/// `|c_1| / ||p_4||_1` valid for every measurable function satisfying the 5 moments
/// `int_0^1 t^k u = delta_{k, 1}` (`k = 0..=4`).
///
/// **Caller premises**: `Ok(audit)` certifies all 5 exact moments, `||u||_inf <= primal_ub`, and
/// `dual_lb <= |c_1| / ||p_4||_1 <= primal_ub`; the almost-everywhere `L^inf` duality proof
/// linking the 5 moments to endpoint jets and zero integral is mechanized in
/// `GyroscopicKypPeanoSplineFrontiers.lean`.
pub fn verify_zero_integral_j2_repair_spline(
    params: ZeroIntegralRepairParams,
) -> Result<ZeroIntegralRepairAudit, GyroscopicKypPeanoSplineError> {
    Ok(kernel::verify_zero_integral_j2_repair_spline(params)?)
}

#[cfg(test)]
mod tests;
