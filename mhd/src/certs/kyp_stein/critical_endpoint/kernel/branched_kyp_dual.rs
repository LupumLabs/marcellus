//! Two-branch KYP dual residual penalty verifier and `d = 3, r = 2` KYP ray verifier.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::{CriticalEndpointKypSteinReject, abs_u64};
use crate::exact_limbs::{u256_le, u256_lt, u256_mul_u128_exact};

/// Maximum integer parameter accepted by [`verify_branched_kyp_dual_penalty`](super::super::verify_branched_kyp_dual_penalty).
pub const MAX_KYP_DUAL_PARAM: u64 = 100_000;

/// Selected dual residual certification branch for [`verify_branched_kyp_dual_penalty`](super::super::verify_branched_kyp_dual_penalty).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KypResidualBranch {
    /// Explicit `-G >= 0` Sylvester witness branch yielding exact zero penalty (`0`),
    /// resolving the `G = [[-1, 1], [1, -1]]` counterexample where entrywise penalties fail.
    ExplicitNegSemidefWitness,
    /// Sharp positive-part / half-off-diagonal fallback penalty
    /// `R * (max(g00, 0) + max(g11, 0) + |g01|)` valid for any symmetric `G` under `0 <= C <= R I`.
    EntrywiseHalfOffDiagFallback,
}

/// Parameters for [`verify_branched_kyp_dual_penalty`](super::super::verify_branched_kyp_dual_penalty).
///
/// Rational convention:
/// - symmetric `2 x 2` KYP residual `G = [[g00, g01], [g01, g11]] / scale` (explicitly checks
///   `g01 == g10` symmetry in `Domain`);
/// - storage spectral ceiling `R = r_num / r_den > 0` (`0 <= C <= R I_2`);
/// - scalar dual trace `z_scalar = z_scalar_num / z_scalar_den > 0` checked against `z_scalar <= D`
///   (fixing `track3a_check.cpp`'s omitted `Z_scalar` check!);
/// - declared residual penalty budget `pen_budget = pen_budget_num / pen_budget_den >= 0`;
/// - skew magnitude `q = |omega| = omega_num / omega_den >= 0` for the `d = 3, r = 2` KYP
///   ray check (`t_hi(q) = 4 - (1 - 2 q)^2 / (1 + 2 q^2)` for `q < 1/2`, `t_hi = 4` for `q >= 1/2`).
///
/// Independent integer input caps (rejecting with `Domain` if violated):
/// `1 <= scale, r_num, r_den, z_scalar_num, z_scalar_den, trace_cap_num, trace_cap_den,
/// pen_budget_den, omega_den <= MAX_KYP_DUAL_PARAM`; `omega_num <= MAX_KYP_DUAL_PARAM`;
/// `pen_budget_num <= MAX_KYP_DUAL_PARAM`; `|g00|, |g01|, |g10|, |g11| <= MAX_KYP_DUAL_PARAM`;
/// and `g01 == g10`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchedKypDualParams {
    /// Positive common denominator for `G` entries (`1..=MAX_KYP_DUAL_PARAM`).
    pub scale: u64,
    /// Scaled `(0, 0)` residual entry `scale * G_{00}`.
    pub g00: i64,
    /// Scaled `(0, 1)` residual entry `scale * G_{01}`.
    pub g01: i64,
    /// Scaled `(1, 0)` residual entry `scale * G_{10}` (must equal `g01`).
    pub g10: i64,
    /// Scaled `(1, 1)` residual entry `scale * G_{11}`.
    pub g11: i64,
    /// Numerator of storage spectral cap `R = r_num / r_den > 0`.
    pub r_num: u64,
    /// Denominator of `R` (`1..=MAX_KYP_DUAL_PARAM`).
    pub r_den: u64,
    /// Numerator of dual scalar weight `z_scalar = z_scalar_num / z_scalar_den > 0`.
    pub z_scalar_num: u64,
    /// Denominator of `z_scalar` (`1..=MAX_KYP_DUAL_PARAM`).
    pub z_scalar_den: u64,
    /// Numerator of Pataki/Slater dual trace bound `D = trace_cap_num / trace_cap_den > 0`.
    pub trace_cap_num: u64,
    /// Denominator of `D` (`1..=MAX_KYP_DUAL_PARAM`).
    pub trace_cap_den: u64,
    /// Numerator of claimed dual residual penalty upper bound `pen <= pen_budget`.
    pub pen_budget_num: u64,
    /// Denominator of `pen_budget` (`1..=MAX_KYP_DUAL_PARAM`).
    pub pen_budget_den: u64,
    /// Numerator of non-negative skew magnitude `q = |omega| = omega_num / omega_den`.
    pub omega_num: u64,
    /// Denominator of `q` (`1..=MAX_KYP_DUAL_PARAM`).
    pub omega_den: u64,
    /// Requested certification branch.
    pub branch: KypResidualBranch,
}

/// Audit record for [`verify_branched_kyp_dual_penalty`](super::super::verify_branched_kyp_dual_penalty).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchedKypDualAudit {
    /// Certified branch that produced the residual penalty bound.
    pub branch_used: KypResidualBranch,
    /// Exact certified penalty numerator (`0` on `ExplicitNegSemidefWitness`, or
    /// `r_num * (max(g00, 0) + max(g11, 0) + |g01|)` on `EntrywiseHalfOffDiagFallback`).
    pub penalty_num: u128,
    /// Exact certified penalty denominator (`r_den * scale`).
    pub penalty_den: u128,
    /// Exact naive entrywise `L^1` penalty numerator `r_num * (|g00| + |g11| + 2 |g01|)`
    /// over the same denominator `penalty_den` for direct tightening comparison.
    pub entrywise_l1_penalty_num: u128,
    /// True iff `G` is negative semidefinite (`-G >= 0`).
    pub neg_g_is_psd: bool,
    /// True iff `q = |omega| < 1 / 2`, where strict gain `t_hi(q) < 4` holds.
    pub ray_strict_gain_regime: bool,
    /// Exact rational `d = 3, r = 2` KYP ray value numerator `t_hi_num` (over `t_hi_den`):
    /// equals `4` when `q >= 1/2`, and `4 - (1 - 2 q)^2 / (1 + 2 q^2)` when `q < 1/2`.
    pub ray_t_hi_num: u128,
    /// Exact positive denominator `t_hi_den` of `ray_t_hi`.
    pub ray_t_hi_den: u128,
}

fn validate_kyp_dual_domain(params: &BranchedKypDualParams) -> bool {
    if params.scale == 0 || params.scale > MAX_KYP_DUAL_PARAM {
        return false;
    }
    if params.r_num == 0
        || params.r_den == 0
        || params.r_num > MAX_KYP_DUAL_PARAM
        || params.r_den > MAX_KYP_DUAL_PARAM
    {
        return false;
    }
    if params.z_scalar_num == 0
        || params.z_scalar_den == 0
        || params.z_scalar_num > MAX_KYP_DUAL_PARAM
        || params.z_scalar_den > MAX_KYP_DUAL_PARAM
    {
        return false;
    }
    if params.trace_cap_num == 0
        || params.trace_cap_den == 0
        || params.trace_cap_num > MAX_KYP_DUAL_PARAM
        || params.trace_cap_den > MAX_KYP_DUAL_PARAM
    {
        return false;
    }
    if params.pen_budget_den == 0
        || params.pen_budget_num > MAX_KYP_DUAL_PARAM
        || params.pen_budget_den > MAX_KYP_DUAL_PARAM
    {
        return false;
    }
    if params.omega_den == 0
        || params.omega_num > MAX_KYP_DUAL_PARAM
        || params.omega_den > MAX_KYP_DUAL_PARAM
    {
        return false;
    }
    if abs_u64(params.g00) > MAX_KYP_DUAL_PARAM
        || abs_u64(params.g01) > MAX_KYP_DUAL_PARAM
        || abs_u64(params.g10) > MAX_KYP_DUAL_PARAM
        || abs_u64(params.g11) > MAX_KYP_DUAL_PARAM
        || params.g01 != params.g10
    {
        return false;
    }
    true
}

fn pos_part_u128(x: i64) -> u128 {
    if x > 0 { x as u128 } else { 0 }
}

fn is_neg_semidef_2x2(g00: i128, g01: i128, g11: i128) -> bool {
    g00 <= 0 && g11 <= 0 && g00 * g11 >= g01 * g01
}

/// Verify a `2 x 2` symmetric KYP dual residual under `0 <= C <= R I_2` using either the explicit
/// `-G >= 0` Sylvester zero-penalty witness branch or the sharp positive-part /
/// half-off-diagonal fallback branch, enforce `z_scalar <= trace_cap`, and compute the exact
/// `d = 3, r = 2` KYP ray value `t_hi(|omega|)`.
pub fn verify_branched_kyp_dual_penalty(
    params: BranchedKypDualParams,
) -> Result<BranchedKypDualAudit, CriticalEndpointKypSteinReject> {
    if !validate_kyp_dual_domain(&params) {
        return Err(CriticalEndpointKypSteinReject::Domain);
    }

    // 1. Enforce z_scalar <= trace_cap (fixes track3a_check.cpp's omitted Z_scalar check).
    let z_lhs = (params.z_scalar_num as u128) * (params.trace_cap_den as u128);
    let z_rhs = (params.trace_cap_num as u128) * (params.z_scalar_den as u128);
    if z_lhs > z_rhs {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }

    // 2. Exact -G >= 0 Sylvester check: -g00 >= 0, -g11 >= 0, g00 * g11 >= g01^2.
    let neg_g_is_psd =
        is_neg_semidef_2x2(params.g00 as i128, params.g01 as i128, params.g11 as i128);

    let pos_g00 = pos_part_u128(params.g00);
    let pos_g11 = pos_part_u128(params.g11);
    let abs_g00 = abs_u64(params.g00) as u128;
    let abs_g01 = abs_u64(params.g01) as u128;
    let abs_g11 = abs_u64(params.g11) as u128;

    let r_num = params.r_num as u128;
    let penalty_den = (params.r_den as u128) * (params.scale as u128);
    let entrywise_l1_penalty_num = r_num * (abs_g00 + abs_g11 + 2_u128 * abs_g01);

    let penalty_num = match params.branch {
        KypResidualBranch::ExplicitNegSemidefWitness => {
            if !neg_g_is_psd {
                return Err(CriticalEndpointKypSteinReject::MarginFailed);
            }
            0_u128
        }
        KypResidualBranch::EntrywiseHalfOffDiagFallback => r_num * (pos_g00 + pos_g11 + abs_g01),
    };

    // Check penalty <= pen_budget via division-free U256:
    let pen_lhs = u256_mul_u128_exact(penalty_num, params.pen_budget_den as u128);
    let pen_rhs = u256_mul_u128_exact(params.pen_budget_num as u128, penalty_den);
    if !u256_le(pen_lhs, pen_rhs) {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }

    // 3. Canonical d = 3, r = 2 KYP ray value at q = omega_num / omega_den:
    //    If 2 * omega_num < omega_den:
    //      t_hi(q) = 4 - (1 - 2 q)^2 / (1 + 2 q^2)
    //              = (4 * (d^2 + 2 n^2) - (d - 2 n)^2) / (d^2 + 2 n^2)
    //              = (3 d^2 + 4 n d + 4 n^2) / (d^2 + 2 n^2) < 4.
    let qn = params.omega_num as u128;
    let qd = params.omega_den as u128;
    let ray_strict_gain_regime = 2_u128 * qn < qd;
    let (ray_t_hi_num, ray_t_hi_den) = if ray_strict_gain_regime {
        let den = qd * qd + 2_u128 * qn * qn;
        let num = 3_u128 * qd * qd + 4_u128 * qn * qd + 4_u128 * qn * qn;
        // Verify strict gain num < 4 * den:
        if !u256_lt(
            u256_mul_u128_exact(num, 1),
            u256_mul_u128_exact(4_u128, den),
        ) {
            return Err(CriticalEndpointKypSteinReject::MarginFailed);
        }
        (num, den)
    } else {
        (4_u128, 1_u128)
    };

    Ok(BranchedKypDualAudit {
        branch_used: params.branch,
        penalty_num,
        penalty_den,
        entrywise_l1_penalty_num,
        neg_g_is_psd,
        ray_strict_gain_regime,
        ray_t_hi_num,
        ray_t_hi_den,
    })
}
