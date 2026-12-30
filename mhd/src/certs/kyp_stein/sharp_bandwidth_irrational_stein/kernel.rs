//! Core-only, division-free, overflow-free arithmetic verifiers for:
//! 1. Sharp `m`-tightened gyroscopic KYP joint `(rho, delta)` bandwidth ceiling and
//!    `m`-independent endpoint floor (`delta >= 1/24` as `rho -> (7/5)^-`).
//! 2. `kappa`-free positive-diagonal damping refutation (`4 eta^4 + 4 (c + d) eta^2 <= d`).
//! 3. Commutant-aware edge survival (`r^2 (c + d_i)(c + d_j) < 1`) versus Frobenius survival.
//! 4. Constant-rational-frame `2 x 2` periodic Stein step contraction and exact Lucas-recurrence
//!    unconditional cubic height refutation (`320 H^6 < L_{8k}` iff `320 H^6 < lambda^{4k}`).
//! 5. Finite-slab Combes-Thomas grad-div Yee Hall coercivity strip (`41/160` perturbation ceiling,
//!    `119/160` coercivity floor).
//!
//! Designed for Charon/Aeneas extraction: `core`-only, safe Rust, zero heap allocations,
//! explicit `while` loops, zero closures, zero `?`, zero floats, and zero integer division or
//! modulo.

#![allow(clippy::question_mark)]

use crate::exact_limbs::{
    U256, U512, u256_add, u256_from_u128, u256_le, u256_lt, u256_mul_u64, u256_mul_u128_exact,
    u512_from_u64, u512_lt, u512_mul_u64, u512_mul_u256, u512_sub,
};

/// Maximum supported half-dimension `m` (`2m x 2m` KYP operators).
pub const MAX_SHARP_KYP_BLOCK_DIM: u32 = 1_000_000;
/// Maximum frequency or spectral-margin numerator/denominator for sharp KYP bandwidth checks.
pub const MAX_SHARP_KYP_FREQ: u64 = 1_000_000_000;
/// Maximum rational numerator, denominator, or minimum degree for `kappa`-free diagonal damping.
pub const MAX_DAMPING_PARAM: u64 = 1_000_000;
/// Maximum rational numerator, denominator, or vertex degree for commutant edge survival.
pub const MAX_COMMUTANT_PARAM: u64 = 1_000_000;
/// Maximum absolute matrix entry for `2 x 2` constant-frame periodic Stein checks.
pub const MAX_FRAME_ENTRY: i64 = 1_000;
/// Maximum positive scale or diagonal weight for `2 x 2` constant-frame periodic Stein checks.
pub const MAX_FRAME_SCALE: u64 = 1_000_000;
/// Maximum half-period `k` for exact `U512` Lucas comparison (`4 * 90 * log2(phi^2) < 500 < 512`).
pub const MAX_IRRATIONAL_STEIN_HALF_PERIOD: u32 = 90;
/// Maximum positive rational numerator or denominator for Combes-Thomas grad-div Yee slab checks.
pub const MAX_YEE_SLAB_PARAM: u64 = 1_000_000;

/// Canonical Combes-Thomas perturbation ceiling numerator (`41 / 160 = 10 * (1/40 + 1/40^2)`).
pub const YEE_PERTURBATION_CEILING_NUM: u64 = 41;
/// Canonical Combes-Thomas perturbation ceiling denominator (`41 / 160`).
pub const YEE_PERTURBATION_CEILING_DEN: u64 = 160;
/// Canonical Combes-Thomas coercivity floor numerator (`119 / 160 = 1 - 41/160`).
pub const YEE_COERCIVITY_FLOOR_NUM: u64 = 119;
/// Canonical Combes-Thomas coercivity floor denominator (`119 / 160`).
pub const YEE_COERCIVITY_FLOOR_DEN: u64 = 160;

/// A `2 x 2` integer matrix in row-major order.
pub type Mat2 = [[i64; 2]; 2];

/// Low-level rejection reason returned by `core`-only kernel verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharpBandwidthIrrationalSteinReject {
    /// Positivity, ordering, invertibility, or documented parameter cap failed.
    Domain,
    /// Strict contraction or algebraic certificate check failed.
    CertificateFailed,
    /// Checked fixed-width limb arithmetic overflowed.
    Overflow,
}

/// Exact rational parameters for the sharp `m`-tightened two-frequency gyroscopic KYP ceiling.
///
/// Represents frequency ratio `rho = V / W = v_num / w_num >= 1` (homogeneous in common frequency
/// denominator) and spectral margin `delta = 7/12 - gamma(S) = delta_num / delta_den in [0, 7/12]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharpKypBandwidthParams {
    /// Half-dimension `m >= 1` of the `2m x 2m` skew-symmetric operator `S`.
    pub block_dim: u32,
    /// Positive numerator of the lower probe frequency `W`.
    pub w_num: u64,
    /// Positive numerator of the upper probe frequency `V >= W`.
    pub v_num: u64,
    /// Nonnegative numerator of `delta = 7/12 - gamma(S)` (`12 * delta_num <= 7 * delta_den`).
    pub delta_num: u64,
    /// Positive denominator of `delta = 7/12 - gamma(S)`.
    pub delta_den: u64,
}

/// Exact audit outcome for [`verify_sharp_kyp_bandwidth_ceiling`](super::verify_sharp_kyp_bandwidth_ceiling).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharpKypBandwidthAudit {
    /// Whether `5 * V >= 7 * W` (`rho >= 7/5`), which refutes finite-frequency KYP feasibility.
    pub finite_freq_ratio_cap_refuted: bool,
    /// Whether `V > W` and either `5 * V > 7 * W` or the sharp `m`-tightened ceiling
    /// `(35 + 24 delta)(V - W)^2 <= 24 delta (V + W)[(7 W - 5 V)(m - 1) + (V + W)]` fails.
    pub sharp_ceiling_refuted: bool,
    /// Whether `V > W` and the coarser linear-`m` ceiling
    /// `(35 + 24 delta)(V - W)^2 <= 24 m delta (V + W)^2` fails (evaluated directly from
    /// `sharp_lhs` and `linear_m_rhs` across the entire accepted domain; ratio-cap failures
    /// `5 * V >= 7 * W` are reported separately via `finite_freq_ratio_cap_refuted`).
    pub linear_m_ceiling_refuted: bool,
    /// Whether `sharp_rhs < linear_m_rhs` strictly (always holds for `m >= 2, W < V <= (7/5) W, delta > 0`).
    pub sharp_strictly_tighter_than_linear_m: bool,
    /// Whether `delta < 1/24` (`gamma(S) > 13/24`), violating the endpoint floor at `5 V = 7 W`
    /// (fixed `m` as `rho -> (7/5)^-`, or any sequence with `(7 - 5 rho)(m - 1) -> 0`).
    pub endpoint_floor_below_1_24: bool,
    /// Exact cleared LHS `(35 delta_den + 24 delta_num) * (V - W)^2`.
    pub sharp_lhs: U256,
    /// Exact cleared sharp RHS `24 delta_num (V + W) [(7 W - 5 V)(m - 1) + (V + W)]` when
    /// `5 * V <= 7 * W`, or `None` when `5 * V > 7 * W`.
    pub sharp_rhs: Option<U256>,
    /// Exact cleared linear-`m` RHS `24 m delta_num (V + W)^2`.
    pub linear_m_rhs: U256,
}

/// Verify the sharp `m`-tightened joint `(rho, delta)` gyroscopic KYP bandwidth ceiling in exact
/// division-free `U256` arithmetic.
pub fn verify_sharp_kyp_bandwidth_ceiling(
    p: SharpKypBandwidthParams,
) -> Result<SharpKypBandwidthAudit, SharpBandwidthIrrationalSteinReject> {
    if p.block_dim == 0
        || p.block_dim > MAX_SHARP_KYP_BLOCK_DIM
        || p.w_num == 0
        || p.w_num > MAX_SHARP_KYP_FREQ
        || p.v_num < p.w_num
        || p.v_num > MAX_SHARP_KYP_FREQ
        || p.delta_den == 0
        || p.delta_den > MAX_SHARP_KYP_FREQ
        || p.delta_num > MAX_SHARP_KYP_FREQ
    {
        return Err(SharpBandwidthIrrationalSteinReject::Domain);
    }
    let dn = u128::from(p.delta_num);
    let dd = u128::from(p.delta_den);
    // Enforce gamma(S) = 7/12 - delta >= 0, i.e., 12 * delta_num <= 7 * delta_den.
    if 12u128 * dn > 7u128 * dd {
        return Err(SharpBandwidthIrrationalSteinReject::Domain);
    }

    let m = u128::from(p.block_dim);
    let w = u128::from(p.w_num);
    let v = u128::from(p.v_num);
    let diff = v - w;
    let sum = v + w;

    // 35 * dd + 24 * dn <= 59e9; diff^2 <= 1e18; product <= 5.9e28 < 2^96.
    let lhs_factor = 35u128 * dd + 24u128 * dn;
    let diff_sq = diff * diff;
    let sharp_lhs = u256_mul_u128_exact(lhs_factor, diff_sq);

    // 24 * dn * sum <= 4.8e19; m * sum <= 2e15; product <= 9.6e34 < 2^117.
    let common_rhs = 24u128 * dn * sum;
    let linear_m_rhs = u256_mul_u128_exact(common_rhs, m * sum);

    let five_v = 5u128 * v;
    let seven_w = 7u128 * w;
    let finite_freq_ratio_cap_refuted = five_v >= seven_w;
    let endpoint_floor_below_1_24 = 24u128 * dn < dd;

    let linear_m_ceiling_refuted = p.v_num > p.w_num && u256_lt(linear_m_rhs, sharp_lhs);

    let (sharp_rhs, sharp_ceiling_refuted, sharp_strictly_tighter) = if five_v > seven_w {
        (None, p.v_num > p.w_num, false)
    } else {
        let bracket = (seven_w - five_v) * (m - 1) + sum;
        let rhs = u256_mul_u128_exact(common_rhs, bracket);
        let sharp_refuted = p.v_num > p.w_num && u256_lt(rhs, sharp_lhs);
        let tighter = u256_lt(rhs, linear_m_rhs);
        (Some(rhs), sharp_refuted, tighter)
    };

    Ok(SharpKypBandwidthAudit {
        finite_freq_ratio_cap_refuted,
        sharp_ceiling_refuted,
        linear_m_ceiling_refuted,
        sharp_strictly_tighter_than_linear_m: sharp_strictly_tighter,
        endpoint_floor_below_1_24,
        sharp_lhs,
        sharp_rhs,
        linear_m_rhs,
    })
}

/// Exact rational parameters for the `kappa`-free positive-diagonal damping refutation check.
///
/// Represents damping rate `eta = eta_num / eta_den > 0`, graph-Laplacian shift
/// `c = c_num / c_den >= 0` in `H = c I + L_G`, and graph minimum vertex degree `min_deg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KappaFreeDiagonalDampingParams {
    /// Positive numerator of the damping rate `eta`.
    pub eta_num: u64,
    /// Positive denominator of the damping rate `eta`.
    pub eta_den: u64,
    /// Nonnegative numerator of the diagonal shift `c >= 0` in `H = c I + L_G`.
    pub c_num: u64,
    /// Positive denominator of `c`.
    pub c_den: u64,
    /// Minimum vertex degree `min_i deg(i)` across the finite nonempty undirected graph `G`.
    pub min_deg: u64,
}

/// Exact audit outcome for [`verify_kappa_free_diagonal_damping`](super::verify_kappa_free_diagonal_damping).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KappaFreeDiagonalDampingAudit {
    /// Whether `4 eta^4 + 4 (c + min_deg) eta^2 <= min_deg` holds, which (for `min_deg >= 1`)
    /// implies `4 eta^2 < 1` and hence `4 eta^4 + 4 (c + deg(i)) eta^2 <= deg(i)` for every vertex
    /// `i`, refuting `2 eta P - (S_H^T P + P S_H) > 0` for `S_H = [[0, I], [-H, 0]]` and EVERY
    /// positive diagonal `P = diag(X, Y)` of unbounded condition number `kappa(P)`.
    pub diagonal_damping_refuted_for_all_kappa: bool,
    /// Whether `2 * eta < 1` (`4 eta^2 < 1`), necessary for any degree to refute damping.
    pub eta_below_half: bool,
    /// Exact cleared LHS `4 c_den eta_num^4 + 4 (c_num + c_den min_deg) eta_num^2 eta_den^2`.
    pub cleared_lhs: U256,
    /// Exact cleared RHS `min_deg * c_den * eta_den^4`.
    pub cleared_rhs: U256,
}

/// Verify the `kappa`-free positive-diagonal damping refutation inequality in exact `U256`
/// arithmetic.
pub fn verify_kappa_free_diagonal_damping(
    p: KappaFreeDiagonalDampingParams,
) -> Result<KappaFreeDiagonalDampingAudit, SharpBandwidthIrrationalSteinReject> {
    if p.eta_num == 0
        || p.eta_num > MAX_DAMPING_PARAM
        || p.eta_den == 0
        || p.eta_den > MAX_DAMPING_PARAM
        || p.c_num > MAX_DAMPING_PARAM
        || p.c_den == 0
        || p.c_den > MAX_DAMPING_PARAM
        || p.min_deg > MAX_DAMPING_PARAM
    {
        return Err(SharpBandwidthIrrationalSteinReject::Domain);
    }

    let en = u128::from(p.eta_num);
    let ed = u128::from(p.eta_den);
    let cn = u128::from(p.c_num);
    let cd = u128::from(p.c_den);
    let d = u128::from(p.min_deg);

    let en2 = en * en;
    let ed2 = ed * ed;
    let en4 = en2 * en2;
    let ed4 = ed2 * ed2;

    // 4 * cd <= 4e6, en4 <= 1e24 -> term1 <= 4e30.
    let term1 = u256_mul_u128_exact(4u128 * cd, en4);
    // 4 * (cn + cd * d) <= 4.01e12, en2 * ed2 <= 1e24 -> term2 <= 4.01e36 < 2^122.
    let term2 = u256_mul_u128_exact(4u128 * (cn + cd * d), en2 * ed2);
    let Some(cleared_lhs) = u256_add(term1, term2) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };
    let cleared_rhs = u256_mul_u128_exact(d * cd, ed4);

    let eta_below_half = 2u128 * en < ed;
    let diagonal_damping_refuted_for_all_kappa = p.min_deg > 0 && u256_le(cleared_lhs, cleared_rhs);

    Ok(KappaFreeDiagonalDampingAudit {
        diagonal_damping_refuted_for_all_kappa,
        eta_below_half,
        cleared_lhs,
        cleared_rhs,
    })
}

/// Exact rational parameters for commutant-aware vs Frobenius edge survival on an edge `i ~ j`
/// of `H = c I + L_G = S^2` (`S^T = S`) under a commuting perturbation `Z = a I + E` (`S E = E S`,
/// `||E||_2 <= a r`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommutantEdgeSurvivalParams {
    /// Nonnegative numerator of the relative operator-norm perturbation radius `r = r_num / r_den`.
    pub r_num: u64,
    /// Positive denominator of `r`.
    pub r_den: u64,
    /// Nonnegative numerator of the diagonal shift `c = c_num / c_den >= 0`.
    pub c_num: u64,
    /// Positive denominator of `c`.
    pub c_den: u64,
    /// Degree `deg(i)` of endpoint `i` (must be `>= 1` for an edge `i ~ j`).
    pub deg_i: u64,
    /// Degree `deg(j)` of endpoint `j` (must be `>= 1` for an edge `i ~ j`).
    pub deg_j: u64,
}

/// Exact audit outcome for [`verify_commutant_edge_survival`](super::verify_commutant_edge_survival).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommutantEdgeSurvivalAudit {
    /// Whether `r^2 (c + deg_i)(c + deg_j) < 1`, guaranteeing `(H (a I + E))_{ij} < 0` (edge
    /// survives) whenever `S E = E S`, `S^2 = H`, `a > 0`, and `||E||_2 <= a r`.
    pub commutant_edge_survives: bool,
    /// Whether the coarser Frobenius criterion `r^2 ((c + deg_max)^2 + deg_max) < 1` holds.
    pub frobenius_edge_survives: bool,
    /// Exact cleared commutant LHS `r_num^2 (c_num + c_den deg_i)(c_num + c_den deg_j)`.
    pub commutant_lhs: U256,
    /// Exact cleared Frobenius LHS `r_num^2 ((c_num + c_den deg_max)^2 + c_den^2 deg_max)`.
    pub frobenius_lhs: U256,
    /// Exact cleared shared RHS `r_den^2 * c_den^2`.
    pub threshold_rhs: U256,
}

/// Verify commutant-aware edge survival against the coarser Frobenius bound in exact `U256`
/// arithmetic.
pub fn verify_commutant_edge_survival(
    p: CommutantEdgeSurvivalParams,
) -> Result<CommutantEdgeSurvivalAudit, SharpBandwidthIrrationalSteinReject> {
    if p.r_num > MAX_COMMUTANT_PARAM
        || p.r_den == 0
        || p.r_den > MAX_COMMUTANT_PARAM
        || p.c_num > MAX_COMMUTANT_PARAM
        || p.c_den == 0
        || p.c_den > MAX_COMMUTANT_PARAM
        || p.deg_i == 0
        || p.deg_i > MAX_COMMUTANT_PARAM
        || p.deg_j == 0
        || p.deg_j > MAX_COMMUTANT_PARAM
    {
        return Err(SharpBandwidthIrrationalSteinReject::Domain);
    }

    let rn = u128::from(p.r_num);
    let rd = u128::from(p.r_den);
    let cn = u128::from(p.c_num);
    let cd = u128::from(p.c_den);
    let di = u128::from(p.deg_i);
    let dj = u128::from(p.deg_j);
    let dmax = if di >= dj { di } else { dj };

    let rn2 = rn * rn;
    let hi = cn + cd * di;
    let hj = cn + cd * dj;
    let hmax = cn + cd * dmax;

    // hi, hj <= 1e6 + 1e12 < 1.01e12; hi * hj <= 1.02e24; rn2 <= 1e12 -> product < 1.02e36 < 2^120.
    let commutant_lhs = u256_mul_u128_exact(rn2, hi * hj);
    let frob_factor = hmax * hmax + cd * cd * dmax;
    let frobenius_lhs = u256_mul_u128_exact(rn2, frob_factor);
    let threshold_rhs = u256_mul_u128_exact(rd * rd, cd * cd);

    Ok(CommutantEdgeSurvivalAudit {
        commutant_edge_survives: u256_lt(commutant_lhs, threshold_rhs),
        frobenius_edge_survives: u256_lt(frobenius_lhs, threshold_rhs),
        commutant_lhs,
        frobenius_lhs,
        threshold_rhs,
    })
}

/// Exact integer/rational parameters for one constant-rational-frame `2 x 2` periodic Stein
/// contraction step `T^T N_next T < N_cur`, where `R = frame_hat / frame_den` (`det(R) != 0`),
/// `T = prop_hat / prop_den`, `N_cur = (q_cur / s_cur) R diag(w_cur) R^T`, and
/// `N_next = (q_next / s_next) R diag(w_next) R^T`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstantFrameSteinStepParams {
    /// Integer numerator matrix `R_hat` of the constant rational frame `R = R_hat / frame_den`.
    pub frame_hat: Mat2,
    /// Positive denominator `frame_den` of `R` (used to test exact orthogonality `R^T R = I`).
    pub frame_den: u64,
    /// Integer numerator matrix `A_hat` of the propagator `T = A_hat / prop_den`.
    pub prop_hat: Mat2,
    /// Positive denominator `prop_den` of `T` (`1 <= prop_den <= MAX_FRAME_SCALE`).
    pub prop_den: u64,
    /// Positive diagonal weights `[w_0, w_1]` of `N_cur` in the `R`-frame.
    pub w_cur: [u64; 2],
    /// Positive scalar numerator `q_cur` of `N_cur`.
    pub q_cur: u64,
    /// Positive scalar denominator `s_cur` of `N_cur`.
    pub s_cur: u64,
    /// Positive diagonal weights `[w_0, w_1]` of `N_next` in the `R`-frame.
    pub w_next: [u64; 2],
    /// Positive scalar numerator `q_next` of `N_next`.
    pub q_next: u64,
    /// Positive scalar denominator `s_next` of `N_next`.
    pub s_next: u64,
}

/// Exact audit outcome for [`verify_constant_frame_periodic_stein_step`](super::verify_constant_frame_periodic_stein_step).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstantFrameSteinStepAudit {
    /// Exact integer determinant `det(frame_hat)` (nonzero).
    pub frame_det: i128,
    /// Whether `frame_hat^T * frame_hat == frame_den^2 * I_2` (exact rational orthogonality).
    pub frame_is_orthogonal: bool,
    /// Cleared SPD residual `(0, 0)` entry `prop_den^2 s_next N_cur_hat[0,0] - s_cur (A^T N_next_hat A)[0,0]`.
    pub residual_00: i128,
    /// Cleared SPD residual `(0, 1)` entry.
    pub residual_01: i128,
    /// Cleared SPD residual `(1, 1)` entry.
    pub residual_11: i128,
}

const fn mat2_within_cap(m: Mat2, cap: i64) -> bool {
    let mut r = 0_usize;
    while r < 2 {
        let mut c = 0_usize;
        while c < 2 {
            let v = m[r][c];
            if v < -cap || v > cap {
                return false;
            }
            c += 1;
        }
        r += 1;
    }
    true
}

/// Verify strict positive definiteness of one constant-rational-frame `2 x 2` periodic Stein step
/// `N_cur - T^T N_next T > 0` in exact division-free `i128` / `U256` arithmetic.
pub fn verify_constant_frame_periodic_stein_step(
    p: ConstantFrameSteinStepParams,
) -> Result<ConstantFrameSteinStepAudit, SharpBandwidthIrrationalSteinReject> {
    if !mat2_within_cap(p.frame_hat, MAX_FRAME_ENTRY)
        || !mat2_within_cap(p.prop_hat, MAX_FRAME_ENTRY)
        || p.frame_den == 0
        || p.frame_den > MAX_FRAME_SCALE
        || p.prop_den == 0
        || p.prop_den > MAX_FRAME_SCALE
        || p.w_cur[0] == 0
        || p.w_cur[0] > MAX_FRAME_SCALE
        || p.w_cur[1] == 0
        || p.w_cur[1] > MAX_FRAME_SCALE
        || p.w_next[0] == 0
        || p.w_next[0] > MAX_FRAME_SCALE
        || p.w_next[1] == 0
        || p.w_next[1] > MAX_FRAME_SCALE
        || p.q_cur == 0
        || p.q_cur > MAX_FRAME_SCALE
        || p.s_cur == 0
        || p.s_cur > MAX_FRAME_SCALE
        || p.q_next == 0
        || p.q_next > MAX_FRAME_SCALE
        || p.s_next == 0
        || p.s_next > MAX_FRAME_SCALE
    {
        return Err(SharpBandwidthIrrationalSteinReject::Domain);
    }

    let r00 = i128::from(p.frame_hat[0][0]);
    let r01 = i128::from(p.frame_hat[0][1]);
    let r10 = i128::from(p.frame_hat[1][0]);
    let r11 = i128::from(p.frame_hat[1][1]);
    let frame_det = r00 * r11 - r01 * r10;
    if frame_det == 0 {
        return Err(SharpBandwidthIrrationalSteinReject::Domain);
    }
    let fden = i128::from(p.frame_den);
    let fden_sq = fden * fden;
    let frame_is_orthogonal = (r00 * r00 + r10 * r10 == fden_sq)
        && (r01 * r01 + r11 * r11 == fden_sq)
        && (r00 * r01 + r10 * r11 == 0);

    let qc = i128::from(p.q_cur);
    let wc0 = i128::from(p.w_cur[0]);
    let wc1 = i128::from(p.w_cur[1]);
    let n00 = qc * (wc0 * r00 * r00 + wc1 * r01 * r01);
    let n01 = qc * (wc0 * r00 * r10 + wc1 * r01 * r11);
    let n11 = qc * (wc0 * r10 * r10 + wc1 * r11 * r11);

    let qn = i128::from(p.q_next);
    let wn0 = i128::from(p.w_next[0]);
    let wn1 = i128::from(p.w_next[1]);
    let m00 = qn * (wn0 * r00 * r00 + wn1 * r01 * r01);
    let m01 = qn * (wn0 * r00 * r10 + wn1 * r01 * r11);
    let m11 = qn * (wn0 * r10 * r10 + wn1 * r11 * r11);

    let a00 = i128::from(p.prop_hat[0][0]);
    let a01 = i128::from(p.prop_hat[0][1]);
    let a10 = i128::from(p.prop_hat[1][0]);
    let a11 = i128::from(p.prop_hat[1][1]);

    // U = N_next_hat * A_hat, B = A_hat^T * U.
    let u00 = m00 * a00 + m01 * a10;
    let u01 = m00 * a01 + m01 * a11;
    let u10 = m01 * a00 + m11 * a10;
    let u11 = m01 * a01 + m11 * a11;

    let b00 = a00 * u00 + a10 * u10;
    let b01 = a00 * u01 + a10 * u11;
    let b11 = a01 * u01 + a11 * u11;

    let pden = i128::from(p.prop_den);
    let sc = i128::from(p.s_cur);
    let sn = i128::from(p.s_next);
    let c_cur = pden * pden * sn;

    // |c_cur * n| <= 1e18 * 2e18 = 2e36, |sc * b| <= 8e30 -> |residual_ij| < 2.1e36 << i128::MAX.
    let residual_00 = c_cur * n00 - sc * b00;
    let residual_01 = c_cur * n01 - sc * b01;
    let residual_11 = c_cur * n11 - sc * b11;

    if residual_00 <= 0 || residual_11 <= 0 {
        return Err(SharpBandwidthIrrationalSteinReject::CertificateFailed);
    }
    let diag_prod = u256_mul_u128_exact(residual_00 as u128, residual_11 as u128);
    let off_abs = residual_01.unsigned_abs();
    let off_sq = u256_mul_u128_exact(off_abs, off_abs);
    if !u256_lt(off_sq, diag_prod) {
        return Err(SharpBandwidthIrrationalSteinReject::CertificateFailed);
    }

    Ok(ConstantFrameSteinStepAudit {
        frame_det,
        frame_is_orthogonal,
        residual_00,
        residual_01,
        residual_11,
    })
}

/// Exact integer parameters for the unconditional cubic-exponent irrational-frame periodic Stein
/// height floor on the `(2k + 1)`-phase Fibonacci hyperbolic-swap system (`E = [[2, 1], [1, 1]]`,
/// `lambda = (3 + sqrt(5)) / 2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IrrationalSteinCubicHeightParams {
    /// Positive half-period `k` (`1 <= k <= MAX_IRRATIONAL_STEIN_HALF_PERIOD = 90`), defining a
    /// `(2k + 1)`-phase periodic Stein system.
    pub half_period_k: u32,
    /// Candidate integer frame/mantissa height bound `H >= 1`.
    pub height_h: u64,
}

/// Exact audit outcome for [`verify_irrational_stein_cubic_height_floor`](super::verify_irrational_stein_cubic_height_floor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IrrationalSteinCubicHeightAudit {
    /// Exact decision for the refutation inequality `320 * H^6 < lambda^(4k)` (equivalently
    /// `320 * H^6 < L_{8k}` because `L_{8k} - 1 < lambda^(4k) < L_{8k}` for all `k >= 1`). When
    /// `true`, every factorization `N_k = (1/s) Q D M D Q^T` with integer `Q, M` of entry height
    /// `<= H`, `det(M) >= 1`, and arbitrary positive real diagonal `D` is unconditionally refuted
    /// for the midpoint matrix `N_k` of any SPD sequence `N_0..N_{2k}` satisfying all `2k + 1`
    /// strict periodic Stein steps of the `(E^k, E^{-k}, F)` cycle, including the wraparound step
    /// `F^T N_0 F < N_{2k}`.
    pub height_unconditionally_refuted: bool,
    /// Exact integer value `320 * H^6` in `U512`.
    pub height_bound_320_h6: U512,
    /// Exact Lucas number `L_{8k} = ceil(lambda^(4k))` in `U512`.
    pub lucas_l_8k: U512,
}

/// Compute `L_{2n} = ((3 + sqrt(5))/2)^n + ((3 - sqrt(5))/2)^n` for `n >= 1` via the exact
/// 2-term integer recurrence `a_0 = 2, a_1 = 3, a_{j+1} = 3 a_j - a_{j-1}` in `U512`.
fn lucas_even_u512(n: u32) -> Option<U512> {
    if n == 0 {
        return Some(u512_from_u64(2));
    }
    let mut prev = u512_from_u64(2);
    let mut curr = u512_from_u64(3);
    let mut step = 1_u32;
    while step < n {
        let Some(tripled) = u512_mul_u64(curr, 3) else {
            return None;
        };
        let Some(next) = u512_sub(tripled, prev) else {
            return None;
        };
        prev = curr;
        curr = next;
        step += 1;
    }
    Some(curr)
}

/// Decide the refutation inequality `320 * H^6 < lambda^(4k)` (negating the unconditional cubic
/// height floor `320 * H^6 > lambda^(4k)`) for the midpoint `N_k` of any strict `(2k + 1)`-phase
/// Fibonacci hyperbolic-swap periodic Stein certificate in pure `U512` arithmetic.
pub fn verify_irrational_stein_cubic_height_floor(
    p: IrrationalSteinCubicHeightParams,
) -> Result<IrrationalSteinCubicHeightAudit, SharpBandwidthIrrationalSteinReject> {
    if p.half_period_k == 0 || p.half_period_k > MAX_IRRATIONAL_STEIN_HALF_PERIOD || p.height_h == 0
    {
        return Err(SharpBandwidthIrrationalSteinReject::Domain);
    }

    // Compute 320 * H^6 exactly in U512: H^2 fits in u128, H^4 fits in U256, H^6 * 320 < 2^393 < 2^512.
    let h = u128::from(p.height_h);
    let h2 = h * h;
    let h4 = u256_mul_u128_exact(h2, h2);
    let h2_u256 = u256_from_u128(h2);
    let Some(h6) = u512_mul_u256([h4[0], h4[1], h4[2], h4[3], 0, 0, 0, 0], h2_u256) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };
    let Some(height_bound_320_h6) = u512_mul_u64(h6, 320) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };

    let Some(lucas_l_8k) = lucas_even_u512(4 * p.half_period_k) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };

    // Since L_{8k} - 1 < lambda^(4k) < L_{8k} for all k >= 1 and 320 * H^6 is an integer:
    //   320 * H^6 <= lambda^(4k)  <==>  320 * H^6 < L_{8k}.
    let height_unconditionally_refuted = u512_lt(height_bound_320_h6, lucas_l_8k);

    Ok(IrrationalSteinCubicHeightAudit {
        height_unconditionally_refuted,
        height_bound_320_h6,
        lucas_l_8k,
    })
}

/// Exact rational parameters for the finite-slab Combes-Thomas grad-div Yee Hall coercivity strip
/// `tau <= min(1, eta * h * r / (40 * K))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CombesThomasYeeSlabParams {
    /// Positive numerator of grad-div stabilization / resistivity `eta = eta_num / eta_den`.
    pub eta_num: u64,
    /// Positive denominator of `eta`.
    pub eta_den: u64,
    /// Positive numerator of grid spacing `h = h_num / h_den`.
    pub h_num: u64,
    /// Positive denominator of `h`.
    pub h_den: u64,
    /// Positive numerator of root-free radius / coercivity scale `r = r_num / r_den`.
    pub r_num: u64,
    /// Positive denominator of `r`.
    pub r_den: u64,
    /// Positive numerator of Hall-coupled operator bound `K = k_num / k_den`.
    pub k_num: u64,
    /// Positive denominator of `K`.
    pub k_den: u64,
    /// Positive numerator of candidate Combes-Thomas exponential weight `tau = tau_num / tau_den`.
    pub tau_num: u64,
    /// Positive denominator of `tau`.
    pub tau_den: u64,
}

/// Exact audit outcome for [`verify_combes_thomas_yee_slab_margin`](super::verify_combes_thomas_yee_slab_margin).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CombesThomasYeeSlabAudit {
    /// Whether `tau <= 1`.
    pub tau_le_one: bool,
    /// Whether the scalar strip inequality `tau <= min(1, eta * h * r / (40 * K))` holds.
    /// When `true`, `u = K tau / (eta h r) <= 1/40` so `10 (u + u^2) <= 41/160`.
    pub within_canonical_strip_1_40: bool,
    /// Whether `tau <= 1` and the exact rational perturbation bound `10 (u + u^2) <= 41/160` holds
    /// for `u = K tau / (eta h r)`.
    pub perturbation_within_41_160: bool,
    /// Whether `tau <= 1` and `10 (u + u^2) < 1/2` (strict coercivity margin `> 1/2`).
    pub perturbation_below_half: bool,
    /// Exact cleared LHS `40 * K_num * tau_num * eta_den * h_den * r_den`.
    pub forty_u_lhs: U256,
    /// Exact cleared RHS `eta_num * h_num * r_num * K_den * tau_den`.
    pub forty_u_rhs: U256,
}

/// Verify the finite-slab Combes-Thomas grad-div Yee Hall strip condition and `41/160`
/// perturbation / `119/160` coercivity margin in exact division-free `U256` arithmetic.
pub fn verify_combes_thomas_yee_slab_margin(
    p: CombesThomasYeeSlabParams,
) -> Result<CombesThomasYeeSlabAudit, SharpBandwidthIrrationalSteinReject> {
    if p.eta_num == 0
        || p.eta_num > MAX_YEE_SLAB_PARAM
        || p.eta_den == 0
        || p.eta_den > MAX_YEE_SLAB_PARAM
        || p.h_num == 0
        || p.h_num > MAX_YEE_SLAB_PARAM
        || p.h_den == 0
        || p.h_den > MAX_YEE_SLAB_PARAM
        || p.r_num == 0
        || p.r_num > MAX_YEE_SLAB_PARAM
        || p.r_den == 0
        || p.r_den > MAX_YEE_SLAB_PARAM
        || p.k_num == 0
        || p.k_num > MAX_YEE_SLAB_PARAM
        || p.k_den == 0
        || p.k_den > MAX_YEE_SLAB_PARAM
        || p.tau_num == 0
        || p.tau_num > MAX_YEE_SLAB_PARAM
        || p.tau_den == 0
        || p.tau_den > MAX_YEE_SLAB_PARAM
    {
        return Err(SharpBandwidthIrrationalSteinReject::Domain);
    }

    let en = u128::from(p.eta_num);
    let ed = u128::from(p.eta_den);
    let hn = u128::from(p.h_num);
    let hd = u128::from(p.h_den);
    let rn = u128::from(p.r_num);
    let rd = u128::from(p.r_den);
    let kn = u128::from(p.k_num);
    let kd = u128::from(p.k_den);
    let tn = u128::from(p.tau_num);
    let td = u128::from(p.tau_den);

    // u = u_num / u_den = (K * tau) / (eta * h * r). Each product <= 10^30 < 2^100 < u128::MAX.
    let u_num = kn * tn * ed * hd * rd;
    let u_den = en * hn * rn * kd * td;

    let tau_le_one = p.tau_num <= p.tau_den;
    let forty_u_lhs = u256_mul_u128_exact(40u128, u_num);
    let forty_u_rhs = u256_from_u128(u_den);
    let within_canonical_strip_1_40 = tau_le_one && u256_le(forty_u_lhs, forty_u_rhs);

    // Exact perturbation ratio: 10 * (u + u^2) = 10 * (u_num * u_den + u_num^2) / u_den^2.
    let u_num_den = u256_mul_u128_exact(u_num, u_den);
    let u_num_sq = u256_mul_u128_exact(u_num, u_num);
    let u_den_sq = u256_mul_u128_exact(u_den, u_den);
    let Some(sum_u) = u256_add(u_num_den, u_num_sq) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };
    let Some(pert_num) = u256_mul_u64(sum_u, 10) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };
    let Some(lhs_41) = u256_mul_u64(pert_num, YEE_PERTURBATION_CEILING_DEN) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };
    let Some(rhs_41) = u256_mul_u64(u_den_sq, YEE_PERTURBATION_CEILING_NUM) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };
    let Some(two_pert) = u256_mul_u64(pert_num, 2) else {
        return Err(SharpBandwidthIrrationalSteinReject::Overflow);
    };

    let perturbation_within_41_160 = tau_le_one && u256_le(lhs_41, rhs_41);
    let perturbation_below_half = tau_le_one && u256_lt(two_pert, u_den_sq);

    Ok(CombesThomasYeeSlabAudit {
        tau_le_one,
        within_canonical_strip_1_40,
        perturbation_within_41_160,
        perturbation_below_half,
        forty_u_lhs,
        forty_u_rhs,
    })
}
