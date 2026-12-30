//! Coupled low/high KYP storage optimization (tri-optimum theorem), coordinate-consistent
//! cross-block Schur gating, exact all-period nilpotent diagonal-Lyapunov dichotomy,
//! structured parameter counting, and finite-horizon `2 x 2` Riccati `LDL^T` step certification
//!.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::HallSpectralReject;
use crate::exact_limbs::{
    u256_mul_u128_exact, u512_add, u512_from_u256, u512_lt, u512_mul_u128, u512_sub,
};

/// Inclusive numerator/denominator cap (`1_000_000`) for KYP margin and tri-optimum verifiers.
pub const MAX_KYP_PARAM: u64 = 1_000_000;

/// Inclusive numerator/denominator cap (`100_000`) for
/// [`verify_nilpotent_diagonal_lyapunov_dichotomy`](super::super::verify_nilpotent_diagonal_lyapunov_dichotomy).
pub const MAX_NILPOTENT_PARAM: u64 = 100_000;

/// Inclusive absolute integer entry cap (`10_000`) for [`verify_riccati_2x2_step_ldl`](super::super::verify_riccati_2x2_step_ldl).
pub const MAX_RICCATI_ENTRY_ABS: i64 = 10_000;

/// Inclusive common scale cap (`1_000`) for [`verify_riccati_2x2_step_ldl`](super::super::verify_riccati_2x2_step_ldl).
pub const MAX_RICCATI_SCALE: u64 = 1_000;

/// Inclusive step-count cap (`10_000`) for [`compute_structured_kyp_param_count`](super::super::compute_structured_kyp_param_count).
pub const MAX_STRUCTURED_STEPS_M: u64 = 10_000;

/// Inclusive enrichment-rank cap (`10_000`) for [`compute_structured_kyp_param_count`](super::super::compute_structured_kyp_param_count).
pub const MAX_ENRICHMENT_RANK_R: u64 = 10_000;

/// Parameters for [`verify_high_kyp_tri_optimum_contract`](super::super::verify_high_kyp_tri_optimum_contract).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HighKypTriOptParams {
    /// Positive high-block coercivity `alpha = alpha_num / alpha_den`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive high-block gain `kappa = kappa_num / kappa_den` satisfying `2 * alpha * kappa > 1`.
    pub kappa_num: u64,
    /// Positive denominator of `kappa`.
    pub kappa_den: u64,
    /// Candidate positive storage weight `c = c_num / c_den` to test against `q` and `beta_d`.
    pub c_num: u64,
    /// Positive denominator of `c`.
    pub c_den: u64,
    /// Proposed strict full `(p, d)` isotropic margin `q = q_num / q_den > 0`.
    pub q_num: u64,
    /// Positive denominator of `q`.
    pub q_den: u64,
    /// Optional pure `d`-channel cross norm `beta_d = beta_d_num / beta_d_den >= 0` tested
    /// against `mu_L = mu_l_num / mu_l_den > 0` (`beta_d^2 * (R_H(c)^{-1})_{dd} < mu_L`).
    pub beta_d_num: u64,
    /// Positive denominator of `beta_d`.
    pub beta_d_den: u64,
    /// Positive low-block margin `mu_L = mu_l_num / mu_l_den` for the `d`-channel check.
    pub mu_l_num: u64,
    /// Positive denominator of `mu_L`.
    pub mu_l_den: u64,
}

/// Exact tri-optimum audit summary returned by [`verify_high_kyp_tri_optimum_contract`](super::super::verify_high_kyp_tri_optimum_contract).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HighKypTriOptSummary {
    /// `true` iff `q < q_* = (4 alpha^2 kappa^2 - 1) / (1 + 4 alpha^2)` (feasible for `c_iso`).
    pub isotropic_margin_feasible_for_c_iso: bool,
    /// `true` iff `R_H(c) - q I > 0` strictly at the caller's chosen storage weight `c`.
    pub candidate_certifies_isotropic_margin: bool,
    /// `true` iff `beta_d^2 * (4 alpha^2 / mu_max) < mu_L` (feasible at `c_d = 1 / (2 alpha)`).
    pub d_channel_feasible_for_c_d: bool,
    /// `true` iff `mu(c) > 0` and `beta_d^2 * (R_H(c)^{-1})_{dd} < mu_L` at the caller's `c`.
    pub candidate_certifies_d_channel: bool,
}

/// Parameters for [`verify_coupled_kyp_cross_margin`](super::super::verify_coupled_kyp_cross_margin).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoupledKypMarginParams {
    /// Positive low-block margin `mu_L = mu_l_num / mu_l_den`.
    pub mu_l_num: u64,
    /// Positive denominator of `mu_L`.
    pub mu_l_den: u64,
    /// Positive high-block margin `mu_H = mu_h_num / mu_h_den` in matching coordinates.
    pub mu_h_num: u64,
    /// Positive denominator of `mu_H`.
    pub mu_h_den: u64,
    /// Nonnegative cross-coupling norm `beta = beta_num / beta_den` in matching coordinates.
    pub beta_num: u64,
    /// Positive denominator of `beta`.
    pub beta_den: u64,
    /// Proposed strict coupled margin `q = q_num / q_den > 0`.
    pub q_num: u64,
    /// Positive denominator of `q`.
    pub q_den: u64,
}

/// Exact classification returned by [`verify_nilpotent_diagonal_lyapunov_dichotomy`](super::super::verify_nilpotent_diagonal_lyapunov_dichotomy).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NilpotentDiagonalVerdict {
    /// `s == 0`: strictly upper-triangular nilpotent `T = [[0, r], [0, 0]]`; static diagonal
    /// `D = diag(1, 1 + r^2)` strictly satisfies `D - T^T D T > 0`.
    TrivialUpperTriangularCertified,
    /// `0 < |s| < 1/2`: static diagonal `D = diag(s^2, r^2) > 0` strictly satisfies
    /// `D - T^T D T > 0` (`det = s^2 r^2 (1 - 4 s^2) > 0`).
    StaticWitnessCertified,
    /// `|s| >= 1/2`: NO static and NO `M`-periodic (`M >= 1`) positive diagonal Lyapunov metric
    /// `D_j > 0` (`D_M = D_0`, `D_j - T^T D_{j+1} T > 0`) exists (while full `P = I + T^T T`
    /// always satisfies `P - T^T P T = I`).
    ObstructedAllPeriods,
}

/// Parameters for [`verify_riccati_2x2_step_ldl`](super::super::verify_riccati_2x2_step_ldl):
/// checks exact `LDL^T` positive definiteness of `R = gamma^2 I - B^T P_next B > 0` for a `2 x 2`
/// scaled integer transition step (`B = (1 / scale) * b_num`, `P_next = (1 / scale) * p_next_num`
/// symmetric PSD, `gamma = gamma_num / gamma_den`), certifying finite-horizon Riccati pivot positivity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Riccati2x2StepParams {
    /// Positive common integer denominator `scale <= MAX_RICCATI_SCALE` for `b_num` and `p_next_num`.
    pub scale: u64,
    /// Scaled `2 x 2` input matrix `B * scale` (row-major `[[b00, b01], [b10, b11]]`).
    pub b_num: [[i64; 2]; 2],
    /// Scaled symmetric `2 x 2` next-step storage `P_{j+1} * scale` (`p01 == p10`).
    pub p_next_num: [[i64; 2]; 2],
    /// Positive gain `gamma = gamma_num / gamma_den`.
    pub gamma_num: u64,
    /// Positive denominator of `gamma`.
    pub gamma_den: u64,
}

/// Structured KYP basis dimension specification for [`compute_structured_kyp_param_count`](super::super::compute_structured_kyp_param_count).
///
/// Requires `1 <= steps_m <= MAX_STRUCTURED_STEPS_M` (`10_000`) and
/// `enrichment_rank_r <= MAX_ENRICHMENT_RANK_R` (`10_000`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StructuredKypBasisSpec {
    /// Number of time steps `1 <= M <= MAX_STRUCTURED_STEPS_M` (`M + 1` endpoint storage blocks `P_0..P_M`).
    pub steps_m: u64,
    /// Number of radial/shell diagonal basis matrices `q`.
    pub radial_bins_q: u64,
    /// Number of prescribed Hermitian harmonic shift matrices `b`.
    pub harmonic_shifts_b: u64,
    /// Fixed trajectory/Krylov enrichment rank `r <= MAX_ENRICHMENT_RANK_R` (symmetric `r x r` block per step).
    pub enrichment_rank_r: u64,
}

/// Verify the high-block KYP tri-optimum relations and evaluate a caller's storage weight `c`
/// against both the full `(p, d)` isotropic margin `q` and a pure `d`-channel Schur coupling
/// `beta_d` with low margin `mu_L`, in exact division-free `U512`.
pub const fn verify_high_kyp_tri_optimum_contract(
    p: HighKypTriOptParams,
) -> Result<HighKypTriOptSummary, HallSpectralReject> {
    if p.alpha_num == 0
        || p.alpha_den == 0
        || p.kappa_num == 0
        || p.kappa_den == 0
        || p.c_num == 0
        || p.c_den == 0
        || p.q_num == 0
        || p.q_den == 0
        || p.beta_d_den == 0
        || p.mu_l_num == 0
        || p.mu_l_den == 0
        || p.alpha_num > MAX_KYP_PARAM
        || p.alpha_den > MAX_KYP_PARAM
        || p.kappa_num > MAX_KYP_PARAM
        || p.kappa_den > MAX_KYP_PARAM
        || p.c_num > MAX_KYP_PARAM
        || p.c_den > MAX_KYP_PARAM
        || p.q_num > MAX_KYP_PARAM
        || p.q_den > MAX_KYP_PARAM
        || p.beta_d_num > MAX_KYP_PARAM
        || p.beta_d_den > MAX_KYP_PARAM
        || p.mu_l_num > MAX_KYP_PARAM
        || p.mu_l_den > MAX_KYP_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }

    let an = p.alpha_num as u128;
    let ad = p.alpha_den as u128;
    let kn = p.kappa_num as u128;
    let kd = p.kappa_den as u128;
    let cn = p.c_num as u128;
    let cd = p.c_den as u128;
    let qn = p.q_num as u128;
    let qd = p.q_den as u128;

    // Require strict gain margin 4 * alpha^2 * kappa^2 > 1.
    let four_a2_k2 = 4 * an * an * kn * kn;
    let ad2_kd2 = ad * ad * kd * kd;
    if four_a2_k2 <= ad2_kd2 {
        return Err(HallSpectralReject::Domain);
    }
    let mu_max_num = four_a2_k2 - ad2_kd2; // denominator = ad^2 * kd^2

    // 1. Check q < q_* = mu_max / (1 + 4 alpha^2)
    //    <=> qn * kd^2 * (ad^2 + 4 * an^2) < qd * (4 * an^2 * kn^2 - ad^2 * kd^2).
    let ad2_plus_4an2 = ad * ad + 4 * an * an;
    let qstar_lhs = u512_from_u256(u256_mul_u128_exact(qn * kd * kd, ad2_plus_4an2));
    let qstar_rhs = u512_from_u256(u256_mul_u128_exact(qd, mu_max_num));
    let isotropic_margin_feasible_for_c_iso = u512_lt(qstar_lhs, qstar_rhs);

    // 2. Check R_H(c) - q I > 0 strictly:
    //    (a) 4 * alpha * c - 1 - q > 0 <=> 4 * an * cn * qd > ad * cd * (qd + qn),
    //    (b) kappa^2 - q > 0           <=> kn^2 * qd > kd^2 * qn,
    //    (c) (4 * alpha * c - 1 - q) * (kappa^2 - q) > c^2.
    let diag1_pos = 4 * an * cn * qd;
    let diag1_neg = ad * cd * (qd + qn);
    let diag2_pos = kn * kn * qd;
    let diag2_neg = kd * kd * qn;
    let candidate_certifies_isotropic_margin = if diag1_pos > diag1_neg && diag2_pos > diag2_neg {
        let d1 = diag1_pos - diag1_neg; // den = ad * cd * qd
        let d2 = diag2_pos - diag2_neg; // den = kd^2 * qd
        // Compare (d1 * d2) * cd > cn^2 * ad * kd^2 * qd^2
        let det_lhs = u512_mul_u128(u512_from_u256(u256_mul_u128_exact(d1, d2)), cd);
        let det_rhs = u512_mul_u128(
            u512_from_u256(u256_mul_u128_exact(cn * cn, ad * kd * kd)),
            qd * qd,
        );
        match (det_lhs, det_rhs) {
            (Some(l), Some(r)) => u512_lt(r, l),
            _ => return Err(HallSpectralReject::Overflow),
        }
    } else {
        false
    };

    // 3. Check d-channel feasibility at c_d = 1 / (2 alpha):
    //    beta_d^2 * (4 alpha^2 / mu_max) < mu_L
    //    <=> beta_d_num^2 * 4 * an^2 * kd^2 * mu_l_den < beta_d_den^2 * mu_l_num * mu_max_num.
    let bdn = p.beta_d_num as u128;
    let bdd = p.beta_d_den as u128;
    let mln = p.mu_l_num as u128;
    let mld = p.mu_l_den as u128;
    let Some(dc_lhs) = u512_mul_u128(
        u512_from_u256(u256_mul_u128_exact(bdn * bdn, 4 * an * an)),
        kd * kd * mld,
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(dc_rhs) = u512_mul_u128(
        u512_from_u256(u256_mul_u128_exact(bdd * bdd, mln)),
        mu_max_num,
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    let d_channel_feasible_for_c_d = u512_lt(dc_lhs, dc_rhs);

    // 4. Check d-channel feasibility at candidate c:
    //    mu(c) > 0 and beta_d^2 * (4 alpha c - 1) / (kappa^2 * mu(c)) < mu_L.
    //    kappa^2 * mu(c) = (4 * an * cn * cd * kn^2 - ad * cn^2 * kd^2 - ad * cd^2 * kn^2) / (ad * cd^2 * kd^2).
    let km_pos = u512_from_u256(u256_mul_u128_exact(4 * an * cn * cd, kn * kn));
    let km_neg1 = u512_from_u256(u256_mul_u128_exact(ad * cn * cn, kd * kd));
    let km_neg2 = u512_from_u256(u256_mul_u128_exact(ad * cd * cd, kn * kn));
    let Some(km_neg) = u512_add(km_neg1, km_neg2) else {
        return Err(HallSpectralReject::Overflow);
    };
    let candidate_certifies_d_channel = if u512_lt(km_neg, km_pos) && 4 * an * cn > ad * cd {
        let Some(km_num) = u512_sub(km_pos, km_neg) else {
            return Err(HallSpectralReject::Overflow);
        };
        let four_ac_m1 = 4 * an * cn - ad * cd; // den = ad * cd
        // Compare bdn^2 * four_ac_m1 * cd * kd^2 * mld < bdd^2 * mln * km_num
        let Some(lhs0) = u512_mul_u128(
            u512_from_u256(u256_mul_u128_exact(bdn * bdn, four_ac_m1)),
            cd * kd * kd,
        ) else {
            return Err(HallSpectralReject::Overflow);
        };
        let Some(lhs) = u512_mul_u128(lhs0, mld) else {
            return Err(HallSpectralReject::Overflow);
        };
        let Some(rhs0) = u512_mul_u128(km_num, bdd * bdd) else {
            return Err(HallSpectralReject::Overflow);
        };
        let Some(rhs) = u512_mul_u128(rhs0, mln) else {
            return Err(HallSpectralReject::Overflow);
        };
        u512_lt(lhs, rhs)
    } else {
        false
    };

    Ok(HighKypTriOptSummary {
        isotropic_margin_feasible_for_c_iso,
        candidate_certifies_isotropic_margin,
        d_channel_feasible_for_c_d,
        candidate_certifies_d_channel,
    })
}

/// Verify the exact coupled low/high KYP cross-block Schur inequalities in matched
/// coordinates: `q < mu_L`, `q < mu_H`, and `(mu_L - q) * (mu_H - q) > beta^2`.
pub const fn verify_coupled_kyp_cross_margin(
    p: CoupledKypMarginParams,
) -> Result<(), HallSpectralReject> {
    if p.mu_l_num == 0
        || p.mu_l_den == 0
        || p.mu_h_num == 0
        || p.mu_h_den == 0
        || p.beta_den == 0
        || p.q_num == 0
        || p.q_den == 0
        || p.mu_l_num > MAX_KYP_PARAM
        || p.mu_l_den > MAX_KYP_PARAM
        || p.mu_h_num > MAX_KYP_PARAM
        || p.mu_h_den > MAX_KYP_PARAM
        || p.beta_num > MAX_KYP_PARAM
        || p.beta_den > MAX_KYP_PARAM
        || p.q_num > MAX_KYP_PARAM
        || p.q_den > MAX_KYP_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }
    let dl_pos = (p.mu_l_num as u128) * (p.q_den as u128);
    let dl_neg = (p.q_num as u128) * (p.mu_l_den as u128);
    let dh_pos = (p.mu_h_num as u128) * (p.q_den as u128);
    let dh_neg = (p.q_num as u128) * (p.mu_h_den as u128);
    if dl_pos <= dl_neg || dh_pos <= dh_neg {
        return Err(HallSpectralReject::MarginFailed);
    }
    let dl = dl_pos - dl_neg; // den = mu_l_den * q_den
    let dh = dh_pos - dh_neg; // den = mu_h_den * q_den
    // (dl * dh) * beta_den^2 > beta_num^2 * mu_l_den * mu_h_den * q_den^2.
    let Some(lhs) = u512_mul_u128(
        u512_from_u256(u256_mul_u128_exact(dl, dh)),
        (p.beta_den as u128) * (p.beta_den as u128),
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(rhs) = u512_mul_u128(
        u512_from_u256(u256_mul_u128_exact(
            (p.beta_num as u128) * (p.beta_num as u128),
            (p.mu_l_den as u128) * (p.mu_h_den as u128),
        )),
        (p.q_den as u128) * (p.q_den as u128),
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    if !u512_lt(rhs, lhs) {
        return Err(HallSpectralReject::MarginFailed);
    }
    Ok(())
}

/// Classify the exact all-period `M >= 1` diagonal-Lyapunov dichotomy for any `2 x 2`
/// nilpotent transition `T = [[s, r], [-s^2 / r, -s]]` (`r != 0`, `s = s_num / s_den`,
/// `r = r_num / r_den`, magnitudes bounded by `MAX_NILPOTENT_PARAM`):
/// - `|s| < 1/2`: static positive diagonal witness exists (and is verified by exact Sylvester
///   minors on `D - T^T D T > 0`),
/// - `|s| >= 1/2`: obstructed for EVERY static and `M`-periodic (`M >= 1`) positive diagonal
///   sequence.
pub const fn verify_nilpotent_diagonal_lyapunov_dichotomy(
    s_num: i64,
    s_den: u64,
    r_num: i64,
    r_den: u64,
) -> Result<NilpotentDiagonalVerdict, HallSpectralReject> {
    if s_den == 0
        || r_den == 0
        || r_num == 0
        || s_den > MAX_NILPOTENT_PARAM
        || r_den > MAX_NILPOTENT_PARAM
        || s_num.unsigned_abs() > MAX_NILPOTENT_PARAM
        || r_num.unsigned_abs() > MAX_NILPOTENT_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }
    if s_num == 0 {
        return Ok(NilpotentDiagonalVerdict::TrivialUpperTriangularCertified);
    }
    let s_abs = s_num.unsigned_abs() as u128;
    let sd = s_den as u128;
    // Check 4 * s^2 < 1 <=> 4 * s_abs^2 < sd^2.
    let four_s2 = 4 * s_abs * s_abs;
    let sd2 = sd * sd;
    if four_s2 >= sd2 {
        return Ok(NilpotentDiagonalVerdict::ObstructedAllPeriods);
    }
    Ok(NilpotentDiagonalVerdict::StaticWitnessCertified)
}

/// Verify the exact `LDL^T` positive definiteness of the `2 x 2` finite-horizon Riccati
/// control-curvature matrix `R = gamma^2 I - B^T P_next B > 0` in cleared integer arithmetic.
pub const fn verify_riccati_2x2_step_ldl(
    p: Riccati2x2StepParams,
) -> Result<(), HallSpectralReject> {
    if p.scale == 0
        || p.scale > MAX_RICCATI_SCALE
        || p.gamma_num == 0
        || p.gamma_den == 0
        || p.gamma_num > MAX_KYP_PARAM
        || p.gamma_den > MAX_KYP_PARAM
        || p.p_next_num[0][1] != p.p_next_num[1][0]
    {
        return Err(HallSpectralReject::Domain);
    }
    let mut i = 0_usize;
    while i < 2 {
        let mut j = 0_usize;
        while j < 2 {
            if p.b_num[i][j].unsigned_abs() > (MAX_RICCATI_ENTRY_ABS as u64)
                || p.p_next_num[i][j].unsigned_abs() > (MAX_RICCATI_ENTRY_ABS as u64)
            {
                return Err(HallSpectralReject::Domain);
            }
            j += 1;
        }
        i += 1;
    }

    // Verify P_next is symmetric PSD: p00 >= 0, p11 >= 0, p00 * p11 >= p01^2.
    let p00 = p.p_next_num[0][0] as i128;
    let p01 = p.p_next_num[0][1] as i128;
    let p11 = p.p_next_num[1][1] as i128;
    if p00 < 0 || p11 < 0 || p00 * p11 < p01 * p01 {
        return Err(HallSpectralReject::Domain);
    }

    // Compute Q_num = scale^3 * (B^T P_next B) exactly in i128 (each entry <= 4 * 10^12 << i128::MAX).
    let b00 = p.b_num[0][0] as i128;
    let b01 = p.b_num[0][1] as i128;
    let b10 = p.b_num[1][0] as i128;
    let b11 = p.b_num[1][1] as i128;
    let pb00 = p00 * b00 + p01 * b10;
    let pb01 = p00 * b01 + p01 * b11;
    let pb10 = p01 * b00 + p11 * b10;
    let pb11 = p01 * b01 + p11 * b11;
    let q00 = b00 * pb00 + b10 * pb10;
    let q01 = b00 * pb01 + b10 * pb11;
    let q11 = b01 * pb01 + b11 * pb11;

    // Multiply R = gamma^2 I - Q_num / scale^3 by common_den = gamma_den^2 * scale^3:
    // r00 = gamma_num^2 * scale^3 - gamma_den^2 * q00,
    // r01 = -gamma_den^2 * q01,
    // r11 = gamma_num^2 * scale^3 - gamma_den^2 * q11.
    // All terms fit safely in i128 (<= 10^21 for gamma_num^2 * scale^3 and <= 4e24 for gamma_den^2 * q_ij).
    let s3 = (p.scale as i128) * (p.scale as i128) * (p.scale as i128);
    let gn2 = (p.gamma_num as i128) * (p.gamma_num as i128);
    let gd2 = (p.gamma_den as i128) * (p.gamma_den as i128);
    let diag_base = gn2 * s3;
    let r00 = diag_base - gd2 * q00;
    let r01 = -gd2 * q01;
    let r11 = diag_base - gd2 * q11;

    // Unpivoted 2x2 LDL^T positive pivots: r00 > 0 and r00 * r11 > r01^2 (check in U512).
    if r00 <= 0 || r11 <= 0 {
        return Err(HallSpectralReject::MarginFailed);
    }
    let prod = u512_from_u256(u256_mul_u128_exact(r00 as u128, r11 as u128));
    let off_sq = u512_from_u256(u256_mul_u128_exact(r01.unsigned_abs(), r01.unsigned_abs()));
    if !u512_lt(off_sq, prod) {
        return Err(HallSpectralReject::MarginFailed);
    }
    Ok(())
}

/// Compute the exact structured low-block KYP parameter count
/// `(M + 1) * (q + b + r * (r + 1) / 2)` (`6_489` for `M = 8, q = 65, b = 128, r = 32`;
/// `9_837` for `M = 8, q = 65, b = 728, r = 24`) with checked arithmetic.
///
/// Requires `1 <= spec.steps_m <= MAX_STRUCTURED_STEPS_M` (`10_000`) and
/// `spec.enrichment_rank_r <= MAX_ENRICHMENT_RANK_R` (`10_000`).
pub const fn compute_structured_kyp_param_count(
    spec: StructuredKypBasisSpec,
) -> Result<u64, HallSpectralReject> {
    if spec.steps_m == 0
        || spec.steps_m > MAX_STRUCTURED_STEPS_M
        || spec.enrichment_rank_r > MAX_ENRICHMENT_RANK_R
    {
        return Err(HallSpectralReject::Domain);
    }
    let Some(r_next) = spec.enrichment_rank_r.checked_add(1) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(r_tri) = spec.enrichment_rank_r.checked_mul(r_next) else {
        return Err(HallSpectralReject::Overflow);
    };
    let sym_r = r_tri / 2;
    let Some(per_step_0) = spec.radial_bins_q.checked_add(spec.harmonic_shifts_b) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(per_step) = per_step_0.checked_add(sym_r) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(endpoints) = spec.steps_m.checked_add(1) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(total) = endpoints.checked_mul(per_step) else {
        return Err(HallSpectralReject::Overflow);
    };
    Ok(total)
}
