//! Full symmetric `2 x 2` gyroscopic strong-skew KYP lifting vs. symmetric-interval `[-omega, omega]`
//! commutator pinning collapse.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::{GyroscopicKypPeanoSplineReject, abs_u64, abs_u128};
use crate::exact_limbs::{u256_lt, u256_mul_u128_exact};

/// Maximum entry magnitude allowed in the cleared `6 x 6` integer KYP epigraph matrix
/// (`720 * 100_000^6 = 7.2 * 10^32 < i128::MAX`).
pub const MAX_GYRO_KYP_ENTRY: u64 = 100_000;

/// Parameters for [`verify_gyroscopic_strong_skew_kyp`](super::super::verify_gyroscopic_strong_skew_kyp).
///
/// Rational convention: `alpha = alpha_num / alpha_den`, `kappa^2 = kappa_sq_num / kappa_sq_den`,
/// symmetric `2 x 2` storage `C = [[c1_num, g_num], [g_num, c2_num]] / scale`, signed skew
/// `omega = omega_num / scale`, channels `E_p = ep / scale`, `E_d = ed / scale`, claimed objective
/// `t_op = t_op_num / scale`, and comparison zero-skew benchmark `t_bench = t_bench_num / t_bench_den`.
///
/// Independent integer input caps (rejecting with `Domain` if violated): `1 <= scale <= 1_000`;
/// `1 <= alpha_num, alpha_den, kappa_sq_num, kappa_sq_den <= 100` (with `4 alpha^2 kappa^2 > 1`);
/// `1 <= c1_num, c2_num, t_op_num <= 10_000`; `|g_num| <= 10_000` (with `C > 0`, i.e.
/// `c1_num * c2_num > g_num^2`); `|omega_num| <= 10_000`; `1 <= t_bench_num, t_bench_den <= 10_000`;
/// and every entry of the cleared `6 x 6` integer epigraph matrix `D_mat * L(C, t_op, +-omega)`
/// (`D_mat = scale^2 * alpha_den * kappa_sq_den`) must satisfy `|entry| <= MAX_GYRO_KYP_ENTRY`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GyroscopicKypParams {
    /// Positive common denominator `scale` for `C, omega, E_p, E_d, t_op` (`1 <= scale <= 1_000`).
    pub scale: u64,
    /// Numerator of primary damping parameter `alpha = alpha_num / alpha_den > 0` (`1..=100`).
    pub alpha_num: u64,
    /// Denominator of `alpha` (`1..=100`).
    pub alpha_den: u64,
    /// Numerator of squared dissipation factor `kappa^2 = kappa_sq_num / kappa_sq_den > 0` (`1..=100`).
    pub kappa_sq_num: u64,
    /// Denominator of `kappa^2` (`1..=100`).
    pub kappa_sq_den: u64,
    /// Scaled `(0, 0)` diagonal entry `scale * c1` of symmetric storage `C` (`1..=10_000`).
    pub c1_num: u64,
    /// Scaled `(1, 1)` diagonal entry `scale * c2` of symmetric storage `C` (`1..=10_000`).
    pub c2_num: u64,
    /// Scaled off-diagonal gyroscopic entry `scale * g` of symmetric storage `C` (`|g_num| <= 10_000`).
    pub g_num: i64,
    /// Signed scaled skew parameter `scale * omega` (`|omega_num| <= 10_000`) multiplying
    /// `2 [C, J]` where `J = [[0, -1], [1, 0]]` and `[C, J] = C J - J C`.
    pub omega_num: i64,
    /// Scaled `2 x 2` primary channel matrix `scale * E_p` (bounded via `|entry| <= MAX_GYRO_KYP_ENTRY`
    /// in the cleared `6 x 6` matrix `D_mat * L`).
    pub ep: [[i64; 2]; 2],
    /// Scaled `2 x 2` secondary channel matrix `scale * E_d` (bounded via `|entry| <= MAX_GYRO_KYP_ENTRY`
    /// in the cleared `6 x 6` matrix `D_mat * L`).
    pub ed: [[i64; 2]; 2],
    /// Scaled objective `scale * t_op` certified strictly SPD at `+omega` (`1..=10_000`).
    pub t_op_num: u64,
    /// Numerator of zero-skew benchmark `t_bench = t_bench_num / t_bench_den` (`1..=10_000`).
    pub t_bench_num: u64,
    /// Denominator of `t_bench` (`1..=10_000`).
    pub t_bench_den: u64,
}

/// Audit record for [`verify_gyroscopic_strong_skew_kyp`](super::super::verify_gyroscopic_strong_skew_kyp).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GyroscopicKypAudit {
    /// Exact strictly positive leading principal minors `det_1..det_6` of `D_mat * L(C, t_op, +omega)`.
    pub signed_minors: [i128; 6],
    /// True iff `D_mat * L(C, t_op, -omega)` ALSO has all 6 leading principal minors strictly positive.
    pub opposite_sign_endpoint_spd: bool,
    /// True iff `t_op < t_bench` strictly against the caller-supplied benchmark fraction
    /// `t_bench = t_bench_num / t_bench_den` (claiming a zero-skew improvement requires an
    /// independently established zero-skew lower bound for the same channel and damping parameters).
    pub below_supplied_benchmark: bool,
    /// True iff `t_op > 1` and `24 * t_op^2 - 37 * t_op + 8 > 0`, i.e., `t_op` strictly exceeds
    /// the exact strong-skew algebraic limit `(37 + sqrt(601)) / 48` for the canonical
    /// `alpha = 1, kappa^2 = 1, E_p = diag(2, 1/2), E_d = diag(0, -1)` benchmark system.
    pub strictly_above_canonical_strong_skew_limit: bool,
}

/// Parameters for [`verify_symmetric_interval_collapse_bound`](super::super::verify_symmetric_interval_collapse_bound).
///
/// Rational convention: `alpha = alpha_num / alpha_den`, `kappa^2 = kappa_sq_num / kappa_sq_den`,
/// symmetric `2 x 2` storage `C = [[c1_num, g_num], [g_num, c2_num]] / scale`, and positive
/// skew half-width `omega = omega_num / scale > 0`.
///
/// Independent integer input caps (rejecting with `Domain` if violated): `1 <= scale <= 1_000`;
/// `1 <= alpha_num, alpha_den, kappa_sq_num, kappa_sq_den <= 100` (with `4 alpha^2 kappa^2 > 1`);
/// `|c1_num|, |c2_num|, |g_num| <= 10_000`; and `1 <= omega_num <= 10_000`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymmetricIntervalCollapseParams {
    /// Positive common denominator `scale` for `C` and `omega` (`1..=1_000`).
    pub scale: u64,
    /// Numerator of primary damping parameter `alpha > 0` (`1..=100`).
    pub alpha_num: u64,
    /// Denominator of `alpha` (`1..=100`).
    pub alpha_den: u64,
    /// Numerator of squared dissipation factor `kappa^2 > 0` (`1..=100`).
    pub kappa_sq_num: u64,
    /// Denominator of `kappa^2` (`1..=100`).
    pub kappa_sq_den: u64,
    /// Scaled `(0, 0)` entry `scale * c1` of symmetric `C` (`|c1_num| <= 10_000`).
    pub c1_num: i64,
    /// Scaled `(1, 1)` entry `scale * c2` of symmetric `C` (`|c2_num| <= 10_000`).
    pub c2_num: i64,
    /// Scaled `(0, 1)` entry `scale * g` of symmetric `C` (`|g_num| <= 10_000`).
    pub g_num: i64,
    /// Positive scaled skew half-width `scale * omega` (`1..=10_000`) multiplying `+- 2 [C, J]`
    /// with `J = [[0, -1], [1, 0]]` and `[C, J] = C J - J C`.
    pub omega_num: u64,
}

/// Audit record for [`verify_symmetric_interval_collapse_bound`](super::super::verify_symmetric_interval_collapse_bound).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymmetricIntervalCollapseAudit {
    /// True iff both `2 x 2` Schur upper-left blocks
    /// `S(+-omega) = 4 alpha C - I - kappa^{-2} C^2 +- 2 omega [C, J]` are PSD.
    pub both_schur_endpoints_psd: bool,
    /// Exact scaled anisotropy numerator `(c1_num - c2_num)^2 + 4 * g_num^2` (`scale^2 * 4 ||Delta C||_2^2`).
    pub anisotropy_sq_scaled: u128,
    /// True iff `4 omega^2 ((c1 - c2)^2 + 4 g^2) <= (4 alpha^2 kappa^2 - 1)^2` holds
    /// (algebraically necessary whenever `both_schur_endpoints_psd` is `true`, pinning
    /// `||C - ((c1 + c2)/2) I||_2 <= (4 alpha^2 kappa^2 - 1) / (4 omega)`).
    pub commutator_pinning_bound_holds: bool,
}

fn checked_mul_i128(a: i128, b: i128) -> Result<i128, GyroscopicKypPeanoSplineReject> {
    match a.checked_mul(b) {
        Some(v) => Ok(v),
        None => Err(GyroscopicKypPeanoSplineReject::Overflow),
    }
}

fn checked_add_i128(a: i128, b: i128) -> Result<i128, GyroscopicKypPeanoSplineReject> {
    match a.checked_add(b) {
        Some(v) => Ok(v),
        None => Err(GyroscopicKypPeanoSplineReject::Overflow),
    }
}

fn checked_sub_i128(a: i128, b: i128) -> Result<i128, GyroscopicKypPeanoSplineReject> {
    match a.checked_sub(b) {
        Some(v) => Ok(v),
        None => Err(GyroscopicKypPeanoSplineReject::Overflow),
    }
}

fn det2(m: &[[i128; 6]; 6], cols: [usize; 2]) -> Result<i128, GyroscopicKypPeanoSplineReject> {
    let p1 = match checked_mul_i128(m[0][cols[0]], m[1][cols[1]]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let p2 = match checked_mul_i128(m[0][cols[1]], m[1][cols[0]]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    checked_sub_i128(p1, p2)
}

fn det3(m: &[[i128; 6]; 6], cols: [usize; 3]) -> Result<i128, GyroscopicKypPeanoSplineReject> {
    let mut acc = 0_i128;
    let mut j = 0_usize;
    while j < 3 {
        let sub = match j {
            0 => [cols[1], cols[2]],
            1 => [cols[0], cols[2]],
            _ => [cols[0], cols[1]],
        };
        let minor = match det2(m, sub) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let term = match checked_mul_i128(m[2][cols[j]], minor) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        acc = if (2 + j) % 2 == 0 {
            match checked_add_i128(acc, term) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        } else {
            match checked_sub_i128(acc, term) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        };
        j += 1;
    }
    Ok(acc)
}

fn det4(m: &[[i128; 6]; 6], cols: [usize; 4]) -> Result<i128, GyroscopicKypPeanoSplineReject> {
    let mut acc = 0_i128;
    let mut j = 0_usize;
    while j < 4 {
        let mut sub = [0_usize; 3];
        let mut k = 0_usize;
        let mut out = 0_usize;
        while k < 4 {
            if k != j {
                sub[out] = cols[k];
                out += 1;
            }
            k += 1;
        }
        let minor = match det3(m, sub) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let term = match checked_mul_i128(m[3][cols[j]], minor) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        acc = if (3 + j) % 2 == 0 {
            match checked_add_i128(acc, term) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        } else {
            match checked_sub_i128(acc, term) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        };
        j += 1;
    }
    Ok(acc)
}

fn det5(m: &[[i128; 6]; 6], cols: [usize; 5]) -> Result<i128, GyroscopicKypPeanoSplineReject> {
    let mut acc = 0_i128;
    let mut j = 0_usize;
    while j < 5 {
        let mut sub = [0_usize; 4];
        let mut k = 0_usize;
        let mut out = 0_usize;
        while k < 5 {
            if k != j {
                sub[out] = cols[k];
                out += 1;
            }
            k += 1;
        }
        let minor = match det4(m, sub) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let term = match checked_mul_i128(m[4][cols[j]], minor) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        acc = if (4 + j) % 2 == 0 {
            match checked_add_i128(acc, term) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        } else {
            match checked_sub_i128(acc, term) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        };
        j += 1;
    }
    Ok(acc)
}

fn det6(m: &[[i128; 6]; 6]) -> Result<i128, GyroscopicKypPeanoSplineReject> {
    let mut acc = 0_i128;
    let mut j = 0_usize;
    while j < 6 {
        let mut sub = [0_usize; 5];
        let mut k = 0_usize;
        let mut out = 0_usize;
        while k < 6 {
            if k != j {
                sub[out] = k;
                out += 1;
            }
            k += 1;
        }
        let minor = match det5(m, sub) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let term = match checked_mul_i128(m[5][j], minor) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        acc = if (5 + j) % 2 == 0 {
            match checked_add_i128(acc, term) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        } else {
            match checked_sub_i128(acc, term) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        };
        j += 1;
    }
    Ok(acc)
}

fn leading_minors_6x6(m: &[[i128; 6]; 6]) -> Result<[i128; 6], GyroscopicKypPeanoSplineReject> {
    let d1 = m[0][0];
    let d2 = match det2(m, [0, 1]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let d3 = match det3(m, [0, 1, 2]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let d4 = match det4(m, [0, 1, 2, 3]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let d5 = match det5(m, [0, 1, 2, 3, 4]) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let d6 = match det6(m) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    Ok([d1, d2, d3, d4, d5, d6])
}

fn build_gyro_epigraph_scaled(
    params: &GyroscopicKypParams,
    omega_sign: i128,
) -> Result<[[i128; 6]; 6], GyroscopicKypPeanoSplineReject> {
    let s = params.scale as i128;
    let a_n = params.alpha_num as i128;
    let a_d = params.alpha_den as i128;
    let k_n = params.kappa_sq_num as i128;
    let k_d = params.kappa_sq_den as i128;
    let c1 = params.c1_num as i128;
    let c2 = params.c2_num as i128;
    let g = params.g_num as i128;
    let w = omega_sign * (params.omega_num as i128);
    let t_op = params.t_op_num as i128;

    let s2 = s * s;
    let ak_d = a_d * k_d;
    let d_mat = s2 * ak_d;
    let s_ak_d = s * ak_d;

    // For C = [[c1, g], [g, c2]] / s and J = [[0, -1], [1, 0]]:
    //   [C, J] = [[2 g, c2 - c1], [c2 - c1, -2 g]] / s.
    // Hence K_11 = 4 alpha C + 2 omega [C, J] - I_2 cleared by D_mat = s^2 a_d k_d:
    let k00 = 4_i128 * a_n * c1 * s * k_d + 4_i128 * w * g * ak_d - d_mat;
    let k11 = 4_i128 * a_n * c2 * s * k_d - 4_i128 * w * g * ak_d - d_mat;
    let k01 = 4_i128 * a_n * g * s * k_d + 2_i128 * w * (c2 - c1) * ak_d;
    let neg_c1 = -c1 * s_ak_d;
    let neg_c2 = -c2 * s_ak_d;
    let neg_g = -g * s_ak_d;
    let kap_diag = k_n * s2 * a_d;
    let t_diag = t_op * s_ak_d;

    let ep00 = (params.ep[0][0] as i128) * s_ak_d;
    let ep01 = (params.ep[0][1] as i128) * s_ak_d;
    let ep10 = (params.ep[1][0] as i128) * s_ak_d;
    let ep11 = (params.ep[1][1] as i128) * s_ak_d;
    let ed00 = (params.ed[0][0] as i128) * s_ak_d;
    let ed01 = (params.ed[0][1] as i128) * s_ak_d;
    let ed10 = (params.ed[1][0] as i128) * s_ak_d;
    let ed11 = (params.ed[1][1] as i128) * s_ak_d;

    let m = [
        [k00, k01, neg_c1, neg_g, ep00, ep01],
        [k01, k11, neg_g, neg_c2, ep10, ep11],
        [neg_c1, neg_g, kap_diag, 0, ed00, ed01],
        [neg_g, neg_c2, 0, kap_diag, ed10, ed11],
        [ep00, ep10, ed00, ed10, t_diag, 0],
        [ep01, ep11, ed01, ed11, 0, t_diag],
    ];

    let mut entries_within_cap = true;
    let mut i = 0_usize;
    while i < 6 {
        let mut j = 0_usize;
        while j < 6 {
            if abs_u128(m[i][j]) > (MAX_GYRO_KYP_ENTRY as u128) {
                entries_within_cap = false;
            }
            j += 1;
        }
        i += 1;
    }
    if !entries_within_cap {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }
    Ok(m)
}

/// Verify full symmetric `2 x 2` gyroscopic KYP lifting `L(C, t_op, +omega) > 0` via exact `6 x 6`
/// Sylvester leading minors, report whether the opposite-sign endpoint `L(C, t_op, -omega)` is
/// also SPD, and compare `t_op` against the caller-supplied benchmark `t_bench` and the exact
/// canonical strong-skew algebraic limit `24 t^2 - 37 t + 8 = 0`.
///
/// `Ok(audit)` certifies strict positivity `L(C, t_op, +omega) > 0` (all 6 minors `> 0`);
/// `below_supplied_benchmark` (which certifies outperforming the zero-skew optimum only when the
/// caller supplies a certified lower bound `t_bench` for the same `(alpha, kappa^2, E_p, E_d)`
/// system), `opposite_sign_endpoint_spd`, and `strictly_above_canonical_strong_skew_limit` (which
/// compares against the canonical channel `alpha = 1, kappa^2 = 1, E_p = diag(2, 1/2),
/// E_d = diag(0, -1)` limit) are reported as audit booleans.
pub fn verify_gyroscopic_strong_skew_kyp(
    params: GyroscopicKypParams,
) -> Result<GyroscopicKypAudit, GyroscopicKypPeanoSplineReject> {
    if params.scale == 0
        || params.scale > 1_000
        || params.alpha_num == 0
        || params.alpha_den == 0
        || params.alpha_num > 100
        || params.alpha_den > 100
        || params.kappa_sq_num == 0
        || params.kappa_sq_den == 0
        || params.kappa_sq_num > 100
        || params.kappa_sq_den > 100
        || params.c1_num == 0
        || params.c2_num == 0
        || params.c1_num > 10_000
        || params.c2_num > 10_000
        || abs_u64(params.g_num) > 10_000
        || abs_u64(params.omega_num) > 10_000
        || params.t_op_num == 0
        || params.t_op_num > 10_000
        || params.t_bench_num == 0
        || params.t_bench_den == 0
        || params.t_bench_num > 10_000
        || params.t_bench_den > 10_000
    {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }

    // Require 4 alpha^2 kappa^2 > 1 and C > 0 (c1 * c2 > g^2).
    let a_n = params.alpha_num as u128;
    let a_d = params.alpha_den as u128;
    let k_n = params.kappa_sq_num as u128;
    let k_d = params.kappa_sq_den as u128;
    if 4_u128 * a_n * a_n * k_n <= a_d * a_d * k_d {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }
    let g_abs = abs_u64(params.g_num) as u128;
    if (params.c1_num as u128) * (params.c2_num as u128) <= g_abs * g_abs {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }

    let m_signed = match build_gyro_epigraph_scaled(&params, 1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let m_opp = match build_gyro_epigraph_scaled(&params, -1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let signed_minors = match leading_minors_6x6(&m_signed) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let opp_minors = match leading_minors_6x6(&m_opp) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let mut idx = 0_usize;
    while idx < 6 {
        if signed_minors[idx] <= 0 {
            return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
        }
        idx += 1;
    }

    let mut opposite_sign_endpoint_spd = true;
    let mut j = 0_usize;
    while j < 6 {
        if opp_minors[j] <= 0 {
            opposite_sign_endpoint_spd = false;
        }
        j += 1;
    }

    let below_supplied_benchmark = (params.t_op_num as u128) * (params.t_bench_den as u128)
        < (params.t_bench_num as u128) * (params.scale as u128);

    // Check t_op > (37 + sqrt(601)) / 48 via t_op > 1 and 24 t_op^2 - 37 t_op + 8 > 0:
    let t_n = params.t_op_num as i128;
    let s = params.scale as i128;
    let poly_val = 24_i128 * t_n * t_n - 37_i128 * t_n * s + 8_i128 * s * s;
    let strictly_above_canonical_strong_skew_limit = t_n > s && poly_val > 0;

    Ok(GyroscopicKypAudit {
        signed_minors,
        opposite_sign_endpoint_spd,
        below_supplied_benchmark,
        strictly_above_canonical_strong_skew_limit,
    })
}

/// Audit symmetric-interval `[-omega, +omega]` Schur upper-left block PSD feasibility and verify
/// the exact commutator pinning bound `4 omega^2 ((c1 - c2)^2 + 4 g^2) <= (4 alpha^2 kappa^2 - 1)^2`
/// forcing every symmetric-interval-feasible `C` to approach scalar `bar_c I_2` at rate `O(1 / omega)`.
///
/// `Ok(audit)` reports the classification; if both Schur endpoints `S(+-omega)` are PSD, the
/// pinning bound must hold mathematically (any violation returns `Err(MarginFailed)`).
pub fn verify_symmetric_interval_collapse_bound(
    params: SymmetricIntervalCollapseParams,
) -> Result<SymmetricIntervalCollapseAudit, GyroscopicKypPeanoSplineReject> {
    if params.scale == 0
        || params.scale > 1_000
        || params.alpha_num == 0
        || params.alpha_den == 0
        || params.alpha_num > 100
        || params.alpha_den > 100
        || params.kappa_sq_num == 0
        || params.kappa_sq_den == 0
        || params.kappa_sq_num > 100
        || params.kappa_sq_den > 100
        || abs_u64(params.c1_num) > 10_000
        || abs_u64(params.c2_num) > 10_000
        || abs_u64(params.g_num) > 10_000
        || params.omega_num == 0
        || params.omega_num > 10_000
    {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }

    let a_n = params.alpha_num as u128;
    let a_d = params.alpha_den as u128;
    let k_n = params.kappa_sq_num as u128;
    let k_d = params.kappa_sq_den as u128;
    let four_a2_k2 = 4_u128 * a_n * a_n * k_n;
    let a2_k2_den = a_d * a_d * k_d;
    if four_a2_k2 <= a2_k2_den {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }

    // Clear S(+-omega) = 4 alpha C - I - kappa^{-2} C^2 +- 2 omega [C, J] by
    // D = scale^2 * alpha_den * kappa_sq_num:
    //   C^2 = [[c1^2 + g^2, g(c1 + c2)], [g(c1 + c2), c2^2 + g^2]] / s^2.
    let s = params.scale as i128;
    let s2 = s * s;
    let an_i = params.alpha_num as i128;
    let ad_i = params.alpha_den as i128;
    let kn_i = params.kappa_sq_num as i128;
    let kd_i = params.kappa_sq_den as i128;
    let c1 = params.c1_num as i128;
    let c2 = params.c2_num as i128;
    let g = params.g_num as i128;
    let w = params.omega_num as i128;

    let d_sc = s2 * ad_i * kn_i;
    let a00 = 4_i128 * an_i * kn_i * s * c1 - d_sc - ad_i * kd_i * (c1 * c1 + g * g);
    let a11 = 4_i128 * an_i * kn_i * s * c2 - d_sc - ad_i * kd_i * (c2 * c2 + g * g);
    let a01 = 4_i128 * an_i * kn_i * s * g - ad_i * kd_i * g * (c1 + c2);

    // Commutator shift B = 2 omega [C, J] cleared by D = s^2 * a_d * k_n:
    let b00 = 4_i128 * w * g * ad_i * kn_i;
    let b01 = 2_i128 * w * (c2 - c1) * ad_i * kn_i;

    // Check S(+omega) = A + B >= 0 and S(-omega) = A - B >= 0 via trace >= 0 and det >= 0:
    let p00 = a00 + b00;
    let p11 = a11 - b00;
    let p01 = a01 + b01;
    let m00 = a00 - b00;
    let m11 = a11 + b00;
    let m01 = a01 - b01;

    let plus_psd = p00 >= 0 && p11 >= 0 && p00 * p11 >= p01 * p01;
    let minus_psd = m00 >= 0 && m11 >= 0 && m00 * m11 >= m01 * m01;
    let both_schur_endpoints_psd = plus_psd && minus_psd;

    // Exact anisotropy: (c1 - c2)^2 + 4 g^2 (in scale^{-2} units).
    let diff = abs_u128(c1 - c2);
    let g_abs = abs_u128(g);
    let anisotropy_sq_scaled = diff * diff + 4_u128 * g_abs * g_abs;

    // Compare 4 * omega^2 * ((c1 - c2)^2 + 4 g^2) <= (4 alpha^2 kappa^2 - 1)^2:
    //   LHS = 4 * omega_num^2 * anisotropy_sq_scaled / scale^4
    //   RHS = (four_a2_k2 - a2_k2_den)^2 / a2_k2_den^2.
    let w_u = params.omega_num as u128;
    let s_u = params.scale as u128;
    let s4 = s_u * s_u * s_u * s_u;
    let gap = four_a2_k2 - a2_k2_den;
    let lhs_pin = u256_mul_u128_exact(
        4_u128 * w_u * w_u * anisotropy_sq_scaled,
        a2_k2_den * a2_k2_den,
    );
    let rhs_pin = u256_mul_u128_exact(gap * gap, s4);
    let commutator_pinning_bound_holds = !u256_lt(rhs_pin, lhs_pin);

    // Mathematical invariant: if both endpoints are PSD, commutator pinning MUST hold!
    if both_schur_endpoints_psd && !commutator_pinning_bound_holds {
        return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
    }

    Ok(SymmetricIntervalCollapseAudit {
        both_schur_endpoints_psd,
        anisotropy_sq_scaled,
        commutator_pinning_bound_holds,
    })
}
