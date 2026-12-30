//! Stretched signed block-transfer norm certificates, optimal `{2, 3}`-block DP partitioning vs
//! deterministic pair/terminal-triple separation, strong no-slip MAC corner obstruction,
//! universal symmetric-weight Pareto tradeoff, and global smooth-envelope rescue kernels
//!.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::StretchedShockSplineReject;
use crate::exact_limbs::{u256_le, u256_lt, u256_mul_u128_exact};

/// Inclusive maximum number of 1D cells (`32`) accepted by [`audit_stretched_block_transfer`](super::super::audit_stretched_block_transfer).
pub const MAX_BLOCK_TRANSFER_CELLS: usize = 32;

/// Inclusive maximum positive integer cell width (`1_024`) accepted by [`audit_stretched_block_transfer`](super::super::audit_stretched_block_transfer).
pub const MAX_BLOCK_TRANSFER_WIDTH: u64 = 1_024;

/// Inclusive numerator/denominator cap (`100_000`) for [`audit_stretched_block_transfer`](super::super::audit_stretched_block_transfer) norm targets.
pub const MAX_TRANSFER_TARGET_PARAM: u64 = 100_000;

/// Inclusive rational parameter cap (`10_000`) for [`verify_noslip_corner_and_envelope_pareto`](super::super::verify_noslip_corner_and_envelope_pareto).
pub const MAX_NOSLIP_PARAM: u64 = 10_000;

/// Exact rational pair `(num, den)` representing `num / den` (`den >= 1`) in `u128`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExactRatioU128 {
    /// Numerator of the exact rational quantity.
    pub num: u128,
    /// Strictly positive denominator of the exact rational quantity.
    pub den: u128,
}

/// Exact audit returned by [`audit_stretched_block_transfer`](super::super::audit_stretched_block_transfer).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StretchedBlockTransferAudit {
    /// Exact squared-norm ceiling `max_B (L_B^3 + 2 Q_B) / (L_B^3 - Q_B)` under the
    /// deterministic left-to-right pair/terminal-triple partition (`<= 5`-cell row stencil).
    pub deterministic_c_sq_upper: ExactRatioU128,
    /// Exact optimal squared-norm ceiling `min_{partition into {2,3}-blocks} max_B C_B^2`
    /// computed via exact `O(n)` dynamic programming, with `<= 6`-cell row stencil
    /// (since adjacent 3-cell blocks merge `3 + 3 = 6` cells at their shared vertex).
    pub optimal_dp_c_sq_upper: ExactRatioU128,
    /// Exact global adjacent-ratio ceiling `rho + 1 / rho` (`rho = max_k max(h_{k+1}/h_k, h_k/h_{k+1})`).
    pub adjacent_ratio_c_sq_upper: ExactRatioU128,
    /// Exact universal all-vertex dense affine-reproducing lower bound `(L^3 + 2 Q) / (L^3 - Q)`.
    pub global_dense_c_sq_lower: ExactRatioU128,
    /// `true` iff `deterministic_c_sq_upper <= target_c_sq`.
    pub deterministic_meets_target: bool,
    /// `true` iff `optimal_dp_c_sq_upper <= target_c_sq`.
    pub optimal_dp_meets_target: bool,
    /// `true` iff `optimal_dp_c_sq_upper < deterministic_c_sq_upper` strictly.
    pub dp_strictly_improves_deterministic: bool,
}

/// Parameters for [`verify_noslip_corner_and_envelope_pareto`](super::super::verify_noslip_corner_and_envelope_pareto):
/// verifies strong-no-slip MAC corner loss `3 * eps / (2 * (eps + H) * (1 - eps^3)) <= mac_beta_sq_upper`
/// on unit-cube meshes starting with `(eps, H)` (`0 < eps <= H < 1`), evaluates the universal
/// weight-free symmetric Pareto lower bound
/// `Res_0(eps, H) / R_corner(H, eps) = H^3 * (H + eps) * (1 - H^3 / 8) / (3 * eps^2)` against a
/// caller's requested coercivity floor `r_min` and fine-first quadratic residual cap `res_max`, and
/// checks the global smooth-envelope rescue `M_i = alpha * H^2 * x_i^2 * (1 - x_i)^2` on both
/// corner orientations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoslipCornerParetoParams {
    /// Coarse first/second cell width `H = coarse_h_num / coarse_h_den` (`0 < eps <= H < 1`),
    /// also serving as the axis maximum cell width `h_max = H` in the global smooth-envelope
    /// check `M_i = alpha * H^2 * x_i^2 * (1 - x_i)^2`.
    pub coarse_h_num: u64,
    /// Positive denominator of `H`.
    pub coarse_h_den: u64,
    /// Fine cell width `eps = fine_eps_num / fine_eps_den` (`0 < eps <= H`).
    pub fine_eps_num: u64,
    /// Positive denominator of `eps`.
    pub fine_eps_den: u64,
    /// Claimed upper bound `mac_beta_sq_upper = mac_ub_num / mac_ub_den` on `beta_h^2` at fine-first corner.
    pub mac_ub_num: u64,
    /// Positive denominator of `mac_beta_sq_upper`.
    pub mac_ub_den: u64,
    /// Requested uniform coarse-corner coercivity floor `r_min = r_min_num / r_min_den > 0`.
    pub r_min_num: u64,
    /// Positive denominator of `r_min`.
    pub r_min_den: u64,
    /// Requested fine-first endpoint quadratic strong residual cap `res_max = res_max_num / res_max_den > 0`.
    pub res_max_num: u64,
    /// Positive denominator of `res_max`.
    pub res_max_den: u64,
    /// Positive global smooth-envelope amplitude `alpha = env_alpha_num / env_alpha_den > 0`.
    pub env_alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub env_alpha_den: u64,
}

/// Exact audit returned by [`verify_noslip_corner_and_envelope_pareto`](super::super::verify_noslip_corner_and_envelope_pareto).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoslipCornerParetoSummary {
    /// `true` iff the exact MAC corner upper bound `3 * eps / (2 * (eps + H) * (1 - eps^3)) <= mac_beta_sq_upper`.
    pub mac_corner_upper_certified: bool,
    /// `true` iff the symmetric Pareto ratio proves NO symmetric positive local slope-jump weight
    /// `sigma(a, b) = sigma(b, a)` can simultaneously achieve `R_corner(H, eps) >= r_min` and
    /// `Res_0(eps, H) <= res_max`.
    pub symmetric_local_weight_refuted: bool,
    /// `true` iff the global smooth envelope `M_i = alpha * H^2 * x_i^2 * (1 - x_i)^2` achieves BOTH
    /// coarse-first corner coercivity `3 * alpha * (1 - H)^2 >= r_min` (sufficient lower bound) AND
    /// fine-first endpoint quadratic residual `2 * alpha * H^2 * (1 - eps)^2 <= res_max`.
    pub smooth_envelope_rescues_both_orientations: bool,
}

/// Exact rational comparison `a <= b` for positive-denominator ratios in `U256`.
const fn ratio_le(a: ExactRatioU128, b: ExactRatioU128) -> bool {
    let lhs = u256_mul_u128_exact(a.num, b.den);
    let rhs = u256_mul_u128_exact(b.num, a.den);
    u256_le(lhs, rhs)
}

/// Exact rational strict comparison `a < b` for positive-denominator ratios in `U256`.
const fn ratio_lt(a: ExactRatioU128, b: ExactRatioU128) -> bool {
    let lhs = u256_mul_u128_exact(a.num, b.den);
    let rhs = u256_mul_u128_exact(b.num, a.den);
    u256_lt(lhs, rhs)
}

const fn ratio_max(a: ExactRatioU128, b: ExactRatioU128) -> ExactRatioU128 {
    if ratio_le(a, b) { b } else { a }
}

const fn ratio_min(a: ExactRatioU128, b: ExactRatioU128) -> ExactRatioU128 {
    if ratio_le(a, b) { a } else { b }
}

/// Compute exact block variance squared-norm ceiling `(L_B^3 + 2 Q_B) / (L_B^3 - Q_B)` for a
/// 2-cell or 3-cell block (`len in {2, 3}`, positive widths `<= MAX_BLOCK_TRANSFER_WIDTH`).
const fn block_c_sq_2(h0: u64, h1: u64) -> ExactRatioU128 {
    let a = h0 as u128;
    let b = h1 as u128;
    let l = a + b;
    let l3 = l * l * l;
    let q = a * a * a + b * b * b;
    ExactRatioU128 {
        num: l3 + 2 * q,
        den: l3 - q,
    }
}

const fn block_c_sq_3(h0: u64, h1: u64, h2: u64) -> ExactRatioU128 {
    let a = h0 as u128;
    let b = h1 as u128;
    let c = h2 as u128;
    let l = a + b + c;
    let l3 = l * l * l;
    let q = a * a * a + b * b * b + c * c * c;
    ExactRatioU128 {
        num: l3 + 2 * q,
        den: l3 - q,
    }
}

/// Audit a 1D positive integer cell-width array (`2 <= widths.len() <= MAX_BLOCK_TRANSFER_CELLS`,
/// `1 <= widths[k] <= MAX_BLOCK_TRANSFER_WIDTH`) for the deterministic pair/terminal-triple
/// signed transfer norm bound, the exact optimal `{2, 3}`-block DP norm bound, the adjacent-ratio
/// bound `rho + 1 / rho`, and the global all-vertex dense lower bound `(L^3 + 2 Q) / (L^3 - Q)`,
/// comparing against `target_c_sq = target_num / target_den`.
///
/// See [`crate::certs::shock_stokes_spline::stretched_shock_spline::audit_stretched_block_transfer`] for full caller
/// premises.
pub fn audit_stretched_block_transfer(
    widths: &[u64],
    target_num: u64,
    target_den: u64,
) -> Result<StretchedBlockTransferAudit, StretchedShockSplineReject> {
    let n = widths.len();
    if !(2..=MAX_BLOCK_TRANSFER_CELLS).contains(&n)
        || target_num == 0
        || target_den == 0
        || target_num > MAX_TRANSFER_TARGET_PARAM
        || target_den > MAX_TRANSFER_TARGET_PARAM
    {
        return Err(StretchedShockSplineReject::Domain);
    }

    let mut total_l = 0_u128;
    let mut total_q = 0_u128;
    let mut i = 0_usize;
    while i < n {
        let w = widths[i];
        if w == 0 || w > MAX_BLOCK_TRANSFER_WIDTH {
            return Err(StretchedShockSplineReject::Domain);
        }
        let wu = w as u128;
        total_l += wu;
        total_q += wu * wu * wu;
        i += 1;
    }

    // Global all-vertex dense affine lower bound: (L^3 + 2 Q) / (L^3 - Q).
    // Max L <= 32 * 1024 = 32768 => L^3 <= 3.52e13 << u128::MAX.
    let l3 = total_l * total_l * total_l;
    let global_dense_c_sq_lower = ExactRatioU128 {
        num: l3 + 2 * total_q,
        den: l3 - total_q,
    };

    // Adjacent ratio rho = max_k max(h_{k+1}/h_k, h_k/h_{k+1}) and rho + 1/rho = (p^2 + q^2)/(p*q).
    let mut rho_num = 1_u128;
    let mut rho_den = 1_u128;
    let mut k = 0_usize;
    while k + 1 < n {
        let a = widths[k] as u128;
        let b = widths[k + 1] as u128;
        let (hi, lo) = if a >= b { (a, b) } else { (b, a) };
        if hi * rho_den > rho_num * lo {
            rho_num = hi;
            rho_den = lo;
        }
        k += 1;
    }
    let adjacent_ratio_c_sq_upper = ExactRatioU128 {
        num: rho_num * rho_num + rho_den * rho_den,
        den: rho_num * rho_den,
    };

    // 1. deterministic pair / terminal-triple partition.
    let mut det_max = ExactRatioU128 { num: 0, den: 1 };
    let mut start = 0_usize;
    while start < n {
        let rem = n - start;
        let c_sq = if rem == 3 {
            let v = block_c_sq_3(widths[start], widths[start + 1], widths[start + 2]);
            start += 3;
            v
        } else {
            let v = block_c_sq_2(widths[start], widths[start + 1]);
            start += 2;
            v
        };
        det_max = ratio_max(det_max, c_sq);
    }

    // 2. exact O(n) DP over all partitions of [0..n) into blocks of size 2 or 3.
    // dp[m] = optimal max block C_B^2 on prefix widths[0..m], with dp_valid[m] marking reachability.
    let mut dp = [ExactRatioU128 { num: 0, den: 1 }; MAX_BLOCK_TRANSFER_CELLS + 1];
    let mut dp_valid = [false; MAX_BLOCK_TRANSFER_CELLS + 1];
    dp_valid[0] = true;

    let mut m = 2_usize;
    while m <= n {
        let mut has_best = false;
        let mut best = ExactRatioU128 { num: 0, den: 1 };

        if dp_valid[m - 2] {
            let c2 = block_c_sq_2(widths[m - 2], widths[m - 1]);
            let cand = if m == 2 { c2 } else { ratio_max(dp[m - 2], c2) };
            best = cand;
            has_best = true;
        }
        if m >= 3 && dp_valid[m - 3] {
            let c3 = block_c_sq_3(widths[m - 3], widths[m - 2], widths[m - 1]);
            let cand = if m == 3 { c3 } else { ratio_max(dp[m - 3], c3) };
            if has_best {
                best = ratio_min(best, cand);
            } else {
                best = cand;
                has_best = true;
            }
        }

        if has_best {
            dp[m] = best;
            dp_valid[m] = true;
        }
        m += 1;
    }

    let opt_dp = dp[n];
    let target = ExactRatioU128 {
        num: target_num as u128,
        den: target_den as u128,
    };

    Ok(StretchedBlockTransferAudit {
        deterministic_c_sq_upper: det_max,
        optimal_dp_c_sq_upper: opt_dp,
        adjacent_ratio_c_sq_upper,
        global_dense_c_sq_lower,
        deterministic_meets_target: ratio_le(det_max, target),
        optimal_dp_meets_target: ratio_le(opt_dp, target),
        dp_strictly_improves_deterministic: ratio_lt(opt_dp, det_max),
    })
}

const fn valid_pos_noslip(num: u64, den: u64) -> bool {
    num >= 1 && den >= 1 && num <= MAX_NOSLIP_PARAM && den <= MAX_NOSLIP_PARAM
}

/// Verify the strong-no-slip MAC corner obstruction and the symmetric local-weight
/// Pareto impossibility vs global smooth-envelope rescue in exact `U256` arithmetic.
///
/// See [`crate::certs::shock_stokes_spline::stretched_shock_spline::verify_noslip_corner_and_envelope_pareto`] for full
/// caller premises.
pub fn verify_noslip_corner_and_envelope_pareto(
    params: NoslipCornerParetoParams,
) -> Result<NoslipCornerParetoSummary, StretchedShockSplineReject> {
    if !valid_pos_noslip(params.coarse_h_num, params.coarse_h_den)
        || !valid_pos_noslip(params.fine_eps_num, params.fine_eps_den)
        || !valid_pos_noslip(params.mac_ub_num, params.mac_ub_den)
        || !valid_pos_noslip(params.r_min_num, params.r_min_den)
        || !valid_pos_noslip(params.res_max_num, params.res_max_den)
        || !valid_pos_noslip(params.env_alpha_num, params.env_alpha_den)
    {
        return Err(StretchedShockSplineReject::Domain);
    }

    let hn = params.coarse_h_num as u128;
    let hd = params.coarse_h_den as u128;
    let en = params.fine_eps_num as u128;
    let ed = params.fine_eps_den as u128;

    // Require 0 < eps <= H < 1 and eps + H <= 1 (valid unit-cube boundary pair).
    if hn >= hd || en * hd > hn * ed || en * hd + hn * ed > hd * ed {
        return Err(StretchedShockSplineReject::Domain);
    }

    let h3_n = hn * hn * hn;
    let h3_d = hd * hd * hd;
    let e3_n = en * en * en;
    let e3_d = ed * ed * ed;
    let sum_he_n = hn * ed + en * hd; // (H + eps) * hd * ed

    // 1. MAC corner upper bound:
    //    3 * eps / (2 * (eps + H) * (1 - eps^3)) <= mac_ub_num / mac_ub_den
    //    Wait: 3 * (en/ed) / (2 * (sum_he_n / (hd*ed)) * ((e3_d - e3_n)/e3_d))
    //        = 3 * en * hd * e3_d / (2 * sum_he_n * (e3_d - e3_n)).
    let mac_lhs = u256_mul_u128_exact(3 * en * hd * (params.mac_ub_den as u128), e3_d);
    let mac_rhs = u256_mul_u128_exact(2 * sum_he_n * (params.mac_ub_num as u128), e3_d - e3_n);
    let mac_corner_upper_certified = u256_le(mac_lhs, mac_rhs);

    // 2. universal symmetric-weight Pareto impossibility:
    //    For ANY symmetric local weight sigma(a, b) = sigma(b, a) > 0,
    //    Res_0(eps, H) / R_corner(H, eps) = H^3 * (H + eps) * (1 - H^3 / 8) / (3 * eps^2).
    //    Thus R_corner >= r_min AND Res_0 <= res_max is IMPOSSIBLE whenever
    //    H^3 * (H + eps) * (8 - H^3) / (24 * eps^2) > res_max / r_min.
    //    Over cleared denominators:
    //    H^3 * (H + eps) * (1 - H^3 / 8) / (3 * eps^2)
    //      = (h3_n / h3_d) * (sum_he_n / (hd * ed)) * ((8*h3_d - h3_n) / (8*h3_d)) / (3 * en^2 / ed^2)
    //      = h3_n * sum_he_n * (8*h3_d - h3_n) * ed / (24 * h3_d * h3_d * hd * en^2).
    //    Compare strictly > (res_max_num / res_max_den) * (r_min_den / r_min_num):
    //      LHS = h3_n * sum_he_n * (8*h3_d - h3_n) * ed * res_max_den * r_min_num
    //      RHS = 24 * h3_d^2 * hd * en^2 * res_max_num * r_min_den.
    //    Check max magnitude: h3_n <= 10^12, sum_he_n <= 2e8, 8*h3_d <= 8e12, ed <= 10^4,
    //    res_max_den <= 10^4, r_min_num <= 10^4 => product <= 1.6e45 << U256::MAX (1.15e77)!
    let p_l1 = h3_n * sum_he_n; // <= 2e20
    let p_l2 = (8 * h3_d - h3_n) * ed; // <= 8e16
    let p_l3 = (params.res_max_den as u128) * (params.r_min_num as u128); // <= 1e8
    let pareto_lhs_a = u256_mul_u128_exact(p_l1, p_l2);
    let Some(pareto_lhs) = crate::exact_limbs::u256_mul_u128(pareto_lhs_a, p_l3) else {
        return Err(StretchedShockSplineReject::Overflow);
    };

    let p_r1 = 24 * h3_d * hd; // <= 2.4e17
    let p_r2 = h3_d * (en * en); // <= 1e20
    let p_r3 = (params.res_max_num as u128) * (params.r_min_den as u128); // <= 1e8
    let pareto_rhs_a = u256_mul_u128_exact(p_r1, p_r2);
    let Some(pareto_rhs) = crate::exact_limbs::u256_mul_u128(pareto_rhs_a, p_r3) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let symmetric_local_weight_refuted = u256_lt(pareto_rhs, pareto_lhs);

    // 3. global smooth-envelope rescue M_i = alpha * H^2 * x_i^2 * (1 - x_i)^2:
    //    (a) Coarse-first corner lower bound: 3 * alpha * (1 - H)^2 >= r_min
    //        <==> 3 * env_alpha_num * (hd - hn)^2 * r_min_den >= r_min_num * env_alpha_den * hd^2.
    //    (b) Fine-first endpoint quadratic residual: 2 * alpha * H^2 * (1 - eps)^2 <= res_max
    //        <==> 2 * env_alpha_num * hn^2 * (ed - en)^2 * res_max_den <= res_max_num * env_alpha_den * hd^2 * ed^2.
    let an = params.env_alpha_num as u128;
    let ad = params.env_alpha_den as u128;
    let one_m_h = hd - hn;
    let one_m_e = ed - en;

    let env_c_lhs = u256_mul_u128_exact(3 * an * (params.r_min_den as u128), one_m_h * one_m_h);
    let env_c_rhs = u256_mul_u128_exact(ad * (params.r_min_num as u128), hd * hd);
    let env_coarse_ok = u256_le(env_c_rhs, env_c_lhs);

    let env_f_lhs = u256_mul_u128_exact(
        2 * an * (hn * hn),
        (one_m_e * one_m_e) * (params.res_max_den as u128),
    );
    let env_f_rhs = u256_mul_u128_exact(ad * (params.res_max_num as u128), (hd * hd) * (ed * ed));
    let env_fine_ok = u256_le(env_f_lhs, env_f_rhs);

    Ok(NoslipCornerParetoSummary {
        mac_corner_upper_certified,
        symmetric_local_weight_refuted,
        smooth_envelope_rescues_both_orientations: env_coarse_ok && env_fine_ok,
    })
}
