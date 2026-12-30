//! Finite-band gyroscopic KYP dual-barrier oracle and lifted `6 x 6` linear dual verifier.
//!
//! `core`-only, zero heap allocations, loop-free, zero closures, zero `?`, zero floats, and zero
//! integer division.

use super::{FiniteBandKypStokesBoxReject, in_range_u64};

/// Inclusive rational numerator/denominator cap (`10_000`) for finite-band KYP verification.
pub const MAX_KYP_BAND_PARAM: u64 = 10_000;

/// Parameters for [`verify_finite_band_kyp_barrier_and_dual`](super::super::verify_finite_band_kyp_barrier_and_dual).
///
/// Audits two complementary exact rational finite-band gyroscopic KYP certificates on the
/// canonical `6 x 6` block `gyroKypBlock6(1, 1, c1, c2, g, omega, 2, 1/2, 0, -1, t)`:
/// 1. Given a positive lower band frequency `W = w_num / w_den` (`1 <= w_num, w_den <= 10_000`)
///    and a frequency ratio `rho = rho_num / rho_den` in `(1, 7/5)` (`rho_den < rho_num` and
///    `5 * rho_num < 7 * rho_den`), compares `64 * W^2 * rho * (7 - 5 * rho)` against the exact
///    dual-barrier constant `147`, and checks the onset condition `W^2 > 147 / 128`.
/// 2. Given a positive rational dual parameter `h = h_num / h_den` obeying `27 * h^2 < 2`
///    (`27 * h_num^2 < 2 * h_den^2`) and a target objective `t = t_num / t_den`, computes the
///    exact rational lifted-dual curve endpoints `W(h) = (5 + 27 h^2) / (24 h)`,
///    `V(h) = 7 / (24 h)`, strictly positive multiplier `lambda(h) = (5 - 27 h^2) / 7`,
///    strictly positive objective coefficient `gamma(h) = (11 - 9 h^2)(13 + 27 h^2) / 28`,
///    and certifies whether `t < 4 / 3` (which refutes simultaneous endpoint PSD at `W(h)` and
///    `V(h)` for every real `(c1, c2, g)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiniteBandKypParams {
    /// Positive numerator of lower band frequency `W = w_num / w_den` (`1..=10_000`).
    pub w_num: u64,
    /// Positive denominator of `W` (`1..=10_000`).
    pub w_den: u64,
    /// Numerator of frequency ratio `rho = rho_num / rho_den` in `(1, 7/5)` (`1..=10_000`).
    pub rho_num: u64,
    /// Denominator of `rho` (`1..=10_000`).
    pub rho_den: u64,
    /// Positive numerator of lifted-dual parameter `h = h_num / h_den` (`27 h^2 < 2`).
    pub h_num: u64,
    /// Positive denominator of `h` (`1..=10_000`).
    pub h_den: u64,
    /// Positive numerator of objective `t = t_num / t_den` (`1..=10_000`).
    pub t_num: u64,
    /// Positive denominator of `t` (`1..=10_000`).
    pub t_den: u64,
}

/// Exact audit returned by [`verify_finite_band_kyp_barrier_and_dual`](super::super::verify_finite_band_kyp_barrier_and_dual).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiniteBandKypAudit {
    /// `true` iff `64 * W^2 * rho * (7 - 5 * rho) > 147` strictly (strictly above the dual barrier).
    pub strictly_beats_dual_barrier: bool,
    /// `true` iff `W^2 > 147 / 128` strictly (beyond the onset frequency threshold).
    pub onset_w_beats_threshold: bool,
    /// `true` iff `t < 4 / 3` strictly, so the lifted `6 x 6` linear dual at `h` refutes
    /// simultaneous endpoint PSD at `(W(h), V(h))` for every `(c1, c2, g)`.
    pub objective_refuted_by_lifted_dual: bool,
    /// Exact numerator of `W(h) = (5 * h_den^2 + 27 * h_num^2) / (24 * h_num * h_den)`.
    pub w_curve_num: u128,
    /// Exact denominator of `W(h)` (`24 * h_num * h_den`).
    pub w_curve_den: u128,
    /// Exact numerator of `V(h) = (7 * h_den) / (24 * h_num)`.
    pub v_curve_num: u128,
    /// Exact denominator of `V(h)` (`24 * h_num`).
    pub v_curve_den: u128,
    /// Exact positive numerator of `lambda(h) = (5 * h_den^2 - 27 * h_num^2) / (7 * h_den^2)`.
    pub lambda_num: u128,
    /// Exact positive denominator of `lambda(h)` (`7 * h_den^2`).
    pub lambda_den: u128,
    /// Exact positive numerator of `gamma(h) = (11 h_den^2 - 9 h_num^2)(13 h_den^2 + 27 h_num^2) / (28 h_den^4)`.
    pub gamma_num: u128,
    /// Exact positive denominator of `gamma(h)` (`28 * h_den^4`).
    pub gamma_den: u128,
}

fn kyp_band_domain_ok(p: &FiniteBandKypParams) -> bool {
    if !in_range_u64(p.w_num, 1, MAX_KYP_BAND_PARAM) {
        return false;
    }
    if !in_range_u64(p.w_den, 1, MAX_KYP_BAND_PARAM) {
        return false;
    }
    if !in_range_u64(p.rho_num, 1, MAX_KYP_BAND_PARAM) {
        return false;
    }
    if !in_range_u64(p.rho_den, 1, MAX_KYP_BAND_PARAM) {
        return false;
    }
    if !in_range_u64(p.h_num, 1, MAX_KYP_BAND_PARAM) {
        return false;
    }
    if !in_range_u64(p.h_den, 1, MAX_KYP_BAND_PARAM) {
        return false;
    }
    if !in_range_u64(p.t_num, 1, MAX_KYP_BAND_PARAM) {
        return false;
    }
    if !in_range_u64(p.t_den, 1, MAX_KYP_BAND_PARAM) {
        return false;
    }
    // Require 1 < rho < 7/5.
    if p.rho_num <= p.rho_den {
        return false;
    }
    if 5 * (p.rho_num as u128) >= 7 * (p.rho_den as u128) {
        return false;
    }
    // Require 27 * h^2 < 2.
    let hn = p.h_num as u128;
    let hd = p.h_den as u128;
    27 * hn * hn < 2 * hd * hd
}

/// Verify the finite-band KYP dual-barrier inequality `64 * W^2 * rho * (7 - 5 * rho)` vs. `147`,
/// the onset threshold `128 * W^2 > 147`, and the exact lifted `6 x 6` linear dual parameterization
/// at `h = h_num / h_den` (`27 * h^2 < 2`) in division-free `u128` arithmetic.
pub fn verify_finite_band_kyp_barrier_and_dual(
    params: FiniteBandKypParams,
) -> Result<FiniteBandKypAudit, FiniteBandKypStokesBoxReject> {
    if !kyp_band_domain_ok(&params) {
        return Err(FiniteBandKypStokesBoxReject::Domain);
    }

    let wn = params.w_num as u128;
    let wd = params.w_den as u128;
    let rn = params.rho_num as u128;
    let rd = params.rho_den as u128;
    let hn = params.h_num as u128;
    let hd = params.h_den as u128;
    let tn = params.t_num as u128;
    let td = params.t_den as u128;

    let gap_7_5 = 7 * rd - 5 * rn;
    let lhs_barrier = 64 * wn * wn * rn * gap_7_5;
    let rhs_barrier = 147 * wd * wd * rd * rd;
    let strictly_beats_dual_barrier = lhs_barrier > rhs_barrier;
    let onset_w_beats_threshold = 128 * wn * wn > 147 * wd * wd;
    let objective_refuted_by_lifted_dual = 3 * tn < 4 * td;

    let hn2 = hn * hn;
    let hd2 = hd * hd;
    let w_curve_num = 5 * hd2 + 27 * hn2;
    let w_curve_den = 24 * hn * hd;
    let v_curve_num = 7 * hd;
    let v_curve_den = 24 * hn;
    let lambda_num = 5 * hd2 - 27 * hn2;
    let lambda_den = 7 * hd2;
    let gamma_num = (11 * hd2 - 9 * hn2) * (13 * hd2 + 27 * hn2);
    let gamma_den = 28 * hd2 * hd2;

    Ok(FiniteBandKypAudit {
        strictly_beats_dual_barrier,
        onset_w_beats_threshold,
        objective_refuted_by_lifted_dual,
        w_curve_num,
        w_curve_den,
        v_curve_num,
        v_curve_den,
        lambda_num,
        lambda_den,
        gamma_num,
        gamma_den,
    })
}
