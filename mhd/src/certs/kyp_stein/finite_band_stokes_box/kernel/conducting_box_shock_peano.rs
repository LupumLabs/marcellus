//! Degree-10 conducting-box mask unit-integral & relaxed-cap bracket audit, Peano curvature-distance
//! law (`b^3 <= 36 * N * e_max^2`), and two-temperature shock radii-polynomial threshold extractor.
//!
//! `core`-only, zero heap allocations, loop-free, zero closures, zero `?`, zero floats, and zero
//! integer division.

use super::{FiniteBandKypStokesBoxReject, in_range_u64};

/// Inclusive denominator cap (`100_000`) for symmetric degree-10 conducting-box mask coefficients.
pub const MAX_MASK_COEFF_DEN: u64 = 100_000;

/// Inclusive magnitude cap (`100_000_000`) for symmetric degree-10 mask numerators.
pub const MAX_MASK_COEFF_NUM_ABS: i64 = 100_000_000;

/// Inclusive rational numerator/denominator cap (`100_000`) for relaxed-observable cap bounds.
pub const MAX_BOX_CAP_PARAM: u64 = 100_000;

/// Inclusive rational numerator/denominator cap (`10_000`) for Peano curvature-distance and shock
/// radii-polynomial parameters.
pub const MAX_PEANO_RADII_PARAM: u64 = 10_000;

/// Parameters for [`verify_conducting_box_peano_and_shock_radii`](super::super::verify_conducting_box_peano_and_shock_radii).
///
/// Combines three exact division-free rational checks:
/// 1. **Symmetric Degree-10 Mask Unit Integral & Relaxed Cap Hierarchy**: for a symmetric mask
///    `w(t) = sum_{k=1}^5 (mask_num[k-1] / mask_den) * (t * (1 - t))^k`, checks exact unit integral
///    `int_0^1 w(t) dt == 1` (`4620 a_1 + 924 a_2 + 198 a_3 + 44 a_4 + 10 a_5 == 27720 * mask_den`)
///    and compares caller-supplied relaxed single-cell observable point witness `pt = pt_num / pt_den`
///    and cap `cap = cap_num / cap_den` against `10 < pt <= cap <= 1318/125 < 211/20 < 1323/125`.
/// 2. **Peano Curvature-Distance Law**: for `b = b_num / b_den > 0`, `N = n_num / n_den > 0`
///    satisfying `4 * b <= N` (ensuring valid step `h = sqrt(b / N) <= 1/2`), and `e_max = e_num / e_den`,
///    checks `b^3 <= 36 * N * e_max^2`.
/// 3. **Radii-Polynomial Positive Threshold Extractor**: for `r = r_num / r_den > 0`, common
///    denominator `rad_den >= 1`, nonnegative `(y0, y1, y2, z0, z1, z2)` (over `rad_den`),
///    `L = l_num / l_den in (0, 1]`, and candidate `lam = lam_num / lam_den >= 0`, checks positive
///    base margin `m = (1 - z0) r - z2 r^2 - y0 > 0`, positive denominator `d = y1 + z1 r + y2 > 0`,
///    and `lam <= min(L, m / (4 d))` (guaranteeing strict contraction
///    `(y0 + y1 lam + y2 lam^2) + (z0 + z1 lam - 1) r + z2 r^2 < 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConductingBoxPeanoRadiiParams {
    /// Numerators `[a_1, a_2, a_3, a_4, a_5]` of `w(t) = sum (a_k / mask_den) (t (1 - t))^k`.
    pub mask_num: [i64; 5],
    /// Positive common denominator `mask_den` (`1..=100_000`).
    pub mask_den: u64,
    /// Numerator of caller-supplied relaxed single-cell observable witness `pt = pt_num / pt_den`.
    pub pt_num: u64,
    /// Denominator of `pt` (`1..=100_000`).
    pub pt_den: u64,
    /// Numerator of caller-supplied relaxed single-cell observable cap `cap = cap_num / cap_den`.
    pub cap_num: u64,
    /// Denominator of `cap` (`1..=100_000`).
    pub cap_den: u64,
    /// Numerator of wall second-derivative discrepancy `b = b_num / b_den > 0` (`1..=10_000`).
    pub b_num: u64,
    /// Denominator of `b` (`1..=10_000`).
    pub b_den: u64,
    /// Numerator of fourth-derivative budget `N = n_num / n_den > 0` (`4 * b <= N`).
    pub n_num: u64,
    /// Denominator of `N` (`1..=10_000`).
    pub n_den: u64,
    /// Numerator of derivative distance `e_max = e_num / e_den >= 0` (`0..=10_000`).
    pub e_num: u64,
    /// Denominator of `e_max` (`1..=10_000`).
    pub e_den: u64,
    /// Numerator of radii-polynomial ball radius `r = r_num / r_den > 0` (`1..=10_000`).
    pub r_num: u64,
    /// Denominator of `r` (`1..=10_000`).
    pub r_den: u64,
    /// Shared positive denominator (`1..=10_000`) for `y0, y1, y2, z0, z1, z2`.
    pub rad_den: u64,
    /// Scaled `Y_0 = y0_num / rad_den >= 0` (`0..=10_000`).
    pub y0_num: u64,
    /// Scaled `Y_1 = y1_num / rad_den >= 0` (`0..=10_000`).
    pub y1_num: u64,
    /// Scaled `Y_2 = y2_num / rad_den >= 0` (`0..=10_000`).
    pub y2_num: u64,
    /// Scaled `Z_0 = z0_num / rad_den >= 0` (`0..=10_000`).
    pub z0_num: u64,
    /// Scaled `Z_1 = z1_num / rad_den >= 0` (`0..=10_000`).
    pub z1_num: u64,
    /// Scaled `Z_2 = z2_num / rad_den >= 0` (`0..=10_000`).
    pub z2_num: u64,
    /// Numerator of `L = l_num / l_den in (0, 1]` (`1 <= l_num <= l_den <= 10_000`).
    pub l_num: u64,
    /// Denominator of `L` (`1..=10_000`).
    pub l_den: u64,
    /// Numerator of candidate filter length `lam = lam_num / lam_den >= 0` (`0..=10_000`).
    pub lam_num: u64,
    /// Denominator of `lam` (`1..=10_000`).
    pub lam_den: u64,
}

/// Exact audit returned by [`verify_conducting_box_peano_and_shock_radii`](super::super::verify_conducting_box_peano_and_shock_radii).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConductingBoxPeanoRadiiAudit {
    /// `true` iff `int_0^1 w(t) dt == 1` identically for the symmetric degree-10 mask.
    pub mask_unit_integral_exact: bool,
    /// `true` iff `10 < pt <= cap <= 1318/125` (which strictly beats `211/20` and `1323/125`).
    pub relaxed_cap_below_1318_125: bool,
    /// `true` iff `b^3 <= 36 * N * e_max^2` (consistent with the Peano curvature-distance lower bound).
    pub peano_curvature_distance_consistent: bool,
    /// `true` iff `m > 0`, `d > 0`, `lam <= L`, and `4 * d * lam <= m`. This establishes scalar
    /// negativity of the radii polynomial `(Y_0 + Y_1 lam + Y_2 lam^2) + (Z_0 + Z_1 lam + Z_2 r - 1) r < 0`
    /// at `lam`; deducing contraction of a target Newton-like map `T` additionally requires the
    /// caller to verify that `Y_0 + Y_1 lam + Y_2 lam^2` bounds the center defect and
    /// `Z_0 + Z_1 lam + Z_2 r` bounds the Lipschitz constant of `T` on the entire closed ball of
    /// radius `r`.
    pub shock_radii_contraction_certified: bool,
}

fn in_mask_num_cap(x: i64) -> bool {
    x >= -MAX_MASK_COEFF_NUM_ABS && x <= MAX_MASK_COEFF_NUM_ABS
}

fn box_peano_radii_domain_ok(p: &ConductingBoxPeanoRadiiParams) -> bool {
    if !in_range_u64(p.mask_den, 1, MAX_MASK_COEFF_DEN) {
        return false;
    }
    if !in_mask_num_cap(p.mask_num[0])
        || !in_mask_num_cap(p.mask_num[1])
        || !in_mask_num_cap(p.mask_num[2])
        || !in_mask_num_cap(p.mask_num[3])
        || !in_mask_num_cap(p.mask_num[4])
    {
        return false;
    }
    if !in_range_u64(p.pt_num, 1, MAX_BOX_CAP_PARAM)
        || !in_range_u64(p.pt_den, 1, MAX_BOX_CAP_PARAM)
        || !in_range_u64(p.cap_num, 1, MAX_BOX_CAP_PARAM)
        || !in_range_u64(p.cap_den, 1, MAX_BOX_CAP_PARAM)
    {
        return false;
    }
    if !in_range_u64(p.b_num, 1, MAX_PEANO_RADII_PARAM)
        || !in_range_u64(p.b_den, 1, MAX_PEANO_RADII_PARAM)
        || !in_range_u64(p.n_num, 1, MAX_PEANO_RADII_PARAM)
        || !in_range_u64(p.n_den, 1, MAX_PEANO_RADII_PARAM)
        || p.e_num > MAX_PEANO_RADII_PARAM
        || !in_range_u64(p.e_den, 1, MAX_PEANO_RADII_PARAM)
    {
        return false;
    }
    // Require 4 * b <= N so step h = sqrt(b / N) <= 1/2 is valid on [0, 1].
    if 4 * (p.b_num as u128) * (p.n_den as u128) > (p.n_num as u128) * (p.b_den as u128) {
        return false;
    }
    if !in_range_u64(p.r_num, 1, MAX_PEANO_RADII_PARAM)
        || !in_range_u64(p.r_den, 1, MAX_PEANO_RADII_PARAM)
        || !in_range_u64(p.rad_den, 1, MAX_PEANO_RADII_PARAM)
        || p.y0_num > MAX_PEANO_RADII_PARAM
        || p.y1_num > MAX_PEANO_RADII_PARAM
        || p.y2_num > MAX_PEANO_RADII_PARAM
        || p.z0_num > MAX_PEANO_RADII_PARAM
        || p.z1_num > MAX_PEANO_RADII_PARAM
        || p.z2_num > MAX_PEANO_RADII_PARAM
    {
        return false;
    }
    if !in_range_u64(p.l_den, 1, MAX_PEANO_RADII_PARAM)
        || p.l_num == 0
        || p.l_num > p.l_den
        || p.lam_num > MAX_PEANO_RADII_PARAM
        || !in_range_u64(p.lam_den, 1, MAX_PEANO_RADII_PARAM)
    {
        return false;
    }
    true
}

fn check_mask_unit_integral(mask_num: &[i64; 5], mask_den: u64) -> bool {
    let lhs = 4_620_i128 * (mask_num[0] as i128)
        + 924_i128 * (mask_num[1] as i128)
        + 198_i128 * (mask_num[2] as i128)
        + 44_i128 * (mask_num[3] as i128)
        + 10_i128 * (mask_num[4] as i128);
    let rhs = 27_720_i128 * (mask_den as i128);
    lhs == rhs
}

fn check_relaxed_cap_hierarchy(pt_num: u64, pt_den: u64, cap_num: u64, cap_den: u64) -> bool {
    let pn = pt_num as u128;
    let pd = pt_den as u128;
    let cn = cap_num as u128;
    let cd = cap_den as u128;
    pn > 10 * pd && pn * cd <= cn * pd && 125 * cn <= 1_318 * cd
}

fn check_peano_curvature_distance(
    b_num: u64,
    b_den: u64,
    n_num: u64,
    n_den: u64,
    e_num: u64,
    e_den: u64,
) -> bool {
    let bn = b_num as u128;
    let bd = b_den as u128;
    let nn = n_num as u128;
    let nd = n_den as u128;
    let en = e_num as u128;
    let ed = e_den as u128;
    let lhs = bn * bn * bn * nd * ed * ed;
    let rhs = 36 * nn * en * en * bd * bd * bd;
    lhs <= rhs
}

fn check_shock_radii_threshold(p: &ConductingBoxPeanoRadiiParams) -> bool {
    let rn = p.r_num as i128;
    let rd = p.r_den as i128;
    let d_rad = p.rad_den as i128;
    let y0 = p.y0_num as i128;
    let y1 = p.y1_num as i128;
    let y2 = p.y2_num as i128;
    let z0 = p.z0_num as i128;
    let z1 = p.z1_num as i128;
    let z2 = p.z2_num as i128;
    let ln = p.l_num as i128;
    let ld = p.l_den as i128;
    let lam_n = p.lam_num as i128;
    let lam_d = p.lam_den as i128;

    // m = ((d_rad - z0) * rn * rd - z2 * rn^2 - y0 * rd^2) / (d_rad * rd^2)
    let m_num = (d_rad - z0) * rn * rd - z2 * rn * rn - y0 * rd * rd;
    if m_num <= 0 {
        return false;
    }
    // denom = ((y1 + y2) * rd + z1 * rn) / (d_rad * rd)
    let d_num = (y1 + y2) * rd + z1 * rn;
    if d_num <= 0 {
        return false;
    }
    // Check lam <= L and 4 * denom * lam <= m:
    if lam_n * ld > ln * lam_d {
        return false;
    }
    // 4 * (d_num / (d_rad * rd)) * (lam_n / lam_d) <= m_num / (d_rad * rd^2)
    // <=> 4 * d_num * rd * lam_n <= m_num * lam_d
    4 * d_num * rd * lam_n <= m_num * lam_d
}

/// Verify the degree-10 conducting-box mask unit-integral identity, relaxed-observable cap bracket
/// (`10 < pt <= cap <= 1318/125`), Peano curvature-distance inequality (`b^3 <= 36 * N * e_max^2`),
/// and two-temperature shock radii-polynomial contraction threshold (`lam <= min(L, m / (4 d))`).
pub fn verify_conducting_box_peano_and_shock_radii(
    params: ConductingBoxPeanoRadiiParams,
) -> Result<ConductingBoxPeanoRadiiAudit, FiniteBandKypStokesBoxReject> {
    if !box_peano_radii_domain_ok(&params) {
        return Err(FiniteBandKypStokesBoxReject::Domain);
    }

    let mask_unit_integral_exact = check_mask_unit_integral(&params.mask_num, params.mask_den);
    let relaxed_cap_below_1318_125 =
        check_relaxed_cap_hierarchy(params.pt_num, params.pt_den, params.cap_num, params.cap_den);
    let peano_curvature_distance_consistent = check_peano_curvature_distance(
        params.b_num,
        params.b_den,
        params.n_num,
        params.n_den,
        params.e_num,
        params.e_den,
    );
    let shock_radii_contraction_certified = check_shock_radii_threshold(&params);

    Ok(ConductingBoxPeanoRadiiAudit {
        mask_unit_integral_exact,
        relaxed_cap_below_1318_125,
        peano_curvature_distance_consistent,
        shock_radii_contraction_certified,
    })
}
