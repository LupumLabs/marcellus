//! Anisotropic `Q_4` moment-map layer-lift bounds, two-stage Fortin assembly (`3/118`),
//! 5-cell hanging-face Hadamard eigenvalue cap (`268`), and independent-width anisotropic corner
//! scaling (`cornerUpper4(ex, ey)`) distinguishing isotropic `O(eps)` collapse from parabolic
//! Hartmann-Shercliff breakdown (`> 25/3`).
//!
//! `core`-only, zero heap allocations, loop-free, zero closures, zero `?`, zero floats, and zero
//! integer division.

use super::{FiniteBandKypStokesBoxReject, in_range_u64};

/// Inclusive rational numerator/denominator cap (`10_000`) for Stokes layer and hanging-face params.
pub const MAX_STOKES_PARAM: u64 = 10_000;

/// Inclusive denominator cap (`256`) for independent corner widths `ex, ey in (0, 1/2]` so every
/// exact cleared 8th-degree rational product fits comfortably inside `u128`.
pub const MAX_CORNER_DEN: u64 = 256;

/// Parameters for [`verify_stokes_layer_hanging_and_corner`](super::super::verify_stokes_layer_hanging_and_corner).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StokesLayerCornerParams {
    /// Numerator of claimed 1D `Q_4` mass-to-Legendre bound `m_bound = m_num / m_den` (`5/3` sharp).
    pub m_num: u64,
    /// Denominator of `m_bound` (`1..=10_000`).
    pub m_den: u64,
    /// Numerator of claimed 1D `Q_4` stiffness-to-Legendre bound `d_bound = d_num / d_den`
    /// (`171` smallest integer bound; exact threshold `90 + sqrt(6420)`).
    pub d_num: u64,
    /// Denominator of `d_bound` (`1..=10_000`).
    pub d_den: u64,
    /// Numerator of local bubble energy bound `C_b = bubble_num / bubble_den` (`8/3` canonical).
    pub bubble_num: u64,
    /// Denominator of `C_b` (`1..=10_000`).
    pub bubble_den: u64,
    /// Numerator of transverse layer-lift bound `C_1 = layer_num / layer_den` (`10` canonical).
    pub layer_num: u64,
    /// Denominator of `C_1` (`1..=10_000`).
    pub layer_den: u64,
    /// Numerator of target normalized pairing floor `min_beta = min_beta_num / min_beta_den` (`3/118`).
    pub min_beta_num: u64,
    /// Denominator of `min_beta` (`1..=10_000`).
    pub min_beta_den: u64,
    /// Claimed integer eigenvalue ceiling for the 5-cell hanging-face tensor energy `E <= cap * I_4` (`268`).
    pub hanging_eig_cap: u64,
    /// Numerator of corner x-layer width `ex = ex_num / ex_den in (0, 1/2]`.
    pub ex_num: u64,
    /// Denominator of `ex` (`2..=256`, with `2 * ex_num <= ex_den`).
    pub ex_den: u64,
    /// Numerator of corner y-layer width `ey = ey_num / ey_den in (0, 1/2]`.
    pub ey_num: u64,
    /// Denominator of `ey` (`2..=256`, with `2 * ey_num <= ey_den`).
    pub ey_den: u64,
    /// Numerator of caller-supplied upper cap `corner_cap = corner_cap_num / corner_cap_den` on `cornerUpper4(ex, ey)`.
    pub corner_cap_num: u64,
    /// Denominator of `corner_cap` (`1..=10_000`).
    pub corner_cap_den: u64,
}

/// Exact audit returned by [`verify_stokes_layer_hanging_and_corner`](super::super::verify_stokes_layer_hanging_and_corner).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StokesLayerCornerAudit {
    /// `true` iff `m_bound * N - M >= 0` on the exact `Q_4` moment-map `3 x 3` Gram matrices.
    pub moment_mass_psd: bool,
    /// `true` iff `d_bound * N - D >= 0` on the exact `Q_4` moment-map `3 x 3` Gram matrices.
    pub moment_stiffness_psd: bool,
    /// `true` iff both `moment_mass_psd` and `moment_stiffness_psd` hold and
    /// `m_bound^2 + (1/3) * d_bound * m_bound <= layer^2`.
    pub layer_energy_ceiling_certified: bool,
    /// `true` iff the arithmetic assembly inequality `C_b + C_1 * (1 + C_b) <= 1 / min_beta` holds
    /// on the caller-supplied constants (does not by itself verify the underlying Fortin pairing).
    pub two_stage_fortin_bound_met: bool,
    /// `true` iff `hanging_eig_cap` bounds all 4 Hadamard eigenvalues `{1872/25, 29696/175, 65536/245}`.
    pub hanging_face_hadamard_capped: bool,
    /// `true` iff `cornerUpper4(ex, ey) <= corner_cap_num / corner_cap_den`.
    pub corner_within_cap: bool,
    /// `true` iff the scalar inequality `cornerUpper4(ex, ey) > 25 / 3` holds strictly.
    /// The parabolic Hartmann-Shercliff curve `(ex, ey) = (eps^2, eps)` is one sufficient family
    /// satisfying this inequality for all `eps in (0, 1/2]`; large isotropic widths such as
    /// `ex = ey = 1/2` (`cornerUpper4 = 200/9`) also satisfy it.
    pub corner_exceeds_parabolic_floor: bool,
}

fn stokes_corner_domain_ok(p: &StokesLayerCornerParams) -> bool {
    if !in_range_u64(p.m_num, 1, MAX_STOKES_PARAM) || !in_range_u64(p.m_den, 1, MAX_STOKES_PARAM) {
        return false;
    }
    if !in_range_u64(p.d_num, 1, MAX_STOKES_PARAM) || !in_range_u64(p.d_den, 1, MAX_STOKES_PARAM) {
        return false;
    }
    if !in_range_u64(p.bubble_num, 1, MAX_STOKES_PARAM)
        || !in_range_u64(p.bubble_den, 1, MAX_STOKES_PARAM)
    {
        return false;
    }
    if !in_range_u64(p.layer_num, 1, MAX_STOKES_PARAM)
        || !in_range_u64(p.layer_den, 1, MAX_STOKES_PARAM)
    {
        return false;
    }
    if !in_range_u64(p.min_beta_num, 1, MAX_STOKES_PARAM)
        || !in_range_u64(p.min_beta_den, 1, MAX_STOKES_PARAM)
    {
        return false;
    }
    if !in_range_u64(p.hanging_eig_cap, 1, MAX_STOKES_PARAM) {
        return false;
    }
    if !in_range_u64(p.ex_den, 2, MAX_CORNER_DEN) || !in_range_u64(p.ey_den, 2, MAX_CORNER_DEN) {
        return false;
    }
    if p.ex_num == 0 || 2 * (p.ex_num as u128) > (p.ex_den as u128) {
        return false;
    }
    if p.ey_num == 0 || 2 * (p.ey_num as u128) > (p.ey_den as u128) {
        return false;
    }
    if !in_range_u64(p.corner_cap_num, 1, MAX_STOKES_PARAM)
        || !in_range_u64(p.corner_cap_den, 1, MAX_STOKES_PARAM)
    {
        return false;
    }
    true
}

fn check_moment_mass_psd(m_num: u64, m_den: u64) -> bool {
    // 315 * N = diag(315, 105, 63)
    // 315 * M = [[350, 0, 35], [0, 150, 0], [35, 0, 98]]
    // Check 315 * (m_num * N - m_den * M) >= 0:
    //   a00 = 315 * mn - 350 * md >= 0
    //   a11 = 105 * mn - 150 * md >= 0
    //   a22 =  63 * mn -  98 * md >= 0
    //   a00 * a22 - (35 * md)^2 >= 0
    let mn = m_num as i128;
    let md = m_den as i128;
    let a00 = 315 * mn - 350 * md;
    let a11 = 105 * mn - 150 * md;
    let a22 = 63 * mn - 98 * md;
    let a02 = 35 * md;
    if a00 < 0 || a11 < 0 || a22 < 0 {
        return false;
    }
    a00 * a22 >= a02 * a02
}

fn check_moment_stiffness_psd(d_num: u64, d_den: u64) -> bool {
    // 15 * N = diag(15, 5, 3)
    // 15 * D = [[600, 0, 420], [0, 300, 0], [420, 0, 420]]
    // Check 15 * (d_num * N - d_den * D) >= 0:
    let dn = d_num as i128;
    let dd = d_den as i128;
    let a00 = 15 * dn - 600 * dd;
    let a11 = 5 * dn - 300 * dd;
    let a22 = 3 * dn - 420 * dd;
    let a02 = 420 * dd;
    if a00 < 0 || a11 < 0 || a22 < 0 {
        return false;
    }
    a00 * a22 >= a02 * a02
}

fn check_layer_energy_ceiling(
    mass_ok: bool,
    stiff_ok: bool,
    m_num: u64,
    m_den: u64,
    d_num: u64,
    d_den: u64,
    layer_num: u64,
    layer_den: u64,
) -> bool {
    if !mass_ok || !stiff_ok {
        return false;
    }
    // Check (m_num / m_den)^2 + (1/3) * (d_num / d_den) * (m_num / m_den) <= (layer_num / layer_den)^2
    // Cleared by 3 * m_den^2 * d_den * layer_den^2:
    let mn = m_num as u128;
    let md = m_den as u128;
    let dn = d_num as u128;
    let dd = d_den as u128;
    let ln = layer_num as u128;
    let ld = layer_den as u128;
    let lhs = (3 * mn * mn * dd + dn * mn * md) * ld * ld;
    let rhs = 3 * md * md * dd * ln * ln;
    lhs <= rhs
}

fn check_two_stage_fortin(
    bubble_num: u64,
    bubble_den: u64,
    layer_num: u64,
    layer_den: u64,
    min_beta_num: u64,
    min_beta_den: u64,
) -> bool {
    // Check C_b + C_1 * (1 + C_b) <= 1 / min_beta:
    let bn = bubble_num as u128;
    let bd = bubble_den as u128;
    let ln = layer_num as u128;
    let ld = layer_den as u128;
    let mn = min_beta_num as u128;
    let md = min_beta_den as u128;
    let lhs = (bn * ld + ln * (bd + bn)) * mn;
    let rhs = bd * ld * md;
    lhs <= rhs
}

fn check_hanging_face_cap(cap: u64) -> bool {
    let c = cap as u128;
    25 * c >= 1_872 && 175 * c >= 29_696 && 245 * c >= 65_536
}

fn corner_upper4_rational(ex_num: u64, ex_den: u64, ey_num: u64, ey_den: u64) -> (u128, u128) {
    let xn = ex_num as u128;
    let xd = ex_den as u128;
    let yn = ey_num as u128;
    let yd = ey_den as u128;
    let xd2 = xd * xd;
    let xd4 = xd2 * xd2;
    let yd2 = yd * yd;
    let yd4 = yd2 * yd2;
    let ox = xd - xn;
    let oy = yd - yn;
    let num = 25 * (yn * yn * yn * xd4 * oy + xn * xn * xn * yd4 * ox);
    let den = 3 * xd * yd * xn * yn * ox * oy * (xd * yd - xn * yn);
    (num, den)
}

/// Verify the `Q_4` moment-map Gram matrix bounds, two-stage Fortin assembly (`3/118`), 5-cell
/// hanging-face Hadamard eigenvalue cap (`268`), and independent-width corner scaling
/// `cornerUpper4(ex, ey)` in exact division-free `u128` / `i128` arithmetic.
pub fn verify_stokes_layer_hanging_and_corner(
    params: StokesLayerCornerParams,
) -> Result<StokesLayerCornerAudit, FiniteBandKypStokesBoxReject> {
    if !stokes_corner_domain_ok(&params) {
        return Err(FiniteBandKypStokesBoxReject::Domain);
    }

    let moment_mass_psd = check_moment_mass_psd(params.m_num, params.m_den);
    let moment_stiffness_psd = check_moment_stiffness_psd(params.d_num, params.d_den);
    let layer_energy_ceiling_certified = check_layer_energy_ceiling(
        moment_mass_psd,
        moment_stiffness_psd,
        params.m_num,
        params.m_den,
        params.d_num,
        params.d_den,
        params.layer_num,
        params.layer_den,
    );
    let two_stage_fortin_bound_met = check_two_stage_fortin(
        params.bubble_num,
        params.bubble_den,
        params.layer_num,
        params.layer_den,
        params.min_beta_num,
        params.min_beta_den,
    );
    let hanging_face_hadamard_capped = check_hanging_face_cap(params.hanging_eig_cap);

    let (corner_num, corner_den) =
        corner_upper4_rational(params.ex_num, params.ex_den, params.ey_num, params.ey_den);
    let corner_within_cap = corner_num * (params.corner_cap_den as u128)
        <= (params.corner_cap_num as u128) * corner_den;
    let corner_exceeds_parabolic_floor = 3 * corner_num > 25 * corner_den;

    Ok(StokesLayerCornerAudit {
        moment_mass_psd,
        moment_stiffness_psd,
        layer_energy_ceiling_certified,
        two_stage_fortin_bound_met,
        hanging_face_hadamard_capped,
        corner_within_cap,
        corner_exceeds_parabolic_floor,
    })
}
