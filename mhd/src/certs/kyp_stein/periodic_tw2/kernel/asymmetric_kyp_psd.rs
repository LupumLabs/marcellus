//! Division-free `U256` all-principal-minor PSD verifier for `d in {3, 4, 6}` (`(B5)`),
//! asymmetric-band `[omega_1, omega_2]` full `6 x 6` gyroscopic KYP verifier, and
//! universal all-finite-`W > 0` KYP impossibility dual checker at `rho_* = 7/5`.
//!
//! `core`-only, zero heap allocations, zero floats, zero division, and Aeneas-ready.

use super::{PeriodicSteinKypTw2Reject, abs_i64_to_u64, in_sym_cap_i64};
use crate::exact_limbs::{
    U256, u256_add, u256_from_u128, u256_is_zero, u256_le, u256_lt, u256_mul_u64,
    u256_mul_u128_exact, u256_sub,
};

/// Maximum entry magnitude allowed in cleared `6 x 6` integer KYP / PSD matrices
/// (`720 * 2_000_000^6 < 2^136 << 2^256`, satisfying `(B5)` with 120 bits of headroom).
pub const MAX_KYP_BAND_ENTRY: i64 = 2_000_000;

/// Maximum rational numerator/denominator for finite-`W` impossibility dual (`1..=10_000`).
pub const MAX_CROSSING_W_PARAM: u64 = 10_000;

/// Sign-magnitude 256-bit integer for exact division-free cofactor determinants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SignedU256 {
    mag: U256,
    neg: bool,
}

const fn s256_zero() -> SignedU256 {
    SignedU256 {
        mag: [0, 0, 0, 0],
        neg: false,
    }
}

const fn s256_from_i64(x: i64) -> SignedU256 {
    SignedU256 {
        mag: [abs_i64_to_u64(x), 0, 0, 0],
        neg: x < 0,
    }
}

const fn s256_is_nonneg(a: SignedU256) -> bool {
    !a.neg || u256_is_zero(a.mag)
}

const fn s256_add(a: SignedU256, b: SignedU256) -> Option<SignedU256> {
    if a.neg == b.neg {
        match u256_add(a.mag, b.mag) {
            Some(sum) => Some(SignedU256 {
                mag: sum,
                neg: if u256_is_zero(sum) { false } else { a.neg },
            }),
            None => None,
        }
    } else if u256_le(b.mag, a.mag) {
        match u256_sub(a.mag, b.mag) {
            Some(diff) => Some(SignedU256 {
                mag: diff,
                neg: if u256_is_zero(diff) { false } else { a.neg },
            }),
            None => None,
        }
    } else {
        match u256_sub(b.mag, a.mag) {
            Some(diff) => Some(SignedU256 {
                mag: diff,
                neg: if u256_is_zero(diff) { false } else { b.neg },
            }),
            None => None,
        }
    }
}

const fn s256_mul_i64(a: SignedU256, b: i64) -> Option<SignedU256> {
    let b_abs = abs_i64_to_u64(b);
    if b_abs == 0 || u256_is_zero(a.mag) {
        return Some(s256_zero());
    }
    match u256_mul_u64(a.mag, b_abs) {
        Some(prod) => Some(SignedU256 {
            mag: prod,
            neg: a.neg != (b < 0),
        }),
        None => None,
    }
}

/// Exact `k x k` determinant (`1 <= k <= 6`) of a submatrix extracted from a `6 x 6` integer
/// matrix using indices `idx[0..k]`, computed in exact division-free `SignedU256`.
fn submatrix_det_s256(mat: &[[i64; 6]; 6], idx: &[usize; 6], k: usize) -> Option<SignedU256> {
    if k == 1 {
        return Some(s256_from_i64(mat[idx[0]][idx[0]]));
    }
    if k == 2 {
        let a = mat[idx[0]][idx[0]] as i128;
        let d = mat[idx[1]][idx[1]] as i128;
        let b = mat[idx[0]][idx[1]] as i128;
        let c = mat[idx[1]][idx[0]] as i128;
        let v = a * d - b * c;
        let mag = if v < 0 { (-v) as u128 } else { v as u128 };
        return Some(SignedU256 {
            mag: u256_from_u128(mag),
            neg: v < 0,
        });
    }
    if k == 3 {
        let mut acc = s256_zero();
        let mut col = 0_usize;
        let mut ok = true;
        while col < 3 {
            let mut sub = [0_usize; 6];
            let mut pos = 0_usize;
            let mut c = 0_usize;
            while c < 3 {
                if c != col {
                    sub[pos] = idx[c];
                    pos += 1;
                }
                c += 1;
            }
            let r0 = idx[1];
            let r1 = idx[2];
            let d2 = (mat[r0][sub[0]] as i128) * (mat[r1][sub[1]] as i128)
                - (mat[r0][sub[1]] as i128) * (mat[r1][sub[0]] as i128);
            let mag2 = if d2 < 0 { (-d2) as u128 } else { d2 as u128 };
            let s2 = SignedU256 {
                mag: u256_from_u128(mag2),
                neg: d2 < 0,
            };
            let entry = if (col & 1) == 1 {
                -mat[idx[0]][idx[col]]
            } else {
                mat[idx[0]][idx[col]]
            };
            match s256_mul_i64(s2, entry) {
                Some(term) => match s256_add(acc, term) {
                    Some(next) => acc = next,
                    None => ok = false,
                },
                None => ok = false,
            }
            col += 1;
        }
        return if ok { Some(acc) } else { None };
    }
    // Generic cofactor expansion for k = 4, 5, 6 via fixed-depth helper.
    cofactor_det_general(mat, idx, idx, k)
}

fn cofactor_det_general(
    mat: &[[i64; 6]; 6],
    rows: &[usize; 6],
    cols: &[usize; 6],
    k: usize,
) -> Option<SignedU256> {
    if k == 2 {
        let v = (mat[rows[0]][cols[0]] as i128) * (mat[rows[1]][cols[1]] as i128)
            - (mat[rows[0]][cols[1]] as i128) * (mat[rows[1]][cols[0]] as i128);
        let mag = if v < 0 { (-v) as u128 } else { v as u128 };
        return Some(SignedU256 {
            mag: u256_from_u128(mag),
            neg: v < 0,
        });
    }
    let mut next_rows = [0_usize; 6];
    let mut r = 1_usize;
    while r < k {
        next_rows[r - 1] = rows[r];
        r += 1;
    }
    let mut acc = s256_zero();
    let mut ok = true;
    let mut col = 0_usize;
    while col < k {
        let mut next_cols = [0_usize; 6];
        let mut pos = 0_usize;
        let mut c = 0_usize;
        while c < k {
            if c != col {
                next_cols[pos] = cols[c];
                pos += 1;
            }
            c += 1;
        }
        let raw_entry = mat[rows[0]][cols[col]];
        if raw_entry != 0 {
            match cofactor_det_general(mat, &next_rows, &next_cols, k - 1) {
                Some(minor) => {
                    let signed_entry = if (col & 1) == 1 {
                        -raw_entry
                    } else {
                        raw_entry
                    };
                    match s256_mul_i64(minor, signed_entry) {
                        Some(term) => match s256_add(acc, term) {
                            Some(next) => acc = next,
                            None => ok = false,
                        },
                        None => ok = false,
                    }
                }
                None => ok = false,
            }
        }
        col += 1;
    }
    if ok { Some(acc) } else { None }
}

/// Check PSD of a `d x d` symmetric integer matrix (`d in {3, 4, 6}`, `|entry| <= MAX_KYP_BAND_ENTRY`)
/// by verifying all `2^d - 1` principal minors are `>= 0` in exact division-free `U256` arithmetic
/// (handles singular rank-deficient boundaries cleanly with zero division).
pub(crate) fn verify_all_principal_minors_psd_u256(
    mat: &[[i64; 6]; 6],
    d: usize,
) -> Result<(bool, u32), PeriodicSteinKypTw2Reject> {
    if d != 3 && d != 4 && d != 6 {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }
    let mut ok_dom = true;
    let mut i = 0_usize;
    while i < d {
        let mut j = 0_usize;
        while j < d {
            if !in_sym_cap_i64(mat[i][j], MAX_KYP_BAND_ENTRY) || mat[i][j] != mat[j][i] {
                ok_dom = false;
            }
            j += 1;
        }
        i += 1;
    }
    if !ok_dom {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    let total_masks = 1_u32 << (d as u32);
    let mut mask = 1_u32;
    let mut checked = 0_u32;
    let mut all_psd = true;
    let mut overflowed = false;
    while mask < total_masks {
        let mut idx = [0_usize; 6];
        let mut k = 0_usize;
        let mut bit = 0_usize;
        while bit < d {
            if ((mask >> (bit as u32)) & 1) != 0 {
                idx[k] = bit;
                k += 1;
            }
            bit += 1;
        }
        match submatrix_det_s256(mat, &idx, k) {
            Some(det) => {
                checked += 1;
                if !s256_is_nonneg(det) {
                    all_psd = false;
                }
            }
            None => {
                overflowed = true;
            }
        }
        mask += 1;
    }
    if overflowed {
        return Err(PeriodicSteinKypTw2Reject::Overflow);
    }
    Ok((all_psd, checked))
}

/// Parameters for [`verify_asymmetric_kyp_band_and_impossibility`](super::super::verify_asymmetric_kyp_band_and_impossibility).
///
/// Canonical `6 x 6` KYP epigraph matrix `L(C, t, omega)` (`alpha = 1, kappa^2 = 1,
/// E_p = diag(2, 1/2), E_d = diag(0, -1)`):
/// - Symmetric storage `C = [[c1_num, g_num], [g_num, c2_num]] / c_den` (`C > 0` strictly,
///   i.e., `c1_num * c2_num > g_num^2`),
/// - Objective `t = t_num / t_den > 1` (`t_num > t_den`),
/// - Positive frequency band `[omega_1, omega_2]` with `omega_i = omega_i_num / omega_den`
///   (`0 < omega_1 <= omega_2`),
/// - Exact division-free clearing multipliers `c_mul`, `t_mul` (`1..=50_000`) and
///   `gyro1_mul`, `gyro2_mul` (`1..=500_000`) satisfying:
///   - Even common scale `scale = c_mul * c_den == t_mul * t_den <= 1_000_000` (`scale % 2 == 0`),
///   - Gyroscopic clearing identities `gyro1_mul * omega_den == 2 * omega1_num * c_mul` and
///     `gyro2_mul * omega_den == 2 * omega2_num * c_mul`,
/// - Optional nonnegative uniform diagonal margin shift `margin_shift` (`0..=1_000`, `0` for PSD,
///   `>= 1` for strict `L >= (margin_shift / scale) I_6`),
/// - Shifted cleared `6 x 6` endpoint matrix entry cap
///   `|(scale * L(C, t, omega_i) - margin_shift * I_6)_{jk}| <= MAX_KYP_BAND_ENTRY` (`2_000_000`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsymmetricKypBandParams {
    /// Positive storage denominator `c_den` (`1..=10_000`).
    pub c_den: i64,
    /// Storage `(0, 0)` numerator `c1_num` (`1..=50_000`).
    pub c1_num: i64,
    /// Storage `(1, 1)` numerator `c2_num` (`1..=50_000`).
    pub c2_num: i64,
    /// Storage `(0, 1)` gyroscopic numerator `g_num` (`|g_num| <= 50_000`).
    pub g_num: i64,
    /// Objective numerator `t_num` (`1..=50_000`, with `t_num > t_den`).
    pub t_num: i64,
    /// Objective denominator `t_den` (`1..=50_000`).
    pub t_den: i64,
    /// Positive common denominator `omega_den` for `[omega_1, omega_2]` (`1..=1_000`).
    pub omega_den: i64,
    /// Lower band frequency numerator `omega1_num` (`1..=50_000`).
    pub omega1_num: i64,
    /// Upper band frequency numerator `omega2_num` (`omega1_num <= omega2_num <= 50_000`).
    pub omega2_num: i64,
    /// Exact integer multiplier `c_mul` (`1..=50_000`) with even `scale = c_mul * c_den <= 1_000_000`.
    pub c_mul: i64,
    /// Exact integer multiplier `t_mul` (`1..=50_000`) matching `scale = t_mul * t_den`.
    pub t_mul: i64,
    /// Exact integer multiplier `gyro1_mul` (`1..=500_000`) with `gyro1_mul * omega_den == 2 * omega1_num * c_mul`.
    pub gyro1_mul: i64,
    /// Exact integer multiplier `gyro2_mul` (`1..=500_000`) with `gyro2_mul * omega_den == 2 * omega2_num * c_mul`.
    pub gyro2_mul: i64,
    /// Nonnegative uniform diagonal shift `margin_shift` subtracted from `scale * L` (`0..=1_000`).
    pub margin_shift: i64,
}

/// Audit record for [`verify_asymmetric_kyp_band_and_impossibility`](super::super::verify_asymmetric_kyp_band_and_impossibility).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsymmetricKypBandAudit {
    /// Total principal minors checked across both `6 x 6` endpoints (`126`).
    pub total_minors_checked: u32,
    /// True iff BOTH shifted endpoint matrices `scale * L(C, t, omega_1) - margin_shift * I_6` and
    /// `scale * L(C, t, omega_2) - margin_shift * I_6` have all 63 principal minors `>= 0`.
    pub both_endpoints_psd: bool,
    /// True iff `t < 4 / 3` strictly (`3 * t_num < 4 * t_den`).
    pub strictly_beats_four_thirds: bool,
    /// True iff the band ratio satisfies `rho = omega_2 / omega_1 < 7 / 5` (below crossing).
    pub strictly_below_seven_fifths_crossing: bool,
}

fn build_kyp_endpoint_matrix(
    params: &AsymmetricKypBandParams,
    scale: i64,
    gyro_mul: i64,
) -> Result<[[i64; 6]; 6], PeriodicSteinKypTw2Reject> {
    let mut a = [[0_i64; 6]; 6];
    let c00 = params.c1_num;
    let c11 = params.c2_num;
    let c01 = params.g_num;
    // [C, J] = [[2 g, c2 - c1], [c2 - c1, -2 g]]
    let comm00 = 2 * c01;
    let comm11 = -2 * c01;
    let comm01 = c11 - c00;

    let half_scale = scale; // we verify 2 * half = scale via caller scale evenness
    // E_p = diag(2, 1/2), E_d = diag(0, -1): require scale even so (1/2) * scale is exact.
    if (half_scale & 1) != 0 {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }
    let ep11 = scale >> 1;

    // Upper-left 2x2: 4 * c_mul * C + gyro_mul * [C, J] - scale * I_2
    let s00 = 4 * params.c_mul * c00 + gyro_mul * comm00 - scale;
    let s11 = 4 * params.c_mul * c11 + gyro_mul * comm11 - scale;
    let s01 = 4 * params.c_mul * c01 + gyro_mul * comm01;

    a[0][0] = s00;
    a[1][1] = s11;
    a[0][1] = s01;
    a[1][0] = s01;

    // Off-diagonal -c_mul * C
    a[0][2] = -params.c_mul * c00;
    a[2][0] = a[0][2];
    a[0][3] = -params.c_mul * c01;
    a[3][0] = a[0][3];
    a[1][2] = -params.c_mul * c01;
    a[2][1] = a[1][2];
    a[1][3] = -params.c_mul * c11;
    a[3][1] = a[1][3];

    // Middle 2x2: scale * I_2
    a[2][2] = scale;
    a[3][3] = scale;

    // Channel blocks E_p = diag(2, 1/2), E_d = diag(0, -1)
    a[0][4] = 2 * scale;
    a[4][0] = a[0][4];
    a[1][5] = ep11;
    a[5][1] = a[1][5];
    a[3][5] = -scale;
    a[5][3] = a[3][5];

    // Bottom-right 2x2: t_mul * t_num * I_2
    let t_scaled = params.t_mul * params.t_num;
    a[4][4] = t_scaled;
    a[5][5] = t_scaled;

    // Subtract uniform diagonal margin_shift
    let mut k = 0_usize;
    while k < 6 {
        a[k][k] -= params.margin_shift;
        k += 1;
    }
    Ok(a)
}

/// Verify both `6 x 6` full KYP epigraph endpoints across an asymmetric positive band
/// `[omega_1, omega_2]` using division-free `U256` all-principal-minor PSD checks (63 minors per
/// endpoint, 126 total).
pub fn verify_asymmetric_kyp_band_and_impossibility(
    params: AsymmetricKypBandParams,
) -> Result<AsymmetricKypBandAudit, PeriodicSteinKypTw2Reject> {
    if params.c_den < 1
        || params.c_den > 10_000
        || params.c1_num < 1
        || params.c1_num > 50_000
        || params.c2_num < 1
        || params.c2_num > 50_000
        || !in_sym_cap_i64(params.g_num, 50_000)
        || params.t_num < 1
        || params.t_num > 50_000
        || params.t_den < 1
        || params.t_den > 50_000
        || params.t_num <= params.t_den
        || params.omega_den < 1
        || params.omega_den > 1_000
        || params.omega1_num < 1
        || params.omega1_num > params.omega2_num
        || params.omega2_num > 50_000
        || params.c_mul < 1
        || params.c_mul > 50_000
        || params.t_mul < 1
        || params.t_mul > 50_000
        || params.gyro1_mul < 1
        || params.gyro1_mul > 500_000
        || params.gyro2_mul < 1
        || params.gyro2_mul > 500_000
        || params.margin_shift < 0
        || params.margin_shift > 1_000
    {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    // Verify C > 0 strictly and exact division-free clearing identities.
    if (params.c1_num as i128) * (params.c2_num as i128)
        <= (params.g_num as i128) * (params.g_num as i128)
    {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }
    let scale = (params.c_mul as i128) * (params.c_den as i128);
    if scale != (params.t_mul as i128) * (params.t_den as i128)
        || scale > 1_000_000
        || (scale & 1) != 0
    {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }
    if (params.gyro1_mul as i128) * (params.omega_den as i128)
        != 2 * (params.omega1_num as i128) * (params.c_mul as i128)
        || (params.gyro2_mul as i128) * (params.omega_den as i128)
            != 2 * (params.omega2_num as i128) * (params.c_mul as i128)
    {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    let scale_i64 = scale as i64;
    let m1 = match build_kyp_endpoint_matrix(&params, scale_i64, params.gyro1_mul) {
        Ok(m) => m,
        Err(e) => return Err(e),
    };
    let m2 = match build_kyp_endpoint_matrix(&params, scale_i64, params.gyro2_mul) {
        Ok(m) => m,
        Err(e) => return Err(e),
    };
    let (psd1, n1) = match verify_all_principal_minors_psd_u256(&m1, 6) {
        Ok(res) => res,
        Err(e) => return Err(e),
    };
    let (psd2, n2) = match verify_all_principal_minors_psd_u256(&m2, 6) {
        Ok(res) => res,
        Err(e) => return Err(e),
    };

    let strictly_beats_four_thirds = 3 * (params.t_num as i128) < 4 * (params.t_den as i128);
    let strictly_below_seven_fifths_crossing =
        5 * (params.omega2_num as i128) < 7 * (params.omega1_num as i128);

    Ok(AsymmetricKypBandAudit {
        total_minors_checked: n1 + n2,
        both_endpoints_psd: psd1 && psd2,
        strictly_beats_four_thirds,
        strictly_below_seven_fifths_crossing,
    })
}

/// Parameters for [`verify_finite_w_crossing_impossibility_dual`](super::super::verify_finite_w_crossing_impossibility_dual).
///
/// Certifies at ANY positive rational frequency `W = w_num / w_den` (`1 <= w_num, w_den <= 10_000`)
/// that the exact 3-square SOS quadratic dual remainder at `rho = 7/5, t = 4/3` is strictly
/// negative (selecting the small-`W` branch for `W <= 1` and the large-`W` branch for `W > 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossingImpossibilityParams {
    /// Positive numerator of finite frequency `W = w_num / w_den` (`1..=10_000`).
    pub w_num: u64,
    /// Positive denominator of finite frequency `W = w_num / w_den` (`1..=10_000`).
    pub w_den: u64,
}

/// Audit record for [`verify_finite_w_crossing_impossibility_dual`](super::super::verify_finite_w_crossing_impossibility_dual).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossingImpossibilityAudit {
    /// True if the small-`W` SOS branch (`W <= 1`, `lambda = 4/W^2, a = W/2, b = 0`) was used;
    /// false if the large-`W` SOS branch (`W > 1`, `lambda = 7/5 + 21/(32 W^2), a = b = 5/(24 W)`)
    /// was used.
    pub used_small_w_branch: bool,
    /// True iff the exact cleared-denominator SOS residual inequality proved strictly negative,
    /// certifying `v_W(7/5) > 4/3` at `W = w_num / w_den`.
    pub finite_w_impossibility_certified: bool,
}

/// Verify the exact division-free SOS residual inequality proving `v_W(7/5) > 4/3` at any
/// positive rational frequency `W = w_num / w_den` (`1 <= w_num, w_den <= 10_000`).
pub fn verify_finite_w_crossing_impossibility_dual(
    params: CrossingImpossibilityParams,
) -> Result<CrossingImpossibilityAudit, PeriodicSteinKypTw2Reject> {
    if params.w_num == 0
        || params.w_den == 0
        || params.w_num > MAX_CROSSING_W_PARAM
        || params.w_den > MAX_CROSSING_W_PARAM
    {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    let wn = params.w_num as u128;
    let wd = params.w_den as u128;
    let wn2 = wn * wn;
    let wd2 = wd * wd;
    let wn4 = wn2 * wn2;
    let wd4 = wd2 * wd2;

    if params.w_num <= params.w_den {
        // Small-W branch (0 < W <= 1):
        // 2368 * W^4 + 1045 * W^2 < 3800  <=>  2368 * wn^4 + 1045 * wn^2 * wd^2 < 3800 * wd^4.
        // Max value <= 3800 * 10^16 = 3.8e19 < u128::MAX (3.4e38).
        let lhs = 2368_u128 * wn4 + 1045_u128 * wn2 * wd2;
        let rhs = 3800_u128 * wd4;
        if lhs >= rhs {
            return Err(PeriodicSteinKypTw2Reject::MarginFailed);
        }
        Ok(CrossingImpossibilityAudit {
            used_small_w_branch: true,
            finite_w_impossibility_certified: true,
        })
    } else {
        // Large-W branch (W > 1 >= 1/2):
        // Check 24 * wn > 5 * wd (strictly positive Hessian pivot p3) AND
        // 25952256 * wn^6 + 17326080 * wn^4 * wd^2 > 1637440 * wn^2 * wd^4 + 18375 * wd^6
        // in exact division-free U256 arithmetic (max term <= 2.6e7 * 10^24 < 2^105 << 2^256).
        if 24_u128 * wn <= 5_u128 * wd {
            return Err(PeriodicSteinKypTw2Reject::MarginFailed);
        }
        let wn6 = u256_mul_u128_exact(wn4, wn2);
        let wd6 = u256_mul_u128_exact(wd4, wd2);
        let wn4_wd2 = u256_mul_u128_exact(wn4, wd2);
        let wn2_wd4 = u256_mul_u128_exact(wn2, wd4);

        let p1 = match u256_mul_u64(wn6, 25_952_256) {
            Some(v) => v,
            None => return Err(PeriodicSteinKypTw2Reject::Overflow),
        };
        let p2 = match u256_mul_u64(wn4_wd2, 17_326_080) {
            Some(v) => v,
            None => return Err(PeriodicSteinKypTw2Reject::Overflow),
        };
        let pos_sum = match u256_add(p1, p2) {
            Some(v) => v,
            None => return Err(PeriodicSteinKypTw2Reject::Overflow),
        };

        let n1 = match u256_mul_u64(wn2_wd4, 1_637_440) {
            Some(v) => v,
            None => return Err(PeriodicSteinKypTw2Reject::Overflow),
        };
        let n2 = match u256_mul_u64(wd6, 18_375) {
            Some(v) => v,
            None => return Err(PeriodicSteinKypTw2Reject::Overflow),
        };
        let neg_sum = match u256_add(n1, n2) {
            Some(v) => v,
            None => return Err(PeriodicSteinKypTw2Reject::Overflow),
        };

        if !u256_lt(neg_sum, pos_sum) {
            return Err(PeriodicSteinKypTw2Reject::MarginFailed);
        }
        Ok(CrossingImpossibilityAudit {
            used_small_w_branch: false,
            finite_w_impossibility_certified: true,
        })
    }
}
