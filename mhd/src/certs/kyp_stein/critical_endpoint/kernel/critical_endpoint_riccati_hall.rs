//! All-`m` critical-endpoint Jordan Riccati verifier (fixing `track2_endpoint.cpp:50`'s weak
//! `4 * (m - 1) < D` guard to `4 * m <= D`), treewidth-1 conditioning obstruction
//! `(K^2 + 1) / 16 <= L / mu`, and tangential `B = e_1` `3 x 3` Hall inverse + `c <-> -c`
//! block-diagonal parity cancellation verifier.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::{CriticalEndpointKypSteinReject, abs_u64};
use crate::exact_limbs::{u256_le, u256_mul_u128_exact};

/// Maximum integer parameter accepted by [`verify_critical_endpoint_riccati_and_hall`](super::super::verify_critical_endpoint_riccati_and_hall).
pub const MAX_ENDPOINT_HALL_PARAM: u64 = 10_000;

/// Parameters for [`verify_critical_endpoint_riccati_and_hall`](super::super::verify_critical_endpoint_riccati_and_hall).
///
/// Encodes:
/// - Jordan multiplicity `m >= 1` and ambient state dimension `d_dim >= 4 * m` (enforcing the
///   tight `4 * m <= d_dim` guard fixing `track2_endpoint.cpp:50`);
/// - real-symmetric `2 x 2` Riccati metric `P = [[p00, p01], [p10, p11]] / scale > 0` (`p01 == p10`)
///   and claimed condition-number bound `kappa_bound = kappa_bound_num / kappa_bound_den >= 1`
///   checked via `tr(P)^2 * kappa_bound <= det(P) * (1 + kappa_bound)^2` (so `kappa(M_m) < 2 kappa(P)`
///   via the Kronecker scaling `M_m = P otimes D_m^2`);
/// - skew-drift strength `K = k_num / k_den > 0` and candidate treewidth-1 SPD conditioning ratio
///   `cond_ratio = cond_num / cond_den >= 1` checked against the obstruction
///   `(K^2 + 1) / 16 <= cond_ratio`;
/// - tangential `B = e_1` Hall modal triple `(lam, a, c) = (lam_num, a_num, c_num) / hall_den`
///   with `lam > 0`, checking the exact `3 x 3` matrix inverse identity `M_skew * M_adj = D * I_3`
///   and exact cancellation of the four odd-in-`c` off-diagonal entries under `c <-> -c`.
///
/// Independent integer input caps (rejecting with `Domain` if violated):
/// `1 <= m <= MAX_ENDPOINT_HALL_PARAM`; `4 * m <= d_dim <= 400_000`;
/// `1 <= scale, p00, p11, kappa_bound_num, kappa_bound_den, k_num, k_den, cond_num, cond_den,
/// hall_den, lam_num <= MAX_ENDPOINT_HALL_PARAM`; `kappa_bound_num >= kappa_bound_den`;
/// `cond_num >= cond_den`; `|p01|, |p10|, |a_num|, |c_num| <= MAX_ENDPOINT_HALL_PARAM`;
/// and `p01 == p10`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CriticalEndpointHallParams {
    /// Jordan multiplicity `m >= 1`.
    pub m: u64,
    /// Ambient dimension `d_dim` (must satisfy `4 * m <= d_dim`).
    pub d_dim: u64,
    /// Positive common denominator for `P` entries (`1..=MAX_ENDPOINT_HALL_PARAM`).
    pub scale: u64,
    /// Scaled `(0, 0)` entry `scale * P_{00} > 0`.
    pub p00: u64,
    /// Scaled `(0, 1)` entry `scale * P_{01}`.
    pub p01: i64,
    /// Scaled `(1, 0)` entry `scale * P_{10}` (must equal `p01`).
    pub p10: i64,
    /// Scaled `(1, 1)` entry `scale * P_{11} > 0`.
    pub p11: u64,
    /// Numerator of claimed `kappa(P) <= kappa_bound_num / kappa_bound_den`.
    pub kappa_bound_num: u64,
    /// Denominator of `kappa_bound` (`kappa_bound_num >= kappa_bound_den`).
    pub kappa_bound_den: u64,
    /// Numerator of skew drift `K = k_num / k_den > 0`.
    pub k_num: u64,
    /// Denominator of `K`.
    pub k_den: u64,
    /// Numerator of candidate SPD conditioning ratio `L / mu = cond_num / cond_den >= 1`.
    pub cond_num: u64,
    /// Denominator of `L / mu`.
    pub cond_den: u64,
    /// Common positive denominator for tangential Hall parameters `(lam, a, c)`.
    pub hall_den: u64,
    /// Scaled positive shift `hall_den * lam > 0`.
    pub lam_num: u64,
    /// Scaled tangential wavenumber `hall_den * a`.
    pub a_num: i64,
    /// Scaled normal wavenumber `hall_den * c`.
    pub c_num: i64,
}

/// Audit record for [`verify_critical_endpoint_riccati_and_hall`](super::super::verify_critical_endpoint_riccati_and_hall).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CriticalEndpointHallAudit {
    /// Exact scaled determinant `scale^2 * det(P) = p00 * p11 - p01^2 > 0`.
    pub riccati_det_scaled: u128,
    /// Exact scaled trace `scale * tr(P) = p00 + p11 > 0`.
    pub riccati_trace_scaled: u128,
    /// True iff `kappa(P) <= kappa_bound` (yielding uniform `kappa(M_m) < 2 * kappa_bound`).
    pub kappa_p_bound_verified: bool,
    /// True iff the candidate conditioning ratio respects the treewidth-1 obstruction
    /// `(K^2 + 1) / 16 <= cond_num / cond_den` (false flags an impossible conditioning claim!).
    pub respects_treewidth1_obstruction: bool,
    /// Exact scaled denominator `D = hall_den^6 * lam * (lam^2 + a^2 * (a^2 + c^2)) > 0`
    /// of the `3 x 3` tangential Hall inverse `M_skew(lam, a, c)^{-1}`.
    pub hall_inverse_det_scaled: i128,
    /// True iff `M_skew(lam, a, c) * M_adj == D * I_3` and paired `c <-> -c` sums cancel all four
    /// off-diagonal entries `(0, 1), (1, 0), (0, 2), (2, 0)` identically.
    pub tangential_hall_block_diagonal_verified: bool,
}

fn hall_m_skew_scaled(lam: i128, a: i128, c: i128, d: i128) -> [[i128; 3]; 3] {
    // Scaled by d^2: M_skew(lam, a, c) = lam I + a [s]_x, s = (a, 0, c).
    // [s]_x = [[0, -c, 0], [c, 0, -a], [0, a, 0]].
    let ld = lam * d;
    [[ld, -a * c, 0], [a * c, ld, -a * a], [0, a * a, ld]]
}

fn hall_m_adj_scaled(lam: i128, a: i128, c: i128, d: i128) -> [[i128; 3]; 3] {
    // Scaled by d^4: adjugate of M_skew(lam, a, c) =
    // [[lam^2 + a^4, lam a c, a^3 c],
    //  [-lam a c, lam^2, lam a^2],
    //  [a^3 c, -lam a^2, lam^2 + a^2 c^2]] (with d factors clearing lam/d, a/d, c/d).
    let d2 = d * d;
    let l2d2 = lam * lam * d2;
    let a2 = a * a;
    let a4 = a2 * a2;
    let lacd = lam * a * c * d;
    let a3c = a2 * a * c;
    let la2d = lam * a2 * d;
    let a2c2 = a2 * c * c;
    [
        [l2d2 + a4, lacd, a3c],
        [-lacd, l2d2, la2d],
        [a3c, -la2d, l2d2 + a2c2],
    ]
}

fn validate_endpoint_hall_domain(params: &CriticalEndpointHallParams) -> bool {
    if params.m == 0
        || params.m > MAX_ENDPOINT_HALL_PARAM
        || params.d_dim > 400_000
        || params.d_dim < 4 * params.m
    {
        return false;
    }
    if params.scale == 0
        || params.scale > MAX_ENDPOINT_HALL_PARAM
        || params.p00 == 0
        || params.p00 > MAX_ENDPOINT_HALL_PARAM
        || params.p11 == 0
        || params.p11 > MAX_ENDPOINT_HALL_PARAM
        || abs_u64(params.p01) > MAX_ENDPOINT_HALL_PARAM
        || abs_u64(params.p10) > MAX_ENDPOINT_HALL_PARAM
        || params.p01 != params.p10
    {
        return false;
    }
    if params.kappa_bound_den == 0
        || params.kappa_bound_num > MAX_ENDPOINT_HALL_PARAM
        || params.kappa_bound_den > MAX_ENDPOINT_HALL_PARAM
        || params.kappa_bound_num < params.kappa_bound_den
    {
        return false;
    }
    if params.k_num == 0
        || params.k_den == 0
        || params.k_num > MAX_ENDPOINT_HALL_PARAM
        || params.k_den > MAX_ENDPOINT_HALL_PARAM
        || params.cond_den == 0
        || params.cond_num > MAX_ENDPOINT_HALL_PARAM
        || params.cond_den > MAX_ENDPOINT_HALL_PARAM
        || params.cond_num < params.cond_den
    {
        return false;
    }
    if params.hall_den == 0
        || params.hall_den > MAX_ENDPOINT_HALL_PARAM
        || params.lam_num == 0
        || params.lam_num > MAX_ENDPOINT_HALL_PARAM
        || abs_u64(params.a_num) > MAX_ENDPOINT_HALL_PARAM
        || abs_u64(params.c_num) > MAX_ENDPOINT_HALL_PARAM
    {
        return false;
    }
    true
}

fn check_hall_inverse_and_parity(
    lam: i128,
    a: i128,
    c: i128,
    d: i128,
    det_prod_scaled: i128,
) -> bool {
    let m_pos = hall_m_skew_scaled(lam, a, c, d);
    let adj_pos = hall_m_adj_scaled(lam, a, c, d);
    let adj_neg = hall_m_adj_scaled(lam, a, -c, d);

    let mut inv_ok = true;
    let mut r = 0_usize;
    while r < 3 {
        let mut col = 0_usize;
        while col < 3 {
            let prod = m_pos[r][0] * adj_pos[0][col]
                + m_pos[r][1] * adj_pos[1][col]
                + m_pos[r][2] * adj_pos[2][col];
            let target = if r == col { det_prod_scaled } else { 0_i128 };
            if prod != target {
                inv_ok = false;
            }
            col += 1;
        }
        r += 1;
    }

    if !inv_ok {
        return false;
    }
    if adj_pos[0][1] + adj_neg[0][1] != 0 {
        return false;
    }
    if adj_pos[1][0] + adj_neg[1][0] != 0 {
        return false;
    }
    if adj_pos[0][2] + adj_neg[0][2] != 0 {
        return false;
    }
    adj_pos[2][0] + adj_neg[2][0] == 0
}

/// Verify all-`m` critical-endpoint Jordan Riccati SPD + `kappa(P)` conditioning (with tight
/// `4 * m <= d_dim`), audit the treewidth-1 conditioning obstruction, and verify the exact
/// `3 x 3` tangential `B = e_1` Hall inverse and `c <-> -c` block-diagonal parity cancellation.
pub fn verify_critical_endpoint_riccati_and_hall(
    params: CriticalEndpointHallParams,
) -> Result<CriticalEndpointHallAudit, CriticalEndpointKypSteinReject> {
    if !validate_endpoint_hall_domain(&params) {
        return Err(CriticalEndpointKypSteinReject::Domain);
    }

    // 1. Exact 2 x 2 Riccati SPD check: det(P) = p00 * p11 - p01^2 > 0.
    let p00 = params.p00 as u128;
    let p11 = params.p11 as u128;
    let p01_abs = abs_u64(params.p01) as u128;
    let prod_diag = p00 * p11;
    let off_sq = p01_abs * p01_abs;
    if prod_diag <= off_sq {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }
    let riccati_det_scaled = prod_diag - off_sq;
    let riccati_trace_scaled = p00 + p11;

    // Exact condition-number check kappa(P) <= kb_num / kb_den:
    // tr(P)^2 * kb_num * kb_den <= det(P) * (kb_num + kb_den)^2.
    let kbn = params.kappa_bound_num as u128;
    let kbd = params.kappa_bound_den as u128;
    let ksum = kbn + kbd;
    let kappa_lhs = u256_mul_u128_exact(riccati_trace_scaled * riccati_trace_scaled, kbn * kbd);
    let kappa_rhs = u256_mul_u128_exact(riccati_det_scaled, ksum * ksum);
    if !u256_le(kappa_lhs, kappa_rhs) {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }

    // 2. Treewidth-1 conditioning obstruction:
    //    (K^2 + 1) / 16 <= cond_num / cond_den
    //    <=> (k_num^2 + k_den^2) * cond_den <= 16 * k_den^2 * cond_num.
    let kn = params.k_num as u128;
    let kd = params.k_den as u128;
    let cn = params.cond_num as u128;
    let cd = params.cond_den as u128;
    let tw1_lhs = u256_mul_u128_exact(kn * kn + kd * kd, cd);
    let tw1_rhs = u256_mul_u128_exact(16_u128 * kd * kd, cn);
    let respects_treewidth1_obstruction = u256_le(tw1_lhs, tw1_rhs);

    // 3. Tangential B = e_1 3 x 3 Hall inverse & paired c <-> -c block-diagonal cancellation:
    //    Max |entry| <= 10^4 => lam * d * (lam^2 * d^2 + a^2 * (a^2 + c^2)) <= 3 * 10^24 << i128::MAX.
    let lam = params.lam_num as i128;
    let a = params.a_num as i128;
    let c = params.c_num as i128;
    let d = params.hall_den as i128;
    let d2 = d * d;
    let det_inner = lam * lam * d2 + a * a * (a * a + c * c);
    let hall_inverse_det_scaled = lam * d * det_inner;
    if hall_inverse_det_scaled <= 0 {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }
    if !check_hall_inverse_and_parity(lam, a, c, d, hall_inverse_det_scaled) {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }

    Ok(CriticalEndpointHallAudit {
        riccati_det_scaled,
        riccati_trace_scaled,
        kappa_p_bound_verified: true,
        respects_treewidth1_obstruction,
        hall_inverse_det_scaled,
        tangential_hall_block_diagonal_verified: true,
    })
}
