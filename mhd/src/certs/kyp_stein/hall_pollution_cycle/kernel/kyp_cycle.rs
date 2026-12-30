//! Commutator-consistent operator-weighted KYP lifting, anticommuting no-gain symmetry,
//! exact `M`-phase real/complex transformed-correlation cycle product law, and 1 GiB streaming
//! periodic Stein verifier memory accounting.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::HallPollutionKypCycleReject;
use crate::exact_limbs::{
    U512, u256_lt, u256_mul_u128_exact, u512_from_u128, u512_lt, u512_mul_u64,
};

/// Maximum entry magnitude allowed in the cleared `6 x 6` integer KYP epigraph matrix
/// (`720 * 100_000^6 = 7.2 * 10^32 < i128::MAX`).
pub const MAX_KYP_ENTRY: u64 = 100_000;

/// Maximum phase count supported by [`verify_periodic_cycle_product_law`](super::super::verify_periodic_cycle_product_law).
pub const MAX_CYCLE_PHASES: usize = 8;

/// Maximum rational numerator/denominator per phase in [`verify_periodic_cycle_product_law`](super::super::verify_periodic_cycle_product_law).
pub const MAX_CYCLE_RAT: u64 = 1_000;

/// Maximum matrix dimension `d` accepted by [`audit_periodic_streaming_memory`](super::super::audit_periodic_streaming_memory).
pub const MAX_STREAM_DIM: u64 = 65_536;

/// Maximum phase count `M` accepted by [`audit_periodic_streaming_memory`](super::super::audit_periodic_streaming_memory).
pub const MAX_STREAM_PHASES: u64 = 1024;

/// Strict 1 GiB byte cap (`1_073_741_824` bytes) from the reference H3b.
const ONE_GIB_BYTES: u64 = 1_073_741_824;

/// Exact 32-byte complex rectangular interval record size (`4 * binary64`).
const INTERVAL_BYTES: u64 = 32;

/// Parameters for [`verify_commutator_kyp_gain`](super::super::verify_commutator_kyp_gain).
///
/// Rational convention: `alpha = alpha_num / alpha_den`, `kappa^2 = kappa_sq_num / kappa_sq_den`,
/// `c1 = c1_num / scale`, `c2 = c2_num / scale`, `omega = omega_num / scale`,
/// `E_p = ep / scale`, `E_d = ed / scale`, `t_op_hi = t_op_hi_num / scale`.
///
/// Independent integer input caps enforced by [`verify_commutator_kyp_gain`](super::super::verify_commutator_kyp_gain) (rejecting with
/// `Domain` if violated): `1 <= scale <= 1_000`; `1 <= alpha_num, alpha_den, kappa_sq_num,
/// kappa_sq_den <= 100` (with `4 * alpha^2 * kappa^2 > 1`); `1 <= c1_num, c2_num, t_op_hi_num <=
/// 10_000`; `0 <= omega_num <= 10_000`; `0 <= w1, w2 <= 10_000` (`w1 + w2 > 0`); `1 <=
/// t_sc_lo_num, t_sc_lo_den <= 10_000`; and when `has_operator_dual` is true, `|v_num[i]| <=
/// 100_000`, `1 <= v_den <= 100_000`, and `1 <= t_op_lo_num, t_op_lo_den <= 100_000`. All `6 x 6`
/// entries of `D_mat * L(C, t_op_hi, +-omega)` (`D_mat = scale^2 * alpha_den * kappa_sq_den`)
/// must satisfy `|entry| <= MAX_KYP_ENTRY`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommutatorKypGainParams {
    /// Common denominator `scale > 0` for `c1, c2, omega, E_p, E_d, t_op_hi`.
    pub scale: u64,
    /// Numerator of primary damping parameter `alpha = alpha_num / alpha_den > 0`.
    pub alpha_num: u64,
    /// Denominator of `alpha`.
    pub alpha_den: u64,
    /// Numerator of squared dissipation factor `kappa^2 = kappa_sq_num / kappa_sq_den > 0`.
    pub kappa_sq_num: u64,
    /// Denominator of `kappa^2`.
    pub kappa_sq_den: u64,
    /// Scaled first diagonal entry `scale * c1` of operator storage `C = diag(c1, c2)`.
    pub c1_num: u64,
    /// Scaled second diagonal entry `scale * c2` of operator storage `C = diag(c1, c2)`.
    pub c2_num: u64,
    /// Scaled skew half-width `scale * omega` (verified at both `+omega` and `-omega`).
    pub omega_num: u64,
    /// Scaled `2 x 2` primary channel matrix `scale * E_p`.
    pub ep: [[i64; 2]; 2],
    /// Scaled `2 x 2` secondary channel matrix `scale * E_d`.
    pub ed: [[i64; 2]; 2],
    /// Scaled upper-bound objective `scale * t_op_hi` certified strictly SPD at `+-omega`.
    pub t_op_hi_num: u64,
    /// First diagonal weight of scalar-dual matrix `W = diag(w1, w2) / (w1 + w2)`.
    pub w1: u64,
    /// Second diagonal weight of scalar-dual matrix `W = diag(w1, w2) / (w1 + w2)`.
    pub w2: u64,
    /// Numerator of certified scalar lower bound `t_sc_lo = t_sc_lo_num / t_sc_lo_den`.
    pub t_sc_lo_num: u64,
    /// Denominator of `t_sc_lo`.
    pub t_sc_lo_den: u64,
    /// Whether an optional rank-1 operator dual `(v, t_op_lo)` at `+omega` is supplied.
    pub has_operator_dual: bool,
    /// Numerator entries of rank-1 dual vector `v = v_num / v_den` in `R^6`.
    pub v_num: [i64; 6],
    /// Positive common denominator of `v`.
    pub v_den: u64,
    /// Numerator of claimed operator lower bound `t_op_lo = t_op_lo_num / t_op_lo_den`.
    pub t_op_lo_num: u64,
    /// Denominator of `t_op_lo`.
    pub t_op_lo_den: u64,
}

/// Audit record for [`verify_commutator_kyp_gain`](super::super::verify_commutator_kyp_gain).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommutatorKypGainAudit {
    /// Exact leading principal minors `det_1..det_6` of `D_mat * L(C, t_op_hi, +omega)`.
    pub plus_minors: [i128; 6],
    /// Exact leading principal minors `det_1..det_6` of `D_mat * L(C, t_op_hi, -omega)`.
    pub minus_minors: [i128; 6],
    /// True iff `t_op_hi < t_sc_lo` strictly across the entire closed skew interval `[-omega, omega]`.
    pub strict_improvement_certified: bool,
    /// True iff a rank-1 operator dual at `+omega` was supplied and verified (`t_op_lo <= t_op_hi`).
    pub operator_dual_certified: bool,
}

/// Parameters for [`verify_anticommuting_kyp_no_gain`](super::super::verify_anticommuting_kyp_no_gain) (counterexample; entry caps
/// `|ep[i][j]|, |ed[i][j]| <= 10_000`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnticommutingNoGainParams {
    /// Scaled `2 x 2` primary channel matrix `E_p`.
    pub ep: [[i64; 2]; 2],
    /// Scaled `2 x 2` secondary channel matrix `E_d`.
    pub ed: [[i64; 2]; 2],
}

/// Audit record for [`verify_anticommuting_kyp_no_gain`](super::super::verify_anticommuting_kyp_no_gain).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnticommutingNoGainAudit {
    /// True iff `J E_p = -E_p J` and `J E_d = -E_d J`, guaranteeing `diag(J, J, -J)` intertwining
    /// symmetry and forcing `t_operator(omega) == t_scalar` for every real `omega`.
    pub j_intertwining_holds: bool,
    /// True iff `E_p E_d != E_d E_p` (noncommuting channels).
    pub channels_noncommuting: bool,
}

/// One phase specification for [`verify_periodic_cycle_product_law`](super::super::verify_periodic_cycle_product_law) (caps:
/// `1 <= r_num, r_den, rho_den <= MAX_CYCLE_RAT`, `|x_num|, |y_num| <= MAX_CYCLE_RAT`,
/// `x_num^2 + y_num^2 < rho_den^2`): transition gain `r = r_num / r_den > 0` for `T_j = r_j p q^*`
/// on the fixed reducing plane spanned by `p = (e_1 - e_2)/sqrt(2), q = (e_1 + e_2)/sqrt(2)`,
/// together with the normalized off-diagonal correlation `rho = x + i y` (`x = x_num / rho_den`,
/// `y = y_num / rho_den`, `x^2 + y^2 < 1`) of an equal-diagonal `2 x 2` Hermitian storage block
/// `P_j = u_j [[1, rho_j], [conj(rho_j), 1]]` (`u_j > 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicPhaseSpec {
    /// Numerator of phase transition gain `r = r_num / r_den > 0`.
    pub r_num: u64,
    /// Denominator of `r`.
    pub r_den: u64,
    /// Numerator of real correlation `x = x_num / rho_den`.
    pub x_num: i64,
    /// Numerator of imaginary correlation `y = y_num / rho_den`.
    pub y_num: i64,
    /// Positive common denominator of complex correlation `rho = (x_num + i y_num) / rho_den`.
    pub rho_den: u64,
}

/// Parameters for [`verify_periodic_cycle_product_law`](super::super::verify_periodic_cycle_product_law) (Prop. T3.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicCycleParams {
    /// Active phase count `M` (`1 <= phase_count <= MAX_CYCLE_PHASES`).
    pub phase_count: usize,
    /// Fixed-capacity array of phase specifications; indices `0..phase_count` are audited.
    pub phases: [PeriodicPhaseSpec; MAX_CYCLE_PHASES],
}

/// Audit record for [`verify_periodic_cycle_product_law`](super::super::verify_periodic_cycle_product_law).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicCycleAudit {
    /// True iff `prod (1 - x_j^2 - y_j^2) / (1 - x_j)^2 > prod r_j^2`, which is necessary and
    /// sufficient for the existence of positive phase scales `u_j > 0` making the equal-diagonal
    /// Hermitian storage blocks `P_j = u_j [[1, rho_j], [conj(rho_j), 1]]` satisfy
    /// `P_j - T_j^* P_{j+1} T_j > 0` across the cycle.
    pub cycle_law_satisfied: bool,
    /// True iff at least one phase has negative real correlation `x_j < 0`.
    pub has_negative_correlation_phase: bool,
    /// True iff at least one phase has nonzero imaginary correlation `y_j != 0` (strictly
    /// penalizing the transformed factor relative to `(1 + x_j) / (1 - x_j)`).
    pub has_imaginary_penalty: bool,
}

/// Memory layout selector for [`audit_periodic_streaming_memory`](super::super::audit_periodic_streaming_memory).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamingRepresentation {
    /// Single dense packed Hermitian `d x d` matrix (`d(d + 1)/2` intervals).
    SingleDenseHermitian,
    /// Streaming 2-phase diagonal/correlated alternating `2 x 2` blocks: one diagonal phase
    /// (`2` intervals/pair) alternating with one correlated Hermitian phase (`3` intervals/pair),
    /// plus `4` transition and `3` residual intervals/pair (`12 * (d/2)` intervals total).
    /// Assumes phase-0 is reloaded/regenerated at wraparound (with immutability verified
    /// externally) when `phases >= 3`; callers retaining phase-0 in memory across middle edges
    /// must include its bytes (`2 * (d/2) * 32` or `3 * (d/2) * 32`) in `reserve_bytes`.
    /// Callers whose adjacent phases are both correlated must use [`Self::CorrelatedTwoPhaseStream`].
    AlternatingTwoPhaseStream,
    /// Streaming 2-phase general correlated Hermitian `2 x 2` blocks: two distinct correlated
    /// Hermitian phases (`6` intervals/pair), plus `4` transition and `3` residual intervals/pair
    /// (`13 * (d/2)` intervals total). Assumes phase-0 is reloaded/regenerated at wraparound when
    /// `phases >= 3`; callers retaining phase-0 in memory during middle edges must include its
    /// `3 * (d/2) * 32` bytes in `reserve_bytes`.
    CorrelatedTwoPhaseStream,
    /// Single genuinely shared correlated `2 x 2` phase (`3 * (d/2)` storage + `4 * (d/2)`
    /// transition + `3 * (d/2)` residual = `10 * (d/2)` intervals).
    SharedCorrelatedSinglePhase,
    /// Two packed Hermitian storage bands with half-bandwidth `b`
    /// (`2 * (d(b + 1) - b(b + 1)/2)` intervals). Assumes phase-0 is reloaded/regenerated at
    /// wraparound when `phases >= 3`; callers retaining a third phase-0 band or separately live
    /// transition/residual workspace must include those bytes in `reserve_bytes`.
    BandedTwoPhase {
        /// Half-bandwidth `b` (`b < dim`).
        half_bandwidth: u64,
    },
}

/// Parameters for [`audit_periodic_streaming_memory`](super::super::audit_periodic_streaming_memory).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamingMemoryParams {
    /// State-space dimension `d` (`1 <= dim <= MAX_STREAM_DIM`).
    pub dim: u64,
    /// Cycle length `M` (`1 <= phases <= MAX_STREAM_PHASES`).
    pub phases: u64,
    /// Reserved memory overhead in bytes, including non-payload residency plus any separately
    /// live transition/residual workspace or retained wraparound phase-0 buffers not counted in
    /// `live_interval_scalars`.
    pub reserve_bytes: u64,
    /// Memory layout variant to audit.
    pub representation: StreamingRepresentation,
}

/// Audit record for [`audit_periodic_streaming_memory`](super::super::audit_periodic_streaming_memory).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamingMemoryAudit {
    /// Exact count of modeled 32-byte complex-interval payload scalars for the selected layout
    /// (excluding any buffers accounted for in `reserve_bytes`).
    pub live_interval_scalars: u64,
    /// Exact payload size in bytes (`32 * live_interval_scalars`).
    pub payload_bytes: u64,
    /// Total bytes including `reserve_bytes`.
    pub total_bytes_with_reserve: u64,
    /// True iff `total_bytes_with_reserve < 1 GiB` (strictly below `1_073_741_824` bytes).
    pub fits_under_one_gib: bool,
}

fn checked_mul_i128(a: i128, b: i128) -> Result<i128, HallPollutionKypCycleReject> {
    match a.checked_mul(b) {
        Some(v) => Ok(v),
        None => Err(HallPollutionKypCycleReject::Overflow),
    }
}

fn checked_add_i128(a: i128, b: i128) -> Result<i128, HallPollutionKypCycleReject> {
    match a.checked_add(b) {
        Some(v) => Ok(v),
        None => Err(HallPollutionKypCycleReject::Overflow),
    }
}

fn checked_sub_i128(a: i128, b: i128) -> Result<i128, HallPollutionKypCycleReject> {
    match a.checked_sub(b) {
        Some(v) => Ok(v),
        None => Err(HallPollutionKypCycleReject::Overflow),
    }
}

fn det2(m: &[[i128; 6]; 6], cols: [usize; 2]) -> Result<i128, HallPollutionKypCycleReject> {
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

fn det3(m: &[[i128; 6]; 6], cols: [usize; 3]) -> Result<i128, HallPollutionKypCycleReject> {
    let mut acc = 0_i128;
    let mut j = 0_usize;
    while j < 3 {
        let mut sub = [0_usize; 2];
        let mut dst = 0_usize;
        let mut k = 0_usize;
        while k < 3 {
            if k != j {
                sub[dst] = cols[k];
                dst += 1;
            }
            k += 1;
        }
        let minor = match det2(m, sub) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let term = match checked_mul_i128(m[2][cols[j]], minor) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        acc = if ((2 + j) & 1) == 0 {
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

fn det4(m: &[[i128; 6]; 6], cols: [usize; 4]) -> Result<i128, HallPollutionKypCycleReject> {
    let mut acc = 0_i128;
    let mut j = 0_usize;
    while j < 4 {
        let mut sub = [0_usize; 3];
        let mut dst = 0_usize;
        let mut k = 0_usize;
        while k < 4 {
            if k != j {
                sub[dst] = cols[k];
                dst += 1;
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
        acc = if ((3 + j) & 1) == 0 {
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

fn det5(m: &[[i128; 6]; 6], cols: [usize; 5]) -> Result<i128, HallPollutionKypCycleReject> {
    let mut acc = 0_i128;
    let mut j = 0_usize;
    while j < 5 {
        let mut sub = [0_usize; 4];
        let mut dst = 0_usize;
        let mut k = 0_usize;
        while k < 5 {
            if k != j {
                sub[dst] = cols[k];
                dst += 1;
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
        acc = if ((4 + j) & 1) == 0 {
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

fn det6(m: &[[i128; 6]; 6]) -> Result<i128, HallPollutionKypCycleReject> {
    let mut acc = 0_i128;
    let mut j = 0_usize;
    while j < 6 {
        let mut sub = [0_usize; 5];
        let mut dst = 0_usize;
        let mut k = 0_usize;
        while k < 6 {
            if k != j {
                sub[dst] = k;
                dst += 1;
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
        acc = if ((5 + j) & 1) == 0 {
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

fn leading_minors_6x6(m: &[[i128; 6]; 6]) -> Result<[i128; 6], HallPollutionKypCycleReject> {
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

fn build_epigraph_matrix_scaled(
    params: &CommutatorKypGainParams,
    omega_sign: i128,
) -> Result<[[i128; 6]; 6], HallPollutionKypCycleReject> {
    let s = params.scale as i128;
    let a_n = params.alpha_num as i128;
    let a_d = params.alpha_den as i128;
    let k_n = params.kappa_sq_num as i128;
    let k_d = params.kappa_sq_den as i128;
    let c1 = params.c1_num as i128;
    let c2 = params.c2_num as i128;
    let w = omega_sign * (params.omega_num as i128);
    let t_hi = params.t_op_hi_num as i128;

    // Common denominator D_mat = s * s * a_d * k_d.
    let s2 = s * s;
    let ak_d = a_d * k_d;
    let d_mat = s2 * ak_d;
    let s_ak_d = s * ak_d;

    // K_11(C) = 4 alpha C + 2 [C, omega J] - I, where [C, J] = [[0, c2 - c1], [c2 - c1, 0]].
    let k00 = 4_i128 * a_n * c1 * s * k_d - d_mat;
    let k11 = 4_i128 * a_n * c2 * s * k_d - d_mat;
    let k01 = 2_i128 * w * (c2 - c1) * ak_d;
    let neg_c1 = -c1 * s_ak_d;
    let neg_c2 = -c2 * s_ak_d;
    let kap_diag = k_n * s2 * a_d;
    let t_diag = t_hi * s_ak_d;

    let ep00 = (params.ep[0][0] as i128) * s_ak_d;
    let ep01 = (params.ep[0][1] as i128) * s_ak_d;
    let ep10 = (params.ep[1][0] as i128) * s_ak_d;
    let ep11 = (params.ep[1][1] as i128) * s_ak_d;
    let ed00 = (params.ed[0][0] as i128) * s_ak_d;
    let ed01 = (params.ed[0][1] as i128) * s_ak_d;
    let ed10 = (params.ed[1][0] as i128) * s_ak_d;
    let ed11 = (params.ed[1][1] as i128) * s_ak_d;

    let m = [
        [k00, k01, neg_c1, 0, ep00, ep01],
        [k01, k11, 0, neg_c2, ep10, ep11],
        [neg_c1, 0, kap_diag, 0, ed00, ed01],
        [0, neg_c2, 0, kap_diag, ed10, ed11],
        [ep00, ep10, ed00, ed10, t_diag, 0],
        [ep01, ep11, ed01, ed11, 0, t_diag],
    ];

    let mut i = 0_usize;
    while i < 6 {
        let mut j = 0_usize;
        while j < 6 {
            if m[i][j].unsigned_abs() > (MAX_KYP_ENTRY as u128) {
                return Err(HallPollutionKypCycleReject::Domain);
            }
            j += 1;
        }
        i += 1;
    }
    Ok(m)
}

/// Verify commutator-consistent operator-weighted KYP strict gain across `[-omega, +omega]`
/// via exact `6 x 6` Sylvester leading minors at both endpoints, rank-2 scalar dual lower bound,
/// and optional rank-1 operator dual lower bound.
pub fn verify_commutator_kyp_gain(
    params: CommutatorKypGainParams,
) -> Result<CommutatorKypGainAudit, HallPollutionKypCycleReject> {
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
        || params.omega_num > 10_000
        || params.t_op_hi_num == 0
        || params.t_op_hi_num > 10_000
        || (params.w1 == 0 && params.w2 == 0)
        || params.w1 > 10_000
        || params.w2 > 10_000
        || params.t_sc_lo_num == 0
        || params.t_sc_lo_den == 0
        || params.t_sc_lo_num > 10_000
        || params.t_sc_lo_den > 10_000
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    // Require 4 alpha^2 kappa^2 > 1 so scalar admissibility interval (c_-, c_+) is nonempty.
    let a_n = params.alpha_num as u128;
    let a_d = params.alpha_den as u128;
    let k_n = params.kappa_sq_num as u128;
    let k_d = params.kappa_sq_den as u128;
    if 4_u128 * a_n * a_n * k_n <= a_d * a_d * k_d {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    // 1. Exact 6 x 6 Sylvester leading-minor positivity at both +omega and -omega.
    let m_plus = match build_epigraph_matrix_scaled(&params, 1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let m_minus = match build_epigraph_matrix_scaled(&params, -1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let plus_minors = match leading_minors_6x6(&m_plus) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let minus_minors = match leading_minors_6x6(&m_minus) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let mut idx = 0_usize;
    while idx < 6 {
        if plus_minors[idx] <= 0 || minus_minors[idx] <= 0 {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }
        idx += 1;
    }

    // 2. Rank-2 scalar dual lower bound: verify tr(W N_E(c)) >= t_sc_lo * Delta(c) for all c in R
    // using the exact root-free discriminant test
    //   (B_W - 4 alpha kappa^2 t_sc_lo)^2 <= 4 t_sc_lo (A_W + kappa^2 t_sc_lo).
    // With W = diag(w1, w2) / w_sum, column j norms:
    //   np_j = (ep[0][j]^2 + ep[1][j]^2) / s^2, nd_j = (ed[0][j]^2 + ed[1][j]^2) / s^2,
    //   ip_j = (ep[0][j]*ed[0][j] + ep[1][j]*ed[1][j]) / s^2.
    let w1 = params.w1 as i128;
    let w2 = params.w2 as i128;
    let w_sum = (params.w1 as u128) + (params.w2 as u128);
    let np0 = (params.ep[0][0] as i128) * (params.ep[0][0] as i128)
        + (params.ep[1][0] as i128) * (params.ep[1][0] as i128);
    let np1 = (params.ep[0][1] as i128) * (params.ep[0][1] as i128)
        + (params.ep[1][1] as i128) * (params.ep[1][1] as i128);
    let nd0 = (params.ed[0][0] as i128) * (params.ed[0][0] as i128)
        + (params.ed[1][0] as i128) * (params.ed[1][0] as i128);
    let nd1 = (params.ed[0][1] as i128) * (params.ed[0][1] as i128)
        + (params.ed[1][1] as i128) * (params.ed[1][1] as i128);
    let ip0 = (params.ep[0][0] as i128) * (params.ed[0][0] as i128)
        + (params.ep[1][0] as i128) * (params.ed[1][0] as i128);
    let ip1 = (params.ep[0][1] as i128) * (params.ed[0][1] as i128)
        + (params.ep[1][1] as i128) * (params.ed[1][1] as i128);

    let np_w = w1 * np0 + w2 * np1;
    let nd_w = w1 * nd0 + w2 * nd1;
    let ip_w = w1 * ip0 + w2 * ip1;

    // Common denominator Q_w = s^2 * w_sum * a_d * k_d * t_sc_lo_den:
    //   A_W = (k_n * np_w - k_d * nd_w) / (s^2 * w_sum * k_d)
    //   B_W = (2 * a_d * ip_w + 4 * a_n * nd_w) / (s^2 * w_sum * a_d)
    //   4 alpha kappa^2 t = 4 * a_n * k_n * t_n / (a_d * k_d * t_d)
    //   kappa^2 t = k_n * t_n / (k_d * t_d)
    let s2_u = (params.scale as u128) * (params.scale as u128);
    let t_sc_n = params.t_sc_lo_num as u128;
    let t_sc_d = params.t_sc_lo_den as u128;

    // Cleared (B_W - 4 alpha kappa^2 t_sc_lo) * (s^2 * w_sum * a_d * k_d * t_sc_d):
    let b_diff_signed = (2_i128 * (a_d as i128) * ip_w + 4_i128 * (a_n as i128) * nd_w)
        * ((k_d * t_sc_d) as i128)
        - 4_i128 * ((a_n * k_n * t_sc_n * s2_u * w_sum) as i128);
    let b_diff_abs = b_diff_signed.unsigned_abs();
    let lhs_disc = u256_mul_u128_exact(b_diff_abs, b_diff_abs);

    // Cleared (A_W + kappa^2 t_sc_lo) * (s^2 * w_sum * k_d * t_sc_d):
    let a_plus_kt = ((k_n as i128) * np_w - (k_d as i128) * nd_w) * (t_sc_d as i128)
        + ((k_n * t_sc_n * s2_u * w_sum) as i128);
    if a_plus_kt <= 0 {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }
    // Multiply by 4 * t_sc_lo * (s^2 * w_sum * a_d^2 * k_d * t_sc_d):
    // Note (4 t_n / t_d) * (a_plus_kt / (s2 * w_sum * k_d * t_d)) * (s2 * w_sum * a_d * k_d * t_d)^2
    //    = 4 * t_n * a_plus_kt * s2 * w_sum * a_d^2 * k_d.
    let rhs_disc = u256_mul_u128_exact(
        4_u128 * t_sc_n * (a_plus_kt as u128),
        s2_u * w_sum * a_d * a_d * k_d,
    );
    // Require lhs_disc <= rhs_disc (i.e. not rhs_disc < lhs_disc).
    if u256_lt(rhs_disc, lhs_disc) {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }

    // Check strict gain t_op_hi < t_sc_lo: t_op_hi_num * t_sc_lo_den < t_sc_lo_num * scale.
    let strict_improvement_certified =
        (params.t_op_hi_num as u128) * t_sc_d < t_sc_n * (params.scale as u128);
    if !strict_improvement_certified {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }

    // 3. Optional rank-1 operator dual at +omega: Z = v v^T with v = v_num / v_den.
    let mut operator_dual_certified = false;
    if params.has_operator_dual {
        if params.v_den == 0
            || params.v_den > 100_000
            || params.t_op_lo_num == 0
            || params.t_op_lo_den == 0
            || params.t_op_lo_num > 100_000
            || params.t_op_lo_den > 100_000
        {
            return Err(HallPollutionKypCycleReject::Domain);
        }
        let mut vi = 0_usize;
        while vi < 6 {
            if params.v_num[vi].unsigned_abs() > 100_000 {
                return Err(HallPollutionKypCycleReject::Domain);
            }
            vi += 1;
        }
        let x0 = params.v_num[0] as i128;
        let x1 = params.v_num[1] as i128;
        let y0 = params.v_num[2] as i128;
        let y1 = params.v_num[3] as i128;
        let z0 = params.v_num[4] as i128;
        let z1 = params.v_num[5] as i128;
        let vd = params.v_den as i128;

        // Normalization tr(v v^T L_t) = (z0^2 + z1^2) / v_den^2 == 1.
        if z0 * z0 + z1 * z1 != vd * vd {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }

        // Exact annihilation of all 3 symmetric 2 x 2 weight basis matrices F_1, F_2, F_3:
        //   F_1 = [[1,0],[0,0]]: 4 alpha x0^2 - 2 x0 y0 - 4 omega x0 x1 == 0
        //   F_2 = [[0,0],[0,1]]: 4 alpha x1^2 - 2 x1 y1 + 4 omega x0 x1 == 0
        //   F_3 = [[0,1],[1,0]]: 8 alpha x0 x1 - 2 (x0 y1 + x1 y0) + 4 omega (x0^2 - x1^2) == 0
        // Multiply by scale * alpha_den:
        let s_i = params.scale as i128;
        let a_n_i = params.alpha_num as i128;
        let a_d_i = params.alpha_den as i128;
        let w_i = params.omega_num as i128;
        let tr_f1 = 4_i128 * a_n_i * s_i * x0 * x0
            - 2_i128 * a_d_i * s_i * x0 * y0
            - 4_i128 * a_d_i * w_i * x0 * x1;
        let tr_f2 = 4_i128 * a_n_i * s_i * x1 * x1 - 2_i128 * a_d_i * s_i * x1 * y1
            + 4_i128 * a_d_i * w_i * x0 * x1;
        let tr_f3 = 8_i128 * a_n_i * s_i * x0 * x1 - 2_i128 * a_d_i * s_i * (x0 * y1 + x1 * y0)
            + 4_i128 * a_d_i * w_i * (x0 * x0 - x1 * x1);
        if tr_f1 != 0 || tr_f2 != 0 || tr_f3 != 0 {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }

        // Objective pairing -tr(v v^T L_0) >= t_op_lo:
        //   L_0 = diag(-I_2, kappa^2 I_2, 0_2) + off-diag E, E^T.
        //   -v^T L_0 v = ((x0^2 + x1^2) - kappa^2 (y0^2 + y1^2) - 2 [x; y]^T E z) / v_den^2.
        // Multiply by v_den^2 * scale * kappa_sq_den:
        let k_n_i = params.kappa_sq_num as i128;
        let k_d_i = params.kappa_sq_den as i128;
        let ez0 = (params.ep[0][0] as i128) * z0 + (params.ep[0][1] as i128) * z1;
        let ez1 = (params.ep[1][0] as i128) * z0 + (params.ep[1][1] as i128) * z1;
        let dz0 = (params.ed[0][0] as i128) * z0 + (params.ed[0][1] as i128) * z1;
        let dz1 = (params.ed[1][0] as i128) * z0 + (params.ed[1][1] as i128) * z1;
        let cross_s = x0 * ez0 + x1 * ez1 + y0 * dz0 + y1 * dz1;
        let neg_tr_l0_scaled = (x0 * x0 + x1 * x1) * s_i * k_d_i
            - (y0 * y0 + y1 * y1) * s_i * k_n_i
            - 2_i128 * cross_s * k_d_i;
        if neg_tr_l0_scaled <= 0 {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }
        // Require neg_tr_l0_scaled / (v_den^2 * scale * k_d) >= t_op_lo_num / t_op_lo_den.
        let dual_lhs = u256_mul_u128_exact(neg_tr_l0_scaled as u128, params.t_op_lo_den as u128);
        let dual_rhs = u256_mul_u128_exact(
            (vd * vd) as u128,
            (params.scale as u128) * k_d * (params.t_op_lo_num as u128),
        );
        if u256_lt(dual_lhs, dual_rhs) {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }
        // Also verify enclosure ordering t_op_lo <= t_op_hi.
        if (params.t_op_lo_num as u128) * (params.scale as u128)
            > (params.t_op_hi_num as u128) * (params.t_op_lo_den as u128)
        {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }
        operator_dual_certified = true;
    }

    Ok(CommutatorKypGainAudit {
        plus_minors,
        minus_minors,
        strict_improvement_certified,
        operator_dual_certified,
    })
}

/// Audit anticommuting no-gain symmetry (`J E_p = -E_p J`, `J E_d = -E_d J`, and
/// `E_p E_d != E_d E_p`). `Ok(audit)` indicates the audit completed; the no-gain equality
/// `t_operator(omega) == t_scalar` for all real `omega` is certified iff
/// `audit.j_intertwining_holds` is `true`.
pub fn verify_anticommuting_kyp_no_gain(
    params: AnticommutingNoGainParams,
) -> Result<AnticommutingNoGainAudit, HallPollutionKypCycleReject> {
    let mut i = 0_usize;
    while i < 2 {
        let mut j = 0_usize;
        while j < 2 {
            if params.ep[i][j].unsigned_abs() > 10_000 || params.ed[i][j].unsigned_abs() > 10_000 {
                return Err(HallPollutionKypCycleReject::Domain);
            }
            j += 1;
        }
        i += 1;
    }

    // J = [[0, -1], [1, 0]]. For A = [[a, b], [c, d]]:
    //   J A = [[-c, -d], [a, b]],  -A J = [[-b, a], [-d, c]].
    // So J A == -A J iff a == -d and b == c.
    let ep_intertwines = params.ep[0][0] == -params.ep[1][1] && params.ep[0][1] == params.ep[1][0];
    let ed_intertwines = params.ed[0][0] == -params.ed[1][1] && params.ed[0][1] == params.ed[1][0];
    let j_intertwining_holds = ep_intertwines && ed_intertwines;

    // Check E_p E_d != E_d E_p.
    let mut noncommuting = false;
    let mut r = 0_usize;
    while r < 2 {
        let mut c = 0_usize;
        while c < 2 {
            let lhs = (params.ep[r][0] as i128) * (params.ed[0][c] as i128)
                + (params.ep[r][1] as i128) * (params.ed[1][c] as i128);
            let rhs = (params.ed[r][0] as i128) * (params.ep[0][c] as i128)
                + (params.ed[r][1] as i128) * (params.ep[1][c] as i128);
            if lhs != rhs {
                noncommuting = true;
            }
            c += 1;
        }
        r += 1;
    }

    Ok(AnticommutingNoGainAudit {
        j_intertwining_holds,
        channels_noncommuting: noncommuting,
    })
}

fn u512_mul_u64_checked(a: U512, b: u64) -> Result<U512, HallPollutionKypCycleReject> {
    match u512_mul_u64(a, b) {
        Some(v) => Ok(v),
        None => Err(HallPollutionKypCycleReject::Overflow),
    }
}

/// Audit the exact `M`-phase equal-diagonal transformed-correlation cycle product law
/// `prod (1 - x_j^2 - y_j^2) / (1 - x_j)^2 > prod r_j^2` (Prop. T3.3). `Ok(audit)`
/// indicates the audit completed; only `audit.cycle_law_satisfied == true` certifies existence of
/// positive phase scales `u_j > 0` for `P_j = u_j [[1, rho_j], [conj(rho_j), 1]]` against
/// `T_j = r_j p q^*` on `p = (e_1 - e_2)/sqrt(2), q = (e_1 + e_2)/sqrt(2)`.
pub fn verify_periodic_cycle_product_law(
    params: PeriodicCycleParams,
) -> Result<PeriodicCycleAudit, HallPollutionKypCycleReject> {
    if params.phase_count == 0 || params.phase_count > MAX_CYCLE_PHASES {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    // Accumulate LHS = prod (rho_den^2 - x_num^2 - y_num^2) * r_den^2
    //        and RHS = prod (rho_den - x_num)^2 * r_num^2 in U512.
    let mut lhs = u512_from_u128(1);
    let mut rhs = u512_from_u128(1);
    let mut has_negative_correlation_phase = false;
    let mut has_imaginary_penalty = false;

    let mut i = 0_usize;
    while i < params.phase_count {
        let ph = params.phases[i];
        if ph.r_num == 0
            || ph.r_den == 0
            || ph.rho_den == 0
            || ph.r_num > MAX_CYCLE_RAT
            || ph.r_den > MAX_CYCLE_RAT
            || ph.rho_den > MAX_CYCLE_RAT
            || ph.x_num.unsigned_abs() > MAX_CYCLE_RAT
            || ph.y_num.unsigned_abs() > MAX_CYCLE_RAT
        {
            return Err(HallPollutionKypCycleReject::Domain);
        }

        let d2 = ph.rho_den * ph.rho_den;
        let x2 = ph.x_num.unsigned_abs() * ph.x_num.unsigned_abs();
        let y2 = ph.y_num.unsigned_abs() * ph.y_num.unsigned_abs();
        if x2 + y2 >= d2 {
            // Strict SPD requires |rho_j|^2 < 1.
            return Err(HallPollutionKypCycleReject::Domain);
        }
        let num_j = d2 - x2 - y2;
        let one_minus_x = ((ph.rho_den as i64) - ph.x_num) as u64;
        let den_j = one_minus_x * one_minus_x;

        if ph.x_num < 0 {
            has_negative_correlation_phase = true;
        }
        if ph.y_num != 0 {
            has_imaginary_penalty = true;
        }

        lhs = match u512_mul_u64_checked(lhs, num_j) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        lhs = match u512_mul_u64_checked(lhs, ph.r_den * ph.r_den) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        rhs = match u512_mul_u64_checked(rhs, den_j) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        rhs = match u512_mul_u64_checked(rhs, ph.r_num * ph.r_num) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

        i += 1;
    }

    Ok(PeriodicCycleAudit {
        cycle_law_satisfied: u512_lt(rhs, lhs),
        has_negative_correlation_phase,
        has_imaginary_penalty,
    })
}

/// Audit exact 32-byte complex-interval verifier memory strictly below the 1 GiB cap
/// (`total_bytes_with_reserve < 1_073_741_824`).
pub fn audit_periodic_streaming_memory(
    params: StreamingMemoryParams,
) -> Result<StreamingMemoryAudit, HallPollutionKypCycleReject> {
    if params.dim == 0
        || params.dim > MAX_STREAM_DIM
        || params.phases == 0
        || params.phases > MAX_STREAM_PHASES
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    let d = params.dim;
    let live_interval_scalars = match params.representation {
        StreamingRepresentation::SingleDenseHermitian => {
            // d * (d + 1) / 2 using exact bit shift (one of d, d + 1 is even).
            let prod = match d.checked_mul(d + 1_u64) {
                Some(v) => v,
                None => return Err(HallPollutionKypCycleReject::Overflow),
            };
            prod >> 1
        }
        StreamingRepresentation::AlternatingTwoPhaseStream => {
            if (d & 1_u64) != 0 || (params.phases & 1_u64) != 0 {
                return Err(HallPollutionKypCycleReject::Domain);
            }
            let pairs = d >> 1;
            match pairs.checked_mul(12_u64) {
                Some(v) => v,
                None => return Err(HallPollutionKypCycleReject::Overflow),
            }
        }
        StreamingRepresentation::CorrelatedTwoPhaseStream => {
            if (d & 1_u64) != 0 {
                return Err(HallPollutionKypCycleReject::Domain);
            }
            let pairs = d >> 1;
            match pairs.checked_mul(13_u64) {
                Some(v) => v,
                None => return Err(HallPollutionKypCycleReject::Overflow),
            }
        }
        StreamingRepresentation::SharedCorrelatedSinglePhase => {
            if (d & 1_u64) != 0 {
                return Err(HallPollutionKypCycleReject::Domain);
            }
            let pairs = d >> 1;
            match pairs.checked_mul(10_u64) {
                Some(v) => v,
                None => return Err(HallPollutionKypCycleReject::Overflow),
            }
        }
        StreamingRepresentation::BandedTwoPhase { half_bandwidth } => {
            if half_bandwidth >= d {
                return Err(HallPollutionKypCycleReject::Domain);
            }
            // Two packed lower bands: 2 * (d * (b + 1) - b * (b + 1) / 2) = 2 d (b + 1) - b (b + 1).
            let b = half_bandwidth;
            let t1 = match d.checked_mul(b + 1_u64) {
                Some(v) => match v.checked_mul(2_u64) {
                    Some(w) => w,
                    None => return Err(HallPollutionKypCycleReject::Overflow),
                },
                None => return Err(HallPollutionKypCycleReject::Overflow),
            };
            let t2 = match b.checked_mul(b + 1_u64) {
                Some(v) => v,
                None => return Err(HallPollutionKypCycleReject::Overflow),
            };
            t1 - t2
        }
    };

    let payload_bytes = match live_interval_scalars.checked_mul(INTERVAL_BYTES) {
        Some(v) => v,
        None => return Err(HallPollutionKypCycleReject::Overflow),
    };
    let total_bytes_with_reserve = match payload_bytes.checked_add(params.reserve_bytes) {
        Some(v) => v,
        None => return Err(HallPollutionKypCycleReject::Overflow),
    };

    Ok(StreamingMemoryAudit {
        live_interval_scalars,
        payload_bytes,
        total_bytes_with_reserve,
        fits_under_one_gib: total_bytes_with_reserve < ONE_GIB_BYTES,
    })
}
