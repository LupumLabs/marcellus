//! Core-only, division-free, overflow-free arithmetic verifiers for:
//! 1. 4D rank-1 KYP universal lower bounds (`1323/8`, `2499/16`), witness upper bracket
//!    (`35866978249191 / 156250000000`), spectral-gap criterion, and singular-corner rate floors.
//! 2. Near-scalar non-diagonal expander damping floors (`h/c`-free SOS versus Sylvester).
//! 3. Canonical stabilized Yee Hall strip-12, sharpened strip-7, and `D < sqrt(5)/2` breakdown.
//! 4. `O(p)` / `O(1)`-space streaming symbolic-exponent periodic Stein cycle verifiers over
//!    `{E, E^{-1}, rho J_0}` and total exact sign ordering in `Q(sqrt(5)) = Q(phi)`.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, safe Rust, zero heap allocations,
//! explicit `while` loops, zero closures, zero `?`, zero floats, and zero integer division or
//! modulo.

#![allow(clippy::question_mark)]

use crate::exact_limbs::{
    U256, u256_from_u128, u256_le, u256_lt, u256_mul, u256_mul_u64, u256_mul_u128_exact,
    u512_from_u256, u512_lt, u512_mul_u64,
};

/// Maximum magnitude for spectral-weight `(a, b)` and corner-rate rational numerators and
/// denominators in 4D rank-1 KYP audits (`j_num` and `j_den` accept the full positive `u64` range
/// so exact witness fractions such as `35866978249191 / 156250000000` can be audited directly).
pub const MAX_RANK1_KYP_PARAM: u64 = 1_000_000;
/// Maximum rational numerator/denominator for graph parameters `(c, d, kappa, h_0)` in expander
/// damping audits.
pub const MAX_EXPANDER_DAMPING_PARAM: u64 = 10_000;
/// Maximum rational numerator/denominator for candidate damping rate `eta` (accommodates
/// `1 / 10_506_240` and finer rational rates without overflowing `U256`).
pub const MAX_EXPANDER_ETA_PARAM: u64 = 100_000_000;
/// Maximum rational numerator/denominator for Yee strip-7 / strip-12 audits.
pub const MAX_YEE_STRIP_PARAM: u64 = 1_000_000;
/// Maximum rational numerator/denominator for generalized symbolic Stein scalar weights `a_j, rho`.
pub const MAX_STEIN_SCALAR_PARAM: u64 = 1_000_000;
/// Maximum step slice length accepted by [`verify_generalized_stein_holonomy_word`](super::verify_generalized_stein_holonomy_word).
pub const MAX_STEIN_WORD_LEN: usize = 1_000_000;

/// Sharpened 4D rank-1 KYP universal lower bound numerator (`1323 / 8`).
pub const RANK1_KYP_SHARP_FLOOR_NUM: u64 = 1_323;
/// Sharpened 4D rank-1 KYP universal lower bound denominator (`1323 / 8`).
pub const RANK1_KYP_SHARP_FLOOR_DEN: u64 = 8;

/// Coarser 4D rank-1 KYP universal lower bound numerator (`2499 / 16`).
pub const RANK1_KYP_COARSE_FLOOR_NUM: u64 = 2_499;
/// Coarser 4D rank-1 KYP universal lower bound denominator (`2499 / 16`).
pub const RANK1_KYP_COARSE_FLOOR_DEN: u64 = 16;

/// Reference upper comparison threshold numerator (`35866978249191 / 156250000000`); treating
/// this threshold as a feasible 4D rank-1 KYP upper bound is a caller premise not verified in the
/// companion Lean file.
pub const RANK1_KYP_WITNESS_UPPER_NUM: u64 = 35_866_978_249_191;
/// Reference upper comparison threshold denominator (`35866978249191 / 156250000000`).
pub const RANK1_KYP_WITNESS_UPPER_DEN: u64 = 156_250_000_000;

/// Coarse 4D rank-1 singular-corner `[0, 8]` scaling floor numerator (`2025 / 1024`).
pub const RANK1_KYP_CORNER_COARSE_NUM: u64 = 2_025;
/// Coarse 4D rank-1 singular-corner `[0, 8]` scaling floor denominator (`2025 / 1024`).
pub const RANK1_KYP_CORNER_COARSE_DEN: u64 = 1_024;

/// Sharp 4D rank-1 singular-corner `[0, 6]` scaling floor numerator (`442225 / 126144`).
pub const RANK1_KYP_CORNER_SHARP_NUM: u64 = 442_225;
/// Sharp 4D rank-1 singular-corner `[0, 6]` scaling floor denominator (`442225 / 126144`).
pub const RANK1_KYP_CORNER_SHARP_DEN: u64 = 126_144;

/// Canonical strip-12 physical coercivity floor numerator (`607 / 784`).
pub const YEE_STRIP12_COERCIVITY_NUM: u64 = 607;
/// Canonical strip-12 physical coercivity floor denominator (`607 / 784`).
pub const YEE_STRIP12_COERCIVITY_DEN: u64 = 784;

/// Sharpened strip-7 physical coercivity floor numerator on `tau <= 1/2` (`1318231 / 1960000`).
pub const YEE_STRIP7_LO_COERCIVITY_NUM: u64 = 1_318_231;
/// Sharpened strip-7 physical coercivity floor denominator on `tau <= 1/2` (`1318231 / 1960000`).
pub const YEE_STRIP7_LO_COERCIVITY_DEN: u64 = 1_960_000;

/// Sharpened strip-7 physical coercivity floor numerator on `1/2 <= tau <= 1` (`2131 / 2401`).
pub const YEE_STRIP7_HI_COERCIVITY_NUM: u64 = 2_131;
/// Sharpened strip-7 physical coercivity floor denominator on `1/2 <= tau <= 1` (`2131 / 2401`).
pub const YEE_STRIP7_HI_COERCIVITY_DEN: u64 = 2_401;

/// Low-level rejection reason returned by `core`-only kernel verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rank1KypStrip7SteinReject {
    /// Positivity, ordering, or documented parameter cap failed.
    Domain,
    /// Strict periodic Stein contraction, phase ordering, or holonomy closure failed.
    CertificateFailed,
    /// Checked fixed-width limb or exponent arithmetic overflowed.
    Overflow,
}

/// Exact sign classification in `Q(sqrt(5)) = Q(phi)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuadFieldSign {
    /// Strictly negative.
    Negative,
    /// Identically zero (`u == 0 && v == 0`).
    Zero,
    /// Strictly positive.
    Positive,
}

// ---------------------------------------------------------------------------
// 1. 4D Rank-1 KYP Universal Lower Bounds, Spectral Criterion, & Corner Floors
// ---------------------------------------------------------------------------

/// Exact rational parameters for the 4D rank-1 KYP bracket, spectral gap, and corner-rate audit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rank1KypBracketCornerParams {
    /// Positive numerator of candidate invariant `J = j_num / j_den > 0`.
    pub j_num: u64,
    /// Positive denominator of `J`.
    pub j_den: u64,
    /// Signed numerator of spectral weight `a = a_num / a_den` (`|a_num| <= MAX_RANK1_KYP_PARAM`).
    pub a_num: i64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Signed numerator of spectral weight `b = b_num / b_den` (`|b_num| <= MAX_RANK1_KYP_PARAM`).
    pub b_num: i64,
    /// Positive denominator of `b`.
    pub b_den: u64,
    /// Nonnegative numerator of candidate singular-corner rate `c = corner_rate_num / corner_rate_den`.
    pub corner_rate_num: u64,
    /// Positive denominator of `c`.
    pub corner_rate_den: u64,
}

/// Exact audit outcome for [`verify_rank1_kyp_bracket_and_corner`](super::verify_rank1_kyp_bracket_and_corner).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rank1KypBracketCornerAudit {
    /// Exact scalar threshold comparison `J <= 1323/8`; see the wrapper
    /// [`super::verify_rank1_kyp_bracket_and_corner`] for the conditional scalar premises required
    /// to interpret this as a normalized 4D rank-1 KYP feasibility refutation.
    pub j_refuted_by_1323_8: bool,
    /// Exact scalar threshold comparison `J <= 2499/16`; see the wrapper
    /// [`super::verify_rank1_kyp_bracket_and_corner`] for the conditional scalar premises required
    /// to interpret this as a normalized 4D rank-1 KYP feasibility refutation.
    pub j_refuted_by_2499_16: bool,
    /// Exact scalar comparison `J >= 35866978249191 / 156250000000`.
    pub j_at_or_above_witness_upper: bool,
    /// Whether `35 (a^2 - b^2)^2 < 2 a^2 + 2 b^2 + 1` (which implies `||a| - |b|| < 1 / sqrt(5)`).
    pub spectral_gap_satisfied: bool,
    /// Whether `corner_rate < 2025/1024`.
    pub corner_rate_below_coarse_2025_1024: bool,
    /// Whether `corner_rate < 442225/126144`.
    pub corner_rate_below_sharp_442225_126144: bool,
    /// Cleared spectral LHS `35 * (a_num^2 b_den^2 - b_num^2 a_den^2)^2`.
    pub spectral_lhs: U256,
    /// Cleared spectral RHS `(2 a_num^2 b_den^2 + 2 b_num^2 a_den^2 + a_den^2 b_den^2) * a_den^2 b_den^2`.
    pub spectral_rhs: U256,
}

/// Audit 4D rank-1 KYP universal lower bounds, spectral-gap criterion, and singular-corner rate
/// floors in division-free `U256` arithmetic.
pub fn verify_rank1_kyp_bracket_and_corner(
    p: Rank1KypBracketCornerParams,
) -> Result<Rank1KypBracketCornerAudit, Rank1KypStrip7SteinReject> {
    let a_abs = p.a_num.unsigned_abs();
    let b_abs = p.b_num.unsigned_abs();
    if p.j_num == 0
        || p.j_den == 0
        || a_abs > MAX_RANK1_KYP_PARAM
        || p.a_den == 0
        || p.a_den > MAX_RANK1_KYP_PARAM
        || b_abs > MAX_RANK1_KYP_PARAM
        || p.b_den == 0
        || p.b_den > MAX_RANK1_KYP_PARAM
        || p.corner_rate_num > MAX_RANK1_KYP_PARAM
        || p.corner_rate_den == 0
        || p.corner_rate_den > MAX_RANK1_KYP_PARAM
    {
        return Err(Rank1KypStrip7SteinReject::Domain);
    }

    let jn = u128::from(p.j_num);
    let jd = u128::from(p.j_den);
    let j_refuted_by_1323_8 =
        u128::from(RANK1_KYP_SHARP_FLOOR_DEN) * jn <= u128::from(RANK1_KYP_SHARP_FLOOR_NUM) * jd;
    let j_refuted_by_2499_16 =
        u128::from(RANK1_KYP_COARSE_FLOOR_DEN) * jn <= u128::from(RANK1_KYP_COARSE_FLOOR_NUM) * jd;

    let witness_lhs = u256_mul_u128_exact(u128::from(RANK1_KYP_WITNESS_UPPER_DEN), jn);
    let witness_rhs = u256_mul_u128_exact(u128::from(RANK1_KYP_WITNESS_UPPER_NUM), jd);
    let j_at_or_above_witness_upper = u256_le(witness_rhs, witness_lhs);

    // Spectral criterion: 35 (a^2 - b^2)^2 < 2 a^2 + 2 b^2 + 1.
    let an = u128::from(a_abs);
    let ad = u128::from(p.a_den);
    let bn = u128::from(b_abs);
    let bd = u128::from(p.b_den);
    let a_scaled = an * bd; // <= 1e12
    let b_scaled = bn * ad; // <= 1e12
    let d_scaled = ad * bd; // <= 1e12
    let a2 = a_scaled * a_scaled; // <= 1e24
    let b2 = b_scaled * b_scaled; // <= 1e24
    let d2 = d_scaled * d_scaled; // <= 1e24
    let diff = a2.abs_diff(b2);
    let diff_sq = u256_mul_u128_exact(diff, diff);
    let Some(spectral_lhs) = u256_mul_u64(diff_sq, 35) else {
        return Err(Rank1KypStrip7SteinReject::Overflow);
    };
    let spectral_rhs = u256_mul_u128_exact(2u128 * a2 + 2u128 * b2 + d2, d2);
    let spectral_gap_satisfied = u256_lt(spectral_lhs, spectral_rhs);

    let cn = u128::from(p.corner_rate_num);
    let cd = u128::from(p.corner_rate_den);
    let corner_rate_below_coarse_2025_1024 =
        u128::from(RANK1_KYP_CORNER_COARSE_DEN) * cn < u128::from(RANK1_KYP_CORNER_COARSE_NUM) * cd;
    let corner_rate_below_sharp_442225_126144 =
        u128::from(RANK1_KYP_CORNER_SHARP_DEN) * cn < u128::from(RANK1_KYP_CORNER_SHARP_NUM) * cd;

    Ok(Rank1KypBracketCornerAudit {
        j_refuted_by_1323_8,
        j_refuted_by_2499_16,
        j_at_or_above_witness_upper,
        spectral_gap_satisfied,
        corner_rate_below_coarse_2025_1024,
        corner_rate_below_sharp_442225_126144,
        spectral_lhs,
        spectral_rhs,
    })
}

// ---------------------------------------------------------------------------
// 2. Near-Scalar Non-Diagonal Expander Damping Floor (h/c-Free SOS vs Sylvester)
// ---------------------------------------------------------------------------

/// Exact rational parameters for the near-scalar non-diagonal expander damping floor audit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpanderSosDampingParams {
    /// Positive numerator of Hamiltonian shift `c = c_num / c_den > 0`.
    pub c_num: u64,
    /// Positive denominator of `c`.
    pub c_den: u64,
    /// Regular graph degree `d >= 1`.
    pub d: u64,
    /// Numerator of metric condition number `kappa = kappa_num / kappa_den > 1`.
    pub kappa_num: u64,
    /// Positive denominator of `kappa` (`kappa_den < kappa_num`).
    pub kappa_den: u64,
    /// Positive numerator of edge-expansion constant `h_0 = h0_num / h0_den > 0`.
    pub h0_num: u64,
    /// Positive denominator of `h_0`.
    pub h0_den: u64,
    /// Graph vertex count `n >= 1`.
    pub n: u64,
    /// Treewidth cap `k = tw(G(P))`.
    pub treewidth_k: u64,
    /// Positive numerator of candidate damping rate `eta = eta_num / eta_den > 0`.
    pub eta_num: u64,
    /// Positive denominator of `eta`.
    pub eta_den: u64,
}

/// Exact audit outcome for [`verify_near_scalar_expander_damping_floor`](super::verify_near_scalar_expander_damping_floor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpanderSosDampingAudit {
    /// Whether `(kappa - 1) (c + d) < kappa + 1`, so `q = (kappa + 1 - (c + d)(kappa - 1)) / 2 > 0`.
    pub near_scalar_margin_positive: bool,
    /// Whether `n * h_0 >= 8 * d * (treewidth_k + 1)`.
    pub separator_threshold_met: bool,
    /// Exact scalar comparison: `near_scalar_margin_positive`, `separator_threshold_met`, and
    /// `eta < h_0 q^2 / (8 kappa^2 D)`; see [`super::verify_near_scalar_expander_damping_floor`]
    /// for the caller-supplied commutator, residual, and separator estimates required to interpret
    /// this as Lyapunov infeasibility.
    pub eta_refuted_by_sos_floor: bool,
    /// Exact scalar comparison: `near_scalar_margin_positive`, `separator_threshold_met`, and
    /// `eta <= h_0 q^2 / (8 kappa^2 D)`.
    pub eta_at_or_below_sos_floor: bool,
    /// Exact scalar comparison: `near_scalar_margin_positive`, `separator_threshold_met`, and
    /// `eta < h_0 q^2 / (8 (1 + h/c) kappa^2 D)`; see
    /// [`super::verify_near_scalar_expander_damping_floor`] for the caller-supplied commutator,
    /// residual, and separator estimates required to interpret this as Lyapunov infeasibility.
    pub eta_refuted_by_sylvester_floor: bool,
    /// Cleared `h/c`-free SOS floor LHS `8 eta_num h0_den q_den^2 kappa_num^2 D_num`
    /// (zero when `near_scalar_margin_positive` is `false`).
    pub sos_lhs: U256,
    /// Cleared `h/c`-free SOS floor RHS `eta_den h0_num q_num^2 kappa_den^2 D_den`
    /// (zero when `near_scalar_margin_positive` is `false`).
    pub sos_rhs: U256,
}

/// Checked product `U256 * u128` via `u256_mul`.
fn mul_u256_u128(a: U256, b: u128) -> Result<U256, Rank1KypStrip7SteinReject> {
    match u256_mul(a, u256_from_u128(b)) {
        Some(v) => Ok(v),
        None => Err(Rank1KypStrip7SteinReject::Overflow),
    }
}

/// Audit the near-scalar non-diagonal expander damping floor in division-free `U256` arithmetic.
pub fn verify_near_scalar_expander_damping_floor(
    p: ExpanderSosDampingParams,
) -> Result<ExpanderSosDampingAudit, Rank1KypStrip7SteinReject> {
    if p.c_num == 0
        || p.c_den == 0
        || p.c_num > MAX_EXPANDER_DAMPING_PARAM
        || p.c_den > MAX_EXPANDER_DAMPING_PARAM
        || p.d == 0
        || p.d > MAX_EXPANDER_DAMPING_PARAM
        || p.kappa_den == 0
        || p.kappa_num <= p.kappa_den
        || p.kappa_num > MAX_EXPANDER_DAMPING_PARAM
        || p.kappa_den > MAX_EXPANDER_DAMPING_PARAM
        || p.h0_num == 0
        || p.h0_den == 0
        || p.h0_num > MAX_EXPANDER_DAMPING_PARAM
        || p.h0_den > MAX_EXPANDER_DAMPING_PARAM
        || p.n == 0
        || p.eta_num == 0
        || p.eta_den == 0
        || p.eta_num > MAX_EXPANDER_ETA_PARAM
        || p.eta_den > MAX_EXPANDER_ETA_PARAM
    {
        return Err(Rank1KypStrip7SteinReject::Domain);
    }

    let cn = u128::from(p.c_num);
    let cd = u128::from(p.c_den);
    let d = u128::from(p.d);
    let kn = u128::from(p.kappa_num);
    let kd = u128::from(p.kappa_den);
    let h0n = u128::from(p.h0_num);
    let h0d = u128::from(p.h0_den);
    let n = u128::from(p.n);
    let kp1 = u128::from(p.treewidth_k) + 1u128;
    let en = u128::from(p.eta_num);
    let ed = u128::from(p.eta_den);

    // Separator threshold: `n * h0_num >= 8 * d * (k + 1) * h0_den`.
    let sep_lhs = u256_mul_u128_exact(n, h0n);
    let sep_rhs = u256_mul_u128_exact(8u128 * d * h0d, kp1);
    let separator_threshold_met = u256_le(sep_rhs, sep_lhs);

    // Near-scalar margin: `q = ((kn + kd) * cd - (cn + d * cd) * (kn - kd)) / (2 * cd * kd)`.
    let q_pos_part = (kn + kd) * cd;
    let q_neg_part = (cn + d * cd) * (kn - kd);
    if q_pos_part <= q_neg_part {
        return Ok(ExpanderSosDampingAudit {
            near_scalar_margin_positive: false,
            separator_threshold_met,
            eta_refuted_by_sos_floor: false,
            eta_at_or_below_sos_floor: false,
            eta_refuted_by_sylvester_floor: false,
            sos_lhs: [0; 4],
            sos_rhs: [0; 4],
        });
    }

    let q_num = q_pos_part - q_neg_part; // <= 2e8
    let q_den = 2u128 * cd * kd; // <= 2e8

    // `h = H_n / cd`, `D = D_num / D_den` with `D_den = cn * cd^2`.
    let h_num = cn + 2u128 * d * cd; // <= 2.0001e8
    let d_den = cn * cd * cd; // <= 1e12
    let d_num = 8u128 * d_den + 4u128 * h_num * (cd + h_num) * (cn + cd); // <= 3.3e21

    // SOS floor comparison:
    // LHS = `8 * en * h0d * q_den^2 * kn^2 * d_num`
    // RHS = `ed * h0n * q_num^2 * kd^2 * d_den`.
    let l1 = u256_mul_u128_exact(8u128 * en * h0d, q_den * q_den);
    let l2 = match mul_u256_u128(l1, kn * kn) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let sos_lhs = match mul_u256_u128(l2, d_num) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let r1 = u256_mul_u128_exact(ed * h0n, q_num * q_num);
    let r2 = match mul_u256_u128(r1, kd * kd) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let sos_rhs = match mul_u256_u128(r2, d_den) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let eta_refuted_by_sos_floor = separator_threshold_met && u256_lt(sos_lhs, sos_rhs);
    let eta_at_or_below_sos_floor = separator_threshold_met && u256_le(sos_lhs, sos_rhs);

    // Sylvester factor `1 + h/c = (cn + h_num) / cn`:
    // `eta < floor_sos / (1 + h/c) <=> (cn + h_num) * sos_lhs < cn * sos_rhs`.
    let sylv_lhs = match mul_u256_u128(sos_lhs, cn + h_num) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let sylv_rhs = match mul_u256_u128(sos_rhs, cn) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let eta_refuted_by_sylvester_floor = separator_threshold_met && u256_lt(sylv_lhs, sylv_rhs);

    Ok(ExpanderSosDampingAudit {
        near_scalar_margin_positive: true,
        separator_threshold_met,
        eta_refuted_by_sos_floor,
        eta_at_or_below_sos_floor,
        eta_refuted_by_sylvester_floor,
        sos_lhs,
        sos_rhs,
    })
}

// ---------------------------------------------------------------------------
// 3. Canonical Stabilized Yee Strip-12, Sharpened Strip-7, & D < sqrt(5)/2 Breakdown
// ---------------------------------------------------------------------------

/// Exact rational parameters for stabilized Yee Hall strip-7, strip-12, and breakdown checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct YeeStrip7Params {
    /// Nonnegative numerator of dimensionless Hall parameter `b = b_num / b_den >= 0`.
    pub b_num: u64,
    /// Positive denominator of `b`.
    pub b_den: u64,
    /// Positive numerator of mesh spacing `h = h_num / h_den > 0`.
    pub h_num: u64,
    /// Positive denominator of `h`.
    pub h_den: u64,
    /// Positive numerator of spectral coercivity scale `r = r_num / r_den > 0`.
    pub r_num: u64,
    /// Positive denominator of `r`.
    pub r_den: u64,
    /// Nonnegative numerator of normal-layer exponential decay `tau = tau_num / tau_den >= 0`.
    pub tau_num: u64,
    /// Positive denominator of `tau`.
    pub tau_den: u64,
    /// Positive numerator of candidate strip denominator `D = d_num / d_den > 0`.
    pub d_num: u64,
    /// Positive denominator of `D`.
    pub d_den: u64,
}

/// Exact audit outcome for [`verify_yee_strip7_and_strip12_margin`](super::verify_yee_strip7_and_strip12_margin).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct YeeStrip7Audit {
    /// Whether `tau <= 1`.
    pub tau_le_one: bool,
    /// Whether `tau <= 1/2`.
    pub tau_le_half: bool,
    /// Exact strip-12 membership comparison `tau <= 1` and `12 (1 + b) tau <= h r`; see
    /// [`super::verify_yee_strip7_and_strip12_margin`] for the spectral (`sqrt(Q) <= r`,
    /// `sqrt(Q) <= 2 sqrt(2) / h`) and weighted-operator premises required to deduce the
    /// `607/784` coercivity floor and `< 2` prefactor bound.
    pub within_strip_12: bool,
    /// Exact strip-7 membership comparison `tau <= 1` and `7 (1 + b) tau <= h r`; see
    /// [`super::verify_yee_strip7_and_strip12_margin`] for the spectral (`sqrt(Q) <= r`,
    /// `sqrt(Q) <= 2 sqrt(2) / h`) and weighted-operator premises required to deduce the
    /// `1318231/1960000` / `2131/2401` coercivity floors and `< 2` prefactor bound.
    pub within_strip_7: bool,
    /// Exact scalar comparison `4 D^2 < 5` (`D < sqrt(5)/2`); see
    /// [`super::verify_yee_strip7_and_strip12_margin`] for the scalar-expression witness and
    /// external lattice-mode premise.
    pub d_below_breakdown_sqrt5_div_2: bool,
    /// Cleared strip-7 LHS `7 * (b_den + b_num) * tau_num * h_den * r_den`.
    pub strip7_lhs: U256,
    /// Cleared strip-7 RHS `h_num * r_num * b_den * tau_den`.
    pub strip7_rhs: U256,
}

/// Audit stabilized Yee Hall strip-12, sharpened strip-7, and `D < sqrt(5)/2` breakdown in
/// division-free `U256` arithmetic.
pub fn verify_yee_strip7_and_strip12_margin(
    p: YeeStrip7Params,
) -> Result<YeeStrip7Audit, Rank1KypStrip7SteinReject> {
    if p.b_den == 0
        || p.b_num > MAX_YEE_STRIP_PARAM
        || p.b_den > MAX_YEE_STRIP_PARAM
        || p.h_num == 0
        || p.h_den == 0
        || p.h_num > MAX_YEE_STRIP_PARAM
        || p.h_den > MAX_YEE_STRIP_PARAM
        || p.r_num == 0
        || p.r_den == 0
        || p.r_num > MAX_YEE_STRIP_PARAM
        || p.r_den > MAX_YEE_STRIP_PARAM
        || p.tau_den == 0
        || p.tau_num > MAX_YEE_STRIP_PARAM
        || p.tau_den > MAX_YEE_STRIP_PARAM
        || p.d_num == 0
        || p.d_den == 0
        || p.d_num > MAX_YEE_STRIP_PARAM
        || p.d_den > MAX_YEE_STRIP_PARAM
    {
        return Err(Rank1KypStrip7SteinReject::Domain);
    }

    let bn = u128::from(p.b_num);
    let bd = u128::from(p.b_den);
    let hn = u128::from(p.h_num);
    let hd = u128::from(p.h_den);
    let rn = u128::from(p.r_num);
    let rd = u128::from(p.r_den);
    let tn = u128::from(p.tau_num);
    let td = u128::from(p.tau_den);
    let dn = u128::from(p.d_num);
    let dd = u128::from(p.d_den);

    let tau_le_one = tn <= td;
    let tau_le_half = 2u128 * tn <= td;

    // Base product `(1 + b) * tau` vs `h * r`:
    // base_lhs = `(bd + bn) * tn * hd * rd`, base_rhs = `hn * rn * bd * td`.
    let base_lhs = u256_mul_u128_exact((bd + bn) * tn, hd * rd);
    let base_rhs = u256_mul_u128_exact(hn * rn, bd * td);

    let Some(strip12_lhs) = u256_mul_u64(base_lhs, 12) else {
        return Err(Rank1KypStrip7SteinReject::Overflow);
    };
    let Some(strip7_lhs) = u256_mul_u64(base_lhs, 7) else {
        return Err(Rank1KypStrip7SteinReject::Overflow);
    };

    let within_strip_12 = tau_le_one && u256_le(strip12_lhs, base_rhs);
    let within_strip_7 = tau_le_one && u256_le(strip7_lhs, base_rhs);
    let d_below_breakdown_sqrt5_div_2 = 4u128 * dn * dn < 5u128 * dd * dd;

    Ok(YeeStrip7Audit {
        tau_le_one,
        tau_le_half,
        within_strip_12,
        within_strip_7,
        d_below_breakdown_sqrt5_div_2,
        strip7_lhs,
        strip7_rhs: base_rhs,
    })
}

// ---------------------------------------------------------------------------
// 4. Streaming Symbolic-Exponent Periodic Stein Verifiers & Exact Q(phi) Sign
// ---------------------------------------------------------------------------

/// Generator step in a generalized periodic Stein word over `{E, E^{-1}, rho J_0}`
/// (`E = [[2, 1], [1, 1]]`, `J_0 = [[0, 1], [-1, 0]]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SteinWordOp {
    /// Forward hyperbolic step `A = E`, updating `q -> q + 1`, requiring `a_cur > a_next`.
    ForwardE,
    /// Inverse hyperbolic step `A = E^{-1}`, updating `q -> q - 1`, requiring `a_cur > a_next`.
    InverseE,
    /// Scaled symplectic swap `A = (rho_num / rho_den) J_0` (`rho > 0`), updating `q -> -q`,
    /// requiring `a_cur > rho^2 * a_next`.
    SwapJ0 {
        /// Positive numerator of swap scale `rho`.
        rho_num: u64,
        /// Positive denominator of swap scale `rho`.
        rho_den: u64,
    },
}

/// One symbolic phase `(A_j, a_j)` of a holonomy-closed periodic Stein word (`N_j = a_j E^{-2 q_j}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SteinSymbolicStep {
    /// Generator applied at phase `j`.
    pub op: SteinWordOp,
    /// Positive numerator of scalar weight `a_j = a_num / a_den > 0`.
    pub a_num: u64,
    /// Positive denominator of `a_j`.
    pub a_den: u64,
}

/// Exact audit outcome for [`verify_generalized_stein_holonomy_word`](super::verify_generalized_stein_holonomy_word).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GeneralizedSteinWordAudit {
    /// Period length `p = steps.len() >= 1`.
    pub period: usize,
    /// Initial and closing exponent `q_0 == q_p`.
    pub q0: i64,
    /// Maximum `|q_j|` reached along the cycle (`0 <= j < p`).
    pub max_abs_q: u64,
    /// Number of `SwapJ0` phases in the word.
    pub swap_count: usize,
}

/// Verify a holonomy-closed periodic Stein word over `{E, E^{-1}, rho J_0}` in `O(p)` time and
/// `O(1)` stack space, with zero heap allocation and zero matrix expansion.
pub fn verify_generalized_stein_holonomy_word(
    q0: i64,
    steps: &[SteinSymbolicStep],
) -> Result<GeneralizedSteinWordAudit, Rank1KypStrip7SteinReject> {
    if steps.is_empty() || steps.len() > MAX_STEIN_WORD_LEN {
        return Err(Rank1KypStrip7SteinReject::Domain);
    }

    // Validate all step domains first so malformed steps never masquerade as certificate failure.
    let mut idx = 0_usize;
    while idx < steps.len() {
        let s = steps[idx];
        if s.a_num == 0
            || s.a_den == 0
            || s.a_num > MAX_STEIN_SCALAR_PARAM
            || s.a_den > MAX_STEIN_SCALAR_PARAM
        {
            return Err(Rank1KypStrip7SteinReject::Domain);
        }
        if let SteinWordOp::SwapJ0 { rho_num, rho_den } = s.op
            && (rho_num == 0
                || rho_den == 0
                || rho_num > MAX_STEIN_SCALAR_PARAM
                || rho_den > MAX_STEIN_SCALAR_PARAM)
        {
            return Err(Rank1KypStrip7SteinReject::Domain);
        }
        idx += 1;
    }

    let mut q = q0;
    let mut max_abs_q = q.unsigned_abs();
    let mut swap_count = 0_usize;

    let mut j = 0_usize;
    while j < steps.len() {
        let cur = steps[j];
        let next_idx = if j + 1 < steps.len() { j + 1 } else { 0 };
        let next = steps[next_idx];

        let an_cur = u128::from(cur.a_num);
        let ad_cur = u128::from(cur.a_den);
        let an_next = u128::from(next.a_num);
        let ad_next = u128::from(next.a_den);

        match cur.op {
            SteinWordOp::ForwardE => {
                if an_cur * ad_next <= an_next * ad_cur {
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                q = match q.checked_add(1) {
                    Some(v) => v,
                    None => return Err(Rank1KypStrip7SteinReject::Overflow),
                };
            }
            SteinWordOp::InverseE => {
                if an_cur * ad_next <= an_next * ad_cur {
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                q = match q.checked_sub(1) {
                    Some(v) => v,
                    None => return Err(Rank1KypStrip7SteinReject::Overflow),
                };
            }
            SteinWordOp::SwapJ0 { rho_num, rho_den } => {
                let rn = u128::from(rho_num);
                let rd = u128::from(rho_den);
                let lhs = u256_mul_u128_exact(an_cur * ad_next, rd * rd);
                let rhs = u256_mul_u128_exact(an_next * ad_cur, rn * rn);
                if !u256_lt(rhs, lhs) {
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                q = match q.checked_neg() {
                    Some(v) => v,
                    None => return Err(Rank1KypStrip7SteinReject::Overflow),
                };
                swap_count += 1;
            }
        }

        let abs_q = q.unsigned_abs();
        if abs_q > max_abs_q {
            max_abs_q = abs_q;
        }
        j += 1;
    }

    if q != q0 {
        return Err(Rank1KypStrip7SteinReject::CertificateFailed);
    }

    Ok(GeneralizedSteinWordAudit {
        period: steps.len(),
        q0,
        max_abs_q,
        swap_count,
    })
}

/// Operation step for the canonical `(2k + 1)`-phase Fibonacci periodic Stein cycle
/// `E^k E^{-k} (J_0 / 2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanonicalSteinOp {
    /// Forward step `E` (phases `0..k`).
    ForwardE,
    /// Inverse step `E^{-1}` (phases `k..2k`).
    InverseE,
    /// Final contraction swap `J_0 / 2` (phase `2k`).
    HalfSwapJ0,
}

/// Exact audit outcome of [`CanonicalSteinCycleVerifier::finish`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CanonicalSteinCycleAudit {
    /// Half-period parameter `k` (`1 <= k <= u64::MAX / 4`).
    pub k: u64,
    /// Total verified phase count `2 k + 1`.
    pub period: u64,
    /// Starting scalar weight `a_0 = 4 k`.
    pub initial_weight: u64,
    /// Closing wraparound residual coefficient `k` (`R_{2k} = k I`).
    pub wraparound_residual_scalar: u64,
}

/// `O(1)`-memory fail-closed streaming verifier for the canonical `(2k + 1)`-phase periodic Stein
/// cycle `E^k E^{-k} (J_0 / 2)` with `N_j = (4 k - j) E^{-2 min(j, 2k - j)}`.
///
/// Accepts single operations (`step_op`) or run-length compressed blocks (`step_run`), enabling
/// exact verification up to `k = u64::MAX / 4` without heap allocation or matrix expansion.
/// Fail-closed invariant: if any `step_op` or `step_run` call returns an error (including a
/// trailing operation after phase `2k`), the verifier permanently latches a poisoned state so
/// every subsequent step and [`Self::finish`] return `Err(CertificateFailed)`. Move-only (neither
/// `Copy` nor `Clone`) so callers cannot retain an unpoisoned snapshot across stream handoffs.
#[derive(Debug, PartialEq, Eq)]
pub struct CanonicalSteinCycleVerifier {
    k: u64,
    phase: u64,
    q: u64,
    a_cur: u64,
    completed: bool,
    poisoned: bool,
}

impl CanonicalSteinCycleVerifier {
    /// Construct a new streaming verifier for `1 <= k <= u64::MAX / 4`.
    pub const fn new(k: u64) -> Result<Self, Rank1KypStrip7SteinReject> {
        if k == 0 {
            return Err(Rank1KypStrip7SteinReject::Domain);
        }
        let Some(a0) = k.checked_mul(4) else {
            return Err(Rank1KypStrip7SteinReject::Overflow);
        };
        Ok(Self {
            k,
            phase: 0,
            q: 0,
            a_cur: a0,
            completed: false,
            poisoned: false,
        })
    }

    /// Consume a single operation step at the current phase.
    pub fn step_op(&mut self, op: CanonicalSteinOp) -> Result<(), Rank1KypStrip7SteinReject> {
        self.step_run(op, 1)
    }

    /// Consume a run of `count >= 1` identical operations in `O(1)` time, enforcing exact phase
    /// boundaries, exponent updates (`0 -> k -> 0 -> 0`), and scalar contraction steps.
    ///
    /// On any rejection, permanently poisons the verifier so [`Self::finish`] cannot succeed.
    pub fn step_run(
        &mut self,
        op: CanonicalSteinOp,
        count: u64,
    ) -> Result<(), Rank1KypStrip7SteinReject> {
        if self.poisoned {
            return Err(Rank1KypStrip7SteinReject::CertificateFailed);
        }
        if count == 0 {
            self.poisoned = true;
            return Err(Rank1KypStrip7SteinReject::Domain);
        }
        if self.completed {
            self.poisoned = true;
            return Err(Rank1KypStrip7SteinReject::CertificateFailed);
        }
        let two_k = self.k + self.k;
        match op {
            CanonicalSteinOp::ForwardE => {
                if self.phase >= self.k {
                    self.poisoned = true;
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                let rem = self.k - self.phase;
                if count > rem {
                    self.poisoned = true;
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                self.phase += count;
                self.q += count;
                self.a_cur -= count;
                Ok(())
            }
            CanonicalSteinOp::InverseE => {
                if self.phase < self.k || self.phase >= two_k {
                    self.poisoned = true;
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                let rem = two_k - self.phase;
                if count > rem {
                    self.poisoned = true;
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                self.phase += count;
                self.q -= count;
                self.a_cur -= count;
                Ok(())
            }
            CanonicalSteinOp::HalfSwapJ0 => {
                if self.phase != two_k || count != 1 || self.q != 0 {
                    self.poisoned = true;
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                // Wraparound check: `a_{2k} = 2k`, `a_0 = 4k`, `rho = 1/2` -> `4 * a_{2k} > a_0`,
                // with exact residual `(a_{2k} - (1/4) a_0) I = k I`.
                let a0 = self.k * 4;
                if u128::from(self.a_cur) * 4u128 <= u128::from(a0) {
                    self.poisoned = true;
                    return Err(Rank1KypStrip7SteinReject::CertificateFailed);
                }
                self.phase += 1;
                self.completed = true;
                Ok(())
            }
        }
    }

    /// Finalize the stream, certifying full `(2k + 1)`-phase completion, zero prior rejections,
    /// and holonomy closure.
    pub const fn finish(self) -> Result<CanonicalSteinCycleAudit, Rank1KypStrip7SteinReject> {
        let period = self.k + self.k + 1;
        if self.poisoned || !self.completed || self.phase != period || self.q != 0 {
            return Err(Rank1KypStrip7SteinReject::CertificateFailed);
        }
        Ok(CanonicalSteinCycleAudit {
            k: self.k,
            period,
            initial_weight: self.k * 4,
            wraparound_residual_scalar: self.k,
        })
    }
}

/// Verify an explicit slice of [`CanonicalSteinOp`] steps against the canonical `(2k + 1)`-phase
/// cycle `E^k E^{-k} (J_0 / 2)`.
pub fn verify_canonical_stein_cycle_slice(
    k: u64,
    ops: &[CanonicalSteinOp],
) -> Result<CanonicalSteinCycleAudit, Rank1KypStrip7SteinReject> {
    let mut verifier = match CanonicalSteinCycleVerifier::new(k) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mut i = 0_usize;
    while i < ops.len() {
        if let Err(e) = verifier.step_op(ops[i]) {
            return Err(e);
        }
        i += 1;
    }
    verifier.finish()
}

/// Total, zero-overflow exact sign of `u + v * sqrt(5)` in `Q(sqrt(5)) = Q(phi)` for EVERY
/// `(u, v) : (i128, i128)` (including `i128::MIN` and `i128::MAX`).
///
/// Soundness rests on `quad_field_phi_no_rational_sqrt5` and `quad_field_sqrt5_sign_iff`
/// (in `proofs/Mhd/Frontiers/Rank1KypSosDampingStripStein.lean`).
pub const fn quad_field_sqrt5_sign(u: i128, v: i128) -> QuadFieldSign {
    if u == 0 && v == 0 {
        return QuadFieldSign::Zero;
    }
    if u >= 0 && v >= 0 {
        return QuadFieldSign::Positive;
    }
    if u <= 0 && v <= 0 {
        return QuadFieldSign::Negative;
    }
    // Opposite signs: compare |u|^2 vs 5 * |v|^2 in U512 (never overflows: 5 * (2^127)^2 < 2^257).
    let ua = u.unsigned_abs();
    let va = v.unsigned_abs();
    let u_sq = u512_from_u256(u256_mul_u128_exact(ua, ua));
    let v_sq = u512_from_u256(u256_mul_u128_exact(va, va));
    let five_v_sq = match u512_mul_u64(v_sq, 5) {
        Some(w) => w,
        None => [0; 8], // Unreachable: va <= 2^127 => 5 * va^2 < 2^257 < 2^512.
    };
    // Because (u, v) != (0, 0), u^2 != 5 v^2 strictly.
    let u_dominates = u512_lt(five_v_sq, u_sq);
    if u > 0 {
        if u_dominates {
            QuadFieldSign::Positive
        } else {
            QuadFieldSign::Negative
        }
    } else if u_dominates {
        QuadFieldSign::Negative
    } else {
        QuadFieldSign::Positive
    }
}

/// Total, zero-overflow exact sign of `a + b * phi` (`phi = (1 + sqrt(5)) / 2`) for every
/// `(a, b) : (i64, i64)`, using `2 (a + b phi) = (2 a + b) + b sqrt(5)`.
pub const fn quad_field_phi_sign_ab(a: i64, b: i64) -> QuadFieldSign {
    let u = 2i128 * (a as i128) + (b as i128);
    let v = b as i128;
    quad_field_sqrt5_sign(u, v)
}
