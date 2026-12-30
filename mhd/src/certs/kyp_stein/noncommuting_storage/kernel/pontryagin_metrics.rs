//! Pontryagin-to-Hilbert raw-kernel band contraction, negative-index lattice counts, root-free
//! parabolic block-SPD feasibility, exact `c^2 < 4 a alpha d` rotated-SPD diagonal iff, and
//! bipartite cancellation cycles.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::NoncommutingKypStorageReject;
use crate::exact_limbs::{u256_lt, u256_mul_u128_exact};

/// Inclusive rational numerator/denominator cap (`100_000`) for Pontryagin `2 x 2` witnesses.
pub const MAX_PONTRYAGIN_PARAM: u64 = 100_000;

/// Inclusive squared curl-eigenvalue threshold cap (`64`, i.e., `|kappa| <= 8`) for exact
/// negative-helicity lattice mode counting on `Z^3 \ {0}`.
pub const MAX_KAPPA_SQ_MAX: u64 = 64;

/// Inclusive rational numerator/denominator cap (`10_000`) for parabolic and rotated-SPD metric
/// certificates.
pub const MAX_METRIC_PARAM: u64 = 10_000;

/// Parameters for [`verify_pontryagin_raw_kernel_band`](super::super::verify_pontryagin_raw_kernel_band):
/// `Q = diag(1, -1)` and `Q`-self-adjoint `A = [[a, b], [-b, d]]`, so `Q A = [[a, b], [b, -d]]`
/// is Hermitian with ordinary deficiency indices `(0, 0)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PontryaginRawKernelParams {
    /// Numerator of `a = a_num / a_den` (`|a_num| <= MAX_PONTRYAGIN_PARAM`).
    pub a_num: i64,
    /// Positive denominator of `a` (`1 <= a_den <= MAX_PONTRYAGIN_PARAM`).
    pub a_den: u64,
    /// Numerator of `d = d_num / d_den` (`|d_num| <= MAX_PONTRYAGIN_PARAM`).
    pub d_num: i64,
    /// Positive denominator of `d` (`1 <= d_den <= MAX_PONTRYAGIN_PARAM`).
    pub d_den: u64,
    /// Numerator of off-diagonal coupling `b = b_num / b_den` (`|b_num| <= MAX_PONTRYAGIN_PARAM`).
    pub b_num: i64,
    /// Positive denominator of `b` (`1 <= b_den <= MAX_PONTRYAGIN_PARAM`).
    pub b_den: u64,
}

/// Spectral classification of `Q`-self-adjoint `A = [[a, b], [-b, d]]` (`d_+(Q A) = d_-(Q A) = 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PontryaginBandVerdict {
    /// `4 b^2 > (a - d)^2`: `A` has a strict conjugate non-real eigenvalue pair
    /// `((a + d) +- i sqrt(4 b^2 - (a - d)^2)) / 2` despite zero ordinary deficiency indices.
    StrictNonRealPair {
        /// True iff `a == d`, attaining the exact regular-point radius `|Im lambda| = |b|`.
        attains_b_radius: bool,
    },
    /// `4 b^2 == (a - d)^2`: repeated real eigenvalue `(a + d) / 2`.
    RealRepeated,
    /// `4 b^2 < (a - d)^2`: two distinct real eigenvalues.
    RealDistinct,
}

/// Parameters for [`classify_parabolic_block_spd_threshold`](super::super::classify_parabolic_block_spd_threshold) (`(M1)` and
/// Hurwitz-`BC` counterexample): `F = a I`, `D = alpha I`, and `z = x + i y in spec(B C)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParabolicMetricParams {
    /// Positive numerator of `a = a_num / a_den`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive numerator of `alpha = alpha_num / alpha_den`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Signed numerator of `x = Re(z) = x_num / x_den`.
    pub x_num: i64,
    /// Positive denominator of `x`.
    pub x_den: u64,
    /// Signed numerator of `y = Im(z) = y_num / y_den`.
    pub y_num: i64,
    /// Positive denominator of `y`.
    pub y_den: u64,
}

/// Root-free single-eigenvalue classification of `|z| + Re z < 2 a alpha`
/// (`y^2 < 4 a alpha (a alpha - x)`).
///
/// Global block-SPD feasibility requires every eigenvalue `z in spec(B C)` to return
/// [`Self::InsideParabola`]; any single eigenvalue on or outside the boundary rules out
/// feasibility.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParabolicMetricVerdict {
    /// Strictly inside the open parabola `y^2 < 4 a alpha (a alpha - x)` (forces `x < a alpha`);
    /// global feasibility still requires every remaining eigenvalue of `B C` to pass.
    InsideParabola,
    /// On the sharp boundary `y^2 == 4 a alpha (a alpha - x)` (rules out a strict block-SPD metric).
    OnParabolaBoundary,
    /// Strictly outside the parabola `y^2 > 4 a alpha (a alpha - x)` (rules out a block-SPD metric).
    InfeasibleOutsideParabola {
        /// True when `Re(z) = x < 0`, flagging the Hurwitz-`BC` obstruction.
        hurwitz_real_part_negative: bool,
    },
}

/// Parameters for [`audit_rotated_spd_diagonal_iff`](super::super::audit_rotated_spd_diagonal_iff) (`(M2)` and exact iff):
/// `F = a I_2`, `D = alpha I_2`, `B = I_2`, `C = -[[d, c], [c, d]]` with `d > |c| >= 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RotatedSpdDiagonalParams {
    /// Positive numerator of `a = a_num / a_den`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive numerator of `alpha = alpha_num / alpha_den`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive diagonal entry numerator `d = d_num / d_den`.
    pub d_num: u64,
    /// Positive denominator of `d`.
    pub d_den: u64,
    /// Signed off-diagonal coupling numerator `c = c_num / c_den` with `|c| < d`.
    pub c_num: i64,
    /// Positive denominator of `c`.
    pub c_den: u64,
}

/// Exact diagonal-metric feasibility classification for symmetric rotated SPD blocks (`d > |c|`),
/// where the dense metric `P = I_2, Q = G^{-1}` always succeeds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RotatedSpdDiagonalVerdict {
    /// `c^2 < 4 a alpha d`: diagonal metric `P = d I_2, Q = I_2` satisfies `A^T M + M A > 0`
    /// with Schur complement `((4 a alpha d - c^2) / (2 alpha)) I_2 > 0`.
    DiagonalFeasibleByUniformWeight,
    /// `c^2 >= 4 a alpha d`: no positive diagonal metric exists; certified by the universal
    /// rational rank-2 PSD Farkas dual
    /// `Y = (|c| + 2 a alpha) v_1 v_1^T + (|c| - 2 a alpha) v_2 v_2^T` with `s = |c| / (2 alpha)`,
    /// `sgn = sign(c)`, `v_1 = (1, -sgn, -s, sgn * s)^T`, and `v_2 = (1, sgn, s, sgn * s)^T`,
    /// yielding `diag(A Y + Y A^T) = (0, 0, -|c|(c^2 - 4 a alpha d)/alpha, -|c|(c^2 - 4 a alpha d)/alpha) <= 0`.
    DiagonalImpossibilityByRank2FarkasDual {
        /// True iff `c^2 == 4 a alpha d` (exact boundary where `diag(A Y + Y A^T) == 0`).
        exact_boundary: bool,
    },
}

/// Positive rational ratios `r_ij = -C_{ji} / B_{ij} > 0` on a `2 x 2` bipartite coupling cycle
/// for [`verify_bipartite_diagonal_cancellation_cycle`](super::super::verify_bipartite_diagonal_cancellation_cycle) (§1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BipartiteCycleParams {
    /// Numerators `[r11_num, r12_num, r21_num, r22_num]` (all in `1..=MAX_METRIC_PARAM`).
    pub nums: [u64; 4],
    /// Denominators `[r11_den, r12_den, r21_den, r22_den]` (all in `1..=MAX_METRIC_PARAM`).
    pub dens: [u64; 4],
}

/// Audit summary of a `2 x 2` bipartite diagonal-cancellation cycle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BipartiteCycleAudit {
    /// True iff `r11 * r22 == r12 * r21` (exact diagonal cancellation `P B + C^T Q = 0` exists).
    pub cycle_consistent: bool,
    /// Numerator of exact maximum edge-ratio spread `max_k max(r_k, 1 / r_k)` (a lower bound on
    /// `kappa(M)` whenever `cycle_consistent` holds).
    pub max_spread_num: u64,
    /// Denominator of exact maximum edge-ratio spread `max_k max(r_k, 1 / r_k)`.
    pub max_spread_den: u64,
}

fn check_pos_cap(v: u64, cap: u64) -> Result<u64, NoncommutingKypStorageReject> {
    if v == 0 || v > cap {
        Err(NoncommutingKypStorageReject::Domain)
    } else {
        Ok(v)
    }
}

fn check_signed_cap(v: i64, cap: u64) -> Result<i64, NoncommutingKypStorageReject> {
    if v.unsigned_abs() > cap {
        Err(NoncommutingKypStorageReject::Domain)
    } else {
        Ok(v)
    }
}

/// Classify the spectrum of `Q = diag(1, -1)`-self-adjoint `A = [[a, b], [-b, d]]` (`Q A`
/// Hermitian, ordinary deficiency indices `(0, 0)`), demonstrating the raw Pontryagin kernel trap
/// and exact `|Im lambda| <= |b|` band contraction.
pub fn verify_pontryagin_raw_kernel_band(
    params: PontryaginRawKernelParams,
) -> Result<PontryaginBandVerdict, NoncommutingKypStorageReject> {
    let a_num = match check_signed_cap(params.a_num, MAX_PONTRYAGIN_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let a_den = match check_pos_cap(params.a_den, MAX_PONTRYAGIN_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let d_num = match check_signed_cap(params.d_num, MAX_PONTRYAGIN_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let d_den = match check_pos_cap(params.d_den, MAX_PONTRYAGIN_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let b_num = match check_signed_cap(params.b_num, MAX_PONTRYAGIN_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let b_den = match check_pos_cap(params.b_den, MAX_PONTRYAGIN_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    // Compare (a - d)^2 against 4 * b^2:
    // ((a_num * d_den - d_num * a_den) / (a_den * d_den))^2 vs 4 * b_num^2 / b_den^2.
    let diff_num = (a_num as i128) * (d_den as i128) - (d_num as i128) * (a_den as i128);
    let diff_abs = diff_num.unsigned_abs();
    let diff_den = (a_den as u128) * (d_den as u128);
    let b_abs = b_num.unsigned_abs() as u128;
    let b_den_u = b_den as u128;

    let lhs = u256_mul_u128_exact(diff_abs * diff_abs, b_den_u * b_den_u);
    let rhs = u256_mul_u128_exact(4_u128 * b_abs * b_abs, diff_den * diff_den);

    if u256_lt(lhs, rhs) {
        Ok(PontryaginBandVerdict::StrictNonRealPair {
            attains_b_radius: diff_num == 0,
        })
    } else if lhs == rhs {
        Ok(PontryaginBandVerdict::RealRepeated)
    } else {
        Ok(PontryaginBandVerdict::RealDistinct)
    }
}

/// Count nonzero integer wavevectors `k in Z^3 \ {0}` with `|k|^2 < kappa_sq_max`.
///
/// On the `2*pi`-periodic cubic torus `T^3 = (R / 2*pi*Z)^3` where curl eigenvalue magnitudes are
/// `|k|`, passing `kappa_sq_max = kappa^2` gives the exact negative-index dimension `kappa_-` of
/// the Beltrami Hall metric `Q = I - kappa C^{-1}` on the same-helicity subspace (`0` for
/// `|kappa| = 1`, `26 = 6 + 12 + 8` for `|kappa| = 2`). Callers using any other torus period or
/// curl normalization must derive the corresponding lattice cutoff.
///
/// Under the `Q`-skew form identity and matching curl normalization, this bounds the geometric
/// dimension of a `Q`-neutral right-half-plane eigenspace on the nondegenerate complement
/// `E_kappa^perp` of the resonant curl shell `|k| = |kappa|` (not on the degenerate resonant
/// kernel `E_kappa` where `Q` vanishes).
pub fn count_negative_helicity_lattice_modes(
    kappa_sq_max: u64,
) -> Result<u64, NoncommutingKypStorageReject> {
    if kappa_sq_max == 0 || kappa_sq_max > MAX_KAPPA_SQ_MAX {
        return Err(NoncommutingKypStorageReject::Domain);
    }
    let mut radius: i64 = 0;
    while ((radius + 1) as u64) * ((radius + 1) as u64) < kappa_sq_max {
        radius += 1;
    }

    let mut count: u64 = 0;
    let mut x: i64 = -radius;
    while x <= radius {
        let x2 = (x * x) as u64;
        let mut y: i64 = -radius;
        while y <= radius {
            let xy2 = x2 + (y * y) as u64;
            if xy2 < kappa_sq_max {
                let mut z: i64 = -radius;
                while z <= radius {
                    let r2 = xy2 + (z * z) as u64;
                    if r2 > 0 && r2 < kappa_sq_max {
                        count += 1;
                    }
                    z += 1;
                }
            }
            y += 1;
        }
        x += 1;
    }
    Ok(count)
}

/// Root-free single-eigenvalue classification of `(M1)`
/// (`|z| + Re z < 2 a alpha`), algebraically equivalent to `y^2 < 4 a alpha (a alpha - x)` for
/// `z = x + i y`, flagging the Hurwitz-`BC` obstruction where `Re(z) < 0` lies outside the
/// parabola. Global block-SPD feasibility requires every eigenvalue of `B C` to return
/// [`ParabolicMetricVerdict::InsideParabola`].
pub fn classify_parabolic_block_spd_threshold(
    params: ParabolicMetricParams,
) -> Result<ParabolicMetricVerdict, NoncommutingKypStorageReject> {
    let a_num = match check_pos_cap(params.a_num, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let a_den = match check_pos_cap(params.a_den, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let alpha_num = match check_pos_cap(params.alpha_num, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let alpha_den = match check_pos_cap(params.alpha_den, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let x_num = match check_signed_cap(params.x_num, MAX_METRIC_PARAM) {
        Ok(v) => v as i128,
        Err(e) => return Err(e),
    };
    let x_den = match check_pos_cap(params.x_den, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let y_num = match check_signed_cap(params.y_num, MAX_METRIC_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let y_den = match check_pos_cap(params.y_den, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };

    // p = a * alpha = p_num / p_den.
    let p_num = a_num * alpha_num;
    let p_den = a_den * alpha_den;
    // a * alpha - x = diff_num / (p_den * x_den).
    let diff_num = (p_num as i128) * (x_den as i128) - x_num * (p_den as i128);
    if diff_num <= 0 {
        if diff_num == 0 && y_num == 0 {
            return Ok(ParabolicMetricVerdict::OnParabolaBoundary);
        }
        return Ok(ParabolicMetricVerdict::InfeasibleOutsideParabola {
            hurwitz_real_part_negative: x_num < 0,
        });
    }

    let y_abs = y_num.unsigned_abs() as u128;
    let lhs = u256_mul_u128_exact(y_abs * y_abs, p_den * p_den * x_den);
    let rhs = u256_mul_u128_exact(4_u128 * p_num * (diff_num as u128), y_den * y_den);

    if u256_lt(lhs, rhs) {
        Ok(ParabolicMetricVerdict::InsideParabola)
    } else if lhs == rhs {
        Ok(ParabolicMetricVerdict::OnParabolaBoundary)
    } else {
        Ok(ParabolicMetricVerdict::InfeasibleOutsideParabola {
            hurwitz_real_part_negative: x_num < 0,
        })
    }
}

/// Exact iff audit for diagonal accretivity metrics on symmetric rotated SPD couplings
/// `F = a I_2`, `D = alpha I_2`, `B = I_2`, `C = -[[d, c], [c, d]]` (`d > |c| >= 0`) (H2a
/// `(M2)` and): diagonal feasibility holds iff `c^2 < 4 a alpha d`, while `c^2 >= 4 a alpha d`
/// admits the universal rational rank-2 PSD Farkas impossibility dual.
pub fn audit_rotated_spd_diagonal_iff(
    params: RotatedSpdDiagonalParams,
) -> Result<RotatedSpdDiagonalVerdict, NoncommutingKypStorageReject> {
    let a_num = match check_pos_cap(params.a_num, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let a_den = match check_pos_cap(params.a_den, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let alpha_num = match check_pos_cap(params.alpha_num, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let alpha_den = match check_pos_cap(params.alpha_den, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let d_num = match check_pos_cap(params.d_num, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let d_den = match check_pos_cap(params.d_den, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let c_num = match check_signed_cap(params.c_num, MAX_METRIC_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let c_den = match check_pos_cap(params.c_den, MAX_METRIC_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };

    // Enforce G = [[d, c], [c, d]] > 0 strictly: d > |c|.
    let c_abs = c_num.unsigned_abs() as u128;
    if d_num * c_den <= c_abs * d_den {
        return Err(NoncommutingKypStorageReject::Domain);
    }

    // Compare c^2 against 4 * a * alpha * d.
    let lhs = u256_mul_u128_exact(c_abs * c_abs, a_den * alpha_den * d_den);
    let rhs = u256_mul_u128_exact(4_u128 * a_num * alpha_num * d_num, c_den * c_den);

    if u256_lt(lhs, rhs) {
        Ok(RotatedSpdDiagonalVerdict::DiagonalFeasibleByUniformWeight)
    } else {
        Ok(
            RotatedSpdDiagonalVerdict::DiagonalImpossibilityByRank2FarkasDual {
                exact_boundary: lhs == rhs,
            },
        )
    }
}

/// Verify bipartite diagonal-cancellation cycle consistency `r11 * r22 == r12 * r21` on a `2 x 2`
/// positive coupling block and report the exact maximum edge-ratio spread `max_k max(r_k, 1 / r_k)`
/// (a lower bound on `kappa(M)` whenever `cycle_consistent` holds; §1.1).
pub fn verify_bipartite_diagonal_cancellation_cycle(
    params: BipartiteCycleParams,
) -> Result<BipartiteCycleAudit, NoncommutingKypStorageReject> {
    let mut i = 0_usize;
    let mut max_num: u64 = 1;
    let mut max_den: u64 = 1;
    while i < 4 {
        let n = match check_pos_cap(params.nums[i], MAX_METRIC_PARAM) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let d = match check_pos_cap(params.dens[i], MAX_METRIC_PARAM) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let (hi, lo) = if n >= d { (n, d) } else { (d, n) };
        if (hi as u128) * (max_den as u128) > (max_num as u128) * (lo as u128) {
            max_num = hi;
            max_den = lo;
        }
        i += 1;
    }

    let lhs = (params.nums[0] as u128)
        * (params.nums[3] as u128)
        * (params.dens[1] as u128)
        * (params.dens[2] as u128);
    let rhs = (params.nums[1] as u128)
        * (params.nums[2] as u128)
        * (params.dens[0] as u128)
        * (params.dens[3] as u128);

    Ok(BipartiteCycleAudit {
        cycle_consistent: lhs == rhs,
        max_spread_num: max_num,
        max_spread_den: max_den,
    })
}
