//! Streamed coarse/fine Schur singular-value envelopes, diagonal subspace rescaling no-free-lunch
//! audit, skew-accretive cancellation branch, complex-interval RAM payload limits
//!, and Neumann ideal-separator rank crossover.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::HallSpectralReject;
use crate::exact_limbs::{
    U512, u256_mul_u128_exact, u512_add, u512_from_u64, u512_from_u128, u512_from_u256, u512_lt,
    u512_mul_u64, u512_mul_u128, u512_sub,
};

/// Inclusive numerator and denominator cap (`1_000_000`) for [`verify_streamed_schur_floor`](super::super::verify_streamed_schur_floor)
/// and [`verify_skew_accretive_schur_floor`](super::super::verify_skew_accretive_schur_floor).
pub const MAX_SCHUR_PARAM: u64 = 1_000_000;

/// Inclusive numerator and denominator cap (`10_000`) for
/// [`verify_schur_diagonal_rescaling_contract`](super::super::verify_schur_diagonal_rescaling_contract).
pub const MAX_RESCALE_PARAM: u64 = 10_000;

/// Inclusive 3D periodic grid resolution cap (`512`) for [`verify_streamed_memory_budget`](super::super::verify_streamed_memory_budget).
pub const MAX_STREAMED_GRID_N: u64 = 512;

/// Inclusive low-subspace dimension cap (`16_384`) for [`verify_streamed_memory_budget`](super::super::verify_streamed_memory_budget).
pub const MAX_STREAMED_LOW_DIM: u64 = 16_384;

/// Inclusive Neumann expansion order cap (`32`) for [`verify_ideal_separator_neumann_contract`](super::super::verify_ideal_separator_neumann_contract).
pub const MAX_NEUMANN_ORDER: u32 = 32;

/// Rational bounds passed to [`verify_streamed_schur_floor`](super::super::verify_streamed_schur_floor).
///
/// Every numerator and denominator must satisfy `<= MAX_SCHUR_PARAM` (`1_000_000`), with
/// positive denominators and positive `alpha`, `w`, `sigma`, and `delta < 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SchurEnvelopeParams {
    /// Positive lower bound `alpha = alpha_num / alpha_den <= sigma_min(D)`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Nonnegative upper bound `e = e_num / e_den >= ||B||_2` (upper-right block norm).
    pub e_num: u64,
    /// Positive denominator of `e`.
    pub e_den: u64,
    /// Nonnegative upper bound `f = f_num / f_den >= ||C||_2` (lower-left block norm).
    pub f_num: u64,
    /// Positive denominator of `f`.
    pub f_den: u64,
    /// Positive upper bound `w = w_num / w_den >= ||R_L||_2` (coarse inverse norm).
    pub w_num: u64,
    /// Positive denominator of `w`.
    pub w_den: u64,
    /// Nonnegative residual bound `delta = delta_num / delta_den >= ||I - R_L S_hat||_2` (`< 1`).
    pub delta_num: u64,
    /// Positive denominator of `delta`.
    pub delta_den: u64,
    /// Nonnegative streamed column residual bound `rho = rho_num / rho_den >= ||C - D W||_2`
    /// (absorbing assembly error via `e * rho / alpha >= delta_S`).
    pub rho_num: u64,
    /// Positive denominator of `rho`.
    pub rho_den: u64,
    /// Proposed strict singular-value floor `sigma = sigma_num / sigma_den > 0`.
    pub sigma_num: u64,
    /// Positive denominator of `sigma`.
    pub sigma_den: u64,
}

/// Parameters for [`verify_schur_diagonal_rescaling_contract`](super::super::verify_schur_diagonal_rescaling_contract).
///
/// All numerators and denominators must be `<= MAX_RESCALE_PARAM` (`10_000`), with positive
/// `g, d, l_low, l_high, r_low, r_high` and nonnegative `b, c`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SchurDiagonalRescaleParams {
    /// Positive coarse Schur inverse bound `g = g_num / g_den`.
    pub g_num: u64,
    /// Positive denominator of `g`.
    pub g_den: u64,
    /// Positive high-block inverse bound `d = d_num / d_den`.
    pub d_num: u64,
    /// Positive denominator of `d`.
    pub d_den: u64,
    /// Nonnegative upper-right block norm `b = b_num / b_den`.
    pub b_num: u64,
    /// Positive denominator of `b`.
    pub b_den: u64,
    /// Nonnegative lower-left block norm `c = c_num / c_den`.
    pub c_num: u64,
    /// Positive denominator of `c`.
    pub c_den: u64,
    /// Positive left low-subspace scale `l_low = l_low_num / l_low_den`.
    pub l_low_num: u64,
    /// Positive denominator of `l_low`.
    pub l_low_den: u64,
    /// Positive left high-subspace scale `l_high = l_high_num / l_high_den`.
    pub l_high_num: u64,
    /// Positive denominator of `l_high`.
    pub l_high_den: u64,
    /// Positive right low-subspace scale `r_low = r_low_num / r_low_den`.
    pub r_low_num: u64,
    /// Positive denominator of `r_low`.
    pub r_low_den: u64,
    /// Positive right high-subspace scale `r_high = r_high_num / r_high_den`.
    pub r_high_num: u64,
    /// Positive denominator of `r_high`.
    pub r_high_den: u64,
}

/// Audit summary returned by [`verify_schur_diagonal_rescaling_contract`](super::super::verify_schur_diagonal_rescaling_contract).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SchurDiagonalRescaleSummary {
    /// `true` iff `L == R` (`l_low == r_low` and `l_high == r_high`), so `A_s = L A L^{-1}` is a
    /// genuine similarity transformation preserving the spectrum of `A`.
    pub is_similarity: bool,
    /// `true` iff `L == R` (true similarity) and `(r_L / r_H)^2 * b == c` (exact weighted-metric
    /// balancing symmetrizing the off-diagonals of `T_{L, R}`).
    pub similarity_weighted_balanced: bool,
    /// `true` iff the scaled Frobenius norm squared `||T_{L, R}||_F^2` is strictly smaller than
    /// `||T||_F^2` (useful inside the weighted metric when the enclosing contraction keeps it).
    pub weighted_frobenius_strictly_reduced: bool,
    /// `true` iff Euclidean condition-number recovery `(||R^{-1}||_2 * ||L||_2)^2 * ||T_{L, R}||_F^2`
    /// is strictly larger than `||T||_F^2` (never strictly smaller by).
    pub euclidean_recovered_frobenius_strictly_worse: bool,
}

/// Parameters for [`verify_skew_accretive_schur_floor`](super::super::verify_skew_accretive_schur_floor).
///
/// Models a skew-coupled HPD-diagonal system `A = [[A_LL, B], [-B^*, D]]` with
/// `A_LL = A_LL^* > 0`, `D = D^* >= alpha I`, `||B||_2 <= b`, and Schur-complement lower bound
/// `S = A_LL + B D^{-1} B^* >= s_lower I` (at minimum `s_lower = lambda_min(A_LL)`). Because
/// `0 < D^{-1} - D^{-1} B^* S^{-1} B D^{-1} <= D^{-1}`, the bottom-right comparison entry drops
/// from `d + d^2 b^2 g` to `d = 1 / alpha`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SkewAccretiveSchurParams {
    /// Positive lower bound `s_lower = s_lower_num / s_lower_den <= lambda_min(S)`.
    pub s_lower_num: u64,
    /// Positive denominator of `s_lower`.
    pub s_lower_den: u64,
    /// Positive lower bound `alpha = alpha_num / alpha_den <= lambda_min(D)`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Nonnegative upper bound `b = b_num / b_den >= ||B||_2`.
    pub b_num: u64,
    /// Positive denominator of `b`.
    pub b_den: u64,
    /// Proposed strict singular-value floor `sigma = sigma_num / sigma_den > 0`.
    pub sigma_num: u64,
    /// Positive denominator of `sigma`.
    pub sigma_den: u64,
}

/// Parameters for [`verify_streamed_memory_budget`](super::super::verify_streamed_memory_budget).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamedMemoryBudgetParams {
    /// Cubic periodic grid resolution `n` (`1 <= n <= MAX_STREAMED_GRID_N`).
    pub grid_n: u64,
    /// Coarse low-subspace dimension `L` (`1 <= L <= MAX_STREAMED_LOW_DIM`).
    pub low_dim: u64,
    /// Hard byte cap for the reserved streamed complex-interval payload.
    pub budget_bytes: u64,
}

/// Exact byte-level payload accounting returned by [`verify_streamed_memory_budget`](super::super::verify_streamed_memory_budget).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamedMemorySummary {
    /// Exact streamed payload bytes `3456 * n^3 + 256 * L^2 + 64 * L`.
    pub streamed_payload_bytes: u64,
    /// Bytes that would be consumed by storing all `L` ambient complex-interval high-solve columns
    /// (`96 * n^3 * L`), which the streamed Schur design explicitly forbids retaining.
    pub rectangular_high_columns_bytes: u128,
    /// `true` iff retaining the rectangular `L`-column high-solve array would violate `budget_bytes`.
    pub rectangular_storage_exceeds_budget: bool,
}

/// Patch geometry assumption passed to [`verify_ideal_separator_neumann_contract`](super::super::verify_ideal_separator_neumann_contract).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeparatorPatchGeometry {
    /// Two disjoint coplanar half-planes partitioning a single periodic `n x n` separator plane
    /// along two periodic interface lines of length `n` (each patch has at most `p * n^2` DOFs,
    /// and the reachable boundary strip has width `R * (m + 2)` on each side of each interface,
    /// bounding the truncated order-`m` Neumann block rank by
    /// `min(p * n^2, 2 * p * R * (m + 2) * n)`).
    CoplanarPeriodicHalfPlanes,
    /// General patch pair with explicit DOF counts `(patch_a_dofs, patch_b_dofs)` on the `n^3`
    /// grid (`1 <= patch_*_dofs <= p * n^3`, e.g. parallel planes or multi-plane slabs); the
    /// truncated block rank is bounded only by `min(patch_a_dofs, patch_b_dofs)` and
    /// `beats_dense_cap` is always `false`.
    GeneralPatchPair {
        /// Total degrees of freedom in patch A (`1 <= patch_a_dofs <= p * n^3`).
        patch_a_dofs: u64,
        /// Total degrees of freedom in patch B (`1 <= patch_b_dofs <= p * n^3`).
        patch_b_dofs: u64,
    },
}

/// Parameters for [`verify_ideal_separator_neumann_contract`](super::super::verify_ideal_separator_neumann_contract).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdealSeparatorNeumannParams {
    /// Contraction factor `q = q_num / q_den` in `(0, 1)` (`q_den <= MAX_SCHUR_PARAM`).
    pub q_num: u64,
    /// Positive denominator of `q`.
    pub q_den: u64,
    /// Neumann truncation order `m` (`0 <= m <= MAX_NEUMANN_ORDER`).
    pub neumann_order: u32,
    /// Local stencil graph radius `R >= 1` (`R <= 64`).
    pub stencil_radius: u64,
    /// Components per lattice site `p >= 1` (`p <= 64`, e.g. `3` for ambient Hall).
    pub components_per_site: u64,
    /// Periodic cubic grid resolution `n >= 2` (`n <= 4096`).
    pub grid_n: u64,
    /// Target absolute Schur error tolerance `tol = tol_num / tol_den > 0`.
    pub tol_num: u64,
    /// Positive denominator of `tol`.
    pub tol_den: u64,
    /// Separator patch geometry determining whether the coplanar strip bound applies.
    pub patch_geometry: SeparatorPatchGeometry,
}

/// Summary returned by [`verify_ideal_separator_neumann_contract`](super::super::verify_ideal_separator_neumann_contract).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdealSeparatorSummary {
    /// Exact finite-size crossover `n_* = 2 * R * (m + 2)` (applicable only to
    /// [`SeparatorPatchGeometry::CoplanarPeriodicHalfPlanes`]).
    pub crossover_grid_n: u64,
    /// Rank upper bound for the **truncated order-`m` Neumann approximation** to the patch Schur
    /// block (`min(p * n^2, 2 * p * R * (m + 2) * n)` for `CoplanarPeriodicHalfPlanes`, or
    /// `min(patch_a_dofs, patch_b_dofs)` for `GeneralPatchPair`), whose operator-norm distance to
    /// the exact Schur block is bounded by `tol` via `q^(m + 3) / (1 - q) <= tol`.
    pub truncated_neumann_patch_rank_bound: u64,
    /// Reference single-plane separator DOF count `p * n^2`.
    pub dense_separator_size: u64,
    /// `true` iff `patch_geometry == CoplanarPeriodicHalfPlanes` and `grid_n > crossover_grid_n`
    /// (strict compression of the coplanar truncated Neumann block relative to `p * n^2`; always
    /// `false` for `GeneralPatchPair`).
    pub beats_dense_cap: bool,
}

/// Multiply a `U512` accumulator by `x * y` (`u128`) via checked multiplication.
const fn u512_mul_pair(acc: U512, x: u64, y: u64) -> Option<U512> {
    u512_mul_u128(acc, (x as u128) * (y as u128))
}

/// Fixed 832-bit unsigned integer (13 little-endian `u64` limbs), sized to hold exact Neumann
/// tail powers up to `MAX_SCHUR_PARAM^(MAX_NEUMANN_ORDER + 3) * u64::MAX` (`<= 762` bits).
type U832 = [u64; 13];

/// Multiply a `U832` accumulator by a `u64` factor with checked overflow.
const fn u832_mul_u64(acc: U832, factor: u64) -> Option<U832> {
    let mut out = [0_u64; 13];
    let mut carry = 0_u128;
    let f = factor as u128;
    let mut i = 0_usize;
    while i < 13 {
        let prod = (acc[i] as u128) * f + carry;
        out[i] = prod as u64;
        carry = prod >> 64;
        i += 1;
    }
    if carry != 0 {
        return None;
    }
    Some(out)
}

/// Compute `base^exp` in `U832` with checked overflow.
const fn u832_pow_u64(base: u64, exp: u32) -> Option<U832> {
    let mut acc = [0_u64; 13];
    acc[0] = 1;
    let mut i = 0_u32;
    while i < exp {
        let Some(next) = u832_mul_u64(acc, base) else {
            return None;
        };
        acc = next;
        i += 1;
    }
    Some(acc)
}

/// Exact `<=` comparison on `U832`.
const fn u832_le(a: U832, b: U832) -> bool {
    let mut i = 13_usize;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    true
}

/// Check `I - sigma^2 * T^T * T > 0` by exact `U512` rational Sylvester minors for a `2 x 2`
/// matrix `T` with `u128` entries and common positive denominator `den`.
const fn verify_2x2_sylvester_u512(
    t11: u128,
    t12: u128,
    t21: u128,
    t22: u128,
    den: u128,
    sigma_num: u64,
    sigma_den: u64,
) -> Result<(), HallSpectralReject> {
    verify_2x2_sylvester_u512_entries(
        u512_from_u128(t11),
        u512_from_u128(t12),
        u512_from_u128(t21),
        u512_from_u128(t22),
        u512_from_u128(den),
        sigma_num,
        sigma_den,
    )
}

/// Exact division-free `U1024` comparison: returns `true` iff `a * b > c * c`.
const fn u512_prod_gt_sq(a: U512, b: U512, c: U512) -> bool {
    let ab = u512_mul_wide(a, b);
    let cc = u512_mul_wide(c, c);
    let mut i = 16_usize;
    while i > 0 {
        i -= 1;
        if ab[i] != cc[i] {
            return ab[i] > cc[i];
        }
    }
    false
}

/// Exact `U512 * U512 -> [u64; 16]` schoolbook multiplication (overflow-free by construction).
const fn u512_mul_wide(a: U512, b: U512) -> [u64; 16] {
    let mut out = [0_u64; 16];
    let mut i = 0_usize;
    while i < 8 {
        let mut carry = 0_u128;
        let mut j = 0_usize;
        while j < 8 {
            let prod = (a[i] as u128) * (b[j] as u128) + (out[i + j] as u128) + carry;
            out[i + j] = prod as u64;
            carry = prod >> 64;
            j += 1;
        }
        out[i + 8] = carry as u64;
        i += 1;
    }
    out
}

/// Verify the streamed coarse/fine Schur singular-value certificate in exact division-free
/// integer arithmetic:
/// 1. `gamma = (1 - delta)/w - e * rho / alpha > 0`,
/// 2. `I - sigma^2 * T^T * T > 0` by both leading principal minors of `T = [[g, g e a], [a f g, a + a^2 f g e]]`
///    where `a = 1 / alpha` and `g = 1 / gamma`.
pub const fn verify_streamed_schur_floor(
    params: SchurEnvelopeParams,
) -> Result<(), HallSpectralReject> {
    if params.alpha_num == 0
        || params.alpha_den == 0
        || params.e_den == 0
        || params.f_den == 0
        || params.w_num == 0
        || params.w_den == 0
        || params.delta_den == 0
        || params.rho_den == 0
        || params.sigma_num == 0
        || params.sigma_den == 0
        || params.alpha_num > MAX_SCHUR_PARAM
        || params.alpha_den > MAX_SCHUR_PARAM
        || params.e_num > MAX_SCHUR_PARAM
        || params.e_den > MAX_SCHUR_PARAM
        || params.f_num > MAX_SCHUR_PARAM
        || params.f_den > MAX_SCHUR_PARAM
        || params.w_num > MAX_SCHUR_PARAM
        || params.w_den > MAX_SCHUR_PARAM
        || params.delta_num >= params.delta_den
        || params.delta_den > MAX_SCHUR_PARAM
        || params.rho_num > MAX_SCHUR_PARAM
        || params.rho_den > MAX_SCHUR_PARAM
        || params.sigma_num > MAX_SCHUR_PARAM
        || params.sigma_den > MAX_SCHUR_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }

    // Exact rational gamma = gamma_num / gamma_den:
    //   (1 - delta)/w - e*rho/alpha
    //   = ((delta_den - delta_num) * w_den * e_den * rho_den * alpha_num
    //      - e_num * rho_num * alpha_den * delta_den * w_num)
    //     / (delta_den * w_num * e_den * rho_den * alpha_num).
    let one_minus_delta = (params.delta_den - params.delta_num) as u128;
    let g_pos = one_minus_delta
        * (params.w_den as u128)
        * (params.e_den as u128)
        * (params.rho_den as u128)
        * (params.alpha_num as u128);
    let g_neg = (params.e_num as u128)
        * (params.rho_num as u128)
        * (params.alpha_den as u128)
        * (params.delta_den as u128)
        * (params.w_num as u128);
    if g_pos <= g_neg {
        return Err(HallSpectralReject::MarginFailed);
    }
    // Since each factor <= 10^6, product of 5 factors <= 10^30 < 2^100 << u128::MAX.
    let gamma_num = g_pos - g_neg;
    let gamma_den = (params.delta_den as u128)
        * (params.w_num as u128)
        * (params.e_den as u128)
        * (params.rho_den as u128)
        * (params.alpha_num as u128);

    // Build T = (1 / common_den) * [[t11, t12], [t21, t22]] directly in U512, since
    // common_den = gamma_num * alpha_num^2 * e_den * f_den can reach 10^54 > u128::MAX.
    let Some(a_sq) = u512_mul_pair(u512_from_u64(1), params.alpha_num, params.alpha_num) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(tmp_den) = u512_mul_u128(a_sq, gamma_num) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(common_den) = u512_mul_u128(tmp_den, (params.e_den as u128) * (params.f_den as u128))
    else {
        return Err(HallSpectralReject::Overflow);
    };

    // t11 = g * common_den = gamma_den * alpha_num^2 * e_den * f_den
    let Some(t11_0) = u512_mul_u128(a_sq, gamma_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t11) = u512_mul_pair(t11_0, params.e_den, params.f_den) else {
        return Err(HallSpectralReject::Overflow);
    };

    // t12 = g * e * a * common_den = gamma_den * e_num * alpha_den * alpha_num * f_den
    let Some(t12_0) = u512_mul_u128(
        u512_from_u64(params.e_num),
        gamma_den * (params.alpha_den as u128),
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t12) = u512_mul_pair(t12_0, params.alpha_num, params.f_den) else {
        return Err(HallSpectralReject::Overflow);
    };

    // t21 = a * f * g * common_den = gamma_den * f_num * alpha_den * alpha_num * e_den
    let Some(t21_0) = u512_mul_u128(
        u512_from_u64(params.f_num),
        gamma_den * (params.alpha_den as u128),
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t21) = u512_mul_pair(t21_0, params.alpha_num, params.e_den) else {
        return Err(HallSpectralReject::Overflow);
    };

    // t22 = (a + a^2 * f * g * e) * common_den
    //     = alpha_den * alpha_num * gamma_num * e_den * f_den
    //       + alpha_den^2 * f_num * e_num * gamma_den
    let Some(t22_a0) = u512_mul_u128(
        u512_from_u64(params.alpha_den),
        gamma_num * (params.alpha_num as u128),
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t22_a) = u512_mul_pair(t22_a0, params.e_den, params.f_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let ad_sq = (params.alpha_den as u128) * (params.alpha_den as u128);
    let Some(t22_b0) = u512_mul_u128(u512_from_u64(params.f_num), ad_sq) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t22_b1) = u512_mul_u64(t22_b0, params.e_num) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t22_b) = u512_mul_u128(t22_b1, gamma_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t22) = u512_add(t22_a, t22_b) else {
        return Err(HallSpectralReject::Overflow);
    };

    verify_2x2_sylvester_u512_entries(
        t11,
        t12,
        t21,
        t22,
        common_den,
        params.sigma_num,
        params.sigma_den,
    )
}

/// Exact Sylvester check for `I - sigma^2 * T^T * T > 0` where `T` entries and `den` are `U512`
/// (each `< 2^220`, so every square and product fits in `U512` and final `dp * dq > dz^2` uses
/// exact `U1024`).
const fn verify_2x2_sylvester_u512_entries(
    t11: U512,
    t12: U512,
    t21: U512,
    t22: U512,
    den: U512,
    sigma_num: u64,
    sigma_den: u64,
) -> Result<(), HallSpectralReject> {
    let Some(den_sq) = u512_mul_checked(den, den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let sd_sq = (sigma_den as u128) * (sigma_den as u128);
    let s_sq = (sigma_num as u128) * (sigma_num as u128);
    let Some(big_d) = u512_mul_u128(den_sq, sd_sq) else {
        return Err(HallSpectralReject::Overflow);
    };

    let Some(t11_sq) = u512_mul_checked(t11, t11) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t21_sq) = u512_mul_checked(t21, t21) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(c1_sum) = u512_add(t11_sq, t21_sq) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(s_c1) = u512_mul_u128(c1_sum, s_sq) else {
        return Err(HallSpectralReject::Overflow);
    };
    if !u512_lt(s_c1, big_d) {
        return Err(HallSpectralReject::MarginFailed);
    }
    let Some(dp) = u512_sub(big_d, s_c1) else {
        return Err(HallSpectralReject::MarginFailed);
    };

    let Some(t12_sq) = u512_mul_checked(t12, t12) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t22_sq) = u512_mul_checked(t22, t22) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(c2_sum) = u512_add(t12_sq, t22_sq) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(s_c2) = u512_mul_u128(c2_sum, s_sq) else {
        return Err(HallSpectralReject::Overflow);
    };
    if !u512_lt(s_c2, big_d) {
        return Err(HallSpectralReject::MarginFailed);
    }
    let Some(dq) = u512_sub(big_d, s_c2) else {
        return Err(HallSpectralReject::MarginFailed);
    };

    let Some(cr_a) = u512_mul_checked(t11, t12) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(cr_b) = u512_mul_checked(t21, t22) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(cross_sum) = u512_add(cr_a, cr_b) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(dz) = u512_mul_u128(cross_sum, s_sq) else {
        return Err(HallSpectralReject::Overflow);
    };

    if !u512_prod_gt_sq(dp, dq, dz) {
        return Err(HallSpectralReject::MarginFailed);
    }
    Ok(())
}

/// Checked `U512 * U512 -> Option<U512>` returning `None` if any upper limb `8..16` is nonzero.
const fn u512_mul_checked(a: U512, b: U512) -> Option<U512> {
    let wide = u512_mul_wide(a, b);
    let mut i = 8_usize;
    while i < 16 {
        if wide[i] != 0 {
            return None;
        }
        i += 1;
    }
    Some([
        wide[0], wide[1], wide[2], wide[3], wide[4], wide[5], wide[6], wide[7],
    ])
}

/// Audit the diagonal subspace rescaling contract for `A_s = L A R^{-1}`:
/// verifies exact transformation `T_{L, R} = diag(r_L, r_H) T diag(l_L^{-1}, l_H^{-1})` (which
/// proves Euclidean recovery `||R^{-1}||_2 ||L||_2 ||T_{L, R}||_2 >= ||T||_2` can never strictly
/// beat `||T||_2`), checks similarity balancing `(r_L / r_H)^2 * b == c`, and reports whether the
/// weighted Frobenius norm strictly drops.
pub const fn verify_schur_diagonal_rescaling_contract(
    p: SchurDiagonalRescaleParams,
) -> Result<SchurDiagonalRescaleSummary, HallSpectralReject> {
    if p.g_num == 0
        || p.g_den == 0
        || p.d_num == 0
        || p.d_den == 0
        || p.b_den == 0
        || p.c_den == 0
        || p.l_low_num == 0
        || p.l_low_den == 0
        || p.l_high_num == 0
        || p.l_high_den == 0
        || p.r_low_num == 0
        || p.r_low_den == 0
        || p.r_high_num == 0
        || p.r_high_den == 0
        || p.g_num > MAX_RESCALE_PARAM
        || p.g_den > MAX_RESCALE_PARAM
        || p.d_num > MAX_RESCALE_PARAM
        || p.d_den > MAX_RESCALE_PARAM
        || p.b_num > MAX_RESCALE_PARAM
        || p.b_den > MAX_RESCALE_PARAM
        || p.c_num > MAX_RESCALE_PARAM
        || p.c_den > MAX_RESCALE_PARAM
        || p.l_low_num > MAX_RESCALE_PARAM
        || p.l_low_den > MAX_RESCALE_PARAM
        || p.l_high_num > MAX_RESCALE_PARAM
        || p.l_high_den > MAX_RESCALE_PARAM
        || p.r_low_num > MAX_RESCALE_PARAM
        || p.r_low_den > MAX_RESCALE_PARAM
        || p.r_high_num > MAX_RESCALE_PARAM
        || p.r_high_den > MAX_RESCALE_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }

    // Check exact similarity L == R: l_L == r_L and l_H == r_H.
    let low_eq = (p.l_low_num as u128) * (p.r_low_den as u128)
        == (p.r_low_num as u128) * (p.l_low_den as u128);
    let high_eq = (p.l_high_num as u128) * (p.r_high_den as u128)
        == (p.r_high_num as u128) * (p.l_high_den as u128);
    let is_similarity = low_eq && high_eq;

    // Check weighted balancing (r_L / r_H)^2 * b == c (both sides <= 10^24 << u128::MAX).
    let rho_n = (p.r_low_num as u128) * (p.r_high_den as u128);
    let rho_d = (p.r_low_den as u128) * (p.r_high_num as u128);
    let bal_lhs = rho_n * rho_n * (p.b_num as u128) * (p.c_den as u128);
    let bal_rhs = rho_d * rho_d * (p.c_num as u128) * (p.b_den as u128);
    let similarity_weighted_balanced = is_similarity && (bal_lhs == bal_rhs);

    // Compare ||T_{L, R}||_F^2 < ||T||_F^2 using exact U512 on common denominator
    // D_T = g_den * d_den^2 * b_den * c_den (canceling from both sides):
    let t11 = (p.g_num as u128)
        * (p.d_den as u128)
        * (p.d_den as u128)
        * (p.b_den as u128)
        * (p.c_den as u128);
    let t12 = (p.g_num as u128)
        * (p.b_num as u128)
        * (p.d_num as u128)
        * (p.d_den as u128)
        * (p.c_den as u128);
    let t21 = (p.d_num as u128)
        * (p.c_num as u128)
        * (p.g_num as u128)
        * (p.d_den as u128)
        * (p.b_den as u128);
    let t22 = (p.d_num as u128)
        * (p.d_den as u128)
        * (p.g_den as u128)
        * (p.b_den as u128)
        * (p.c_den as u128)
        + (p.d_num as u128)
            * (p.d_num as u128)
            * (p.c_num as u128)
            * (p.g_num as u128)
            * (p.b_num as u128);

    // Multiply both T and T_{L, R} by S_den = r_low_den * r_high_den * l_low_num * l_high_num (<= 10^16).
    let s_den = (p.r_low_den as u128)
        * (p.r_high_den as u128)
        * (p.l_low_num as u128)
        * (p.l_high_num as u128);
    let s11 = (p.r_low_num as u128)
        * (p.r_high_den as u128)
        * (p.l_low_den as u128)
        * (p.l_high_num as u128);
    let s12 = (p.r_low_num as u128)
        * (p.r_high_den as u128)
        * (p.l_low_num as u128)
        * (p.l_high_den as u128);
    let s21 = (p.r_low_den as u128)
        * (p.r_high_num as u128)
        * (p.l_low_den as u128)
        * (p.l_high_num as u128);
    let s22 = (p.r_low_den as u128)
        * (p.r_high_num as u128)
        * (p.l_low_num as u128)
        * (p.l_high_den as u128);

    // Unscaled Frobenius^2 * (D_T * S_den)^2 = S_den^2 * (t11^2 + t12^2 + t21^2 + t22^2)
    let Some(f_orig_0) = u512_add(
        u512_from_u256(u256_mul_u128_exact(t11, t11)),
        u512_from_u256(u256_mul_u128_exact(t12, t12)),
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(f_orig_1) = u512_add(
        u512_from_u256(u256_mul_u128_exact(t21, t21)),
        u512_from_u256(u256_mul_u128_exact(t22, t22)),
    ) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(f_orig_sum) = u512_add(f_orig_0, f_orig_1) else {
        return Err(HallSpectralReject::Overflow);
    };
    let s_den_sq = s_den * s_den;
    let Some(f_orig) = u512_mul_u128(f_orig_sum, s_den_sq) else {
        return Err(HallSpectralReject::Overflow);
    };

    let Some(ts11) = u512_mul_u128(u512_from_u256(u256_mul_u128_exact(t11, t11)), s11 * s11) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(ts12) = u512_mul_u128(u512_from_u256(u256_mul_u128_exact(t12, t12)), s12 * s12) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(ts21) = u512_mul_u128(u512_from_u256(u256_mul_u128_exact(t21, t21)), s21 * s21) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(ts22) = u512_mul_u128(u512_from_u256(u256_mul_u128_exact(t22, t22)), s22 * s22) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(f_s0) = u512_add(ts11, ts12) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(f_s1) = u512_add(ts21, ts22) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(f_scaled) = u512_add(f_s0, f_s1) else {
        return Err(HallSpectralReject::Overflow);
    };

    // Compare Euclidean recovery (max(1/r_L, 1/r_H) * max(l_L, l_H))^2 * ||T_{L, R}||_F^2
    // against ||T||_F^2 in exact U512 (by recovered >= original always).
    let (max_l_num, max_l_den) = if (p.l_low_num as u128) * (p.l_high_den as u128)
        >= (p.l_high_num as u128) * (p.l_low_den as u128)
    {
        (p.l_low_num as u128, p.l_low_den as u128)
    } else {
        (p.l_high_num as u128, p.l_high_den as u128)
    };
    let (inv_r_num, inv_r_den) = if (p.r_low_den as u128) * (p.r_high_num as u128)
        >= (p.r_high_den as u128) * (p.r_low_num as u128)
    {
        (p.r_low_den as u128, p.r_low_num as u128)
    } else {
        (p.r_high_den as u128, p.r_high_num as u128)
    };
    let k_num = inv_r_num * max_l_num; // <= 10^8
    let k_den = inv_r_den * max_l_den; // <= 10^8
    let Some(f_recovered) = u512_mul_u128(f_scaled, k_num * k_num) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(f_orig_scaled) = u512_mul_u128(f_orig, k_den * k_den) else {
        return Err(HallSpectralReject::Overflow);
    };

    Ok(SchurDiagonalRescaleSummary {
        is_similarity,
        similarity_weighted_balanced,
        weighted_frobenius_strictly_reduced: u512_lt(f_scaled, f_orig),
        euclidean_recovered_frobenius_strictly_worse: u512_lt(f_orig_scaled, f_recovered),
    })
}

/// Verify the tightened skew-accretive Schur singular-value floor for `A = [[A_LL, B], [-B^*, D]]`
/// with `A_LL = A_LL^* > 0`, `D = D^* >= alpha I`, `||B||_2 <= b`, and
/// `S = A_LL + B D^{-1} B^* >= s_lower I`: since `0 < D^{-1} - D^{-1} B^* S^{-1} B D^{-1} <= D^{-1}`,
/// checks exact Sylvester positivity of `I - sigma^2 * T_skew^T * T_skew > 0` for
/// `T_skew = [[1/s_lower, b/(s_lower * alpha)], [b/(s_lower * alpha), 1/alpha]]`.
pub const fn verify_skew_accretive_schur_floor(
    p: SkewAccretiveSchurParams,
) -> Result<(), HallSpectralReject> {
    if p.s_lower_num == 0
        || p.s_lower_den == 0
        || p.alpha_num == 0
        || p.alpha_den == 0
        || p.b_den == 0
        || p.sigma_num == 0
        || p.sigma_den == 0
        || p.s_lower_num > MAX_SCHUR_PARAM
        || p.s_lower_den > MAX_SCHUR_PARAM
        || p.alpha_num > MAX_SCHUR_PARAM
        || p.alpha_den > MAX_SCHUR_PARAM
        || p.b_num > MAX_SCHUR_PARAM
        || p.b_den > MAX_SCHUR_PARAM
        || p.sigma_num > MAX_SCHUR_PARAM
        || p.sigma_den > MAX_SCHUR_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }

    // Common denominator den = s_lower_num * alpha_num * b_den (<= 10^18 < u128::MAX).
    let den = (p.s_lower_num as u128) * (p.alpha_num as u128) * (p.b_den as u128);
    let t11 = (p.s_lower_den as u128) * (p.alpha_num as u128) * (p.b_den as u128);
    let t12 = (p.b_num as u128) * (p.s_lower_den as u128) * (p.alpha_den as u128);
    let t21 = t12;
    let t22 = (p.alpha_den as u128) * (p.s_lower_num as u128) * (p.b_den as u128);

    verify_2x2_sylvester_u512(t11, t12, t21, t22, den, p.sigma_num, p.sigma_den)
}

/// Verify the streamed complex-interval payload budget
/// `M_payload = 3456 * n^3 + 256 * L^2 + 64 * L <= budget_bytes`, while also computing the
/// forbidden rectangular `L`-column ambient high-solve storage (`96 * n^3 * L` bytes).
pub const fn verify_streamed_memory_budget(
    params: StreamedMemoryBudgetParams,
) -> Result<StreamedMemorySummary, HallSpectralReject> {
    if params.grid_n == 0
        || params.grid_n > MAX_STREAMED_GRID_N
        || params.low_dim == 0
        || params.low_dim > MAX_STREAMED_LOW_DIM
        || params.budget_bytes == 0
    {
        return Err(HallSpectralReject::Domain);
    }
    let n3 = params.grid_n * params.grid_n * params.grid_n;
    let l2 = params.low_dim * params.low_dim;
    let Some(part_vec) = 3456_u64.checked_mul(n3) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(part_coarse) = 256_u64.checked_mul(l2) else {
        return Err(HallSpectralReject::Overflow);
    };
    let part_book = 64_u64 * params.low_dim;
    let Some(s0) = part_vec.checked_add(part_coarse) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(streamed_payload_bytes) = s0.checked_add(part_book) else {
        return Err(HallSpectralReject::Overflow);
    };
    if streamed_payload_bytes > params.budget_bytes {
        return Err(HallSpectralReject::MarginFailed);
    }
    let rectangular_high_columns_bytes = 96_u128 * (n3 as u128) * (params.low_dim as u128);
    Ok(StreamedMemorySummary {
        streamed_payload_bytes,
        rectangular_high_columns_bytes,
        rectangular_storage_exceeds_budget: rectangular_high_columns_bytes
            > (params.budget_bytes as u128),
    })
}

/// Verify the Neumann ideal-Hall separator error bound `q^(m + 3) / (1 - q) <= tol` in
/// exact `U512` and compute the exact finite-size compression crossover `n_* = 2 * R * (m + 2)`.
pub const fn verify_ideal_separator_neumann_contract(
    p: IdealSeparatorNeumannParams,
) -> Result<IdealSeparatorSummary, HallSpectralReject> {
    if p.q_num == 0
        || p.q_den == 0
        || p.q_num >= p.q_den
        || p.q_den > MAX_SCHUR_PARAM
        || p.neumann_order > MAX_NEUMANN_ORDER
        || p.stencil_radius == 0
        || p.stencil_radius > 64
        || p.components_per_site == 0
        || p.components_per_site > 64
        || p.grid_n < 2
        || p.grid_n > 4096
        || p.tol_num == 0
        || p.tol_den == 0
    {
        return Err(HallSpectralReject::Domain);
    }

    let dense_separator_size = p.components_per_site * p.grid_n * p.grid_n;
    let max_grid_dofs = dense_separator_size * p.grid_n;
    // Validate patch geometry dimensions BEFORE evaluating the Neumann tail bound so malformed
    // patch inputs always return `Domain` regardless of tolerance tightness.
    let (is_coplanar, general_min_dim) = match p.patch_geometry {
        SeparatorPatchGeometry::CoplanarPeriodicHalfPlanes => (true, 0),
        SeparatorPatchGeometry::GeneralPatchPair {
            patch_a_dofs,
            patch_b_dofs,
        } => {
            if patch_a_dofs == 0
                || patch_b_dofs == 0
                || patch_a_dofs > max_grid_dofs
                || patch_b_dofs > max_grid_dofs
            {
                return Err(HallSpectralReject::Domain);
            }
            let min_dim = if patch_a_dofs < patch_b_dofs {
                patch_a_dofs
            } else {
                patch_b_dofs
            };
            (false, min_dim)
        }
    };

    // Check q^(m + 3) / (1 - q) <= tol_num / tol_den in exact 832-bit unsigned arithmetic
    // (covering up to MAX_SCHUR_PARAM^35 * u64::MAX <= 762 bits without overflow):
    //   q_num^(m + 3) * tol_den <= tol_num * (q_den - q_num) * q_den^(m + 2).
    let exp_num = p.neumann_order + 3;
    let exp_den = p.neumann_order + 2;
    let Some(qn_pow) = u832_pow_u64(p.q_num, exp_num) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(lhs) = u832_mul_u64(qn_pow, p.tol_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(qd_pow) = u832_pow_u64(p.q_den, exp_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let q_gap = p.q_den - p.q_num;
    let Some(rhs0) = u832_mul_u64(qd_pow, p.tol_num) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(rhs) = u832_mul_u64(rhs0, q_gap) else {
        return Err(HallSpectralReject::Overflow);
    };
    if !u832_le(lhs, rhs) {
        return Err(HallSpectralReject::MarginFailed);
    }

    let crossover_grid_n = 2 * p.stencil_radius * ((p.neumann_order as u64) + 2);
    let (truncated_neumann_patch_rank_bound, beats_dense_cap) = if is_coplanar {
        let linear_bound = p.components_per_site * crossover_grid_n * p.grid_n;
        if linear_bound < dense_separator_size {
            (linear_bound, true)
        } else {
            (dense_separator_size, false)
        }
    } else {
        (general_min_dim, false)
    };
    Ok(IdealSeparatorSummary {
        crossover_grid_n,
        truncated_neumann_patch_rank_bound,
        dense_separator_size,
        beats_dense_cap,
    })
}
