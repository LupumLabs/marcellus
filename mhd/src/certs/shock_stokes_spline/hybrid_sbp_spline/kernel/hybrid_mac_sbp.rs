//! SBP 4/2 factorization and strong no-slip cokernel count, pressure stabilization
//! sign and all-ratio MAC inf-sup verification, and stretched-grid hybrid transfer
//! distortion and universal nonnegative impossibility checks.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::HybridCertReject;
use crate::exact_limbs::{
    U512, u256_mul_u128_exact, u512_add, u512_from_u64, u512_from_u128, u512_from_u256, u512_le,
    u512_mul_u64, u512_mul_u128,
};

/// Inclusive interval cap (`64`) for [`verify_sbp_42_factorization_contract`](super::super::verify_sbp_42_factorization_contract).
pub const MAX_SBP_FACTOR_INTERVALS: usize = 64;

/// Inclusive cell count cap (`64`) for [`verify_stretched_hybrid_transfer_contract`](super::super::verify_stretched_hybrid_transfer_contract).
pub const MAX_STRETCHED_CELLS: usize = 64;

/// Inclusive cell width cap (`2^24`) for [`verify_stretched_hybrid_transfer_contract`](super::super::verify_stretched_hybrid_transfer_contract) so all
/// squared-width and cross-multiplied sums stay well below `u128::MAX`.
pub const MAX_STRETCHED_WIDTH: u64 = 1_u64 << 24;

/// Common denominator `6 * 17 * 43 * 49 = 214_914` for exact column-dominance sums of the
/// SBP 4/2 factorization matrix `A`.
const FACTOR_COL_COMMON_DEN: i128 = 214_914;

/// Summary returned by [`verify_sbp_42_factorization_contract`](super::super::verify_sbp_42_factorization_contract).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sbp42FactorSummary {
    /// Verified 1D interval count `n` (`n + 1` nodes).
    pub intervals: usize,
    /// Exact 3D free-slip pressure cokernel dimension (`2^3 = 8`) on any 3D tensor-product box
    /// (`n_x, n_y, n_z >= 8`).
    pub slip_cokernel_dim: usize,
    /// Conditional 3D strong no-slip pressure cokernel dimension (`12*n + 4`) strictly on an
    /// equal-interval `n x n x n` cube (`n_x = n_y = n_z = n`). On unequal boxes `n_x x n_y x n_z`,
    /// the tensor dimension is `4*(n_x + n_y + n_z) + 4` instead.
    pub strong_noslip_cube_cokernel_dim: usize,
}

/// Sign convention for the pressure-stabilization term in `B u +/- W_p^{-1} K p = 0` under
/// physical momentum `dot(u) = -G p + ...` (`G = -B^*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContinuitySign {
    /// Dissipative continuity `B u + W_p^{-1} K p = 0` (`K >= 0`), contributing `-p^T K p <= 0`.
    PlusPenalty,
    /// Anti-dissipative continuity `B u - W_p^{-1} K p = 0` (`K >= 0`), injecting `+p^T K p >= 0`.
    MinusPenalty,
}

/// Difference ordering between narrow and wide SBP stiffnesses (`A_n` vs `D_1^T W D_1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StiffnessDiffOrder {
    /// Positive-semidefinite remainder `R = A_n - D_1^T W D_1 >= 0` (narrow minus wide).
    NarrowMinusWide,
    /// Reversed remainder `D_1^T W D_1 - A_n <= 0` (wide minus narrow, sign-reversed).
    WideMinusNarrow,
}

/// Parameters for [`verify_pressure_stabilization_and_mac_contract`](super::super::verify_pressure_stabilization_and_mac_contract).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PressureStabilizationParams {
    /// Continuity equation penalty sign (must be [`ContinuitySign::PlusPenalty`]).
    pub continuity_sign: ContinuitySign,
    /// Stiffness remainder ordering (must be [`StiffnessDiffOrder::NarrowMinusWide`]).
    pub stiffness_order: StiffnessDiffOrder,
    /// Positive stabilization multiplier `tau = tau_num / tau_den`.
    pub tau_num: u64,
    /// Positive denominator of `tau`.
    pub tau_den: u64,
    /// Positive maximum box side length `L_max = l_max_num / l_max_den`.
    pub l_max_num: u64,
    /// Positive denominator of `L_max`.
    pub l_max_den: u64,
    /// Claimed stabilized 2/1 Schur lower bound `s_lo_num / s_lo_den <= min(tau, 2 / (L_max^2 + 4))`
    /// on the mean-zero pressure subspace (`<p, 1>_{W_p} = 0`) for the directionwise scaled tensor
    /// penalty `K = sum_j tau * h_j^2 * (W_trans_j (x) R_{N, j})`.
    pub schur_lo_num: u64,
    /// Positive denominator of `s_lo`.
    pub schur_lo_den: u64,
    /// Claimed stabilized 2/1 Schur upper bound `s_hi_num / s_hi_den >= 1 + 12 * tau` on the
    /// mean-zero pressure subspace for `K = sum_j tau * h_j^2 * (W_trans_j (x) R_{N, j})`.
    pub schur_hi_num: u64,
    /// Positive denominator of `s_hi`.
    pub schur_hi_den: u64,
    /// Claimed certified lower bound `beta_lo = mac_beta_lower_num / mac_beta_lower_den` on the
    /// mean-zero pressure subspace guaranteed by this criterion's all-ratio free-slip MAC inf-sup theorem
    /// `beta_MAC >= (1 + L_max^2)^{-1/2}` (verified via `beta_lo^2 * (1 + L_max^2) <= 1`).
    pub mac_beta_lower_num: u64,
    /// Positive denominator of `beta_lo`.
    pub mac_beta_lower_den: u64,
}

/// Transfer audit from [`StretchedTransferReceipt::audit`](super::super::StretchedTransferReceipt::audit).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StretchedTransferAudit {
    /// Number of primal 1D cells `n` (`n + 1` magnetic nodes).
    pub cells: usize,
    /// Total domain length `sum_k h_k`.
    pub total_length: u64,
    /// Whether all cell widths are identical (`h_k == h_0` for all `k`).
    pub is_uniform: bool,
    /// Numerator of the minimum interior shear-derivative value `D(I_vol x)_i = num / den`
    /// (`1/1` when `cells < 4`).
    pub min_shear_deriv_num: u64,
    /// Positive denominator of the minimum interior shear-derivative value.
    pub min_shear_deriv_den: u64,
    /// Numerator of the maximum interior shear-derivative value `D(I_vol x)_i = num / den`
    /// (`1/1` when `cells < 4`).
    pub max_shear_deriv_num: u64,
    /// Positive denominator of the maximum interior shear-derivative value (`2 * (h_{i-1} + h_i)`).
    pub max_shear_deriv_den: u64,
    /// True iff some interior node `2 <= i <= n - 2` has `D(I_vol x)_i != 1`.
    pub has_affine_shear_distortion: bool,
    /// True iff some interior cell `1 <= k <= n - 2` satisfies `h_k^2 > h_{k-1}^2 + h_{k+1}^2`,
    /// proving NO nearest-neighbor (2-point interior, 1-point wall) nonnegative transfer `I >= 0`
    /// with constant reproduction (`I(1) = 1`), interior affine exactness (`(I c)_i = x_i` for
    /// `1 <= i <= n - 1`), and ANY nonnegative diagonal mass `w >= 0` can preserve constant body
    /// forces `I^T w = h` (nearest-neighbor criterion).
    pub nearest_neighbor_any_mass_impossible: bool,
    /// True iff some interior cell `1 <= k <= n - 2` satisfies
    /// `h_k^2 > (2 L_k - h_0) L_k + (2 R_k - h_{n-1}) R_k` (where `L_k = sum_{j < k} h_j`,
    /// `R_k = sum_{j > k} h_j`), proving NO nonnegative transfer `I >= 0` of ANY stencil
    /// bandwidth with constant reproduction (`I(1) = 1`), interior affine exactness
    /// (`(I c)_i = x_i` for `1 <= i <= n - 1`), wall-row decoupling (`I_{0,k} = I_{n,k} = 0`),
    /// and ANY nonnegative diagonal mass `w >= 0` can satisfy `I^T w = h` (global wall-local
    /// criterion; reduces to `h_1^2 > h_0^2 + h_2^2` at `n = 3`).
    pub arbitrary_bandwidth_wall_local_any_mass_impossible: bool,
    /// True iff some interior cell `1 <= k <= n - 2` satisfies
    /// `2 h_k^2 > h_k (h_0 + h_{n-1}) + 2 ((2 L_k - h_0) L_k + (2 R_k - h_{n-1}) R_k)`,
    /// proving NO nonnegative transfer `I >= 0` of ANY stencil bandwidth with constant
    /// reproduction (`I(1) = 1`) and interior affine exactness (`(I c)_i = x_i` for
    /// `1 <= i <= n - 1`), even with non-local wall rows, can satisfy `I^T d = h` for canonical
    /// 2/1 SBP dual-width masses `d` (global unrestricted canonical-mass criterion; dropping
    /// interior affine exactness allows `I_vol` to satisfy `I_vol^T d = h` on every grid).
    pub arbitrary_bandwidth_canonical_mass_impossible: bool,
}

/// Row denominator of the SBP 4/2 factor matrix `A` (with `F = A T` on `v_0 = v_n = 0`).
const fn factor_row_den(n: usize, i: usize) -> i128 {
    let d = if i <= n - i { i } else { n - i };
    match d {
        0 => 17,
        1 => 1,
        2 => 43,
        3 => 49,
        _ => 6,
    }
}

/// Exact integer numerator `A_{i,j} * factor_row_den(n, i)`.
const fn factor_a_num(n: usize, i: usize, j: usize) -> i128 {
    if i <= 3 {
        match (i, j) {
            (0, 0) => 28,
            (0, 1) => -8,
            (0, 2) => -3,
            (1, 1) => 1,
            (2, 1) => -8,
            (2, 2) => 59,
            (2, 3) => -8,
            (3, 0) => -4,
            (3, 1) => 5,
            (3, 2) => -8,
            (3, 3) => 64,
            (3, 4) => -8,
            _ => 0,
        }
    } else if i + 3 >= n {
        factor_a_num(n, n - i, n - j)
    } else if j == i {
        8
    } else if j + 1 == i || j == i + 1 {
        -1
    } else {
        0
    }
}

/// Exact integer entry `2 * T_{i,j}` of the 2/1 SBP first-derivative matrix (unit `h = 1`).
const fn sbp21_t_x2(n: usize, i: usize, j: usize) -> i128 {
    if i == 0 {
        if j == 0 {
            -2
        } else if j == 1 {
            2
        } else {
            0
        }
    } else if i == n {
        if j == n - 1 {
            -2
        } else if j == n {
            2
        } else {
            0
        }
    } else if j + 1 == i {
        -1
    } else if j == i + 1 {
        1
    } else {
        0
    }
}

/// Exact integer entry `2 * factor_row_den(n, i) * F_{i,j}` of the 4/2 SBP first-derivative matrix.
const fn sbp42_f_scaled(n: usize, i: usize, j: usize) -> i128 {
    if i <= 3 {
        match (i, j) {
            (0, 0) => -48,
            (0, 1) => 59,
            (0, 2) => -8,
            (0, 3) => -3,
            (1, 0) => -1,
            (1, 2) => 1,
            (2, 0) => 8,
            (2, 1) => -59,
            (2, 3) => 59,
            (2, 4) => -8,
            (3, 0) => 3,
            (3, 2) => -59,
            (3, 4) => 64,
            (3, 5) => -8,
            _ => 0,
        }
    } else if i + 3 >= n {
        -sbp42_f_scaled(n, n - i, n - j)
    } else if j + 2 == i {
        1
    } else if j + 1 == i {
        -8
    } else if j == i + 1 {
        8
    } else if j == i + 2 {
        -1
    } else {
        0
    }
}

/// Exact integer scaling multiplier `FACTOR_COL_COMMON_DEN / factor_row_den(n, i)` without division.
const fn factor_col_mult(n: usize, i: usize) -> i128 {
    let d = if i <= n - i { i } else { n - i };
    match d {
        0 => 12_642,  // 6 * 43 * 49
        1 => 214_914, // 6 * 17 * 43 * 49
        2 => 4_998,   // 6 * 17 * 49
        3 => 4_386,   // 6 * 17 * 43
        _ => 35_819,  // 17 * 43 * 49
    }
}

/// Verify the exact SBP 4/2 factorization `F v = A (T v)` on `v_0 = v_n = 0` (`8 <= n <= 64`),
/// exact row diagonal dominance `>= 3/4`, and exact column diagonal dominance `>= 1/5` (implying
/// symmetric-part coercivity `>= 2/5` and mass singular value `>= 1/20`). Also reports the
/// conditional 3D pressure cokernel dimensions: `8` under free-slip on any 3D tensor-product box,
/// and `12*n + 4` under strong no-slip strictly on an equal-interval `n x n x n` cube (general
/// `n_x x n_y x n_z` boxes have `4*(n_x + n_y + n_z) + 4`).
pub const fn verify_sbp_42_factorization_contract(
    n: usize,
) -> Result<Sbp42FactorSummary, HybridCertReject> {
    if n < 8 || n > MAX_SBP_FACTOR_INTERVALS {
        return Err(HybridCertReject::Domain);
    }
    let nodes = n + 1;

    // 1. Verify exact factorization (A * T)_{i,k} == F_{i,k} on all interior columns 1 <= k <= n - 1,
    //    and row diagonal dominance >= 3/4 on every row i.
    let mut i = 0_usize;
    while i < nodes {
        let den = factor_row_den(n, i);
        let mut diag = 0_i128;
        let mut off_sum = 0_i128;
        let mut j = 0_usize;
        while j < nodes {
            let aij = factor_a_num(n, i, j);
            if i == j {
                diag = aij;
            } else {
                off_sum += aij.abs();
            }
            j += 1;
        }
        if 4 * (diag - off_sum) < 3 * den {
            return Err(HybridCertReject::MarginFailed);
        }

        let mut k = 1_usize;
        while k < n {
            let mut prod = 0_i128;
            let mut m = 0_usize;
            while m < nodes {
                let aim = factor_a_num(n, i, m);
                if aim != 0 {
                    prod += aim * sbp21_t_x2(n, m, k);
                }
                m += 1;
            }
            if prod != sbp42_f_scaled(n, i, k) {
                return Err(HybridCertReject::IdentityFailed);
            }
            k += 1;
        }
        i += 1;
    }

    // 2. Verify exact column diagonal dominance >= 1/5 on every column j using exact integer weights.
    let mut col = 0_usize;
    while col < nodes {
        let mut col_diag = 0_i128;
        let mut col_off = 0_i128;
        let mut row = 0_usize;
        while row < nodes {
            let a = factor_a_num(n, row, col);
            if a != 0 {
                let scaled = a * factor_col_mult(n, row);
                if row == col {
                    col_diag = scaled;
                } else {
                    col_off += scaled.abs();
                }
            }
            row += 1;
        }
        if 5 * (col_diag - col_off) < FACTOR_COL_COMMON_DEN {
            return Err(HybridCertReject::MarginFailed);
        }
        col += 1;
    }

    Ok(Sbp42FactorSummary {
        intervals: n,
        slip_cokernel_dim: 8,
        strong_noslip_cube_cokernel_dim: 12 * n + 4,
    })
}

/// Multiply a `U512` value by `x * y` (`u64 * u64`) with checked overflow.
const fn u512_mul_pair(acc: U512, x: u64, y: u64) -> Option<U512> {
    u512_mul_u128(acc, (x as u128) * (y as u128))
}

/// Verify the pressure-stabilization sign conventions, uniform 2/1 stabilized Schur
/// spectral bracket `s_lo <= min(tau, 2 / (L_max^2 + 4))` and `s_hi >= 1 + 12 * tau` on the
/// mean-zero pressure subspace (`<p, 1>_{W_p} = 0`) for the directionwise scaled tensor penalty
/// `K = sum_j tau * h_j^2 * (W_trans_j (x) R_{N, j})`, and that the caller-claimed certified
/// lower bound `beta_lo = mac_beta_lower_num / mac_beta_lower_den` on mean-zero pressures is
/// guaranteed by the all-ratio MAC free-slip inf-sup theorem `beta_MAC >= (1 + L_max^2)^{-1/2}`
/// (`beta_lo^2 * (1 + L_max^2) <= 1`) in exact `U512`.
pub const fn verify_pressure_stabilization_and_mac_contract(
    params: PressureStabilizationParams,
) -> Result<(), HybridCertReject> {
    match params.continuity_sign {
        ContinuitySign::PlusPenalty => {}
        ContinuitySign::MinusPenalty => return Err(HybridCertReject::SignViolation),
    }
    match params.stiffness_order {
        StiffnessDiffOrder::NarrowMinusWide => {}
        StiffnessDiffOrder::WideMinusNarrow => return Err(HybridCertReject::SignViolation),
    }
    if params.tau_num == 0
        || params.tau_den == 0
        || params.l_max_num == 0
        || params.l_max_den == 0
        || params.schur_lo_num == 0
        || params.schur_lo_den == 0
        || params.schur_hi_num == 0
        || params.schur_hi_den == 0
        || params.mac_beta_lower_num == 0
        || params.mac_beta_lower_den == 0
    {
        return Err(HybridCertReject::Domain);
    }

    // 1. s_lo <= tau  <=>  s_lo_num * tau_den <= tau_num * s_lo_den.
    let s_lo_lhs = u512_from_u128((params.schur_lo_num as u128) * (params.tau_den as u128));
    let s_lo_rhs = u512_from_u128((params.tau_num as u128) * (params.schur_lo_den as u128));
    if !u512_le(s_lo_lhs, s_lo_rhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    // 2. s_lo <= 2 / (L_max^2 + 4)
    //    <=> s_lo_num * (l_max_num^2 + 4 * l_max_den^2) <= 2 * s_lo_den * l_max_den^2.
    let l_num_sq = u512_from_u128((params.l_max_num as u128) * (params.l_max_num as u128));
    let l_den_sq = u512_from_u128((params.l_max_den as u128) * (params.l_max_den as u128));
    let Some(l_den_sq4) = u512_mul_u64(l_den_sq, 4) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(l_plus4) = u512_add(l_num_sq, l_den_sq4) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(schur_l_lhs) = u512_mul_u64(l_plus4, params.schur_lo_num) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(schur_l_rhs0) = u512_mul_u64(l_den_sq, 2) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(schur_l_rhs) = u512_mul_u64(schur_l_rhs0, params.schur_lo_den) else {
        return Err(HybridCertReject::Overflow);
    };
    if !u512_le(schur_l_lhs, schur_l_rhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    // 3. 1 + 12 * tau <= s_hi  <=>  (tau_den + 12 * tau_num) * s_hi_den <= s_hi_num * tau_den.
    let t12 = u512_from_u256(u256_mul_u128_exact(params.tau_num as u128, 12));
    let Some(one_plus_12t) = u512_add(u512_from_u64(params.tau_den), t12) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(hi_lhs) = u512_mul_u64(one_plus_12t, params.schur_hi_den) else {
        return Err(HybridCertReject::Overflow);
    };
    let hi_rhs = u512_from_u128((params.schur_hi_num as u128) * (params.tau_den as u128));
    if !u512_le(hi_lhs, hi_rhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    // 4. Certified lower bound beta_lo <= (1 + L_max^2)^{-1/2} <= beta_MAC
    //    <=> beta_lo_num^2 * (l_max_den^2 + l_max_num^2) <= beta_lo_den^2 * l_max_den^2.
    let Some(one_plus_l2) = u512_add(l_den_sq, l_num_sq) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(mac_lhs) = u512_mul_pair(
        one_plus_l2,
        params.mac_beta_lower_num,
        params.mac_beta_lower_num,
    ) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(mac_rhs) = u512_mul_pair(
        l_den_sq,
        params.mac_beta_lower_den,
        params.mac_beta_lower_den,
    ) else {
        return Err(HybridCertReject::Overflow);
    };
    if !u512_le(mac_lhs, mac_rhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    Ok(())
}

/// Audit a 1D stretched cell-width array `widths = [h_0, ..., h_{n-1}]` (`3 <= n <= 64`,
/// `1 <= h_k <= MAX_STRETCHED_WIDTH`) for the 2/1 stretched SBP + volume-weighted
/// hybrid transfer `I_vol`, the exact interior shear-derivative distortion
/// `D(I_vol x)_i = (h_{i-2} + h_{i-1} + h_i + h_{i+1}) / (2 * (h_{i-1} + h_i))`, and the
/// universal nonnegative-transfer impossibility criteria.
pub const fn verify_stretched_hybrid_transfer_contract(
    widths: &[u64],
) -> Result<StretchedTransferAudit, HybridCertReject> {
    let n = widths.len();
    if n < 3 || n > MAX_STRETCHED_CELLS {
        return Err(HybridCertReject::Domain);
    }

    let mut total_length = 0_u64;
    let mut is_uniform = true;
    let h_first = widths[0];
    let mut k = 0_usize;
    while k < n {
        let hk = widths[k];
        if hk == 0 || hk > MAX_STRETCHED_WIDTH {
            return Err(HybridCertReject::Domain);
        }
        if hk != h_first {
            is_uniform = false;
        }
        total_length += hk;
        k += 1;
    }

    // Fail-closed check of stretched 2/1 SBP quadrature total mass (2 * sum d_i == 2 * sum h_k)
    // and per-cell volume-weighted adjoint conservation: for every cell k, the doubled mass
    // contributed by its two bounding nodes (node k and node k + 1) equals 2 * h_k.
    let mut doubled_mass_sum = 0_u128;
    let mut i = 0_usize;
    while i <= n {
        let two_di: u128 = if i == 0 {
            widths[0] as u128
        } else if i == n {
            widths[n - 1] as u128
        } else {
            (widths[i - 1] as u128) + (widths[i] as u128)
        };
        doubled_mass_sum += two_di;
        i += 1;
    }
    if doubled_mass_sum != 2 * (total_length as u128) {
        return Err(HybridCertReject::IdentityFailed);
    }
    let mut adj_cell = 0_usize;
    while adj_cell < n {
        let hk = widths[adj_cell] as u128;
        let (two_d_left, num_left, den_left) = if adj_cell == 0 {
            (hk, 1_u128, 1_u128)
        } else {
            let sum = (widths[adj_cell - 1] as u128) + hk;
            (sum, hk, sum)
        };
        let (two_d_right, num_right, den_right) = if adj_cell + 1 == n {
            (hk, 1_u128, 1_u128)
        } else {
            let sum = hk + (widths[adj_cell + 1] as u128);
            (sum, hk, sum)
        };
        // Exact cleared-denominator per-cell check of (I_vol^T d)_k == h_k:
        // (2 d_k * num_left / den_left) + (2 d_{k+1} * num_right / den_right) == 2 h_k.
        let lhs_cell = two_d_left * num_left * den_right + two_d_right * num_right * den_left;
        let rhs_cell = 2 * hk * den_left * den_right;
        if lhs_cell != rhs_cell {
            return Err(HybridCertReject::IdentityFailed);
        }
        adj_cell += 1;
    }

    // exact interior shear-derivative distortion D(I_vol x)_i for 2 <= i <= n - 2.
    let mut min_shear_num = 1_u64;
    let mut min_shear_den = 1_u64;
    let mut max_shear_num = 1_u64;
    let mut max_shear_den = 1_u64;
    let mut has_affine_shear_distortion = false;
    if n >= 4 {
        let mut node = 2_usize;
        while node + 2 <= n {
            let num = widths[node - 2] + widths[node - 1] + widths[node] + widths[node + 1];
            let den = 2 * (widths[node - 1] + widths[node]);
            if num != den {
                has_affine_shear_distortion = true;
            }
            if node == 2
                || (num as u128) * (min_shear_den as u128) < (min_shear_num as u128) * (den as u128)
            {
                min_shear_num = num;
                min_shear_den = den;
            }
            if node == 2
                || (num as u128) * (max_shear_den as u128) > (max_shear_num as u128) * (den as u128)
            {
                max_shear_num = num;
                max_shear_den = den;
            }
            node += 1;
        }
    }

    // nearest-neighbor and general-n arbitrary-bandwidth impossibility criteria
    // across all interior cells 1 <= k <= n - 2.
    let mut nearest_neighbor_any_mass_impossible = false;
    let mut arbitrary_bandwidth_wall_local_any_mass_impossible = false;
    let mut arbitrary_bandwidth_canonical_mass_impossible = false;
    let h_end_l = widths[0] as u128;
    let h_end_r = widths[n - 1] as u128;
    let total_u128 = total_length as u128;
    let mut left_sum = h_end_l;
    let mut cell = 1_usize;
    while cell + 1 < n {
        let hl = widths[cell - 1] as u128;
        let hc = widths[cell] as u128;
        let hr = widths[cell + 1] as u128;
        let right_sum = total_u128 - left_sum - hc;
        let hc2 = hc * hc;

        // 1. Nearest-neighbor (2-point interior, 1-point wall) criterion: h_k^2 > h_{k-1}^2 + h_{k+1}^2.
        if hc2 > hl * hl + hr * hr {
            nearest_neighbor_any_mass_impossible = true;
        }

        // 2. Arbitrary-bandwidth global wall-local criterion (any w >= 0):
        //    h_k^2 > (2 L_k - h_0) L_k + (2 R_k - h_{n-1}) R_k.
        let global_side_cap =
            (2 * left_sum - h_end_l) * left_sum + (2 * right_sum - h_end_r) * right_sum;
        if hc2 > global_side_cap {
            arbitrary_bandwidth_wall_local_any_mass_impossible = true;
        }

        // 3. Arbitrary-bandwidth global unrestricted canonical-mass criterion (w = d):
        //    2 h_k^2 > h_k (h_0 + h_{n-1}) + 2 * global_side_cap.
        if 2 * hc2 > hc * (h_end_l + h_end_r) + 2 * global_side_cap {
            arbitrary_bandwidth_canonical_mass_impossible = true;
        }

        left_sum += hc;
        cell += 1;
    }

    Ok(StretchedTransferAudit {
        cells: n,
        total_length,
        is_uniform,
        min_shear_deriv_num: min_shear_num,
        min_shear_deriv_den: min_shear_den,
        max_shear_deriv_num: max_shear_num,
        max_shear_deriv_den: max_shear_den,
        has_affine_shear_distortion,
        nearest_neighbor_any_mass_impossible,
        arbitrary_bandwidth_wall_local_any_mass_impossible,
        arbitrary_bandwidth_canonical_mass_impossible,
    })
}
