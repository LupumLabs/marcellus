//! Periodic Yee Cartan ideal/Hodge coercivity and two-sided Woodbury kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::{
    ALPHA_F32_CAP, CertReject, DRIFT_F56_CAP, EPS_F32_CAP, GAMMA_F32_CAP, HALL_K_F24_CAP,
    MAX_CARTAN_GRID_N, POT_F32_CAP, TAU_F44_CAP,
};
use crate::exact_limbs::{
    u256_from_u128, u256_le, u256_lt, u256_mul_u128_exact, u256_shl_checked, u512_add,
    u512_from_u128, u512_le, u512_mul_u64, u512_mul_u128,
};

/// Periodic `n^3` grid specification for discrete Cartan-commutator certification.
///
/// Physical spacings are `h_a = 2^{exponents[a]} / n` with `4 <= n <= MAX_CARTAN_GRID_N`,
/// `4 | n`, and `exponents[a] <= 2` (`h_a / h_b in {1/4, 1/2, 1, 2, 4}`).
///
/// **Memory layout and units**: Each scalar field (`k_f24`, length `n^3`) uses x-fastest site index
/// `site(x, y, z) = x + n * (y + n * z)` (same site order as `crate::hall_ct::operator`), while
/// the 3-component vector potential `a_pot_f32` (length `3 * n^3`) is **component-major (SoA)**
/// at `axis * n^3 + site(x, y, z)` in physical magnetic-field potential units `A_a` (`B = curl_h A`).
/// Because `crate::hall_ct` stores edge-integrated potentials `A_tilde_a = h_a * A_a` in site-major
/// `[site][axis]` order, callers converting from `hall_ct` must both divide by edge length `h_a`
/// and repack: `a_pot_f32[axis * n^3 + site] = exact_f32(native_edge_pot[site][axis] / h_a)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicGridSpec {
    /// Grid side length `n` (`4 <= n <= 64`, `n % 4 == 0`).
    pub n: usize,
    /// Power-of-two spacing exponents `exponents[a] in {0, 1, 2}` giving `h_a = 2^{exponents[a]} / n`.
    pub exponents: [u8; 3],
}

impl PeriodicGridSpec {
    /// Validate grid dimensions and exponents.
    pub const fn validate(self) -> Result<usize, CertReject> {
        if self.n < 4 || self.n > MAX_CARTAN_GRID_N || (self.n & 3) != 0 {
            return Err(CertReject::Shape);
        }
        if self.exponents[0] > 2 || self.exponents[1] > 2 || self.exponents[2] > 2 {
            return Err(CertReject::Shape);
        }
        Ok(self.n * self.n * self.n)
    }
}

/// Exact fixed-point discrete Cartan commutator summary checked by
/// [`certify_periodic_cartan_ideal`](super::super::certify_periodic_cartan_ideal) and [`certify_periodic_cartan_hodge`](super::super::certify_periodic_cartan_hodge).
///
/// Fields are private so callers cannot fabricate a summary without validating the underlying
/// periodic potential and Hall-coefficient arrays.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CartanSummary {
    grid: PeriodicGridSpec,
    c_row_f64: u128,
    g2_f112: u128,
    gamma_f56: [[u128; 3]; 3],
}

impl CartanSummary {
    /// Grid specification certified by this summary.
    pub const fn grid(self) -> PeriodicGridSpec {
        self.grid
    }

    /// Exact F64 numerator `C` such that `c_row = C / 2^64` bounds `|Q_g(y)| <= c_row ||y||_2^2`
    /// on every discrete divergence-free field `y in ker(D_2)`.
    pub const fn c_row_f64(self) -> u128 {
        self.c_row_f64
    }

    /// Exact F112 numerator `G_2` such that `G_*^2 = G_2 / 2^112 = sum_a ||g_a||_inf^2`.
    pub const fn g2_f112(self) -> u128 {
        self.g2_f112
    }

    /// Exact F56 gradient maxima `Gamma_{ab} = gamma_f56[a][b] / 2^56 = ||d_b^+ g_a||_inf`.
    pub const fn gamma_f56(self) -> [[u128; 3]; 3] {
        self.gamma_f56
    }
}

/// Cyclic successor of axis `a in {0, 1, 2}` without `%`.
const fn next_axis(a: usize) -> usize {
    if a == 0 {
        1
    } else if a == 1 {
        2
    } else {
        0
    }
}

/// Cyclic predecessor of axis `a in {0, 1, 2}` without `%`.
const fn prev_axis(a: usize) -> usize {
    if a == 0 {
        2
    } else if a == 1 {
        0
    } else {
        1
    }
}

/// Periodic shift of coordinate `q` along axis `a`.
const fn step_coord(q: [usize; 3], a: usize, forward: bool, n: usize) -> [usize; 3] {
    let mut out = q;
    if forward {
        out[a] = if q[a] + 1 == n { 0 } else { q[a] + 1 };
    } else {
        out[a] = if q[a] == 0 { n - 1 } else { q[a] - 1 };
    }
    out
}

/// X-fastest flat cell index `x + n * (y + n * z)`.
const fn flat_x_fastest(q: [usize; 3], n: usize) -> usize {
    q[0] + n * (q[1] + n * q[2])
}

/// Checked potential entry read from x-fastest component-major slice `a_pot_f32` (`3 * n^3`).
const fn read_pot(
    a_pot_f32: &[i64],
    cells: usize,
    n: usize,
    comp: usize,
    q: [usize; 3],
) -> Result<i128, CertReject> {
    let v = a_pot_f32[comp * cells + flat_x_fastest(q, n)];
    if v < -POT_F32_CAP || v > POT_F32_CAP {
        return Err(CertReject::Domain);
    }
    Ok(v as i128)
}

/// Exact periodic curl `m = curl^+(a_pot)` in F32 magnetic-field units (zero division).
const fn eval_m_field(
    a_pot_f32: &[i64],
    cells: usize,
    grid: PeriodicGridSpec,
    a: usize,
    q: [usize; 3],
) -> Result<i128, CertReject> {
    let j = next_axis(a);
    let k = prev_axis(a);
    let dj = (grid.n >> (grid.exponents[j] as usize)) as i128;
    let dk = (grid.n >> (grid.exponents[k] as usize)) as i128;
    let ak_j = match read_pot(a_pot_f32, cells, grid.n, k, step_coord(q, j, true, grid.n)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ak_0 = match read_pot(a_pot_f32, cells, grid.n, k, q) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let aj_k = match read_pot(a_pot_f32, cells, grid.n, j, step_coord(q, k, true, grid.n)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let aj_0 = match read_pot(a_pot_f32, cells, grid.n, j, q) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let Some(t1) = dj.checked_mul(ak_j - ak_0) else {
        return Err(CertReject::Overflow);
    };
    let Some(t2) = dk.checked_mul(aj_k - aj_0) else {
        return Err(CertReject::Overflow);
    };
    match t1.checked_sub(t2) {
        Some(v) => Ok(v),
        None => Err(CertReject::Overflow),
    }
}

/// Exact periodic adjoint curl `J = curl^*(m)` in F32 units.
const fn eval_current(
    a_pot_f32: &[i64],
    cells: usize,
    grid: PeriodicGridSpec,
    a: usize,
    q: [usize; 3],
) -> Result<i128, CertReject> {
    let j = next_axis(a);
    let k = prev_axis(a);
    let dj = (grid.n >> (grid.exponents[j] as usize)) as i128;
    let dk = (grid.n >> (grid.exponents[k] as usize)) as i128;
    let mk_0 = match eval_m_field(a_pot_f32, cells, grid, k, q) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mk_jm = match eval_m_field(a_pot_f32, cells, grid, k, step_coord(q, j, false, grid.n)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mj_0 = match eval_m_field(a_pot_f32, cells, grid, j, q) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mj_km = match eval_m_field(a_pot_f32, cells, grid, j, step_coord(q, k, false, grid.n)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let Some(t1) = dj.checked_mul(mk_0 - mk_jm) else {
        return Err(CertReject::Overflow);
    };
    let Some(t2) = dk.checked_mul(mj_0 - mj_km) else {
        return Err(CertReject::Overflow);
    };
    match t1.checked_sub(t2) {
        Some(v) => Ok(v),
        None => Err(CertReject::Overflow),
    }
}

/// Exact F56 Hall drift `g_a(q) = k(q) * (T_+ J)_a(q)` (unnormalized `g = 4 v`, matching Eq. 51).
const fn eval_drift_g(
    a_pot_f32: &[i64],
    k_f24: &[i64],
    cells: usize,
    grid: PeriodicGridSpec,
    a: usize,
    q: [usize; 3],
) -> Result<i128, CertReject> {
    let j = next_axis(a);
    let k = prev_axis(a);
    let qj = step_coord(q, j, true, grid.n);
    let qk = step_coord(q, k, true, grid.n);
    let qjk = step_coord(qj, k, true, grid.n);
    let c0 = match eval_current(a_pot_f32, cells, grid, a, q) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let c1 = match eval_current(a_pot_f32, cells, grid, a, qj) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let c2 = match eval_current(a_pot_f32, cells, grid, a, qk) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let c3 = match eval_current(a_pot_f32, cells, grid, a, qjk) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let Some(s01) = c0.checked_add(c1) else {
        return Err(CertReject::Overflow);
    };
    let Some(s23) = c2.checked_add(c3) else {
        return Err(CertReject::Overflow);
    };
    let Some(r) = s01.checked_add(s23) else {
        return Err(CertReject::Overflow);
    };
    let kval = k_f24[flat_x_fastest(q, grid.n)];
    if kval < -HALL_K_F24_CAP || kval > HALL_K_F24_CAP {
        return Err(CertReject::Domain);
    }
    let Some(v) = (kval as i128).checked_mul(r) else {
        return Err(CertReject::Overflow);
    };
    if v < -DRIFT_F56_CAP || v > DRIFT_F56_CAP {
        return Err(CertReject::DriftRange);
    }
    Ok(v)
}

/// Exact power-of-two aspect-ratio weight `base * 2^{ea - eb}`, failing closed if a right shift
/// would discard any nonzero low bit (preventing silent downward rounding of upper bounds).
const fn ratio_weight_exact(base: u128, ea: u8, eb: u8) -> Result<u128, CertReject> {
    if ea >= eb {
        let shift = (ea - eb) as u32;
        if shift >= 64 {
            return Err(CertReject::Overflow);
        }
        Ok(base << shift)
    } else {
        let shift = (eb - ea) as u32;
        if shift >= 64 {
            return Err(CertReject::Overflow);
        }
        let mask = (1_u128 << shift) - 1;
        if (base & mask) != 0 {
            return Err(CertReject::Overflow);
        }
        Ok(base >> shift)
    }
}

/// Compute the exact periodic Yee Cartan-commutator summary `(c_row_f64, g2_f112, gamma_f56)`
/// directly from a component-major (`axis * n^3 + x + n * (y + n * z)`) magnetic-field-unit
/// vector potential `a_pot_f32` (`3 * n^3`, F32) and x-fastest Hall coefficient `k_f24` (`n^3`, F24).
///
/// **Layout and units**: `a_pot_f32` is component-major (SoA) at `axis * n^3 + site` in physical
/// magnetic-field (`B`) potential units (`div_h m = sum d_a^+ m_a = 0`). Because `crate::hall_ct`
/// stores edge-integrated potentials `A_tilde_a = h_a * A_a` in site-major `[site][axis]` order,
/// callers must divide each component by its edge length `h_a = 2^{exponents[a]} / n` before exact
/// F32 encoding and repack as `a_pot_f32[axis * n^3 + site] = exact_f32(native[site][axis] / h_a)`.
pub const fn summarize_periodic_cartan_from_potential(
    grid: PeriodicGridSpec,
    a_pot_f32: &[i64],
    k_f24: &[i64],
) -> Result<CartanSummary, CertReject> {
    let cells = match grid.validate() {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    if a_pot_f32.len() != 3 * cells || k_f24.len() != cells {
        return Err(CertReject::Shape);
    }
    let mut gam = [[0_u128; 3]; 3];
    let mut gm = [0_u128; 3];
    let n = grid.n;

    let mut z = 0_usize;
    while z < n {
        let mut y = 0_usize;
        while y < n {
            let mut x = 0_usize;
            while x < n {
                let q = [x, y, z];
                let mut a = 0_usize;
                while a < 3 {
                    let ga = match eval_drift_g(a_pot_f32, k_f24, cells, grid, a, q) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    let ag = ga.unsigned_abs();
                    if ag > gm[a] {
                        gm[a] = ag;
                    }
                    let mut j = 0_usize;
                    while j < 3 {
                        let g_next = match eval_drift_g(
                            a_pot_f32,
                            k_f24,
                            cells,
                            grid,
                            a,
                            step_coord(q, j, true, n),
                        ) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        };
                        let Some(diff) = g_next.checked_sub(ga) else {
                            return Err(CertReject::Overflow);
                        };
                        let inv_h = (n >> (grid.exponents[j] as usize)) as u128;
                        let Some(dg) = diff.unsigned_abs().checked_mul(inv_h) else {
                            return Err(CertReject::Overflow);
                        };
                        if dg > gam[a][j] {
                            gam[a][j] = dg;
                        }
                        j += 1;
                    }
                    a += 1;
                }
                x += 1;
            }
            y += 1;
        }
        z += 1;
    }

    // 256 * row_j(H / 4) = c_row_f64 (exact integers since exponents[a] <= 2 and 4 | 12, 4 | 16).
    let e = grid.exponents;
    let mut c_row = 0_u128;
    let mut j = 0_usize;
    while j < 3 {
        let Some(mut row) = 32_u128.checked_mul(gam[j][j]) else {
            return Err(CertReject::Overflow);
        };
        let mut l = 0_usize;
        while l < 3 {
            if l != j {
                let w = match ratio_weight_exact(12, e[l], e[j]) {
                    Ok(v) => v,
                    Err(err) => return Err(err),
                };
                let Some(term) = w.checked_mul(gam[j][l]) else {
                    return Err(CertReject::Overflow);
                };
                let Some(nr) = row.checked_add(term) else {
                    return Err(CertReject::Overflow);
                };
                row = nr;
            }
            l += 1;
        }
        let mut a = 0_usize;
        while a < 3 {
            if a != j {
                let k = 3 - a - j;
                let w_ka = match ratio_weight_exact(16, e[k], e[a]) {
                    Ok(v) => v,
                    Err(err) => return Err(err),
                };
                let w_ja = match ratio_weight_exact(16, e[j], e[a]) {
                    Ok(v) => v,
                    Err(err) => return Err(err),
                };
                let w_aj = match ratio_weight_exact(16, e[a], e[j]) {
                    Ok(v) => v,
                    Err(err) => return Err(err),
                };
                let Some(t1) = 32_u128.checked_mul(gam[a][a]) else {
                    return Err(CertReject::Overflow);
                };
                let Some(t2) = w_ka.checked_mul(gam[a][k]) else {
                    return Err(CertReject::Overflow);
                };
                let Some(t3) = 32_u128.checked_mul(gam[j][a]) else {
                    return Err(CertReject::Overflow);
                };
                let Some(t4) = w_ja.checked_mul(gam[j][j]) else {
                    return Err(CertReject::Overflow);
                };
                let Some(t5) = 32_u128.checked_mul(gam[a][j]) else {
                    return Err(CertReject::Overflow);
                };
                let Some(t6) = w_aj.checked_mul(gam[a][a]) else {
                    return Err(CertReject::Overflow);
                };
                let Some(s12) = t1.checked_add(t2) else {
                    return Err(CertReject::Overflow);
                };
                let Some(s34) = t3.checked_add(t4) else {
                    return Err(CertReject::Overflow);
                };
                let Some(s56) = t5.checked_add(t6) else {
                    return Err(CertReject::Overflow);
                };
                let Some(s14) = s12.checked_add(s34) else {
                    return Err(CertReject::Overflow);
                };
                let Some(s16) = s14.checked_add(s56) else {
                    return Err(CertReject::Overflow);
                };
                let Some(nr) = row.checked_add(s16) else {
                    return Err(CertReject::Overflow);
                };
                row = nr;
            }
            a += 1;
        }
        if row > c_row {
            c_row = row;
        }
        j += 1;
    }

    let Some(g0) = gm[0].checked_mul(gm[0]) else {
        return Err(CertReject::Overflow);
    };
    let Some(g1) = gm[1].checked_mul(gm[1]) else {
        return Err(CertReject::Overflow);
    };
    let Some(g2) = gm[2].checked_mul(gm[2]) else {
        return Err(CertReject::Overflow);
    };
    let Some(g01) = g0.checked_add(g1) else {
        return Err(CertReject::Overflow);
    };
    let Some(g2_sum) = g01.checked_add(g2) else {
        return Err(CertReject::Overflow);
    };

    Ok(CartanSummary {
        grid,
        c_row_f64: c_row,
        g2_f112: g2_sum,
        gamma_f56: gam,
    })
}

/// Validate scalar domain preconditions for [`certify_cartan_rank_zero_ideal`].
pub const fn validate_cartan_ideal_scalars(tau_f44: u64, gamma_f32: u64) -> Result<(), CertReject> {
    if tau_f44 > TAU_F44_CAP || gamma_f32 == 0 || gamma_f32 > GAMMA_F32_CAP {
        return Err(CertReject::Domain);
    }
    Ok(())
}

/// Certify Regime-I rank-0 physical-subspace singular margin `sigma_{min,W}(A|_V) >= gamma`
/// (valid even at `eta = 0`) using the simplified exact `U256` inequality
/// `tau_f44 * c_row_f64 <= (2^32 - gamma_f32) * 2^77`, matching Lean `rank_zero_scale_bridge`.
pub const fn certify_cartan_rank_zero_ideal(
    summary: CartanSummary,
    tau_f44: u64,
    gamma_f32: u64,
) -> Result<(), CertReject> {
    if let Err(e) = validate_cartan_ideal_scalars(tau_f44, gamma_f32) {
        return Err(e);
    }
    let lhs = u256_mul_u128_exact(tau_f44 as u128, summary.c_row_f64);
    let rhs_base = u256_from_u128((GAMMA_F32_CAP - gamma_f32) as u128);
    let Some(rhs) = u256_shl_checked(rhs_base, 77) else {
        return Err(CertReject::Overflow);
    };
    if u256_le(lhs, rhs) {
        Ok(())
    } else {
        Err(CertReject::MarginFailed)
    }
}

/// Validate scalar domain preconditions and `nu_hi >= tau * eta / 2` for [`certify_cartan_hodge_penalty`].
pub const fn validate_cartan_hodge_scalars(
    tau_f44: u64,
    alpha_f32: u64,
    nu_hi_f32: u64,
    eta_num: u64,
    eta_den: u64,
    eps_f32: u64,
) -> Result<(), CertReject> {
    if tau_f44 > TAU_F44_CAP
        || alpha_f32 > ALPHA_F32_CAP
        || alpha_f32 <= nu_hi_f32
        || eps_f32 == 0
        || eps_f32 > EPS_F32_CAP
        || eta_den == 0
    {
        return Err(CertReject::Domain);
    }
    // Verify nu_hi_f32 / 2^32 >= (tau_f44 / 2^44) * (eta_num / eta_den) / 2
    // <=> (nu_hi_f32 * eta_den) * 2^13 >= tau_f44 * eta_num.
    let nu_lhs_base = u256_mul_u128_exact(nu_hi_f32 as u128, eta_den as u128);
    let Some(nu_lhs) = u256_shl_checked(nu_lhs_base, 13) else {
        return Err(CertReject::Overflow);
    };
    let nu_rhs = u256_mul_u128_exact(tau_f44 as u128, eta_num as u128);
    if u256_lt(nu_lhs, nu_rhs) {
        return Err(CertReject::Domain);
    }
    Ok(())
}

/// Certify free-`alpha` ambient Hodge penalty `tau^2 * G_*^2 <= 256 * (alpha - nu_hi) * eps`
/// AND verify the caller's upper bound `nu_hi_f32 / 2^32 >= (tau_f44 / 2^44) * (eta_num / eta_den) / 2`
/// directly in exact `U256` (closing `tier1.rs`'s unverified `nu_hi` obligation).
///
/// Note: `nu_hi_f32` is an UPPER bound on `tau * eta / 2` valid ONLY for this penalty check; it
/// must NOT be used as a lower bound for the retained Laplacian coefficient `ell <= tau * eta / 2`.
pub const fn certify_cartan_hodge_penalty(
    summary: CartanSummary,
    tau_f44: u64,
    alpha_f32: u64,
    nu_hi_f32: u64,
    eta_num: u64,
    eta_den: u64,
    eps_f32: u64,
) -> Result<(), CertReject> {
    if let Err(e) =
        validate_cartan_hodge_scalars(tau_f44, alpha_f32, nu_hi_f32, eta_num, eta_den, eps_f32)
    {
        return Err(e);
    }

    let tt = (tau_f44 as u128) * (tau_f44 as u128);
    let lhs = u256_mul_u128_exact(tt, summary.g2_f112);
    let rhs_base = u256_mul_u128_exact((alpha_f32 - nu_hi_f32) as u128, eps_f32 as u128);
    let Some(rhs) = u256_shl_checked(rhs_base, 144) else {
        return Err(CertReject::Overflow);
    };
    if u256_le(lhs, rhs) {
        Ok(())
    } else {
        Err(CertReject::MarginFailed)
    }
}

/// Rational input contract for [`verify_two_sided_woodbury_margin`](super::super::verify_two_sided_woodbury_margin) (`WoodburyBoundGoal`).
///
/// Represents `gamma = gamma_num / gamma_den`, `m = m_num / m_den > 0`, `s = s_num / s_den > 0`,
/// and `beta_py_pz = beta_py_pz_num / beta_py_pz_den >= 0` (upper bound on `beta * p_Y * p_Z`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoSidedWoodburyParams {
    /// Target singular-margin numerator `gamma_num > 0`.
    pub gamma_num: u64,
    /// Target singular-margin denominator `gamma_den > 0`.
    pub gamma_den: u64,
    /// Repaired operator margin numerator `m_num > 0`.
    pub m_num: u64,
    /// Repaired operator margin denominator `m_den > 0`.
    pub m_den: u64,
    /// Certified Schur complement lower-bound numerator `s_num > 0`.
    pub s_num: u64,
    /// Certified Schur complement lower-bound denominator `s_den > 0`.
    pub s_den: u64,
    /// Nonnegative numerator bounding `beta * p_Y * p_Z`.
    pub beta_py_pz_num: u64,
    /// Positive denominator bounding `beta * p_Y * p_Z`.
    pub beta_py_pz_den: u64,
}

/// Verify the division-free two-sided Woodbury singular-margin inequality
/// `gamma * (m * s + beta * p_Y * p_Z) <= m^2 * s` in exact `U512` (both sides `<= 321` bits, so
/// valid `u64` rational encodings never overflow), matching Lean `two_sided_woodbury_margin_sound`.
///
/// Conditionally certifies `gamma * ||A^{-1}|| <= 1` given externally verified bounds
/// `||B^{-1}|| <= 1/m`, `||S^{-1}|| <= 1/s`, and `||A^{-1}|| <= 1/m + beta * p_Y * p_Z / (m^2 * s)`.
pub const fn verify_two_sided_woodbury_margin(p: TwoSidedWoodburyParams) -> Result<(), CertReject> {
    if p.gamma_num == 0
        || p.gamma_den == 0
        || p.m_num == 0
        || p.m_den == 0
        || p.s_num == 0
        || p.s_den == 0
        || p.beta_py_pz_den == 0
    {
        return Err(CertReject::Domain);
    }
    // Clear gamma_den * m_den^2 * s_den * beta_py_pz_den in exact U512 (<= 321 bits):
    //   LHS = (gamma_num * m_den) * (m_num * s_num * beta_py_pz_den + beta_py_pz_num * m_den * s_den)
    //   RHS = (gamma_den * m_num^2) * (s_num * beta_py_pz_den)
    let ms = (p.m_num as u128) * (p.s_num as u128);
    let Some(t1) = u512_mul_u64(u512_from_u128(ms), p.beta_py_pz_den) else {
        return Err(CertReject::Overflow);
    };
    let md_sd = (p.m_den as u128) * (p.s_den as u128);
    let Some(t2) = u512_mul_u64(u512_from_u128(md_sd), p.beta_py_pz_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(inner) = u512_add(t1, t2) else {
        return Err(CertReject::Overflow);
    };
    let gn_md = (p.gamma_num as u128) * (p.m_den as u128);
    let Some(lhs) = u512_mul_u128(inner, gn_md) else {
        return Err(CertReject::Overflow);
    };
    let m2 = (p.m_num as u128) * (p.m_num as u128);
    let Some(g_m2) = u512_mul_u64(u512_from_u128(m2), p.gamma_den) else {
        return Err(CertReject::Overflow);
    };
    let sn_bd = (p.s_num as u128) * (p.beta_py_pz_den as u128);
    let Some(rhs) = u512_mul_u128(g_m2, sn_bd) else {
        return Err(CertReject::Overflow);
    };
    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(CertReject::MarginFailed)
    }
}
