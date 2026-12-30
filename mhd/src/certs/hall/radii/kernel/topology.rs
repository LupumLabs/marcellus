//! Solenoidal spline, Miranda/Krawczyk null, interval Jacobian sign, and persistence kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::{CertReject, PRECOND_ENTRY_CAP};
use crate::exact_limbs::{
    u256_from_u128, u256_lt, u256_mul_u64, u256_mul_u128, u256_mul_u128_exact, u512_add,
    u512_from_u128, u512_lt, u512_mul_u64, u512_mul_u128,
};

/// Verify exact discrete solenoidality `D_2 f = 0` on all 27 cells `(i, j, k) in {0, 1, 2}^3`
/// of the `4 x 3 x 3` compatible `C^0` cardinal-spline face-flux stencil:
/// - `fx` (`4 x 3 x 3`): index `i + 4 * (j + 3 * k)`,
/// - `fy` (`3 x 4 x 3`): index `i + 3 * (j + 4 * k)`,
/// - `fz` (`3 x 3 x 4`): index `i + 3 * (j + 3 * k)`.
///
/// **Unit-cell / flux normalization**: Unweighted differences assume face-integrated fluxes (or
/// equivalently physical face means on a unit/isotropic cell `hx = hy = hz`). On an anisotropic
/// physical mesh `(hx, hy, hz)`, callers must scale physical face means to fluxes
/// (`fx = hy * hz * mean_x`, `fy = hx * hz * mean_y`, `fz = hx * hy * mean_z`, proportional to
/// `mean_a / h_a`) before passing them here or using this check to establish the exact `tr(J) == 0`
/// premise of [`verify_interval_jacobian_det_sign`].
///
/// Under that normalization, by Lean `cardinal_spline_pointwise_div_free`, passing this check
/// guarantees exact pointwise `nabla . (R f) = 0` everywhere on the reconstructed cell.
pub const fn verify_cardinal_spline_div_free_stencil(
    fx: &[i128; 36],
    fy: &[i128; 36],
    fz: &[i128; 36],
) -> Result<(), CertReject> {
    let mut k = 0_usize;
    while k < 3 {
        let mut j = 0_usize;
        while j < 3 {
            let mut i = 0_usize;
            while i < 3 {
                let Some(dx) = fx[i + 1 + 4 * (j + 3 * k)].checked_sub(fx[i + 4 * (j + 3 * k)])
                else {
                    return Err(CertReject::Overflow);
                };
                let Some(dy) = fy[i + 3 * (j + 1 + 4 * k)].checked_sub(fy[i + 3 * (j + 4 * k)])
                else {
                    return Err(CertReject::Overflow);
                };
                let Some(dz) = fz[i + 3 * (j + 3 * (k + 1))].checked_sub(fz[i + 3 * (j + 3 * k)])
                else {
                    return Err(CertReject::Overflow);
                };
                let Some(dxy) = dx.checked_add(dy) else {
                    return Err(CertReject::Overflow);
                };
                let Some(div) = dxy.checked_add(dz) else {
                    return Err(CertReject::Overflow);
                };
                if div != 0 {
                    return Err(CertReject::DivergenceFailed);
                }
                i += 1;
            }
            j += 1;
        }
        k += 1;
    }
    Ok(())
}

/// Closed integer interval `[lo, hi]` bounding one component of `(P R f)` on one face of a box.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaceInterval {
    /// Lower bound (`lo <= hi`).
    pub lo: i128,
    /// Upper bound (`hi >= lo`).
    pub hi: i128,
}

/// Verified degree from [`MirandaDegreeReceipt::summary`](super::super::MirandaDegreeReceipt::summary).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MirandaDegreeSummary {
    /// Exact integer determinant `det(P) != 0` of the linear preconditioner `P`.
    pub det_p: i128,
    /// Certified nonzero topological Brouwer degree `sgn(det P) * prod s_i in {-1, +1}`.
    pub degree: i8,
}

/// Exact `3 x 3` integer determinant for `|entry| <= PRECOND_ENTRY_CAP` (guaranteed `< 2^123`).
const fn det3_i128(m: [[i64; 3]; 3]) -> Result<i128, CertReject> {
    let mut r = 0_usize;
    while r < 3 {
        let mut c = 0_usize;
        while c < 3 {
            let v = m[r][c];
            if v < -PRECOND_ENTRY_CAP || v > PRECOND_ENTRY_CAP {
                return Err(CertReject::Domain);
            }
            c += 1;
        }
        r += 1;
    }
    let a00 = m[0][0] as i128;
    let a01 = m[0][1] as i128;
    let a02 = m[0][2] as i128;
    let a10 = m[1][0] as i128;
    let a11 = m[1][1] as i128;
    let a12 = m[1][2] as i128;
    let a20 = m[2][0] as i128;
    let a21 = m[2][1] as i128;
    let a22 = m[2][2] as i128;
    Ok(
        a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20)
            + a02 * (a10 * a21 - a11 * a20),
    )
}

/// Verify the exact Miranda opposite-sign face-degree certificate (signed face-degree evaluation)
/// on caller-supplied face interval enclosures `face_bounds[axis][0 = minus_face, 1 = plus_face]`
/// of `(P R f)_axis`.
///
/// Rejects zero-touching intervals (`lo == 0` or `hi == 0`) with `CertReject::SignAmbiguous` and
/// singular preconditioners (`det(P) == 0`) with `CertReject::Domain`. Conditionally certifies
/// `deg(R f, K, 0) = degree in {-1, +1}` given that `face_bounds[axis]` encloses `(P R f)_axis`
/// on the `axis`-minus and `axis`-plus faces of the box `K` for a continuous field `R f`.
pub const fn verify_miranda_face_degree(
    p_mat: [[i64; 3]; 3],
    face_bounds: &[[FaceInterval; 2]; 3],
) -> Result<MirandaDegreeSummary, CertReject> {
    let det_p = match det3_i128(p_mat) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    if det_p == 0 {
        return Err(CertReject::Domain);
    }
    let mut deg: i8 = if det_p > 0 { 1 } else { -1 };
    let mut axis = 0_usize;
    while axis < 3 {
        let minus = face_bounds[axis][0];
        let plus = face_bounds[axis][1];
        if minus.lo > minus.hi || plus.lo > plus.hi {
            return Err(CertReject::Domain);
        }
        // Strict sign separation: minus < 0 < plus contributes +1; plus < 0 < minus contributes -1.
        if minus.hi < 0 && plus.lo > 0 {
            // orientation +1
        } else if minus.lo > 0 && plus.hi < 0 {
            deg = -deg;
        } else {
            return Err(CertReject::SignAmbiguous);
        }
        axis += 1;
    }
    Ok(MirandaDegreeSummary { det_p, degree: deg })
}

/// Verify the Krawczyk/Banach null-uniqueness inequality `|P R f(c)|_i + q * s < s` (`q < 1`)
/// for `i in {0, 1, 2}` in exact `U256`:
/// - `center_abs[i] / center_den >= |P R f(c)|_i`,
/// - `q_num / q_den >= sup_K ||I - P D(R f)||_inf` (`q_num < q_den`),
/// - `radius_num / radius_den = s > 0` (half-width of `K` centered at `c`).
///
/// Conditionally certifies a unique zero of `R f` in the smooth interior box `K` given the
/// caller-verified center enclosure and Jacobian contraction bound `q` (recall that the cardinal
/// spline `R f` is `C^1` inside a single cell; across a mesh face `q` must bound the hull of
/// one-sided Jacobians).
pub const fn verify_krawczyk_null_uniqueness(
    center_abs: [u64; 3],
    center_den: u64,
    q_num: u64,
    q_den: u64,
    radius_num: u64,
    radius_den: u64,
) -> Result<(), CertReject> {
    if center_den == 0 || q_den == 0 || radius_num == 0 || radius_den == 0 || q_num >= q_den {
        return Err(CertReject::Domain);
    }
    let gap = (q_den - q_num) as u128;
    let rhs_a = u256_mul_u128_exact(gap, radius_num as u128);
    let Some(rhs) = u256_mul_u64(rhs_a, center_den) else {
        return Err(CertReject::Overflow);
    };
    let qd_rd = (q_den as u128) * (radius_den as u128);
    let mut i = 0_usize;
    while i < 3 {
        let Some(lhs) = u256_mul_u128(u256_from_u128(qd_rd), center_abs[i] as u128) else {
            return Err(CertReject::Overflow);
        };
        if !u256_lt(lhs, rhs) {
            return Err(CertReject::MarginFailed);
        }
        i += 1;
    }
    Ok(())
}

/// Certified nonzero determinant sign enclosure for an interval `3 x 3` Jacobian `[jac_lo, jac_hi]`
/// whose trace interval contains zero (`tr_lo <= 0 <= tr_hi`).
///
/// By itself this result certifies only the determinant sign and trace-interval consistency.
/// Concluding hyperbolicity (absence of purely imaginary eigenvalues) and spine-fan polarity via
/// Lean `trace_zero_nonsingular_3x3_no_imaginary_eigenvalue` requires an independent proof that
/// the actual Jacobian has exact trace `tr(J) == 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeterminantSignEnclosure {
    /// Strictly positive determinant enclosure (`det_lo > 0`).
    Positive {
        /// Outward lower bound `det_lo > 0`.
        det_lo: i128,
        /// Outward upper bound `det_hi >= det_lo`.
        det_hi: i128,
    },
    /// Strictly negative determinant enclosure (`det_hi < 0`).
    Negative {
        /// Outward lower bound `det_lo <= det_hi`.
        det_lo: i128,
        /// Outward upper bound `det_hi < 0`.
        det_hi: i128,
    },
}

/// Exact interval product `[a_lo, a_hi] * [b_lo, b_hi]` in `i128` without division.
const fn iv_mul_i128(a_lo: i128, a_hi: i128, b_lo: i128, b_hi: i128) -> Option<(i128, i128)> {
    let Some(p0) = a_lo.checked_mul(b_lo) else {
        return None;
    };
    let Some(p1) = a_lo.checked_mul(b_hi) else {
        return None;
    };
    let Some(p2) = a_hi.checked_mul(b_lo) else {
        return None;
    };
    let Some(p3) = a_hi.checked_mul(b_hi) else {
        return None;
    };
    let mut lo = p0;
    if p1 < lo {
        lo = p1;
    }
    if p2 < lo {
        lo = p2;
    }
    if p3 < lo {
        lo = p3;
    }
    let mut hi = p0;
    if p1 > hi {
        hi = p1;
    }
    if p2 > hi {
        hi = p2;
    }
    if p3 > hi {
        hi = p3;
    }
    Some((lo, hi))
}

/// Exact interval subtraction `[a_lo, a_hi] - [b_lo, b_hi]` in `i128`.
const fn iv_sub_i128(a_lo: i128, a_hi: i128, b_lo: i128, b_hi: i128) -> Option<(i128, i128)> {
    let Some(lo) = a_lo.checked_sub(b_hi) else {
        return None;
    };
    let Some(hi) = a_hi.checked_sub(b_lo) else {
        return None;
    };
    Some((lo, hi))
}

/// Exact interval addition `[a_lo, a_hi] + [b_lo, b_hi]` in `i128`.
const fn iv_add_i128(a_lo: i128, a_hi: i128, b_lo: i128, b_hi: i128) -> Option<(i128, i128)> {
    let Some(lo) = a_lo.checked_add(b_lo) else {
        return None;
    };
    let Some(hi) = a_hi.checked_add(b_hi) else {
        return None;
    };
    Some((lo, hi))
}

/// Certify determinant sign and trace-zero consistency on an interval `3 x 3` Jacobian enclosure
/// `[jac_lo, jac_hi]` (entries bounded by [`PRECOND_ENTRY_CAP`]).
///
/// Checks `jac_lo[i][j] <= jac_hi[i][j]`, performs the necessary trace-zero consistency check
/// `tr_lo <= 0 <= tr_hi`, computes exact outward interval determinant bounds `[det_lo, det_hi]`
/// in `i128`, and fails closed with `CertReject::SignAmbiguous` if `0 in [det_lo, det_hi]`.
///
/// **Exact zero-trace premise**: Concluding hyperbolicity (no purely imaginary eigenvalues) and
/// spine-fan polarity via Lean `trace_zero_nonsingular_3x3_no_imaginary_eigenvalue` requires the
/// caller to independently establish that the actual Jacobian has exact trace `tr(J) == 0`
/// (e.g., from a solenoidal field certified via [`verify_cardinal_spline_div_free_stencil`]); the
/// interval check `tr_lo <= 0 <= tr_hi` alone is only a consistency check and does not rule out
/// non-zero-trace matrices inside `[jac_lo, jac_hi]`.
pub const fn verify_interval_jacobian_det_sign(
    jac_lo: [[i64; 3]; 3],
    jac_hi: [[i64; 3]; 3],
) -> Result<DeterminantSignEnclosure, CertReject> {
    let mut r = 0_usize;
    while r < 3 {
        let mut c = 0_usize;
        while c < 3 {
            let lo = jac_lo[r][c];
            let hi = jac_hi[r][c];
            if lo > hi
                || lo < -PRECOND_ENTRY_CAP
                || hi > PRECOND_ENTRY_CAP
                || lo > PRECOND_ENTRY_CAP
                || hi < -PRECOND_ENTRY_CAP
            {
                return Err(CertReject::Domain);
            }
            c += 1;
        }
        r += 1;
    }
    let tr_lo = (jac_lo[0][0] as i128) + (jac_lo[1][1] as i128) + (jac_lo[2][2] as i128);
    let tr_hi = (jac_hi[0][0] as i128) + (jac_hi[1][1] as i128) + (jac_hi[2][2] as i128);
    if tr_lo > 0 || tr_hi < 0 {
        return Err(CertReject::DivergenceFailed);
    }

    // Cofactor 00: a11*a22 - a12*a21.
    let Some((m11_22_lo, m11_22_hi)) = iv_mul_i128(
        jac_lo[1][1] as i128,
        jac_hi[1][1] as i128,
        jac_lo[2][2] as i128,
        jac_hi[2][2] as i128,
    ) else {
        return Err(CertReject::Overflow);
    };
    let Some((m12_21_lo, m12_21_hi)) = iv_mul_i128(
        jac_lo[1][2] as i128,
        jac_hi[1][2] as i128,
        jac_lo[2][1] as i128,
        jac_hi[2][1] as i128,
    ) else {
        return Err(CertReject::Overflow);
    };
    let Some((c00_lo, c00_hi)) = iv_sub_i128(m11_22_lo, m11_22_hi, m12_21_lo, m12_21_hi) else {
        return Err(CertReject::Overflow);
    };
    let Some((t0_lo, t0_hi)) =
        iv_mul_i128(jac_lo[0][0] as i128, jac_hi[0][0] as i128, c00_lo, c00_hi)
    else {
        return Err(CertReject::Overflow);
    };

    // Cofactor 01: a10*a22 - a12*a20.
    let Some((m10_22_lo, m10_22_hi)) = iv_mul_i128(
        jac_lo[1][0] as i128,
        jac_hi[1][0] as i128,
        jac_lo[2][2] as i128,
        jac_hi[2][2] as i128,
    ) else {
        return Err(CertReject::Overflow);
    };
    let Some((m12_20_lo, m12_20_hi)) = iv_mul_i128(
        jac_lo[1][2] as i128,
        jac_hi[1][2] as i128,
        jac_lo[2][0] as i128,
        jac_hi[2][0] as i128,
    ) else {
        return Err(CertReject::Overflow);
    };
    let Some((c01_lo, c01_hi)) = iv_sub_i128(m10_22_lo, m10_22_hi, m12_20_lo, m12_20_hi) else {
        return Err(CertReject::Overflow);
    };
    let Some((t1_lo, t1_hi)) =
        iv_mul_i128(jac_lo[0][1] as i128, jac_hi[0][1] as i128, c01_lo, c01_hi)
    else {
        return Err(CertReject::Overflow);
    };

    // Cofactor 02: a10*a21 - a11*a20.
    let Some((m10_21_lo, m10_21_hi)) = iv_mul_i128(
        jac_lo[1][0] as i128,
        jac_hi[1][0] as i128,
        jac_lo[2][1] as i128,
        jac_hi[2][1] as i128,
    ) else {
        return Err(CertReject::Overflow);
    };
    let Some((m11_20_lo, m11_20_hi)) = iv_mul_i128(
        jac_lo[1][1] as i128,
        jac_hi[1][1] as i128,
        jac_lo[2][0] as i128,
        jac_hi[2][0] as i128,
    ) else {
        return Err(CertReject::Overflow);
    };
    let Some((c02_lo, c02_hi)) = iv_sub_i128(m10_21_lo, m10_21_hi, m11_20_lo, m11_20_hi) else {
        return Err(CertReject::Overflow);
    };
    let Some((t2_lo, t2_hi)) =
        iv_mul_i128(jac_lo[0][2] as i128, jac_hi[0][2] as i128, c02_lo, c02_hi)
    else {
        return Err(CertReject::Overflow);
    };

    let Some((d01_lo, d01_hi)) = iv_sub_i128(t0_lo, t0_hi, t1_lo, t1_hi) else {
        return Err(CertReject::Overflow);
    };
    let Some((det_lo, det_hi)) = iv_add_i128(d01_lo, d01_hi, t2_lo, t2_hi) else {
        return Err(CertReject::Overflow);
    };

    if det_lo > 0 {
        Ok(DeterminantSignEnclosure::Positive { det_lo, det_hi })
    } else if det_hi < 0 {
        Ok(DeterminantSignEnclosure::Negative { det_lo, det_hi })
    } else {
        Err(CertReject::SignAmbiguous)
    }
}

/// Input contract for [`verify_current_persistence_bar_threshold`](super::super::verify_current_persistence_bar_threshold).
///
/// Represents observed discrete Yee-curl squared-current (`|J|^2`) superlevel bar
/// `[death_sq, birth_sq]` (`birth_sq_num / bar_den`, `death_sq_num / bar_den`), an independently
/// verified **pointwise Euclidean maximum** current bound
/// `S_J = s_num / s_den >= max_q ||J_nom(q)||_2` over all grid samples used to construct the bar
/// (NOT a volume-weighted `L^2` norm), uniform face-mean error bound
/// `eps_f = eps_f_num / eps_f_den >= 0`, and all three positive directional mesh spacings
/// `h_a = h_num[a] / h_den[a] > 0` (`a in {0, 1, 2}`); the verifier uses
/// `h_min = min(h_0, h_1, h_2)` to bound the discrete Yee curl error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PersistenceBarParams {
    /// Squared-current superlevel birth numerator (`birth_sq_num > death_sq_num`).
    pub birth_sq_num: u64,
    /// Squared-current superlevel death numerator.
    pub death_sq_num: u64,
    /// Positive common denominator `bar_den > 0` for `birth_sq` and `death_sq`.
    pub bar_den: u64,
    /// Nonnegative numerator of the pointwise Euclidean maximum bound
    /// `S_J = s_num / s_den >= max_q ||J_nom(q)||_2` over the bar's samples.
    pub s_num: u64,
    /// Positive denominator `s_den > 0`.
    pub s_den: u64,
    /// Nonnegative face-mean error numerator `eps_f = eps_f_num / eps_f_den`.
    pub eps_f_num: u64,
    /// Positive denominator `eps_f_den > 0`.
    pub eps_f_den: u64,
    /// Positive directional mesh-spacing numerators `[hx_num, hy_num, hz_num]`.
    pub h_num: [u64; 3],
    /// Positive directional mesh-spacing denominators `[hx_den, hy_den, hz_den]`.
    pub h_den: [u64; 3],
}

/// Verify the bottleneck-stability survival inequality for a discrete Yee-curl scalar
/// `|J|^2` `H_0` superlevel bar: `birth_sq - death_sq > 2 * (2 * S_J * d_J + d_J^2)` with
/// conservative exact rational discrete Yee-curl transfer bound `d_J <= 7 * eps_f / h_min`
/// (`h_min = min(h_x, h_y, h_z)`, using `4 * sqrt(3) = sqrt(48) < 7`).
///
/// **Pointwise-norm and semantic guardrails**: Callers must independently establish the pointwise
/// maximum bound `S_J >= max_q ||J_nom(q)||_2` over all samples used to construct the bar (a
/// volume-weighted `L^2` norm is insufficient). Passing this check certifies only that the scalar
/// `|J|^2` superlevel feature persists under face-mean perturbations of size `<= eps_f`; it does
/// NOT certify magnetic nulls, islands, reconnection, or topological entropy (cf. Lean
/// `period8_shear_null_free_persistence_guardrail`).
pub const fn verify_current_persistence_bar_threshold(
    p: PersistenceBarParams,
) -> Result<(), CertReject> {
    if p.bar_den == 0
        || p.s_den == 0
        || p.eps_f_den == 0
        || p.h_num[0] == 0
        || p.h_num[1] == 0
        || p.h_num[2] == 0
        || p.h_den[0] == 0
        || p.h_den[1] == 0
        || p.h_den[2] == 0
        || p.birth_sq_num <= p.death_sq_num
    {
        return Err(CertReject::Domain);
    }
    // Exact zero face-mean error bound yields zero noise threshold, strictly below any positive bar.
    if p.eps_f_num == 0 {
        return Ok(());
    }
    // Select exact minimum directional spacing h_min = min(h_x, h_y, h_z) via u128 cross-product.
    let mut h_min_num = p.h_num[0];
    let mut h_min_den = p.h_den[0];
    if (p.h_num[1] as u128) * (h_min_den as u128) < (h_min_num as u128) * (p.h_den[1] as u128) {
        h_min_num = p.h_num[1];
        h_min_den = p.h_den[1];
    }
    if (p.h_num[2] as u128) * (h_min_den as u128) < (h_min_num as u128) * (p.h_den[2] as u128) {
        h_min_num = p.h_num[2];
        h_min_den = p.h_den[2];
    }

    let lifetime = (p.birth_sq_num - p.death_sq_num) as u128;
    let bar_den = p.bar_den;
    let s_num = p.s_num;
    let s_den = p.s_den;
    let eps_f_num = p.eps_f_num;
    let eps_f_den = p.eps_f_den;
    // Clear bar_den * s_den * h_min_num^2 * eps_f_den^2 in exact U512 (every term <= 392 bits):
    //   LHS = lifetime * s_den * h_min_num^2 * eps_f_den^2
    //   RHS = 2 * bar_den * (14 * s_num * eps_f_num * h_min_den * h_min_num * eps_f_den
    //                        + 49 * s_den * eps_f_num^2 * h_min_den^2)
    let hn2 = (h_min_num as u128) * (h_min_num as u128);
    let ed2 = (eps_f_den as u128) * (eps_f_den as u128);
    let Some(lhs_a) = u512_mul_u128(u512_from_u128(lifetime), s_den as u128) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_b) = u512_mul_u128(lhs_a, hn2) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs) = u512_mul_u128(lhs_b, ed2) else {
        return Err(CertReject::Overflow);
    };

    let Some(t1_a) = u512_mul_u128(u512_from_u128(14_u128 * (s_num as u128)), eps_f_num as u128)
    else {
        return Err(CertReject::Overflow);
    };
    let Some(t1_b) = u512_mul_u64(t1_a, h_min_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(t1_c) = u512_mul_u64(t1_b, h_min_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(t1) = u512_mul_u64(t1_c, eps_f_den) else {
        return Err(CertReject::Overflow);
    };

    let en2 = (eps_f_num as u128) * (eps_f_num as u128);
    let hd2 = (h_min_den as u128) * (h_min_den as u128);
    let Some(t2_a) = u512_mul_u128(u512_from_u128(49_u128 * (s_den as u128)), en2) else {
        return Err(CertReject::Overflow);
    };
    let Some(t2) = u512_mul_u128(t2_a, hd2) else {
        return Err(CertReject::Overflow);
    };

    let Some(inner) = u512_add(t1, t2) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs) = u512_mul_u128(inner, 2_u128 * (bar_den as u128)) else {
        return Err(CertReject::Overflow);
    };

    if u512_lt(rhs, lhs) {
        Ok(())
    } else {
        Err(CertReject::MarginFailed)
    }
}
