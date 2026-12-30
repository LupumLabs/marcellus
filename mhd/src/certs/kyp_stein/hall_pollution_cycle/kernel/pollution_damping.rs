//! Parametric Jacobi Pontryagin spectral pollution and exact `2 x 2` commuting-damping stability
//! window verifiers.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::HallPollutionKypCycleReject;
use crate::exact_limbs::{U256, u256_add, u256_lt, u256_mul_u128_exact};

/// Maximum integer numerator/denominator accepted by [`verify_jacobi_pontryagin_pollution`](super::super::verify_jacobi_pontryagin_pollution).
pub const MAX_JACOBI_PARAM: u64 = 10_000;

/// Maximum integer magnitude/denominator accepted by [`classify_commuting_damping_stability`](super::super::classify_commuting_damping_stability).
pub const MAX_DAMPING_PARAM: u64 = 1_000;

/// Explicit self-adjoint realization of the limit-circle Jacobi expression `J_e` (`a_n = r^n`,
/// `r > 1`, deficiency indices `(1, 1)`) on `ell^2(N)`.
///
/// Because `sum r^{-n} < infinity`, formal coefficients alone do not fix the infinite spectrum:
/// different boundary conditions at infinity produce opposite spectral reality at the same `(r, b)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JacobiRealization {
    /// The zero-free parity-preserving self-adjoint extension whose boundary condition at infinity
    /// admits the odd square-summable solution of `J_e u = e_0` (`J_e^{-1} e_0` well-defined,
    /// `||J_e^{-1} e_0||_2^2 = r^2 / (r^2 - 1)`). Its spectrum is purely real for `b^2 <= 1 - 1/r^2`
    /// (since `b^2 <e_0, (J_e^2 + eta^2)^{-1} e_0> < b^2 ||J_e^{-1} e_0||_2^2 <= 1` for all
    /// `eta > 0`), while `w^{perp_Q}` is strictly `Q`-coercive iff `b^2 < 1 - 1/r^2`.
    ZeroFreeOddSolutionDomain,
    /// The competing parity-preserving self-adjoint extension carrying the square-summable zero
    /// mode `v = (1, 0, -1/r, 0, 1/r^2, ...)` (`<e_0, v> = 1 != 0`), where `J_e^{-1} e_0` is
    /// undefined and the resulting zero spectral mass forces a genuine nonreal eigenvalue `+- i eta`
    /// (`b^2 <e_0, (J_e^2 + eta^2)^{-1} e_0> = 1`) for every `b > 0`.
    ZeroModeDomain,
}

/// Parameters for the parametric Jacobi Pontryagin operator `S = [[0, b e_0^*], [-b e_0, J_e]]`
/// with `a_n = r^n` (`r = r_num / r_den > 1`), `b = b_num / b_den > 0`, all numerators and
/// denominators capped at [`MAX_JACOBI_PARAM`], and an explicit self-adjoint realization of the
/// limit-circle block `J_e`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JacobiPollutionParams {
    /// Numerator of growth ratio `r = r_num / r_den > 1`.
    pub r_num: u64,
    /// Denominator of growth ratio `r = r_num / r_den > 1`.
    pub r_den: u64,
    /// Numerator of coupling `b = b_num / b_den > 0`.
    pub b_num: u64,
    /// Denominator of coupling `b = b_num / b_den > 0`.
    pub b_den: u64,
    /// Self-adjoint boundary-condition realization of the limit-circle Jacobi block `J_e`.
    pub realization: JacobiRealization,
}

/// Classification of the infinite-dimensional operator `S` under the declared self-adjoint
/// realization of `J_e` in the Pontryagin metric `Q = diag(-1, I)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JacobiInfiniteRegime {
    /// Under [`JacobiRealization::ZeroFreeOddSolutionDomain`] with `b^2 < 1 - 1 / r^2`:
    /// `[w, w]_Q < 0` for `w = (1, b J_e^{-1} e_0)` and `w^{perp_Q}` is strictly `Q`-coercive with
    /// exact constant `c_Q = (r^2 - 1 - b^2 r^2) / (r^2 - 1 + b^2 r^2) > 0`, forcing purely real
    /// spectrum of `S`.
    RealSpectrumCoerciveComplement {
        /// Numerator of `c_Q = (r^2 - 1 - b^2 r^2) / (r^2 - 1 + b^2 r^2)`.
        c_q_num: u64,
        /// Denominator of `c_Q`.
        c_q_den: u64,
    },
    /// Under [`JacobiRealization::ZeroFreeOddSolutionDomain`] with `b^2 == 1 - 1 / r^2`:
    /// `[w, w]_Q == 0` (neutral kernel transition boundary; spectrum remains purely real, though
    /// strict `w^{perp_Q}` coercivity `c_Q > 0` vanishes).
    NeutralKernelTransition,
    /// Under [`JacobiRealization::ZeroFreeOddSolutionDomain`] with `b^2 > 1 - 1 / r^2`:
    /// `[w, w]_Q > 0` (past the coercive-complement transition).
    PastCoerciveTransition,
    /// Under [`JacobiRealization::ZeroModeDomain`]: `J_e` carries the `ell^2` zero mode
    /// `v = (1, 0, -1/r, 0, 1/r^2, ...)` overlapping `e_0`, so `J_e^{-1} e_0` is undefined and
    /// `S` possesses a genuine nonreal eigenvalue `+- i eta` for every `b > 0`.
    NonrealZeroModeRealization,
}

/// Exact certification record for [`verify_jacobi_pontryagin_pollution`](super::super::verify_jacobi_pontryagin_pollution).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JacobiPollutionAudit {
    /// Realization-dependent classification of the infinite operator `S`.
    pub infinite_regime: JacobiInfiniteRegime,
    /// Numerator of the finite `N = 3` odd-section zero spectral mass `m_3 = r^2 / (r^2 + 1)`.
    pub m3_num: u64,
    /// Denominator of `m_3 = r^2 / (r^2 + 1)`.
    pub m3_den: u64,
    /// Realization-independent algebraic check that the finite `N = 3` odd-section polynomial
    /// `p_3(x)` satisfies `p_3(b^2 m_3) < 0 < p_3(b^2)`, guaranteeing a nonreal section eigenvalue
    /// `+- i eta_3` with `b^2 (1 - 1 / r^2) < b^2 m_3 < eta_3^2 < b^2`. This represents spurious
    /// spectral pollution whenever the target infinite realization has purely real spectrum (such
    /// as [`JacobiRealization::ZeroFreeOddSolutionDomain`] across `b^2 <= 1 - 1 / r^2`, including
    /// exact equality at [`JacobiInfiniteRegime::NeutralKernelTransition`]).
    pub n3_nonreal_bracket_certified: bool,
}

/// Parameters for the `2 x 2` commuting positive-damping stability window `H_nu = nu R + i S`
/// with `S = [[a, b], [-b, d]]`, `Q = diag(1, -1)`, `R = diag(r1, r2) > 0`, ideal real distinct
/// eigenvalues `(a - d)^2 > 4 b^2`, and all magnitudes/denominators capped at [`MAX_DAMPING_PARAM`]
///.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommutingDampingParams {
    /// Numerator of diagonal entry `a = a_num / a_den`.
    pub a_num: i64,
    /// Denominator of diagonal entry `a`.
    pub a_den: u64,
    /// Numerator of diagonal entry `d = d_num / d_den`.
    pub d_num: i64,
    /// Denominator of diagonal entry `d`.
    pub d_den: u64,
    /// Numerator of off-diagonal coupling `b = b_num / b_den > 0`.
    pub b_num: u64,
    /// Denominator of off-diagonal coupling `b`.
    pub b_den: u64,
    /// Numerator of first damping entry `r1 = r1_num / r1_den > 0`.
    pub r1_num: u64,
    /// Denominator of first damping entry `r1`.
    pub r1_den: u64,
    /// Numerator of second damping entry `r2 = r2_num / r2_den > 0`.
    pub r2_num: u64,
    /// Denominator of second damping entry `r2`.
    pub r2_den: u64,
    /// Numerator of damping parameter `nu = nu_num / nu_den > 0`.
    pub nu_num: u64,
    /// Denominator of damping parameter `nu`.
    pub nu_den: u64,
}

/// Exact stability classification of `H_nu = nu R + i S` (evolution `u' = -H_nu u`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommutingDampingVerdict {
    /// `b^2 (r1 + r2)^2 <= (a - d)^2 r1 r2`: stable (`Re(mu) > 0`) for every `nu > 0`.
    UniformlyStableAllNu,
    /// `nu^2 r1 r2 (r1 + r2)^2 < b^2 (r1 + r2)^2 - (a - d)^2 r1 r2`: strictly growing mode
    /// (`Re(mu) < 0`) despite positive commuting damping `R > 0`.
    GrowingModeDestabilized,
    /// Exact critical damping threshold `nu^2 r1 r2 (r1 + r2)^2 == b^2 (r1 + r2)^2 - (a - d)^2 r1 r2`.
    CriticalDampingBoundary,
    /// `b^2 (r1 + r2)^2 > (a - d)^2 r1 r2` and `nu` strictly exceeds the instability window.
    HighDampingRestabilized,
}

fn u256_add_checked(a: U256, b: U256) -> Result<U256, HallPollutionKypCycleReject> {
    match u256_add(a, b) {
        Some(v) => Ok(v),
        None => Err(HallPollutionKypCycleReject::Overflow),
    }
}

/// Verify the realization-dependent infinite Jacobi Pontryagin classification (for the declared
/// [`JacobiRealization`] of the limit-circle block `J_e`) and the realization-independent finite
/// `N = 3` odd-section nonreal root bracket.
pub fn verify_jacobi_pontryagin_pollution(
    params: JacobiPollutionParams,
) -> Result<JacobiPollutionAudit, HallPollutionKypCycleReject> {
    if params.r_den == 0
        || params.r_num <= params.r_den
        || params.r_num > MAX_JACOBI_PARAM
        || params.b_num == 0
        || params.b_den == 0
        || params.b_num > MAX_JACOBI_PARAM
        || params.b_den > MAX_JACOBI_PARAM
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    let r_n2 = (params.r_num as u128) * (params.r_num as u128);
    let r_d2 = (params.r_den as u128) * (params.r_den as u128);
    let b_n2 = (params.b_num as u128) * (params.b_num as u128);
    let b_d2 = (params.b_den as u128) * (params.b_den as u128);

    // Realization-dependent infinite classification:
    // - ZeroModeDomain carries the l^2 zero mode v = (1, 0, -1/r, 0, 1/r^2, ...) overlapping e_0.
    // - ZeroFreeOddSolutionDomain admits J_e^{-1} e_0 with norm^2 = r^2 / (r^2 - 1), yielding
    //   [w, w]_Q < 0 iff b^2 r^2 < r^2 - 1.
    let infinite_regime = match params.realization {
        JacobiRealization::ZeroModeDomain => JacobiInfiniteRegime::NonrealZeroModeRealization,
        JacobiRealization::ZeroFreeOddSolutionDomain => {
            let r2_minus_1 = r_n2 - r_d2;
            let b2_r2 = b_n2 * r_n2;
            let rhs = b_d2 * r2_minus_1;
            if b2_r2 < rhs {
                let num_u128 = rhs - b2_r2;
                let den_u128 = rhs + b2_r2;
                if den_u128 > u64::MAX as u128 {
                    return Err(HallPollutionKypCycleReject::Overflow);
                }
                JacobiInfiniteRegime::RealSpectrumCoerciveComplement {
                    c_q_num: num_u128 as u64,
                    c_q_den: den_u128 as u64,
                }
            } else if b2_r2 == rhs {
                JacobiInfiniteRegime::NeutralKernelTransition
            } else {
                JacobiInfiniteRegime::PastCoerciveTransition
            }
        }
    };

    // Exact N = 3 odd-section zero spectral mass m_3 = r^2 / (r^2 + 1) = r_n2 / (r_n2 + r_d2).
    let r2_plus_1 = r_n2 + r_d2;

    // Directly evaluate the N = 3 imaginary characteristic polynomial
    //   p_3(x) = x^2 + (r^2 + 1 - b^2) x - b^2 r^2
    // at x_lo = b^2 * m_3 = (b_n2 * r_n2) / (b_d2 * r2_plus_1) with common denominator
    // D = q^2 * r_d2 * b_d2 where p = b_n2 * r_n2 and q = b_d2 * r2_plus_1.
    let p = b_n2 * r_n2;
    let q = b_d2 * r2_plus_1;
    let rd2_bd2 = r_d2 * b_d2;
    // Term 1 (positive): p^2 * (r_d2 * b_d2)
    // Since p <= 10^16 and rd2_bd2 <= 10^16, (p * rd2_bd2) <= 10^32 < u128::MAX.
    let term1 = u256_mul_u128_exact(p, p * rd2_bd2);
    // Term 2 positive part: (r2_plus_1 * b_d2) * p * q = q * p * q
    let pq = p * q;
    let term2_pos = u256_mul_u128_exact(q, pq);
    // Term 2 negative part: (b_n2 * r_d2) * p * q
    let term2_neg = u256_mul_u128_exact(b_n2 * r_d2, pq);
    // Term 3 (negative): b_n2 * r_n2 * q^2 = p * q * q
    let term3_neg = u256_mul_u128_exact(q, pq);

    let pos_lo = match u256_add_checked(term1, term2_pos) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let neg_lo = match u256_add_checked(term2_neg, term3_neg) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    // p_3(x_lo) < 0 iff pos_lo < neg_lo.
    if !u256_lt(pos_lo, neg_lo) {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }

    // Directly evaluate p_3(x_hi) at x_hi = b^2 = b_n2 / b_d2, cleared by r_d2 * b_d2^2:
    //   b_n2^2 * r_d2 + (r2_plus_1 * b_d2 - b_n2 * r_d2) * b_n2 - b_n2 * r_n2 * b_d2
    //   = b_n2 * b_d2 * r_d2 > 0.
    let hi_pos = u256_add_checked(
        u256_mul_u128_exact(b_n2, b_n2 * r_d2),
        u256_mul_u128_exact(r2_plus_1 * b_d2, b_n2),
    );
    let hi_pos = match hi_pos {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let hi_neg = u256_add_checked(
        u256_mul_u128_exact(b_n2, b_n2 * r_d2),
        u256_mul_u128_exact(b_n2 * r_n2, b_d2),
    );
    let hi_neg = match hi_neg {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    // p_3(x_hi) > 0 iff hi_neg < hi_pos.
    if !u256_lt(hi_neg, hi_pos) {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }

    Ok(JacobiPollutionAudit {
        infinite_regime,
        m3_num: r_n2 as u64,
        m3_den: r2_plus_1 as u64,
        n3_nonreal_bracket_certified: true,
    })
}

/// Classify small-`nu` vs. all-`nu` stability of `H_nu = nu R + i S` for `Q = diag(1, -1)`
/// self-adjoint `S = [[a, b], [-b, d]]` (`(a - d)^2 > 4 b^2`) and commuting positive diagonal
/// damping `R = diag(r1, r2) > 0`.
pub fn classify_commuting_damping_stability(
    params: CommutingDampingParams,
) -> Result<CommutingDampingVerdict, HallPollutionKypCycleReject> {
    let a_abs = params.a_num.unsigned_abs();
    let d_abs = params.d_num.unsigned_abs();
    if a_abs > MAX_DAMPING_PARAM
        || d_abs > MAX_DAMPING_PARAM
        || params.a_den == 0
        || params.a_den > MAX_DAMPING_PARAM
        || params.d_den == 0
        || params.d_den > MAX_DAMPING_PARAM
        || params.b_num == 0
        || params.b_num > MAX_DAMPING_PARAM
        || params.b_den == 0
        || params.b_den > MAX_DAMPING_PARAM
        || params.r1_num == 0
        || params.r1_num > MAX_DAMPING_PARAM
        || params.r1_den == 0
        || params.r1_den > MAX_DAMPING_PARAM
        || params.r2_num == 0
        || params.r2_num > MAX_DAMPING_PARAM
        || params.r2_den == 0
        || params.r2_den > MAX_DAMPING_PARAM
        || params.nu_num == 0
        || params.nu_num > MAX_DAMPING_PARAM
        || params.nu_den == 0
        || params.nu_den > MAX_DAMPING_PARAM
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    // delta = a - d = del_n / del_d, with ideal distinct real spectrum (a - d)^2 > 4 b^2.
    let del_signed = (params.a_num as i128) * (params.d_den as i128)
        - (params.d_num as i128) * (params.a_den as i128);
    let del_n = del_signed.unsigned_abs();
    let del_d = (params.a_den as u128) * (params.d_den as u128);
    let b_n2 = (params.b_num as u128) * (params.b_num as u128);
    let b_d2 = (params.b_den as u128) * (params.b_den as u128);
    let del_n2 = del_n * del_n;
    let del_d2 = del_d * del_d;

    if del_n2 * b_d2 <= 4_u128 * b_n2 * del_d2 {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    // r1 + r2 = r_sum_n / r_sum_d; r1 * r2 = r_prod_n / r_sum_d.
    let r_sum_n = (params.r1_num as u128) * (params.r2_den as u128)
        + (params.r2_num as u128) * (params.r1_den as u128);
    let r_sum_d = (params.r1_den as u128) * (params.r2_den as u128);
    let r_prod_n = (params.r1_num as u128) * (params.r2_num as u128);
    let r_sum_n2 = r_sum_n * r_sum_n;

    // Small-nu destabilization window exists iff b^2 (r1 + r2)^2 > delta^2 r1 r2.
    // Multiply both sides by b_d2 * del_d2 * r_sum_d^2:
    let lhs_gap = b_n2 * r_sum_n2 * del_d2;
    let rhs_gap = del_n2 * r_prod_n * r_sum_d * b_d2;
    if lhs_gap <= rhs_gap {
        return Ok(CommutingDampingVerdict::UniformlyStableAllNu);
    }

    let gap_num = lhs_gap - rhs_gap;
    let nu_n2 = (params.nu_num as u128) * (params.nu_num as u128);
    let nu_d2 = (params.nu_den as u128) * (params.nu_den as u128);

    // Compare nu^2 r1 r2 (r1 + r2)^2 vs gap:
    // Multiply both sides by nu_d2 * b_d2 * del_d2 * r_sum_d^3:
    //   nu_term  = (nu_n2 * r_prod_n * r_sum_n2) * (b_d2 * del_d2)
    //   gap_term = gap_num * (nu_d2 * r_sum_d)
    let nu_term = u256_mul_u128_exact(nu_n2 * r_prod_n * r_sum_n2, b_d2 * del_d2);
    let gap_term = u256_mul_u128_exact(gap_num, nu_d2 * r_sum_d);

    if u256_lt(nu_term, gap_term) {
        Ok(CommutingDampingVerdict::GrowingModeDestabilized)
    } else if nu_term == gap_term {
        Ok(CommutingDampingVerdict::CriticalDampingBoundary)
    } else {
        Ok(CommutingDampingVerdict::HighDampingRestabilized)
    }
}
