//! Two-temperature nonlocal shock sonic-obstruction trichotomy,
//! curved-wedge real-root gate, and pairwise rational thermal-entropy
//! dissipation checks.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use crate::exact_limbs::{
    U512, u256_mul_u128_exact, u512_add, u512_from_u64, u512_from_u128, u512_from_u256, u512_le,
    u512_lt, u512_mul_u64, u512_mul_u128, u512_sub,
};

use super::CertReject;

/// Exact rational parameters `(a, alpha, J, d)` for all-`lambda`
/// sonic-compatibility obstruction classification.
///
/// Each quantity is positive (`num > 0, den > 0`). For physical shocks `s > 1`, `4 * d < 3 * J`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SonicObstructionParams {
    /// Positive thermal-fraction parameter `a = a_num / a_den`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive conductivity exponent `alpha = alpha_num / alpha_den` (`5/2` weak Spitzer, `1` canonical).
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive momentum flux `J = j_num / j_den`.
    pub j_num: u64,
    /// Positive denominator of `J`.
    pub j_den: u64,
    /// Positive velocity jump `d = u_- - u_+ = d_num / d_den` across the shock, not half of it.
    pub d_num: u64,
    /// Positive denominator of `d`.
    pub d_den: u64,
}

/// Exact three-regime classification returned by [`verify_2t_sonic_obstruction_all_lambda`](super::super::verify_2t_sonic_obstruction_all_lambda).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SonicObstructionVerdict {
    /// Regime 1 (`a * alpha > 3/22`): interior minimum on `(J/2, 5J/8)` strictly exceeds
    /// `(1 - a) d^2 / 2` (`4 (28 a alpha - 3) d^2 > 3 a alpha^2 J^2`), excluding smooth shocks
    /// for all `lambda > 0`.
    ExcludedAllLambdaInteriorMin,
    /// Regime 2 (`a * alpha <= 3/22`): left boundary minimum at `u = J/2` strictly exceeds
    /// `(1 - a) d^2 / 2` (`48 a d^2 > (3 - 16 a alpha) J^2`), excluding smooth shocks for all
    /// `lambda > 0`.
    ExcludedAllLambdaBoundaryMin,
    /// Regime 3 (`a * (27 + 16 * alpha) <= 3`): all-`lambda` sonic obstruction collapses
    /// uniformly for EVERY shock strength `s > 1` (`d < 3J/4`).
    CollapsedSmallAForAllShocks,
    /// Sonic-compatibility quadratic does not exclude all `lambda > 0` at these parameters.
    SonicMarginOpen,
}

/// Exact rational parameters `(a, u, p, theta)` for the curved-wedge lower-boundary
/// real-root gate (`G(u, z) = u^2 + (10/3) a T z = 0`, `T = theta + p z`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CurvedWedgeGateParams {
    /// Positive thermal-fraction parameter `a = a_num / a_den`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive velocity coordinate `u = u_num / u_den`.
    pub u_num: u64,
    /// Positive denominator of `u`.
    pub u_den: u64,
    /// Nonnegative shock-layer polynomial `p = p_num / p_den` (`2 (1 - u)(u - u_+)`).
    pub p_num: u64,
    /// Positive denominator of `p`.
    pub p_den: u64,
    /// Positive mean temperature `theta = theta_num / theta_den` (`u (J - u) / 2`).
    pub theta_num: u64,
    /// Positive denominator of `theta`.
    pub theta_den: u64,
}

/// Exact admissibility verdict for the curved-wedge lower boundary `G(u, z) = 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CurvedWedgeVerdict {
    /// Real positive root `T > 0` exists (`5 * a * theta^2 >= 6 * p * u^2`).
    RealCurveAdmissible,
    /// Discriminant is strictly negative (`5 * a * theta^2 < 6 * p * u^2`); no real `G = 0`
    /// lower boundary exists at this state (proves failure for `a < 1/5` at `s = 19/15, v = 4/7`).
    ObstructedNoRealRoot,
}

/// Exact rational two-cell thermal/exchange step parameters for positive
/// entropy-dissipative 2T split step (`U = (rho, m, E, Z)`).
///
/// Post-step temperatures and internal energies are coupled through the exact cross-multiplied
/// monatomic 2T EOS (`2 * e_i_new == 3 * rho * T_i_new`, `2 * e_e_new == 3 * rho * T_e_new`) at
/// positive fixed cell density `rho`, matching `entropy_2t.rs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairwiseThermalStepParams {
    /// Positive cell densities `(rho_L, rho_R)` (`> 0`), fixed across the thermal/exchange substep.
    pub rho: [u64; 2],
    /// Pre-step ion internal energies `(e_i_L^-, e_i_R^-)` (`> 0`).
    pub ei_old: [u64; 2],
    /// Pre-step electron internal energies `(e_e_L^-, e_e_R^-)` (`> 0`).
    pub ee_old: [u64; 2],
    /// Post-step ion internal energies `(e_i_L^+, e_i_R^+)` (`> 0`).
    pub ei_new: [u64; 2],
    /// Post-step electron internal energies `(e_e_L^+, e_e_R^+)` (`> 0`).
    pub ee_new: [u64; 2],
    /// Post-step ion temperatures `(T_i_L^+, T_i_R^+)` (`> 0`).
    pub ti_new: [u64; 2],
    /// Post-step electron temperatures `(T_e_L^+, T_e_R^+)` (`> 0`).
    pub te_new: [u64; 2],
    /// Signed conductive electron heat flux `q_{LR}` from cell `L` to cell `R` (same energy scale).
    pub q_lr: i64,
    /// Nonnegative exchange rate coefficient numerator (`0` means no exchange).
    pub nu_exch_num: u64,
}

/// Overflow-free sign compatibility test equivalent to `a * b >= 0` over arbitrary `i128`.
const fn same_or_zero_sign(a: i128, b: i128) -> bool {
    (a >= 0 && b >= 0) || (a <= 0 && b <= 0)
}

/// Multiply a `U512` value by a `u128` product `x * y` with checked overflow.
const fn u512_mul_u64_pair(acc: U512, x: u64, y: u64) -> Option<U512> {
    let prod = (x as u128) * (y as u128);
    u512_mul_u128(acc, prod)
}

/// Classify an arbitrary rational 2T shock parameter tuple `(a, alpha, J, d)` under the all-`lambda`
/// exact three-regime all-`lambda` sonic-obstruction trichotomy in division-free `U512`:
///
/// - Regime 1 (`22 * a_num * alpha_num > 3 * a_den * alpha_den`):
///   interior minimum exclusion `4 * (28 a alpha - 3) * d^2 > 3 * a * alpha^2 * J^2`.
/// - Regime 2 (`22 * a_num * alpha_num <= 3 * a_den * alpha_den`):
///   left-boundary minimum exclusion `48 * a * d^2 > (3 - 16 a alpha) * J^2`.
/// - Regime 3 (`a * (27 + 16 alpha) <= 3`): small-`a` collapse, reported for either range of
///   `a alpha` when the exclusion test fails.
pub const fn verify_2t_sonic_obstruction_all_lambda(
    params: SonicObstructionParams,
) -> Result<SonicObstructionVerdict, CertReject> {
    if params.a_num == 0
        || params.a_den == 0
        || params.alpha_num == 0
        || params.alpha_den == 0
        || params.j_num == 0
        || params.j_den == 0
        || params.d_num == 0
        || params.d_den == 0
    {
        return Err(CertReject::Domain);
    }

    let aa_num = (params.a_num as u128) * (params.alpha_num as u128);
    let aa_den = (params.a_den as u128) * (params.alpha_den as u128);
    let d_num_sq = (params.d_num as u128) * (params.d_num as u128);
    let d_den_sq = (params.d_den as u128) * (params.d_den as u128);
    let j_num_sq = (params.j_num as u128) * (params.j_num as u128);
    let j_den_sq = (params.j_den as u128) * (params.j_den as u128);

    // Compare 22 * (a_num * alpha_num) vs 3 * (a_den * alpha_den) in U256.
    let lhs_reg = u256_mul_u128_exact(aa_num, 22);
    let rhs_reg = u256_mul_u128_exact(aa_den, 3);
    let in_regime1 = u512_lt(u512_from_u256(rhs_reg), u512_from_u256(lhs_reg));

    // Regime 3 small-a collapse: a * (27 + 16 * alpha) <= 3
    // <=> a_num * (27 * alpha_den + 16 * alpha_num) <= 3 * a_den * alpha_den.
    let p27 = u512_from_u128((params.alpha_den as u128) * 27);
    let p16 = u512_from_u128((params.alpha_num as u128) * 16);
    let Some(bracket) = u512_add(p27, p16) else {
        return Err(CertReject::Overflow);
    };
    let Some(c_lhs) = u512_mul_u64(bracket, params.a_num) else {
        return Err(CertReject::Overflow);
    };
    let collapsed = u512_le(c_lhs, u512_from_u256(rhs_reg));

    if in_regime1 {
        // Regime 1: 4 * (28 * a_num * alpha_num - 3 * a_den * alpha_den) * d_num^2 * alpha_den * j_den^2
        //           > 3 * a_num * alpha_num^2 * j_num^2 * d_den^2.
        let t28 = u512_from_u256(u256_mul_u128_exact(aa_num, 28));
        let t3 = u512_from_u256(u256_mul_u128_exact(aa_den, 3));
        let Some(diff) = u512_sub(t28, t3) else {
            return Err(CertReject::Overflow);
        };
        let Some(l1) = u512_mul_u64(diff, 4) else {
            return Err(CertReject::Overflow);
        };
        let Some(l2) = u512_mul_u128(l1, d_num_sq) else {
            return Err(CertReject::Overflow);
        };
        let Some(l3) = u512_mul_u64(l2, params.alpha_den) else {
            return Err(CertReject::Overflow);
        };
        let Some(lhs) = u512_mul_u128(l3, j_den_sq) else {
            return Err(CertReject::Overflow);
        };

        let r0 = u512_from_u128(aa_num);
        let Some(r1) = u512_mul_u64(r0, 3) else {
            return Err(CertReject::Overflow);
        };
        let Some(r2) = u512_mul_u64(r1, params.alpha_num) else {
            return Err(CertReject::Overflow);
        };
        let Some(r3) = u512_mul_u128(r2, j_num_sq) else {
            return Err(CertReject::Overflow);
        };
        let Some(rhs) = u512_mul_u128(r3, d_den_sq) else {
            return Err(CertReject::Overflow);
        };

        if u512_lt(rhs, lhs) {
            Ok(SonicObstructionVerdict::ExcludedAllLambdaInteriorMin)
        } else if collapsed {
            Ok(SonicObstructionVerdict::CollapsedSmallAForAllShocks)
        } else {
            Ok(SonicObstructionVerdict::SonicMarginOpen)
        }
    } else {
        // Regime 2 boundary check: 48 * a * d^2 > (3 - 16 * a * alpha) * J^2
        // Clear denominator a_den * alpha_den * d_den^2 * j_den^2:
        // LHS = 48 * a_num * alpha_den * d_num^2 * j_den^2
        // RHS = (3 * a_den * alpha_den - 16 * a_num * alpha_num) * j_num^2 * d_den^2.
        let t3 = u512_from_u256(u256_mul_u128_exact(aa_den, 3));
        let t16 = u512_from_u256(u256_mul_u128_exact(aa_num, 16));
        let Some(coeff_rhs) = u512_sub(t3, t16) else {
            return Err(CertReject::Overflow);
        };

        let l0 = u512_from_u64(48);
        let Some(l1) = u512_mul_u64_pair(l0, params.a_num, params.alpha_den) else {
            return Err(CertReject::Overflow);
        };
        let Some(l2) = u512_mul_u128(l1, d_num_sq) else {
            return Err(CertReject::Overflow);
        };
        let Some(lhs) = u512_mul_u128(l2, j_den_sq) else {
            return Err(CertReject::Overflow);
        };

        let Some(r1) = u512_mul_u128(coeff_rhs, j_num_sq) else {
            return Err(CertReject::Overflow);
        };
        let Some(rhs) = u512_mul_u128(r1, d_den_sq) else {
            return Err(CertReject::Overflow);
        };

        if u512_lt(rhs, lhs) {
            Ok(SonicObstructionVerdict::ExcludedAllLambdaBoundaryMin)
        } else if collapsed {
            Ok(SonicObstructionVerdict::CollapsedSmallAForAllShocks)
        } else {
            Ok(SonicObstructionVerdict::SonicMarginOpen)
        }
    }
}

/// Evaluate the exact real-root discriminant gate for the curved-wedge lower boundary
/// `G(u, z) = u^2 + (10/3) a T z = 0` (`T = theta + p z`) in division-free `U512`:
/// `5 * a * theta^2 >= 6 * p * u^2`
/// `<=> 5 * a_num * theta_num^2 * p_den * u_den^2 >= 6 * p_num * u_num^2 * a_den * theta_den^2`.
pub const fn verify_curved_wedge_real_root_gate(
    params: CurvedWedgeGateParams,
) -> Result<CurvedWedgeVerdict, CertReject> {
    if params.a_num == 0
        || params.a_den == 0
        || params.u_num == 0
        || params.u_den == 0
        || params.p_den == 0
        || params.theta_num == 0
        || params.theta_den == 0
    {
        return Err(CertReject::Domain);
    }

    let th_num_sq = (params.theta_num as u128) * (params.theta_num as u128);
    let th_den_sq = (params.theta_den as u128) * (params.theta_den as u128);
    let u_num_sq = (params.u_num as u128) * (params.u_num as u128);
    let u_den_sq = (params.u_den as u128) * (params.u_den as u128);

    let l0 = u512_from_u64(5);
    let Some(l1) = u512_mul_u64_pair(l0, params.a_num, params.p_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(l2) = u512_mul_u128(l1, th_num_sq) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs) = u512_mul_u128(l2, u_den_sq) else {
        return Err(CertReject::Overflow);
    };

    let r0 = u512_from_u64(6);
    let Some(r1) = u512_mul_u64_pair(r0, params.p_num, params.a_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(r2) = u512_mul_u128(r1, u_num_sq) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs) = u512_mul_u128(r2, th_den_sq) else {
        return Err(CertReject::Overflow);
    };

    if u512_le(rhs, lhs) {
        Ok(CurvedWedgeVerdict::RealCurveAdmissible)
    } else {
        Ok(CurvedWedgeVerdict::ObstructedNoRealRoot)
    }
}

/// Verify two-cell positive thermal/exchange split step conservation, exact
/// monatomic 2T EOS consistency, and overflow-free pairwise rational entropy dissipation:
/// 1. Strict positivity of densities, energies, and temperatures;
/// 2. Exact cross-multiplied monatomic 2T EOS on post-step states:
///    `2 * ei_new[k] == 3 * rho[k] * ti_new[k]` and `2 * ee_new[k] == 3 * rho[k] * te_new[k]`;
/// 3. Exact total thermal energy conservation across the pair:
///    - Left cell: `(ei_new[0] + ee_new[0]) + q_lr == ei_old[0] + ee_old[0]`,
///    - Right cell: `(ei_new[1] + ee_new[1]) - q_lr == ei_old[1] + ee_old[1]`;
/// 4. Overflow-free conductive entropy dissipation: `same_or_zero_sign(T_{e,L}^+ - T_{e,R}^+, q_lr)`;
/// 5. Overflow-free per-cell implicit-Euler ion-electron relaxation direction:
///    `same_or_zero_sign(ei_old[k] - ei_new[k], T_{i,k}^+ - T_{e,k}^+)` when `nu_exch_num > 0`,
///    or `ei_new[k] == ei_old[k]` when `nu_exch_num == 0`.
pub const fn verify_2t_pairwise_thermal_entropy_step(
    params: PairwiseThermalStepParams,
) -> Result<(), CertReject> {
    let mut k = 0_usize;
    while k < 2 {
        if params.rho[k] == 0
            || params.ei_old[k] == 0
            || params.ee_old[k] == 0
            || params.ei_new[k] == 0
            || params.ee_new[k] == 0
            || params.ti_new[k] == 0
            || params.te_new[k] == 0
        {
            return Err(CertReject::Domain);
        }
        // Exact monatomic 2T EOS consistency in checked U256/u128:
        // 2 * e_i_new == 3 * rho * T_i_new and 2 * e_e_new == 3 * rho * T_e_new.
        let ei_lhs = u256_mul_u128_exact(params.ei_new[k] as u128, 2);
        let ei_rhs = u256_mul_u128_exact((params.rho[k] as u128) * (params.ti_new[k] as u128), 3);
        let ee_lhs = u256_mul_u128_exact(params.ee_new[k] as u128, 2);
        let ee_rhs = u256_mul_u128_exact((params.rho[k] as u128) * (params.te_new[k] as u128), 3);
        if ei_lhs[0] != ei_rhs[0]
            || ei_lhs[1] != ei_rhs[1]
            || ei_lhs[2] != ei_rhs[2]
            || ei_lhs[3] != ei_rhs[3]
            || ee_lhs[0] != ee_rhs[0]
            || ee_lhs[1] != ee_rhs[1]
            || ee_lhs[2] != ee_rhs[2]
            || ee_lhs[3] != ee_rhs[3]
        {
            return Err(CertReject::ConservationFailed);
        }
        k += 1;
    }

    let q = params.q_lr as i128;
    let old_l = (params.ei_old[0] as i128) + (params.ee_old[0] as i128);
    let new_l = (params.ei_new[0] as i128) + (params.ee_new[0] as i128);
    let old_r = (params.ei_old[1] as i128) + (params.ee_old[1] as i128);
    let new_r = (params.ei_new[1] as i128) + (params.ee_new[1] as i128);

    if new_l + q != old_l || new_r - q != old_r {
        return Err(CertReject::ConservationFailed);
    }

    // Conduction entropy dissipation: q_lr * (Te_L^+ - Te_R^+) >= 0 (overflow-free sign test).
    let dte = (params.te_new[0] as i128) - (params.te_new[1] as i128);
    if !same_or_zero_sign(dte, q) {
        return Err(CertReject::OrderViolated);
    }

    // Per-cell implicit-Euler ion-electron relaxation direction (overflow-free sign test).
    let mut c = 0_usize;
    while c < 2 {
        let dei = (params.ei_old[c] as i128) - (params.ei_new[c] as i128);
        if params.nu_exch_num == 0 {
            if dei != 0 {
                return Err(CertReject::ConservationFailed);
            }
        } else {
            let dt = (params.ti_new[c] as i128) - (params.te_new[c] as i128);
            if !same_or_zero_sign(dei, dt) {
                return Err(CertReject::OrderViolated);
            }
        }
        c += 1;
    }

    Ok(())
}
