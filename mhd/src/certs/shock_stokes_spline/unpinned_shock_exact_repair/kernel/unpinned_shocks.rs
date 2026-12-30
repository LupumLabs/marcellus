//! Unpinned singular 2T shock core clearance, exact polynomial entropy factorization, and
//! conditional transonic SH3 long-range exclusion kernels.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::UnpinnedShockRepairReject;
use crate::exact_limbs::{
    U256, U512, u256_from_u128, u256_mul_u64, u256_mul_u128_exact, u256_mul_wide, u512_from_u256,
    u512_lt, u512_mul_u64, u512_mul_u128, u512_mul_u256,
};

/// Inclusive rational numerator/denominator cap (`10_000`) for unpinned 2T shock certificates.
pub const MAX_UNPINNED_SHOCK_PARAM: u64 = 10_000;

/// Material normalization for the blended Helmholtz Spitzer 2T closure
/// `Q - lambda^2 Q'' = -c T^(5/2) T'` with Spitzer exchange `nu (T - I)`, where
/// `nu = A / (c u^2 T^(3/2))` so `kappa * nu = A T / u^2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnpinnedShockMaterial {
    /// Canonical Spitzer normalization (`c = 1`, `A = 1`, `kappa * nu = T / u^2`).
    Canonical,
    /// Weak Spitzer normalization (`c = (10/3)^(5/2)`, `A = 5/2`, `kappa * nu = (5/2) T / u^2`).
    WeakSpitzer,
}

/// Parameters for [`audit_unpinned_singular_shock_core`](super::super::audit_unpinned_singular_shock_core):
/// shock strength `s = s_num / s_den > 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnpinnedShockCoreParams {
    /// Numerator of shock strength `s = s_num / s_den` (`s_num > s_den`, `<= MAX_UNPINNED_SHOCK_PARAM`).
    pub s_num: u64,
    /// Positive denominator of `s` (`1 <= s_den <= MAX_UNPINNED_SHOCK_PARAM`).
    pub s_den: u64,
}

/// Sonic regime classification of the consistent equilibrium unpinned singular core.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnpinnedShockRegime {
    /// `1 < s < 19/15`: fast-plus-exchange concatenation maintains strict sonic margin
    /// `D >= D_+ = d_plus_num / d_plus_den > 0`.
    SubcriticalSonicFreeCore {
        /// Exact unreduced positive numerator `(s_num + 3 s_den) * (19 s_den - 15 s_num)`.
        d_plus_num: u128,
        /// Exact unreduced positive denominator `80 * s_num^2`.
        d_plus_den: u128,
    },
    /// `s == 19/15`: exact downstream equilibrium sonic threshold `D_+ == 0` (`u_+ == 4 J / 7`).
    EquilibriumSonicThreshold,
    /// `s > 19/15`: downstream equilibrium is subsonic (`D_+ < 0`).
    SupercriticalDownstreamSubsonic {
        /// True iff `s <= 9/5` (transonic band `J / 2 <= u_+ < 4 J / 7`), separating `19/15` from `9/5`.
        in_transonic_band: bool,
    },
}

/// Verified exact equilibrium and singular-core summary returned by
/// [`audit_unpinned_singular_shock_core`](super::super::audit_unpinned_singular_shock_core).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnpinnedShockCoreAudit {
    /// Consistent upstream equilibrium temperature numerator `T_- = I_- = t_minus_num / t_minus_den`
    /// (`3 * s_den / (10 * s_num) > 0`, refuting literal `(T_-, I_-) = (0, 0)`).
    pub t_minus_num: u64,
    /// Consistent upstream equilibrium temperature denominator `10 * s_num`.
    pub t_minus_den: u64,
    /// Consistent downstream equilibrium temperature numerator `3 * (s_num + 3 s_den) * (5 s_num - s_den)`.
    pub t_plus_num: u128,
    /// Consistent downstream equilibrium temperature denominator `160 * s_num^2`.
    pub t_plus_den: u128,
    /// Sonic regime and exact `D_+` clearance.
    pub regime: UnpinnedShockRegime,
}

/// Parameters for [`classify_conditional_transonic_sh3`](super::super::classify_conditional_transonic_sh3) (Proposition SH3 and):
/// `19/15 < s <= 9/5`, `0 < a < 1`, `a * A <= 3/28`, `lambda > 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConditionalTransonicParams {
    /// Numerator of shock strength `s = s_num / s_den` (`19/15 < s <= 9/5`).
    pub s_num: u64,
    /// Positive denominator of `s`.
    pub s_den: u64,
    /// Positive numerator of local blend `a = a_num / a_den` (`0 < a < 1`, `a * A <= 3/28`).
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive numerator of filter length `lambda = lam_num / lam_den` expressed in the
    /// dimensionless spatial coordinate matching `u_- = 1`, `J = (5 s + 3) / (5 s)`.
    pub lam_num: u64,
    /// Positive denominator of `lambda` in the same normalized length coordinate.
    pub lam_den: u64,
    /// Material normalization (`Canonical` or `WeakSpitzer`).
    pub material: UnpinnedShockMaterial,
}

/// Classification returned by [`classify_conditional_transonic_sh3`](super::super::classify_conditional_transonic_sh3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConditionalTransonicAudit {
    /// True iff `lambda > (1 - a) c (J/2)^7 / (7 C_+)` exceeds the Proposition SH3 cutoff
    /// (excluding smooth positive whole-line blended-Helmholtz Spitzer 2T profiles satisfying
    /// `Q - lambda^2 Q'' = -c T^(5/2) T'`, Spitzer exchange `nu = A / (c u^2 T^(3/2))` with
    /// `kappa * nu = A T / u^2`, vanishing reservoir flux limits
    /// `Q(+-infinity) = Q'(+-infinity) = 0`, and `u(x) >= u_+`).
    pub excluded_under_u_ge_uplus: bool,
    /// True iff `C(J / 2) < 0` strictly, flagging failure of a positive uniform lower bound on
    /// `C(u)` over the expanded sonic interval `[J / 2, m]`.
    pub left_slab_edge_c_negative: bool,
}

fn check_pos_cap(v: u64, cap: u64) -> Result<u64, UnpinnedShockRepairReject> {
    if v == 0 || v > cap {
        Err(UnpinnedShockRepairReject::Domain)
    } else {
        Ok(v)
    }
}

fn u256_pow_u128(base: u128, exp: u32) -> Result<U256, UnpinnedShockRepairReject> {
    let mut acc = u256_from_u128(1);
    let mut i = 0_u32;
    while i < exp {
        // Since base fits in u64 here (max ~5e4), multiply via u256_mul_u64.
        let b64 = base as u64;
        acc = match u256_mul_u64(acc, b64) {
            Some(v) => v,
            None => return Err(UnpinnedShockRepairReject::Overflow),
        };
        i += 1;
    }
    Ok(acc)
}

fn u512_pow_u64(base: u64, exp: u32) -> Result<U512, UnpinnedShockRepairReject> {
    let mut acc = [1, 0, 0, 0, 0, 0, 0, 0];
    let mut i = 0_u32;
    while i < exp {
        acc = match u512_mul_u64(acc, base) {
            Some(v) => v,
            None => return Err(UnpinnedShockRepairReject::Overflow),
        };
        i += 1;
    }
    Ok(acc)
}

/// Audit the consistent equilibrium reservoirs (`T_- = I_- = 3 / (10 s)`), exact
/// polynomial downstream entropy excess `(s+3)^5 (5s-1)^3 - 65536 s^5 = (s-1)^3 (5s+3) P(s-1) > 0`,
/// and exact singular-core sonic clearance `D_+ = (s+3)(19 - 15s) / (80 s^2)` under the
/// dimensionless Rankine-Hugoniot and Spitzer closure normalization (`kappa(T) = c T^(5/2)`,
/// `nu = A / (c u^2 T^(3/2))`, `kappa * nu = A T / u^2`). See also
/// [`crate::certs::shock_stokes_spline::unpinned_shock_exact_repair::audit_unpinned_singular_shock_core`].
pub fn audit_unpinned_singular_shock_core(
    params: UnpinnedShockCoreParams,
) -> Result<UnpinnedShockCoreAudit, UnpinnedShockRepairReject> {
    let sn = match check_pos_cap(params.s_num, MAX_UNPINNED_SHOCK_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let sd = match check_pos_cap(params.s_den, MAX_UNPINNED_SHOCK_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if sn <= sd {
        return Err(UnpinnedShockRepairReject::Domain);
    }

    // Verify exact homogenized entropy-excess factorization:
    // (sn + 3 sd)^5 * (5 sn - sd)^3 == 65536 * sn^5 * sd^3 + (sn - sd)^3 * (5 sn + 3 sd) * P(sn - sd, sd)
    // where P(z, d) = 25 z^4 + 520 z^3 d + 4416 z^2 d^2 + 6400 z d^3 + 2560 d^4.
    let sn_u = sn as u128;
    let sd_u = sd as u128;
    let z = sn_u - sd_u;

    let a_pow5 = match u256_pow_u128(sn_u + 3 * sd_u, 5) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let b_pow3 = (5 * sn_u - sd_u) * (5 * sn_u - sd_u) * (5 * sn_u - sd_u);
    let lhs = u256_mul_wide(a_pow5, u256_from_u128(b_pow3));

    let sn5 = match u256_pow_u128(sn_u, 5) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let sd3 = sd_u * sd_u * sd_u;
    let base_term = u256_mul_wide(sn5, u256_from_u128(65_536_u128 * sd3));

    let z2 = z * z;
    let d2 = sd_u * sd_u;
    let p_val = 25_u128 * z2 * z2
        + 520_u128 * z2 * z * sd_u
        + 4_416_u128 * z2 * d2
        + 6_400_u128 * z * d2 * sd_u
        + 2_560_u128 * d2 * d2;
    let z3 = z2 * z;
    let lead = z3 * (5 * sn_u + 3 * sd_u);
    let excess_u256 = u256_mul_u128_exact(lead, p_val);
    let excess = u512_from_u256(excess_u256);

    // Confirm lhs == base_term + excess and excess > 0.
    let mut sum = [0_u64; 8];
    let mut carry = 0_u128;
    let mut i = 0_usize;
    while i < 8 {
        let s = (base_term[i] as u128) + (excess[i] as u128) + carry;
        sum[i] = s as u64;
        carry = s >> 64;
        i += 1;
    }
    if carry != 0 || sum != lhs {
        return Err(UnpinnedShockRepairReject::IdentityFailed);
    }
    if excess_u256 == [0; 4] {
        return Err(UnpinnedShockRepairReject::MarginFailed);
    }

    let t_minus_num = 3 * sd;
    let t_minus_den = 10 * sn;
    let t_plus_num = 3_u128 * (sn_u + 3 * sd_u) * (5 * sn_u - sd_u);
    let t_plus_den = 160_u128 * sn_u * sn_u;

    let regime = if 15 * sn_u < 19 * sd_u {
        UnpinnedShockRegime::SubcriticalSonicFreeCore {
            d_plus_num: (sn_u + 3 * sd_u) * (19 * sd_u - 15 * sn_u),
            d_plus_den: 80_u128 * sn_u * sn_u,
        }
    } else if 15 * sn_u == 19 * sd_u {
        UnpinnedShockRegime::EquilibriumSonicThreshold
    } else {
        UnpinnedShockRegime::SupercriticalDownstreamSubsonic {
            in_transonic_band: 5 * sn_u <= 9 * sd_u,
        }
    };

    Ok(UnpinnedShockCoreAudit {
        t_minus_num,
        t_minus_den,
        t_plus_num,
        t_plus_den,
        regime,
    })
}

/// Classify a transonic shock `(s, a, lambda)` (`19/15 < s <= 9/5`, `a * A <= 3/28`) under
/// H1b Proposition SH3 (conditional on the dimensionless Rankine-Hugoniot normalization `u_- = 1`,
/// `J = (5 s + 3) / (5 s)` with `lambda = lam_num / lam_den` in the matching normalized length
/// coordinate, the whole-line blended Helmholtz Spitzer closure `Q - lambda^2 Q'' = -c T^(5/2) T'`,
/// Spitzer exchange `nu = A / (c u^2 T^(3/2))` with `kappa * nu = A T / u^2`, vanishing reservoir
/// limits `Q(+-infinity) = Q'(+-infinity) = 0`, and `u(x) >= u_+`) and the `C(J / 2) < 0`
/// expanded-interval bound check.
pub fn classify_conditional_transonic_sh3(
    params: ConditionalTransonicParams,
) -> Result<ConditionalTransonicAudit, UnpinnedShockRepairReject> {
    let sn = match check_pos_cap(params.s_num, MAX_UNPINNED_SHOCK_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let sd = match check_pos_cap(params.s_den, MAX_UNPINNED_SHOCK_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let an = match check_pos_cap(params.a_num, MAX_UNPINNED_SHOCK_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let ad = match check_pos_cap(params.a_den, MAX_UNPINNED_SHOCK_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let ln = match check_pos_cap(params.lam_num, MAX_UNPINNED_SHOCK_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let ld = match check_pos_cap(params.lam_den, MAX_UNPINNED_SHOCK_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };

    // Enforce transonic band 19/15 < s <= 9/5 and 0 < a < 1.
    if 15 * sn <= 19 * sd || 5 * sn > 9 * sd || an >= ad {
        return Err(UnpinnedShockRepairReject::Domain);
    }
    let (a_mat_n, a_mat_d): (u128, u128) = match params.material {
        UnpinnedShockMaterial::Canonical => (1, 1),
        UnpinnedShockMaterial::WeakSpitzer => (5, 2),
    };
    // Enforce concavity ceiling a * A <= 3/28.
    if 28 * an * a_mat_n > 3 * ad * a_mat_d {
        return Err(UnpinnedShockRepairReject::Domain);
    }

    // sign of C(J/2) = (50 a A s^2 + 60 a A s + 18 a A + 75 s^2 - 180 s + 81) / (300 s^2).
    // Multiply by a_den * A_den * s_den^2:
    let aa_n = (an * a_mat_n) as i128;
    let aa_d = (ad * a_mat_d) as i128;
    let sn_i = sn as i128;
    let sd_i = sd as i128;
    let c_jhalf_num = aa_n * (50 * sn_i * sn_i + 60 * sn_i * sd_i + 18 * sd_i * sd_i)
        + aa_d * (75 * sn_i * sn_i - 180 * sn_i * sd_i + 81 * sd_i * sd_i);
    let left_slab_edge_c_negative = c_jhalf_num < 0;

    let s_minus_1 = sn - sd;
    let s15_minus_19 = 15 * sn - 19 * sd;
    let j_num = (5 * sn + 3 * sd) as u64;
    let one_minus_a = ad - an;

    let excluded_under_u_ge_uplus = match params.material {
        UnpinnedShockMaterial::Canonical => {
            // lam_num * 10_500_000 * a_num * (sn - sd) * (15 sn - 19 sd) * sn^5
            // > lam_den * (ad - an) * (5 sn + 3 sd)^7.
            let sn5 = match u512_pow_u64(sn as u64, 5) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let f1 = 10_500_000_u128 * ln * an;
            let f2 = s_minus_1 * s15_minus_19;
            let lhs_mid = match u512_mul_u128(sn5, f1) {
                Some(v) => v,
                None => return Err(UnpinnedShockRepairReject::Overflow),
            };
            let lhs = match u512_mul_u128(lhs_mid, f2) {
                Some(v) => v,
                None => return Err(UnpinnedShockRepairReject::Overflow),
            };
            let j7 = match u512_pow_u64(j_num, 7) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let rhs = match u512_mul_u128(j7, ld * one_minus_a) {
                Some(v) => v,
                None => return Err(UnpinnedShockRepairReject::Overflow),
            };
            u512_lt(rhs, lhs)
        }
        UnpinnedShockMaterial::WeakSpitzer => {
            // Squared comparison:
            // 1_674_421_875_000 * ln^2 * an^2 * (sn - sd)^2 * (15 sn - 19 sd)^2 * sn^10
            // > ld^2 * (ad - an)^2 * (5 sn + 3 sd)^14.
            let sn10 = match u512_pow_u64(sn as u64, 10) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let p1 = u256_mul_u128_exact(1_674_421_875_000_u128, ln * ln * an * an);
            let p2 = u256_mul_u128_exact(s_minus_1 * s_minus_1, s15_minus_19 * s15_minus_19);
            let lhs_mid = match u512_mul_u256(sn10, p1) {
                Some(v) => v,
                None => return Err(UnpinnedShockRepairReject::Overflow),
            };
            let lhs = match u512_mul_u256(lhs_mid, p2) {
                Some(v) => v,
                None => return Err(UnpinnedShockRepairReject::Overflow),
            };
            let j14 = match u512_pow_u64(j_num, 14) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let r_fac = u256_mul_u128_exact(ld * ld, one_minus_a * one_minus_a);
            let rhs = match u512_mul_u256(j14, r_fac) {
                Some(v) => v,
                None => return Err(UnpinnedShockRepairReject::Overflow),
            };
            u512_lt(rhs, lhs)
        }
    };

    Ok(ConditionalTransonicAudit {
        excluded_under_u_ge_uplus,
        left_slab_edge_c_negative,
    })
}
