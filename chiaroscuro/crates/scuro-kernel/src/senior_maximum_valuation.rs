//! Graham and Dodd's "Rule of Maximum Valuation for Senior Issues" on a
//! communized basis, unpaid dividend-arrears illusion, zero-sum enterprise
//! conservation, and NCAV par-coverage floor (Graham and Dodd,
//! *Security Analysis*, Ch. 26, pp. 328-336: American Zinc Preferred,
//! American Hide and Leather Preferred, Crucible Steel 5s, Belding Heminway 6s).
//!
//! Strictly price-free of market quotes: senior intrinsic ceilings are derived
//! exclusively from fundamental enterprise net tangible assets, net current
//! assets, normalized earning power, contractual par and arrears claims, a
//! caller-supplied capitalization rate, and an optional junior common carveout.

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, cmp_u256, div_rem_u256_by_u128, gcd_u128,
    gcd_u256_u128, mul_u128_wide, negate_u128_to_i128, non_negative_i128_to_u128,
    reduce_signed_u256_over_u128, reduce_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Input parameters for a Ch. 26 senior maximum valuation audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSeniorMaxValInput {
    /// Enterprise net tangible assets available to the target senior issue and
    /// junior common stock (after deducting all liabilities strictly senior to
    /// the target issue).
    pub enterprise_net_tangible_assets: i128,
    /// Enterprise net current assets available to the target senior issue and
    /// junior common stock (Ch. 26, p. 330 NCAV test).
    pub enterprise_net_current_assets: i128,
    /// Normalized earning power available to the target senior issue and junior
    /// common stock (after deducting all charges strictly prior to the target
    /// issue).
    pub enterprise_earning_power: i128,
    /// Number of senior bonds or preferred shares outstanding (strictly positive).
    pub senior_units: u128,
    /// Contractual par or face principal per senior unit (strictly positive).
    pub senior_par_per_unit: u128,
    /// Accrued unpaid cumulative dividends or unpaid interest per senior unit.
    pub senior_arrears_per_unit: u128,
    /// Numerator of the caller-supplied capitalization rate `r = cap_rate_num /
    /// cap_rate_den` (`> 0`); capitalized earning power is
    /// `enterprise_earning_power * cap_rate_den / cap_rate_num`.
    pub cap_rate_num: u128,
    /// Denominator of the caller-supplied capitalization rate (`> 0`).
    pub cap_rate_den: u128,
    /// Numerator of the optional fraction `alpha in [0, 1)` of positive
    /// enterprise value fairly ascribable to junior common stock (Ch. 26, p. 335).
    pub common_carveout_num: u128,
    /// Denominator of the common-stock carveout fraction (`> 0`, with
    /// `common_carveout_num < common_carveout_den`).
    pub common_carveout_den: u128,
}

/// Complete audit under Graham and Dodd's Rule of Maximum Valuation for Senior Issues.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSeniorMaxValAudit {
    /// Contractual principal plus arrears per senior unit (`par + arrears`).
    pub contractual_claim_per_unit: u128,
    /// Total face/par claim (`senior_units * senior_par_per_unit`).
    pub total_par_claim: u128,
    /// Total contractual claim including arrears (`senior_units * contractual_claim_per_unit`).
    pub total_contractual_claim: u128,
    /// Capitalized enterprise earning power (`enterprise_earning_power / r`).
    pub enterprise_capitalized_value: RationalI128,
    /// Earning power per senior unit on a 100%-owned "communized" basis
    /// (`enterprise_earning_power / senior_units`).
    pub communized_earning_power_per_unit: RationalI128,
    /// Capitalized enterprise value per senior unit on a communized basis
    /// (`enterprise_capitalized_value / senior_units`).
    pub communized_earnings_value_per_unit: RationalI128,
    /// Net tangible assets per senior unit on a communized basis.
    pub communized_tangible_assets_per_unit: RationalI128,
    /// Net current assets per senior unit on a communized basis.
    pub communized_ncav_per_unit: RationalI128,
    /// Ratio of enterprise NCAV to total face/par claim (Ch. 26, p. 330 table).
    pub ncav_to_par_coverage: RationalI128,
    /// Maximum fundamental valuation per senior unit:
    /// `min(contractual_claim_per_unit, communized_earnings_value_per_unit)`.
    pub max_senior_value_per_unit: RationalI128,
    /// Senior valuation per unit after deducting the junior common carveout
    /// `alpha` from positive enterprise value:
    /// `min(contractual_claim_per_unit, (1 - alpha) * communized_earnings_value_per_unit)`
    /// when `enterprise_earning_power >= 0`, else `communized_earnings_value_per_unit`.
    pub net_senior_value_per_unit: RationalI128,
    /// Unbacked contractual claim illusion per senior unit:
    /// `max(0, contractual_claim_per_unit - max_senior_value_per_unit)`.
    pub unbacked_claim_illusion_per_unit: RationalU128,
    /// Implied residual enterprise value remaining for common stock:
    /// `max(0, enterprise_capitalized_value - total_contractual_claim)`.
    pub implied_common_residual_value: RationalU128,
    /// `true` iff the communized enterprise ceiling strictly caps the nominal
    /// contractual claim (`communized_earnings_value_per_unit < contractual_claim_per_unit`).
    pub communized_cap_binding: bool,
    /// `true` iff `enterprise_net_current_assets >= total_par_claim` (full NCAV backing).
    pub ncav_covers_par_in_full: bool,
}

/// Rejection reasons for [`evaluate_senior_maximum_valuation`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeniorMaxValKernelError {
    ZeroSeniorUnits,
    ZeroSeniorPar,
    ZeroCapRate,
    InvalidCommonCarveout,
    Overflow,
}

/// Reduce unsigned 256-bit `mag` over product `d1 * d2` (`d1 > 0`, `d2 > 0`).
#[allow(clippy::question_mark)]
fn reduce_u256_over_product(mag: U256, d1: u128, d2: u128) -> Option<RationalU128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    let Some(g1) = gcd_u256_u128(mag, d1) else {
        return None;
    };
    let Some((m1, _)) = div_rem_u256_by_u128(mag, g1) else {
        return None;
    };
    let d1_red = d1 / g1;
    let Some(g2) = gcd_u256_u128(m1, d2) else {
        return None;
    };
    let Some((m2, _)) = div_rem_u256_by_u128(m1, g2) else {
        return None;
    };
    let d2_red = d2 / g2;
    if m2.hi != 0 {
        return None;
    }
    let Some(den) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    Some(RationalU128 { num: m2.lo, den })
}

/// Reduce signed 256-bit difference `(pos - neg)` over product `d1 * d2`.
#[allow(clippy::question_mark)]
fn reduce_signed_u256_over_product(
    pos: U256,
    neg: U256,
    d1: u128,
    d2: u128,
) -> Option<RationalI128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    match cmp_u256(pos, neg) {
        RatioOrdering::Equal => Some(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(m) = sub_u256(pos, neg) else {
                return None;
            };
            let Some(reduced) = reduce_u256_over_product(m, d1, d2) else {
                return None;
            };
            let Some(n) = u128_to_non_negative_i128(reduced.num) else {
                return None;
            };
            Some(RationalI128 {
                num: n,
                den: reduced.den,
            })
        }
        RatioOrdering::Less => {
            let Some(m) = sub_u256(neg, pos) else {
                return None;
            };
            let Some(reduced) = reduce_u256_over_product(m, d1, d2) else {
                return None;
            };
            let Some(n) = negate_u128_to_i128(reduced.num) else {
                return None;
            };
            Some(RationalI128 {
                num: n,
                den: reduced.den,
            })
        }
    }
}

/// Scale signed `i128` by `u128` into `SignedAcc256`.
fn scale_i128_acc(value: i128, factor: u128) -> SignedAcc256 {
    let mag = abs_i128_to_u128(value);
    let prod = mul_u128_wide(mag, factor);
    if value >= 0 {
        SignedAcc256 {
            pos: prod,
            neg: U256 { hi: 0, lo: 0 },
        }
    } else {
        SignedAcc256 {
            pos: U256 { hi: 0, lo: 0 },
            neg: prod,
        }
    }
}

/// Exact unsigned 384-bit integer `hi * 2^256 + mid * 2^128 + lo` used to
/// compare and cancel wide products without premature narrowing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct U384 {
    hi: u128,
    mid: u128,
    lo: u128,
}

fn add_u128_with_carry(a: u128, b: u128) -> (u128, u128) {
    let headroom = u128::MAX - a;
    if b <= headroom {
        (a + b, 0)
    } else {
        (b - headroom - 1, 1)
    }
}

fn add_u256_to_u384(a: U256, b: U256) -> U384 {
    let (lo, c1) = add_u128_with_carry(a.lo, b.lo);
    let (m0, c2) = add_u128_with_carry(a.hi, b.hi);
    let (mid, c3) = add_u128_with_carry(m0, c1);
    U384 {
        hi: c2 + c3,
        mid,
        lo,
    }
}

#[allow(clippy::question_mark)]
fn mul_u256_u128(a: U256, b: u128) -> Option<U384> {
    let p0 = mul_u128_wide(a.lo, b);
    let p1 = mul_u128_wide(a.hi, b);
    let (mid, carry) = add_u128_with_carry(p1.lo, p0.hi);
    let Some(hi) = p1.hi.checked_add(carry) else {
        return None;
    };
    Some(U384 { hi, mid, lo: p0.lo })
}

fn cmp_u384(a: U384, b: U384) -> RatioOrdering {
    if a.hi < b.hi {
        RatioOrdering::Less
    } else if a.hi > b.hi {
        RatioOrdering::Greater
    } else if a.mid < b.mid {
        RatioOrdering::Less
    } else if a.mid > b.mid {
        RatioOrdering::Greater
    } else if a.lo < b.lo {
        RatioOrdering::Less
    } else if a.lo > b.lo {
        RatioOrdering::Greater
    } else {
        RatioOrdering::Equal
    }
}

#[allow(clippy::question_mark)]
fn div_rem_u384_by_u128(a: U384, d: u128) -> Option<(U384, u128)> {
    if d == 0 {
        return None;
    }
    let q_hi = a.hi / d;
    let r_hi = a.hi % d;
    let Some((q_mid, r_mid)) = div_rem_u256_by_u128(
        U256 {
            hi: r_hi,
            lo: a.mid,
        },
        d,
    ) else {
        return None;
    };
    let Some((q_lo, r_lo)) = div_rem_u256_by_u128(
        U256 {
            hi: r_mid,
            lo: a.lo,
        },
        d,
    ) else {
        return None;
    };
    if q_mid.hi != 0 || q_lo.hi != 0 {
        return None;
    }
    Some((
        U384 {
            hi: q_hi,
            mid: q_mid.lo,
            lo: q_lo.lo,
        },
        r_lo,
    ))
}

#[allow(clippy::question_mark)]
fn gcd_u384_u128(a: U384, b: u128) -> Option<u128> {
    if b == 0 {
        return None;
    }
    let Some((_, rem)) = div_rem_u384_by_u128(a, b) else {
        return None;
    };
    Some(gcd_u128(b, rem))
}

/// Reduce unsigned 384-bit `mag` over three positive `u128` denominator factors
/// `d1 * d2 * d3` by cancelling common factors sequentially before narrowing.
#[allow(clippy::question_mark)]
fn reduce_u384_over_3_factors(mag: U384, d1: u128, d2: u128, d3: u128) -> Option<RationalU128> {
    if d1 == 0 || d2 == 0 || d3 == 0 {
        return None;
    }
    let Some(g1) = gcd_u384_u128(mag, d1) else {
        return None;
    };
    let Some((m1, _)) = div_rem_u384_by_u128(mag, g1) else {
        return None;
    };
    let d1_red = d1 / g1;

    let Some(g2) = gcd_u384_u128(m1, d2) else {
        return None;
    };
    let Some((m2, _)) = div_rem_u384_by_u128(m1, g2) else {
        return None;
    };
    let d2_red = d2 / g2;

    let Some(g3) = gcd_u384_u128(m2, d3) else {
        return None;
    };
    let Some((m3, _)) = div_rem_u384_by_u128(m2, g3) else {
        return None;
    };
    let d3_red = d3 / g3;

    if m3.hi != 0 || m3.mid != 0 {
        return None;
    }
    let Some(d12) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    let Some(den) = d12.checked_mul(d3_red) else {
        return None;
    };
    Some(RationalU128 { num: m3.lo, den })
}

#[allow(clippy::question_mark)]
fn claim_as_signed_rational(contractual_claim_per_unit: u128) -> Option<RationalI128> {
    let Some(claim_i128) = u128_to_non_negative_i128(contractual_claim_per_unit) else {
        return None;
    };
    Some(RationalI128 {
        num: claim_i128,
        den: 1,
    })
}

/// Outputs derived from comparing communized capitalized value against contractual claims.
struct ValuationCapOutputs {
    enterprise_capitalized_value: RationalI128,
    communized_earnings_value_per_unit: RationalI128,
    max_senior_value_per_unit: RationalI128,
    net_senior_value_per_unit: RationalI128,
    unbacked_claim_illusion_per_unit: RationalU128,
    implied_common_residual_value: RationalU128,
    communized_cap_binding: bool,
}

#[allow(clippy::question_mark)]
fn compute_carveout_senior_value(
    input: KernelSeniorMaxValInput,
    cap_num_red: u128,
    cap_acc: SignedAcc256,
    claim_scaled: U256,
    contractual_claim_per_unit: u128,
    communized_earnings_value_per_unit: RationalI128,
    max_senior_value_per_unit: RationalI128,
) -> Option<RationalI128> {
    if input.enterprise_earning_power < 0 {
        return Some(communized_earnings_value_per_unit);
    }
    if input.common_carveout_num == 0 {
        return Some(max_senior_value_per_unit);
    }
    let keep_raw = input.common_carveout_den - input.common_carveout_num;
    let g_keep = gcd_u128(keep_raw, input.common_carveout_den);
    let keep_num = keep_raw / g_keep;
    let keep_den = input.common_carveout_den / g_keep;

    // Compare `(ep * cap_den_red * keep_num) / (cap_num_red * units * keep_den)`
    // against `contractual_claim_per_unit` in exact 384-bit arithmetic before
    // narrowing the winning branch.
    let Some(carved_lhs) = mul_u256_u128(cap_acc.pos, keep_num) else {
        return None;
    };
    let Some(claim_rhs) = mul_u256_u128(claim_scaled, keep_den) else {
        return None;
    };
    match cmp_u384(carved_lhs, claim_rhs) {
        RatioOrdering::Less => {
            let Some(carved) =
                reduce_u384_over_3_factors(carved_lhs, cap_num_red, input.senior_units, keep_den)
            else {
                return None;
            };
            let Some(cn) = u128_to_non_negative_i128(carved.num) else {
                return None;
            };
            Some(RationalI128 {
                num: cn,
                den: carved.den,
            })
        }
        RatioOrdering::Equal | RatioOrdering::Greater => {
            claim_as_signed_rational(contractual_claim_per_unit)
        }
    }
}

struct ClaimCapSplit {
    max_senior_value_per_unit: RationalI128,
    unbacked_claim_illusion_per_unit: RationalU128,
    implied_common_residual_value: RationalU128,
    communized_cap_binding: bool,
}

#[allow(clippy::question_mark)]
fn compute_claim_cap_split(
    input: KernelSeniorMaxValInput,
    cap_num_red: u128,
    cap_acc: SignedAcc256,
    claim_scaled: U256,
    contractual_claim_per_unit: u128,
    communized_earnings_value_per_unit: RationalI128,
) -> Option<ClaimCapSplit> {
    if input.enterprise_earning_power < 0 {
        let ill_num_wide = add_u256_to_u384(claim_scaled, cap_acc.neg);
        let Some(illusion) =
            reduce_u384_over_3_factors(ill_num_wide, cap_num_red, input.senior_units, 1)
        else {
            return None;
        };
        return Some(ClaimCapSplit {
            max_senior_value_per_unit: communized_earnings_value_per_unit,
            unbacked_claim_illusion_per_unit: illusion,
            implied_common_residual_value: RationalU128 { num: 0, den: 1 },
            communized_cap_binding: true,
        });
    }
    match cmp_u256(cap_acc.pos, claim_scaled) {
        RatioOrdering::Less => {
            let Some(ill_wide) = sub_u256(claim_scaled, cap_acc.pos) else {
                return None;
            };
            let Some(illusion) =
                reduce_u256_over_product(ill_wide, cap_num_red, input.senior_units)
            else {
                return None;
            };
            Some(ClaimCapSplit {
                max_senior_value_per_unit: communized_earnings_value_per_unit,
                unbacked_claim_illusion_per_unit: illusion,
                implied_common_residual_value: RationalU128 { num: 0, den: 1 },
                communized_cap_binding: true,
            })
        }
        RatioOrdering::Equal => {
            let Some(claim_rat) = claim_as_signed_rational(contractual_claim_per_unit) else {
                return None;
            };
            Some(ClaimCapSplit {
                max_senior_value_per_unit: claim_rat,
                unbacked_claim_illusion_per_unit: RationalU128 { num: 0, den: 1 },
                implied_common_residual_value: RationalU128 { num: 0, den: 1 },
                communized_cap_binding: false,
            })
        }
        RatioOrdering::Greater => {
            let Some(claim_rat) = claim_as_signed_rational(contractual_claim_per_unit) else {
                return None;
            };
            let Some(res_wide) = sub_u256(cap_acc.pos, claim_scaled) else {
                return None;
            };
            let Some((res_num, res_den)) = reduce_u256_over_u128(res_wide, cap_num_red) else {
                return None;
            };
            Some(ClaimCapSplit {
                max_senior_value_per_unit: claim_rat,
                unbacked_claim_illusion_per_unit: RationalU128 { num: 0, den: 1 },
                implied_common_residual_value: RationalU128 {
                    num: res_num,
                    den: res_den,
                },
                communized_cap_binding: false,
            })
        }
    }
}

#[allow(clippy::question_mark)]
fn compute_valuation_cap_outputs(
    input: KernelSeniorMaxValInput,
    contractual_claim_per_unit: u128,
    total_contractual_claim: u128,
) -> Option<ValuationCapOutputs> {
    let g_cap = gcd_u128(input.cap_rate_num, input.cap_rate_den);
    let cap_num_red = input.cap_rate_num / g_cap;
    let cap_den_red = input.cap_rate_den / g_cap;

    let cap_acc = scale_i128_acc(input.enterprise_earning_power, cap_den_red);
    let Some((ev_num, ev_den)) =
        reduce_signed_u256_over_u128(cap_acc.pos, cap_acc.neg, cap_num_red)
    else {
        return None;
    };
    let enterprise_capitalized_value = RationalI128 {
        num: ev_num,
        den: ev_den,
    };
    let Some(communized_earnings_value_per_unit) =
        reduce_signed_u256_over_product(cap_acc.pos, cap_acc.neg, cap_num_red, input.senior_units)
    else {
        return None;
    };

    let claim_scaled = mul_u128_wide(total_contractual_claim, cap_num_red);
    let Some(split) = compute_claim_cap_split(
        input,
        cap_num_red,
        cap_acc,
        claim_scaled,
        contractual_claim_per_unit,
        communized_earnings_value_per_unit,
    ) else {
        return None;
    };

    let Some(net_senior_value_per_unit) = compute_carveout_senior_value(
        input,
        cap_num_red,
        cap_acc,
        claim_scaled,
        contractual_claim_per_unit,
        communized_earnings_value_per_unit,
        split.max_senior_value_per_unit,
    ) else {
        return None;
    };

    Some(ValuationCapOutputs {
        enterprise_capitalized_value,
        communized_earnings_value_per_unit,
        max_senior_value_per_unit: split.max_senior_value_per_unit,
        net_senior_value_per_unit,
        unbacked_claim_illusion_per_unit: split.unbacked_claim_illusion_per_unit,
        implied_common_residual_value: split.implied_common_residual_value,
        communized_cap_binding: split.communized_cap_binding,
    })
}

/// Evaluate Graham and Dodd's Ch. 26 Rule of Maximum Valuation for Senior Issues.
///
/// Validation precedence:
/// 1. [`SeniorMaxValKernelError::ZeroSeniorUnits`]
/// 2. [`SeniorMaxValKernelError::ZeroSeniorPar`]
/// 3. [`SeniorMaxValKernelError::ZeroCapRate`]
/// 4. [`SeniorMaxValKernelError::InvalidCommonCarveout`]
/// 5. [`SeniorMaxValKernelError::Overflow`]
pub fn evaluate_senior_maximum_valuation(
    input: KernelSeniorMaxValInput,
) -> Result<KernelSeniorMaxValAudit, SeniorMaxValKernelError> {
    if input.senior_units == 0 {
        return Err(SeniorMaxValKernelError::ZeroSeniorUnits);
    }
    if input.senior_par_per_unit == 0 {
        return Err(SeniorMaxValKernelError::ZeroSeniorPar);
    }
    if input.cap_rate_num == 0 || input.cap_rate_den == 0 {
        return Err(SeniorMaxValKernelError::ZeroCapRate);
    }
    if input.common_carveout_den == 0 || input.common_carveout_num >= input.common_carveout_den {
        return Err(SeniorMaxValKernelError::InvalidCommonCarveout);
    }

    let Some(contractual_claim_per_unit) = input
        .senior_par_per_unit
        .checked_add(input.senior_arrears_per_unit)
    else {
        return Err(SeniorMaxValKernelError::Overflow);
    };
    let Some(total_par_claim) = input.senior_units.checked_mul(input.senior_par_per_unit) else {
        return Err(SeniorMaxValKernelError::Overflow);
    };
    let Some(total_contractual_claim) = input.senior_units.checked_mul(contractual_claim_per_unit)
    else {
        return Err(SeniorMaxValKernelError::Overflow);
    };

    let Ok(communized_earning_power_per_unit) =
        reduce_rational_i128(input.enterprise_earning_power, input.senior_units)
    else {
        return Err(SeniorMaxValKernelError::Overflow);
    };
    let Ok(communized_tangible_assets_per_unit) =
        reduce_rational_i128(input.enterprise_net_tangible_assets, input.senior_units)
    else {
        return Err(SeniorMaxValKernelError::Overflow);
    };
    let Ok(communized_ncav_per_unit) =
        reduce_rational_i128(input.enterprise_net_current_assets, input.senior_units)
    else {
        return Err(SeniorMaxValKernelError::Overflow);
    };
    let Ok(ncav_to_par_coverage) =
        reduce_rational_i128(input.enterprise_net_current_assets, total_par_claim)
    else {
        return Err(SeniorMaxValKernelError::Overflow);
    };

    let Some(caps) =
        compute_valuation_cap_outputs(input, contractual_claim_per_unit, total_contractual_claim)
    else {
        return Err(SeniorMaxValKernelError::Overflow);
    };

    let ncav_covers_par_in_full =
        match non_negative_i128_to_u128(input.enterprise_net_current_assets) {
            Some(ncav_u) => ncav_u >= total_par_claim,
            None => false,
        };

    Ok(KernelSeniorMaxValAudit {
        contractual_claim_per_unit,
        total_par_claim,
        total_contractual_claim,
        enterprise_capitalized_value: caps.enterprise_capitalized_value,
        communized_earning_power_per_unit,
        communized_earnings_value_per_unit: caps.communized_earnings_value_per_unit,
        communized_tangible_assets_per_unit,
        communized_ncav_per_unit,
        ncav_to_par_coverage,
        max_senior_value_per_unit: caps.max_senior_value_per_unit,
        net_senior_value_per_unit: caps.net_senior_value_per_unit,
        unbacked_claim_illusion_per_unit: caps.unbacked_claim_illusion_per_unit,
        implied_common_residual_value: caps.implied_common_residual_value,
        communized_cap_binding: caps.communized_cap_binding,
        ncav_covers_par_in_full,
    })
}
