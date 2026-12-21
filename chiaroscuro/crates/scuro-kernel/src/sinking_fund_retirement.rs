//! Multi-period sinking-fund principal retirement, realized below-par discount
//! acceleration, fixed-charge coverage amplification, and call-cleanup
//! extinguishment savings (Graham and Dodd, *Security Analysis*, Ch. 18-19 and
//! Ch. 26, p. 328: Francis H. Leggett 7% Preferred, Century Ribbon Mills
//! Preferred, Lawrence Portland Cement Debenture 5.5s, and Belding, Heminway 6s).
//!
//! Strictly price-free of market quotes: `cash_applied` and `principal_retired`
//! record realized historical retirement accounting entries.

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, add_u256, checked_sub_u128_to_i128,
    cmp_u256, div_rem_u256_by_u128, gcd_u256_u128, mul_u128_wide, negate_u128_to_i128,
    reduce_signed_u256_over_u128, reduce_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Maximum number of retirement periods in one sinking-fund audit.
pub const MAX_SINKING_FUND_PERIODS: usize = 32;

/// One realized period of sinking-fund or voluntary senior-issue retirement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSinkingFundPeriod {
    /// Cash actually expended to retire senior principal in this period.
    pub cash_applied: u128,
    /// Face/par principal retired in this period.
    pub principal_retired: u128,
}

/// Top-level parameters for a sinking-fund retirement audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSinkingFundInput {
    /// Opening face/par principal of the bond or preferred issue (strictly positive).
    pub opening_principal: u128,
    /// Numerator of the annual coupon or preferred-dividend rate (`<= coupon_rate_den`).
    pub coupon_rate_num: u128,
    /// Denominator of the annual coupon or preferred-dividend rate (`> 0`).
    pub coupon_rate_den: u128,
    /// Normalized pre-interest earning power available for the senior issue's charges.
    pub normalized_ebit: i128,
    /// Numerator of the contractual call-redemption price per unit of par
    /// (`>= call_price_den`, e.g., `110 / 100` for Leggett at 110).
    pub call_price_num: u128,
    /// Denominator of the contractual call-redemption price (`> 0`).
    pub call_price_den: u128,
}

/// Complete multi-period sinking-fund retirement and coverage-amplification audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSinkingFundAudit {
    /// Number of retirement periods evaluated.
    pub period_count: usize,
    /// Cumulative cash expended across all retirement periods.
    pub total_cash_applied: u128,
    /// Cumulative face/par principal retired across all periods.
    pub total_principal_retired: u128,
    /// Remaining outstanding face/par principal (`opening_principal - total_principal_retired`).
    pub ending_principal: u128,
    /// Net realized retirement discount gain (`total_principal_retired - total_cash_applied`;
    /// positive when retired below par on average).
    pub net_retirement_discount_gain: i128,
    /// Fraction of opening principal retired (`total_principal_retired / opening_principal`).
    pub cumulative_retirement_fraction: RationalU128,
    /// Fraction of opening principal still outstanding (`ending_principal / opening_principal`).
    pub remaining_principal_fraction: RationalU128,
    /// Weighted average cash cost per dollar of par retired
    /// (`Some(total_cash_applied / total_principal_retired)` iff `total_principal_retired > 0`).
    pub average_retirement_price_to_par: Option<RationalU128>,
    /// Opening annual interest or preferred-dividend charge (`opening_principal * coupon_rate`).
    pub opening_annual_charge: RationalU128,
    /// Ending annual charge on remaining principal (`ending_principal * coupon_rate`).
    pub ending_annual_charge: RationalU128,
    /// Annual fixed charge permanently eliminated (`total_principal_retired * coupon_rate`).
    pub annual_charge_saved: RationalU128,
    /// Opening fixed-charge coverage (`Some(normalized_ebit / opening_annual_charge)` iff
    /// `coupon_rate_num > 0`).
    pub opening_coverage: Option<RationalI128>,
    /// Ending fixed-charge coverage (`Some(normalized_ebit / ending_annual_charge)` iff
    /// `ending_principal > 0 && coupon_rate_num > 0`).
    pub ending_coverage: Option<RationalI128>,
    /// Cash required to call the remaining principal (`ending_principal * call_price`).
    pub call_payoff_remaining: RationalU128,
    /// Total cash to extinguish the entire opening issue (`total_cash_applied + call_payoff_remaining`).
    pub total_cash_to_extinguish: RationalU128,
    /// Benchmark cash cost to call the entire opening issue immediately (`opening_principal * call_price`).
    pub opening_full_call_cost: RationalU128,
    /// Net cash savings from sinking-fund retirements vs. calling the entire opening issue
    /// (`opening_full_call_cost - total_cash_to_extinguish`).
    pub extinguishment_savings_vs_full_call: RationalI128,
    /// `true` iff `net_retirement_discount_gain > 0` (average retirement price below par).
    pub retired_at_net_discount: bool,
    /// `true` iff `ending_principal == 0` (issue completely retired).
    pub fully_retired: bool,
}

/// Rejection reasons for [`evaluate_sinking_fund_retirement`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SinkingFundKernelError {
    EmptyPeriods,
    TooManyPeriods,
    ZeroOpeningPrincipal,
    InvalidCouponRate,
    InvalidCallPrice,
    RetirementExceedsPrincipal,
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

/// Sum `principal_retired` across periods and verify it does not exceed `opening_principal`.
fn sum_principal_retired_bounded(
    opening_principal: u128,
    periods: &[KernelSinkingFundPeriod],
) -> Result<u128, SinkingFundKernelError> {
    let mut total_retired: u128 = 0;
    let mut i = 0;
    while i < periods.len() {
        let Some(next) = total_retired.checked_add(periods[i].principal_retired) else {
            return Err(SinkingFundKernelError::RetirementExceedsPrincipal);
        };
        if next > opening_principal {
            return Err(SinkingFundKernelError::RetirementExceedsPrincipal);
        }
        total_retired = next;
        i += 1;
    }
    Ok(total_retired)
}

/// Sum `cash_applied` across periods with overflow checking.
#[allow(clippy::question_mark)]
fn sum_cash_applied(periods: &[KernelSinkingFundPeriod]) -> Option<u128> {
    let mut total_cash: u128 = 0;
    let mut i = 0;
    while i < periods.len() {
        let Some(next) = total_cash.checked_add(periods[i].cash_applied) else {
            return None;
        };
        total_cash = next;
        i += 1;
    }
    Some(total_cash)
}

/// Charge, coverage, and call-cleanup outputs.
struct ChargeAndCallOutputs {
    opening_annual_charge: RationalU128,
    ending_annual_charge: RationalU128,
    annual_charge_saved: RationalU128,
    opening_coverage: Option<RationalI128>,
    ending_coverage: Option<RationalI128>,
    call_payoff_remaining: RationalU128,
    total_cash_to_extinguish: RationalU128,
    opening_full_call_cost: RationalU128,
    extinguishment_savings_vs_full_call: RationalI128,
}

#[allow(clippy::question_mark)]
fn compute_charge_and_call_outputs(
    input: KernelSinkingFundInput,
    total_cash_applied: u128,
    total_principal_retired: u128,
    ending_principal: u128,
) -> Option<ChargeAndCallOutputs> {
    let open_chg_wide = mul_u128_wide(input.opening_principal, input.coupon_rate_num);
    let Some((oc_num, oc_den)) = reduce_u256_over_u128(open_chg_wide, input.coupon_rate_den) else {
        return None;
    };
    let end_chg_wide = mul_u128_wide(ending_principal, input.coupon_rate_num);
    let Some((ec_num, ec_den)) = reduce_u256_over_u128(end_chg_wide, input.coupon_rate_den) else {
        return None;
    };
    let saved_chg_wide = mul_u128_wide(total_principal_retired, input.coupon_rate_num);
    let Some((sc_num, sc_den)) = reduce_u256_over_u128(saved_chg_wide, input.coupon_rate_den)
    else {
        return None;
    };

    let ebit_scaled = scale_i128_acc(input.normalized_ebit, input.coupon_rate_den);
    let opening_coverage = if input.coupon_rate_num > 0 {
        let Some(cov) = reduce_signed_u256_over_product(
            ebit_scaled.pos,
            ebit_scaled.neg,
            input.opening_principal,
            input.coupon_rate_num,
        ) else {
            return None;
        };
        Some(cov)
    } else {
        None
    };

    let ending_coverage = if ending_principal > 0 && input.coupon_rate_num > 0 {
        let Some(cov) = reduce_signed_u256_over_product(
            ebit_scaled.pos,
            ebit_scaled.neg,
            ending_principal,
            input.coupon_rate_num,
        ) else {
            return None;
        };
        Some(cov)
    } else {
        None
    };

    let call_rem_wide = mul_u128_wide(ending_principal, input.call_price_num);
    let Some((cr_num, cr_den)) = reduce_u256_over_u128(call_rem_wide, input.call_price_den) else {
        return None;
    };
    let cash_scaled = mul_u128_wide(total_cash_applied, input.call_price_den);
    let Some(ext_wide) = add_u256(cash_scaled, call_rem_wide) else {
        return None;
    };
    let Some((ext_num, ext_den)) = reduce_u256_over_u128(ext_wide, input.call_price_den) else {
        return None;
    };
    let full_call_wide = mul_u128_wide(input.opening_principal, input.call_price_num);
    let Some((fc_num, fc_den)) = reduce_u256_over_u128(full_call_wide, input.call_price_den) else {
        return None;
    };

    // Extinguishment savings = opening_full_call_cost - total_cash_to_extinguish
    // = (total_principal_retired * call_price_num - total_cash_applied * call_price_den) / call_price_den.
    // Computed via the cancelled form to avoid U256 overflow when opening_principal * call_price_num
    // is large while total_principal_retired is small.
    let retired_call_wide = mul_u128_wide(total_principal_retired, input.call_price_num);
    let Some((sav_num, sav_den)) =
        reduce_signed_u256_over_u128(retired_call_wide, cash_scaled, input.call_price_den)
    else {
        return None;
    };

    Some(ChargeAndCallOutputs {
        opening_annual_charge: RationalU128 {
            num: oc_num,
            den: oc_den,
        },
        ending_annual_charge: RationalU128 {
            num: ec_num,
            den: ec_den,
        },
        annual_charge_saved: RationalU128 {
            num: sc_num,
            den: sc_den,
        },
        opening_coverage,
        ending_coverage,
        call_payoff_remaining: RationalU128 {
            num: cr_num,
            den: cr_den,
        },
        total_cash_to_extinguish: RationalU128 {
            num: ext_num,
            den: ext_den,
        },
        opening_full_call_cost: RationalU128 {
            num: fc_num,
            den: fc_den,
        },
        extinguishment_savings_vs_full_call: RationalI128 {
            num: sav_num,
            den: sav_den,
        },
    })
}

/// Evaluate a multi-period sinking-fund retirement schedule.
///
/// Validation precedence:
/// 1. [`SinkingFundKernelError::EmptyPeriods`]
/// 2. [`SinkingFundKernelError::TooManyPeriods`]
/// 3. [`SinkingFundKernelError::ZeroOpeningPrincipal`]
/// 4. [`SinkingFundKernelError::InvalidCouponRate`]
/// 5. [`SinkingFundKernelError::InvalidCallPrice`]
/// 6. [`SinkingFundKernelError::RetirementExceedsPrincipal`]
/// 7. [`SinkingFundKernelError::Overflow`]
#[allow(clippy::question_mark)]
pub fn evaluate_sinking_fund_retirement(
    input: KernelSinkingFundInput,
    periods: &[KernelSinkingFundPeriod],
) -> Result<KernelSinkingFundAudit, SinkingFundKernelError> {
    if periods.is_empty() {
        return Err(SinkingFundKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_SINKING_FUND_PERIODS {
        return Err(SinkingFundKernelError::TooManyPeriods);
    }
    if input.opening_principal == 0 {
        return Err(SinkingFundKernelError::ZeroOpeningPrincipal);
    }
    if input.coupon_rate_den == 0 || input.coupon_rate_num > input.coupon_rate_den {
        return Err(SinkingFundKernelError::InvalidCouponRate);
    }
    if input.call_price_den == 0 || input.call_price_num < input.call_price_den {
        return Err(SinkingFundKernelError::InvalidCallPrice);
    }

    let total_principal_retired =
        match sum_principal_retired_bounded(input.opening_principal, periods) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let ending_principal = input.opening_principal - total_principal_retired;

    let Some(total_cash_applied) = sum_cash_applied(periods) else {
        return Err(SinkingFundKernelError::Overflow);
    };
    let Some(net_retirement_discount_gain) =
        checked_sub_u128_to_i128(total_principal_retired, total_cash_applied)
    else {
        return Err(SinkingFundKernelError::Overflow);
    };

    let Ok(cumulative_retirement_fraction) =
        reduce_rational_u128(total_principal_retired, input.opening_principal)
    else {
        return Err(SinkingFundKernelError::Overflow);
    };
    let Ok(remaining_principal_fraction) =
        reduce_rational_u128(ending_principal, input.opening_principal)
    else {
        return Err(SinkingFundKernelError::Overflow);
    };
    let average_retirement_price_to_par = if total_principal_retired > 0 {
        let Ok(avg) = reduce_rational_u128(total_cash_applied, total_principal_retired) else {
            return Err(SinkingFundKernelError::Overflow);
        };
        Some(avg)
    } else {
        None
    };

    let Some(cc) = compute_charge_and_call_outputs(
        input,
        total_cash_applied,
        total_principal_retired,
        ending_principal,
    ) else {
        return Err(SinkingFundKernelError::Overflow);
    };

    Ok(KernelSinkingFundAudit {
        period_count: periods.len(),
        total_cash_applied,
        total_principal_retired,
        ending_principal,
        net_retirement_discount_gain,
        cumulative_retirement_fraction,
        remaining_principal_fraction,
        average_retirement_price_to_par,
        opening_annual_charge: cc.opening_annual_charge,
        ending_annual_charge: cc.ending_annual_charge,
        annual_charge_saved: cc.annual_charge_saved,
        opening_coverage: cc.opening_coverage,
        ending_coverage: cc.ending_coverage,
        call_payoff_remaining: cc.call_payoff_remaining,
        total_cash_to_extinguish: cc.total_cash_to_extinguish,
        opening_full_call_cost: cc.opening_full_call_cost,
        extinguishment_savings_vs_full_call: cc.extinguishment_savings_vs_full_call,
        retired_at_net_discount: net_retirement_discount_gain > 0,
        fully_retired: ending_principal == 0,
    })
}
