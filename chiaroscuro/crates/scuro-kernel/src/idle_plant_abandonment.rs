//! Idle-plant carrying expense, surplus-bypassed idle depreciation, and
//! non-operating property abandonment value uplift (Graham and Dodd,
//! *Security Analysis*, Ch. 32, pp. 430-431: Youngstown Sheet and Tube,
//! Stewart Warner, Botany Worsted Mills, and Cumberland Pipe Line Co.).
//!
//! Strictly price-free of security market quotes: capitalizes earnings and
//! eliminated carrying charges at an explicit caller-supplied capitalization
//! rate (`cap_rate_num / cap_rate_den`).

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, add_u256, checked_sub_i128_u128,
    checked_sub_u128_to_i128, cmp_u256, div_rem_u256_by_u128, gcd_u128, gcd_u256_u128,
    mul_u128_wide, negate_u128_to_i128, non_negative_i128_to_u128, reduce_signed_u256_over_u128,
    reduce_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Inputs for an idle-plant carrying-expense and abandonment-value audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIdlePlantInput {
    /// Reported consolidated EBIT after deducting idle-plant carrying expense.
    pub reported_ebit: i128,
    /// Annual carrying expense on idle/non-operating properties deducted from reported income.
    pub idle_plant_carrying_expense: u128,
    /// Annual depreciation on idle facilities bypassed directly to surplus (Stewart Warner).
    pub idle_plant_depreciation_to_surplus: u128,
    /// Annual fixed charges (strictly positive).
    pub annual_fixed_charges: u128,
    /// Common shares outstanding (strictly positive).
    pub common_shares: u128,
    /// Net disposal/salvage cash realizable on selling the idle property (`0` = pure abandonment).
    pub net_disposal_proceeds: u128,
    /// One-time exit/demolition/remediation cash costs required to abandon or dispose.
    pub disposal_costs: u128,
    /// Numerator of the caller-supplied capitalization rate (`> 0`).
    pub cap_rate_num: u128,
    /// Denominator of the caller-supplied capitalization rate (`> 0`).
    pub cap_rate_den: u128,
}

/// Complete idle-plant normalization and abandonment-value audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIdlePlantAudit {
    /// Core operating EBIT excluding temporary idle-plant carrying expense
    /// (`reported_ebit + idle_plant_carrying_expense`).
    pub core_operating_ebit: i128,
    /// Full-inclusive EBIT restoring surplus-bypassed idle-plant depreciation to income
    /// (`reported_ebit - idle_plant_depreciation_to_surplus`).
    pub full_inclusive_ebit: i128,
    /// Reported fixed-charge coverage (`reported_ebit / annual_fixed_charges`).
    pub reported_coverage: RationalI128,
    /// Core operating fixed-charge coverage (`core_operating_ebit / annual_fixed_charges`).
    pub core_coverage: RationalI128,
    /// Full-inclusive fixed-charge coverage (`full_inclusive_ebit / annual_fixed_charges`).
    pub full_inclusive_coverage: RationalI128,
    /// Net one-time cash flow upon abandonment/disposal (`net_disposal_proceeds - disposal_costs`).
    pub net_abandonment_cash_flow: i128,
    /// Net abandonment cash flow per common share (`net_abandonment_cash_flow / common_shares`).
    pub abandonment_cash_per_share: RationalI128,
    /// Capitalized value of the eliminated annual idle-plant carrying expense
    /// (`idle_plant_carrying_expense / cap_rate`).
    pub capitalized_drag_eliminated: RationalU128,
    /// Capitalized value of reported EBIT (`reported_ebit / cap_rate`).
    pub reported_capitalized_value: RationalI128,
    /// Total enterprise intrinsic value uplift from abandonment/disposal
    /// (`capitalized_drag_eliminated + net_abandonment_cash_flow`).
    pub total_abandonment_value_uplift: RationalI128,
    /// Per-share intrinsic value uplift from abandonment/disposal
    /// (`total_abandonment_value_uplift / common_shares`).
    pub abandonment_value_uplift_per_share: RationalI128,
    /// Post-abandonment enterprise intrinsic value
    /// (`core_operating_ebit / cap_rate + net_abandonment_cash_flow`).
    pub post_abandonment_intrinsic_value: RationalI128,
    /// `true` iff `total_abandonment_value_uplift > 0`.
    pub abandonment_value_accretive: bool,
    /// `true` iff `idle_plant_depreciation_to_surplus > 0`.
    pub surplus_bypass_detected: bool,
}

/// Rejection reasons for [`evaluate_idle_plant_abandonment`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IdlePlantKernelError {
    ZeroFixedCharges,
    ZeroCommonShares,
    InvalidCapRate,
    Overflow,
}

/// Scale signed `v` by unsigned `f` into an exact 256-bit signed accumulator.
fn scale_i128_acc(v: i128, f: u128) -> SignedAcc256 {
    let mag = mul_u128_wide(abs_i128_to_u128(v), f);
    if v < 0 {
        SignedAcc256 {
            pos: U256 { hi: 0, lo: 0 },
            neg: mag,
        }
    } else {
        SignedAcc256 {
            pos: mag,
            neg: U256 { hi: 0, lo: 0 },
        }
    }
}

/// Add two `SignedAcc256` values componentwise.
#[allow(clippy::question_mark)]
fn add_signed_acc(a: SignedAcc256, b: SignedAcc256) -> Option<SignedAcc256> {
    let Some(pos) = add_u256(a.pos, b.pos) else {
        return None;
    };
    let Some(neg) = add_u256(a.neg, b.neg) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg })
}

/// Add `i128 + u128` into `i128` without overflow.
#[allow(clippy::question_mark)]
fn checked_add_i128_u128(a: i128, b: u128) -> Option<i128> {
    if let Some(a_u) = non_negative_i128_to_u128(a) {
        let Some(sum_u) = a_u.checked_add(b) else {
            return None;
        };
        u128_to_non_negative_i128(sum_u)
    } else {
        let a_mag = abs_i128_to_u128(a);
        checked_sub_u128_to_i128(b, a_mag)
    }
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

/// Reduce signed `(pos - neg)` over product `d1 * d2` (`d1 > 0`, `d2 > 0`).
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
            let Some(diff) = sub_u256(pos, neg) else {
                return None;
            };
            let Some(red) = reduce_u256_over_product(diff, d1, d2) else {
                return None;
            };
            let Some(num) = u128_to_non_negative_i128(red.num) else {
                return None;
            };
            Some(RationalI128 { num, den: red.den })
        }
        RatioOrdering::Less => {
            let Some(diff) = sub_u256(neg, pos) else {
                return None;
            };
            let Some(red) = reduce_u256_over_product(diff, d1, d2) else {
                return None;
            };
            let Some(num) = negate_u128_to_i128(red.num) else {
                return None;
            };
            Some(RationalI128 { num, den: red.den })
        }
    }
}

/// Intermediate capitalized valuation outputs for an idle-plant audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AbandonmentValues {
    capitalized_drag_eliminated: RationalU128,
    reported_capitalized_value: RationalI128,
    total_abandonment_value_uplift: RationalI128,
    abandonment_value_uplift_per_share: RationalI128,
    post_abandonment_intrinsic_value: RationalI128,
}

/// Compute capitalized drag, reported value, uplift, and post-abandonment value.
#[allow(clippy::question_mark)]
fn compute_abandonment_values(
    input: KernelIdlePlantInput,
    core_operating_ebit: i128,
    net_abandonment_cash_flow: i128,
    rate_num: u128,
    rate_den: u128,
) -> Option<AbandonmentValues> {
    let drag_num_wide = mul_u128_wide(input.idle_plant_carrying_expense, rate_den);
    let Some((drag_num, drag_den)) = reduce_u256_over_u128(drag_num_wide, rate_num) else {
        return None;
    };
    let capitalized_drag_eliminated = RationalU128 {
        num: drag_num,
        den: drag_den,
    };

    let rep_val_acc = scale_i128_acc(input.reported_ebit, rate_den);
    let Some((rep_num, rep_den)) =
        reduce_signed_u256_over_u128(rep_val_acc.pos, rep_val_acc.neg, rate_num)
    else {
        return None;
    };
    let reported_capitalized_value = RationalI128 {
        num: rep_num,
        den: rep_den,
    };

    let cash_scaled = scale_i128_acc(net_abandonment_cash_flow, rate_num);
    let drag_acc = SignedAcc256 {
        pos: drag_num_wide,
        neg: U256 { hi: 0, lo: 0 },
    };
    let Some(uplift_acc) = add_signed_acc(drag_acc, cash_scaled) else {
        return None;
    };
    let Some((up_num, up_den)) =
        reduce_signed_u256_over_u128(uplift_acc.pos, uplift_acc.neg, rate_num)
    else {
        return None;
    };
    let total_abandonment_value_uplift = RationalI128 {
        num: up_num,
        den: up_den,
    };

    let Some(abandonment_value_uplift_per_share) = reduce_signed_u256_over_product(
        uplift_acc.pos,
        uplift_acc.neg,
        rate_num,
        input.common_shares,
    ) else {
        return None;
    };

    let core_val_acc = scale_i128_acc(core_operating_ebit, rate_den);
    let Some(post_acc) = add_signed_acc(core_val_acc, cash_scaled) else {
        return None;
    };
    let Some((post_num, post_den)) =
        reduce_signed_u256_over_u128(post_acc.pos, post_acc.neg, rate_num)
    else {
        return None;
    };
    let post_abandonment_intrinsic_value = RationalI128 {
        num: post_num,
        den: post_den,
    };

    Some(AbandonmentValues {
        capitalized_drag_eliminated,
        reported_capitalized_value,
        total_abandonment_value_uplift,
        abandonment_value_uplift_per_share,
        post_abandonment_intrinsic_value,
    })
}

/// Evaluate idle-plant carrying-expense normalization and abandonment value uplift.
pub fn evaluate_idle_plant_abandonment(
    input: KernelIdlePlantInput,
) -> Result<KernelIdlePlantAudit, IdlePlantKernelError> {
    if input.annual_fixed_charges == 0 {
        return Err(IdlePlantKernelError::ZeroFixedCharges);
    }
    if input.common_shares == 0 {
        return Err(IdlePlantKernelError::ZeroCommonShares);
    }
    if input.cap_rate_num == 0 || input.cap_rate_den == 0 {
        return Err(IdlePlantKernelError::InvalidCapRate);
    }

    let cap_g = gcd_u128(input.cap_rate_num, input.cap_rate_den);
    let rate_num = input.cap_rate_num / cap_g;
    let rate_den = input.cap_rate_den / cap_g;

    let Some(core_operating_ebit) =
        checked_add_i128_u128(input.reported_ebit, input.idle_plant_carrying_expense)
    else {
        return Err(IdlePlantKernelError::Overflow);
    };
    let Some(full_inclusive_ebit) = checked_sub_i128_u128(
        input.reported_ebit,
        input.idle_plant_depreciation_to_surplus,
    ) else {
        return Err(IdlePlantKernelError::Overflow);
    };

    let Ok(reported_coverage) =
        reduce_rational_i128(input.reported_ebit, input.annual_fixed_charges)
    else {
        return Err(IdlePlantKernelError::Overflow);
    };
    let Ok(core_coverage) = reduce_rational_i128(core_operating_ebit, input.annual_fixed_charges)
    else {
        return Err(IdlePlantKernelError::Overflow);
    };
    let Ok(full_inclusive_coverage) =
        reduce_rational_i128(full_inclusive_ebit, input.annual_fixed_charges)
    else {
        return Err(IdlePlantKernelError::Overflow);
    };

    let Some(net_abandonment_cash_flow) =
        checked_sub_u128_to_i128(input.net_disposal_proceeds, input.disposal_costs)
    else {
        return Err(IdlePlantKernelError::Overflow);
    };
    let Ok(abandonment_cash_per_share) =
        reduce_rational_i128(net_abandonment_cash_flow, input.common_shares)
    else {
        return Err(IdlePlantKernelError::Overflow);
    };

    let Some(vals) = compute_abandonment_values(
        input,
        core_operating_ebit,
        net_abandonment_cash_flow,
        rate_num,
        rate_den,
    ) else {
        return Err(IdlePlantKernelError::Overflow);
    };

    Ok(KernelIdlePlantAudit {
        core_operating_ebit,
        full_inclusive_ebit,
        reported_coverage,
        core_coverage,
        full_inclusive_coverage,
        net_abandonment_cash_flow,
        abandonment_cash_per_share,
        capitalized_drag_eliminated: vals.capitalized_drag_eliminated,
        reported_capitalized_value: vals.reported_capitalized_value,
        total_abandonment_value_uplift: vals.total_abandonment_value_uplift,
        abandonment_value_uplift_per_share: vals.abandonment_value_uplift_per_share,
        post_abandonment_intrinsic_value: vals.post_abandonment_intrinsic_value,
        abandonment_value_accretive: vals.total_abandonment_value_uplift.num > 0,
        surplus_bypass_detected: input.idle_plant_depreciation_to_surplus > 0,
    })
}
