//! Holding-company fictitious stock-dividend valuation and consolidated
//! look-through earnings audit (Graham and Dodd, *Security Analysis*, Ch. 33,
//! pp. 442-444, and Ch. 30: Tobacco Products Corporation / United Cigar Stores
//! 1926 and the 1929 New York Stock Exchange stock-dividend rule).
//!
//! Decomposes parent-company reported earnings overstatement vs. true
//! consolidated earning power into three exact additive channels:
//! 1. Parent stock-dividend markup above the subsidiary's earned-surplus charge
//!    (violating the 1929 NYSE rule),
//! 2. Excess cash-plus-surplus-charge payouts above the parent's ownership
//!    equity in subsidiary reported earnings, and
//! 3. Pass-through of non-operating subsidiary asset/leasehold revaluations
//!    embedded in subsidiary reported earnings.

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, acc_add_i128, acc_to_i128, add_u256, add_u256_u128,
    checked_sub_i128_u128, checked_sub_u128_to_i128, cmp_u256, div_rem_u256_by_u128, gcd_u256_u128,
    mul_u128_wide, negative_i128_magnitude, non_negative_i128_to_u128,
    reduce_signed_u256_over_u128, reduce_u256_over_u128, sub_u256,
};

/// Strictly price-free inputs to [`evaluate_stock_dividend_artifice`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelStockDividendArtificeInput {
    /// Parent standalone net income after interest and taxes, excluding affiliate dividends.
    pub parent_standalone_net_income: i128,
    /// Parent preferred / Class A dividends and other prior distributions not already
    /// deducted from `parent_standalone_net_income` (explicitly excluding bond interest
    /// already expensed in standalone net income).
    pub parent_preferred_dividends: u128,
    /// Parent common shares outstanding (`> 0`).
    pub parent_common_shares: u128,
    /// Numerator of parent's ownership fraction in the subsidiary (`0 < num <= den`).
    pub ownership_num: u128,
    /// Denominator of parent's ownership fraction in the subsidiary (`>= num > 0`).
    pub ownership_den: u128,
    /// Cash dividends received by the parent from the subsidiary.
    pub cash_dividends_received: u128,
    /// Value booked into parent income for stock dividends received from the subsidiary.
    pub stock_dividend_booked_income: u128,
    /// Amount charged by the subsidiary against earned surplus for those stock dividends.
    pub stock_dividend_subsidiary_surplus_charge: u128,
    /// Subsidiary's reported net earnings available for its common stock.
    pub subsidiary_reported_earnings: i128,
    /// Fictitious / non-operating revaluation appreciation included in subsidiary reported earnings.
    pub subsidiary_fictitious_revaluation_in_earnings: u128,
}

/// Verified outputs from [`evaluate_stock_dividend_artifice`].
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelStockDividendArtificeAudit {
    /// Parent reported total income (`standalone + cash_dividends + stock_dividend_booked`).
    pub parent_reported_total_income: i128,
    /// Parent reported earnings for common (`parent_reported_total_income - parent_preferred_dividends`).
    pub parent_reported_common_earnings: i128,
    /// Stock-dividend markup over subsidiary surplus charge (`booked - surplus_charge`).
    pub stock_dividend_markup_over_surplus: i128,
    /// Parent total income capped under the 1929 NYSE rule (`booked` capped at `surplus_charge`).
    pub nyse_capped_total_income: i128,
    /// Parent common earnings capped under the 1929 NYSE rule.
    pub nyse_capped_common_earnings: i128,
    /// Subsidiary operating earnings stripped of fictitious revaluation (`sub_reported - reval`).
    pub subsidiary_true_operating_earnings: i128,
    /// Parent's ownership equity in subsidiary reported earnings (`ownership * sub_reported`).
    pub parent_share_of_subsidiary_reported_earnings: RationalI128,
    /// Parent's ownership equity in subsidiary true operating earnings (`ownership * sub_true`).
    pub parent_share_of_subsidiary_true_earnings: RationalI128,
    /// Consolidated true total income (`parent_standalone + ownership * sub_true`).
    pub consolidated_true_total_income: RationalI128,
    /// Consolidated true earnings for common (`consolidated_true_total_income - parent_preferred_dividends`).
    pub consolidated_true_common_earnings: RationalI128,
    /// Excess cash-plus-surplus-charge payout over parent's equity in subsidiary reported earnings.
    pub excess_payout_over_sub_reported_component: RationalI128,
    /// Parent's ownership share of subsidiary fictitious revaluation (`ownership * reval`).
    pub fictitious_revaluation_pass_through: RationalU128,
    /// Total parent earnings overstatement (`parent_reported_common - consolidated_true_common`).
    pub total_parent_overstatement: RationalI128,
    /// Parent reported EPS (`parent_reported_common_earnings / parent_common_shares`).
    pub reported_eps: RationalI128,
    /// NYSE-capped EPS (`nyse_capped_common_earnings / parent_common_shares`).
    pub nyse_capped_eps: RationalI128,
    /// Consolidated true EPS (`consolidated_true_common_earnings / parent_common_shares`).
    pub consolidated_true_eps: RationalI128,
    /// Overstatement per parent common share (`total_parent_overstatement / parent_common_shares`).
    pub overstatement_per_share: RationalI128,
    /// Booked-to-surplus-charge multiple (`None` iff `stock_dividend_subsidiary_surplus_charge == 0`).
    pub stock_dividend_markup_multiple: Option<RationalU128>,
    /// True iff `stock_dividend_booked_income > stock_dividend_subsidiary_surplus_charge`.
    pub nyse_stock_dividend_rule_violated: bool,
    /// True iff `subsidiary_fictitious_revaluation_in_earnings > 0`.
    pub subsidiary_revaluation_artifice_present: bool,
    /// True iff `total_parent_overstatement > 0`.
    pub parent_overstates_consolidated_earnings: bool,
    /// True iff `parent_reported_common_earnings >= 0` while `consolidated_true_common_earnings < 0`.
    pub masked_consolidated_deficit: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_stock_dividend_artifice`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StockDividendArtificeKernelError {
    /// Parent common share count must be strictly positive.
    ZeroCommonShares,
    /// Ownership fraction must lie in `(0, 1]`.
    InvalidOwnershipFraction,
    /// Exact integer or rational reduction exceeded `u128`/`i128` bounds.
    Overflow,
}

#[allow(clippy::question_mark)]
fn acc_add_u128_pos(acc: SignedAcc256, v: u128) -> Option<SignedAcc256> {
    let Some(pos) = add_u256_u128(acc.pos, v) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg: acc.neg })
}

#[allow(clippy::question_mark)]
fn acc_add_u128_neg(acc: SignedAcc256, v: u128) -> Option<SignedAcc256> {
    let Some(neg) = add_u256_u128(acc.neg, v) else {
        return None;
    };
    Some(SignedAcc256 { pos: acc.pos, neg })
}

#[allow(clippy::question_mark)]
fn acc_add_scaled_i128(acc: SignedAcc256, v: i128, scale: u128) -> Option<SignedAcc256> {
    if let Some(mag) = non_negative_i128_to_u128(v) {
        let prod = mul_u128_wide(mag, scale);
        let Some(pos) = add_u256(acc.pos, prod) else {
            return None;
        };
        Some(SignedAcc256 { pos, neg: acc.neg })
    } else {
        let Some(mag) = negative_i128_magnitude(v) else {
            return None;
        };
        let prod = mul_u128_wide(mag, scale);
        let Some(neg) = add_u256(acc.neg, prod) else {
            return None;
        };
        Some(SignedAcc256 { pos: acc.pos, neg })
    }
}

#[allow(clippy::question_mark)]
fn acc_sub_scaled_i128(acc: SignedAcc256, v: i128, scale: u128) -> Option<SignedAcc256> {
    if let Some(mag) = non_negative_i128_to_u128(v) {
        let prod = mul_u128_wide(mag, scale);
        let Some(neg) = add_u256(acc.neg, prod) else {
            return None;
        };
        Some(SignedAcc256 { pos: acc.pos, neg })
    } else {
        let Some(mag) = negative_i128_magnitude(v) else {
            return None;
        };
        let prod = mul_u128_wide(mag, scale);
        let Some(pos) = add_u256(acc.pos, prod) else {
            return None;
        };
        Some(SignedAcc256 { pos, neg: acc.neg })
    }
}

#[allow(clippy::question_mark)]
fn acc_add_scaled_u128(acc: SignedAcc256, v: u128, scale: u128) -> Option<SignedAcc256> {
    let prod = mul_u128_wide(v, scale);
    let Some(pos) = add_u256(acc.pos, prod) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg: acc.neg })
}

#[allow(clippy::question_mark)]
fn acc_sub_scaled_u128(acc: SignedAcc256, v: u128, scale: u128) -> Option<SignedAcc256> {
    let prod = mul_u128_wide(v, scale);
    let Some(neg) = add_u256(acc.neg, prod) else {
        return None;
    };
    Some(SignedAcc256 { pos: acc.pos, neg })
}

#[allow(clippy::question_mark)]
fn acc_to_signed_mag(acc: SignedAcc256) -> Option<(bool, U256)> {
    match cmp_u256(acc.pos, acc.neg) {
        RatioOrdering::Less => {
            let Some(mag) = sub_u256(acc.neg, acc.pos) else {
                return None;
            };
            Some((true, mag))
        }
        RatioOrdering::Equal => Some((false, U256 { hi: 0, lo: 0 })),
        RatioOrdering::Greater => {
            let Some(mag) = sub_u256(acc.pos, acc.neg) else {
                return None;
            };
            Some((false, mag))
        }
    }
}

#[allow(clippy::question_mark)]
fn reduce_acc_over_u128(acc: SignedAcc256, den: u128) -> Option<RationalI128> {
    let Some((num, d)) = reduce_signed_u256_over_u128(acc.pos, acc.neg, den) else {
        return None;
    };
    Some(RationalI128 { num, den: d })
}

#[allow(clippy::question_mark)]
fn reduce_acc_over_product(acc: SignedAcc256, d1: u128, d2: u128) -> Option<RationalI128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    let Some((is_neg, mag)) = acc_to_signed_mag(acc) else {
        return None;
    };
    if mag.hi == 0 && mag.lo == 0 {
        return Some(RationalI128 { num: 0, den: 1 });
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

    let Some(den) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    let (pos, neg) = if is_neg {
        (U256 { hi: 0, lo: 0 }, m2)
    } else {
        (m2, U256 { hi: 0, lo: 0 })
    };
    let Some((num, d)) = reduce_signed_u256_over_u128(pos, neg, den) else {
        return None;
    };
    Some(RationalI128 { num, den: d })
}

#[allow(clippy::question_mark)]
fn scale_i128_by_ratio(value: i128, num: u128, den: u128) -> Option<RationalI128> {
    if let Some(mag) = non_negative_i128_to_u128(value) {
        let Some((n, d)) =
            reduce_signed_u256_over_u128(mul_u128_wide(mag, num), U256 { hi: 0, lo: 0 }, den)
        else {
            return None;
        };
        Some(RationalI128 { num: n, den: d })
    } else {
        let Some(mag) = negative_i128_magnitude(value) else {
            return None;
        };
        let Some((n, d)) =
            reduce_signed_u256_over_u128(U256 { hi: 0, lo: 0 }, mul_u128_wide(mag, num), den)
        else {
            return None;
        };
        Some(RationalI128 { num: n, den: d })
    }
}

struct ParentReportedOutputs {
    parent_reported_total_income: i128,
    parent_reported_common_earnings: i128,
    stock_dividend_markup_over_surplus: i128,
    nyse_capped_total_income: i128,
    nyse_capped_common_earnings: i128,
}

struct ConsolidatedOutputs {
    subsidiary_true_operating_earnings: i128,
    parent_share_of_subsidiary_reported_earnings: RationalI128,
    parent_share_of_subsidiary_true_earnings: RationalI128,
    consolidated_true_total_income: RationalI128,
    consolidated_true_common_earnings: RationalI128,
    consolidated_true_eps: RationalI128,
}

struct OverstatementOutputs {
    excess_payout_over_sub_reported_component: RationalI128,
    fictitious_revaluation_pass_through: RationalU128,
    total_parent_overstatement: RationalI128,
    overstatement_per_share: RationalI128,
}

#[allow(clippy::question_mark)]
fn compute_parent_reported_outputs(
    input: KernelStockDividendArtificeInput,
) -> Option<ParentReportedOutputs> {
    let Some(a0) = acc_add_i128(SignedAcc256::ZERO, input.parent_standalone_net_income) else {
        return None;
    };
    let Some(a1) = acc_add_u128_pos(a0, input.cash_dividends_received) else {
        return None;
    };
    let Some(rep_tot_acc) = acc_add_u128_pos(a1, input.stock_dividend_booked_income) else {
        return None;
    };
    let Some(parent_reported_total_income) = acc_to_i128(rep_tot_acc) else {
        return None;
    };
    let Some(rep_com_acc) = acc_add_u128_neg(rep_tot_acc, input.parent_preferred_dividends) else {
        return None;
    };
    let Some(parent_reported_common_earnings) = acc_to_i128(rep_com_acc) else {
        return None;
    };
    let Some(stock_dividend_markup_over_surplus) = checked_sub_u128_to_i128(
        input.stock_dividend_booked_income,
        input.stock_dividend_subsidiary_surplus_charge,
    ) else {
        return None;
    };

    let nyse_stock_div =
        if input.stock_dividend_booked_income <= input.stock_dividend_subsidiary_surplus_charge {
            input.stock_dividend_booked_income
        } else {
            input.stock_dividend_subsidiary_surplus_charge
        };
    let Some(nyse_tot_acc) = acc_add_u128_pos(a1, nyse_stock_div) else {
        return None;
    };
    let Some(nyse_capped_total_income) = acc_to_i128(nyse_tot_acc) else {
        return None;
    };
    let Some(nyse_com_acc) = acc_add_u128_neg(nyse_tot_acc, input.parent_preferred_dividends)
    else {
        return None;
    };
    let Some(nyse_capped_common_earnings) = acc_to_i128(nyse_com_acc) else {
        return None;
    };

    Some(ParentReportedOutputs {
        parent_reported_total_income,
        parent_reported_common_earnings,
        stock_dividend_markup_over_surplus,
        nyse_capped_total_income,
        nyse_capped_common_earnings,
    })
}

#[allow(clippy::question_mark)]
fn compute_consolidated_outputs(
    input: KernelStockDividendArtificeInput,
) -> Option<ConsolidatedOutputs> {
    let Some(subsidiary_true_operating_earnings) = checked_sub_i128_u128(
        input.subsidiary_reported_earnings,
        input.subsidiary_fictitious_revaluation_in_earnings,
    ) else {
        return None;
    };
    let Some(parent_share_of_subsidiary_reported_earnings) = scale_i128_by_ratio(
        input.subsidiary_reported_earnings,
        input.ownership_num,
        input.ownership_den,
    ) else {
        return None;
    };
    let Some(parent_share_of_subsidiary_true_earnings) = scale_i128_by_ratio(
        subsidiary_true_operating_earnings,
        input.ownership_num,
        input.ownership_den,
    ) else {
        return None;
    };

    let Some(c0) = acc_add_scaled_i128(
        SignedAcc256::ZERO,
        input.parent_standalone_net_income,
        input.ownership_den,
    ) else {
        return None;
    };
    let Some(cons_tot_acc) =
        acc_add_scaled_i128(c0, subsidiary_true_operating_earnings, input.ownership_num)
    else {
        return None;
    };
    let Some(consolidated_true_total_income) =
        reduce_acc_over_u128(cons_tot_acc, input.ownership_den)
    else {
        return None;
    };
    let Some(cons_com_acc) = acc_sub_scaled_u128(
        cons_tot_acc,
        input.parent_preferred_dividends,
        input.ownership_den,
    ) else {
        return None;
    };
    let Some(consolidated_true_common_earnings) =
        reduce_acc_over_u128(cons_com_acc, input.ownership_den)
    else {
        return None;
    };
    let Some(consolidated_true_eps) = reduce_acc_over_product(
        cons_com_acc,
        input.ownership_den,
        input.parent_common_shares,
    ) else {
        return None;
    };

    Some(ConsolidatedOutputs {
        subsidiary_true_operating_earnings,
        parent_share_of_subsidiary_reported_earnings,
        parent_share_of_subsidiary_true_earnings,
        consolidated_true_total_income,
        consolidated_true_common_earnings,
        consolidated_true_eps,
    })
}

#[allow(clippy::question_mark)]
fn compute_overstatement_outputs(
    input: KernelStockDividendArtificeInput,
    subsidiary_true_operating_earnings: i128,
) -> Option<OverstatementOutputs> {
    let Some(p0) = acc_add_scaled_u128(
        SignedAcc256::ZERO,
        input.cash_dividends_received,
        input.ownership_den,
    ) else {
        return None;
    };
    let Some(p1) = acc_add_scaled_u128(
        p0,
        input.stock_dividend_subsidiary_surplus_charge,
        input.ownership_den,
    ) else {
        return None;
    };
    let Some(excess_acc) =
        acc_sub_scaled_i128(p1, input.subsidiary_reported_earnings, input.ownership_num)
    else {
        return None;
    };
    let Some(excess_payout_over_sub_reported_component) =
        reduce_acc_over_u128(excess_acc, input.ownership_den)
    else {
        return None;
    };

    let reval_w = mul_u128_wide(
        input.subsidiary_fictitious_revaluation_in_earnings,
        input.ownership_num,
    );
    let Some((reval_num, reval_den)) = reduce_u256_over_u128(reval_w, input.ownership_den) else {
        return None;
    };
    let fictitious_revaluation_pass_through = RationalU128 {
        num: reval_num,
        den: reval_den,
    };

    let Some(ov1) =
        acc_add_scaled_u128(p0, input.stock_dividend_booked_income, input.ownership_den)
    else {
        return None;
    };
    let Some(over_acc) =
        acc_sub_scaled_i128(ov1, subsidiary_true_operating_earnings, input.ownership_num)
    else {
        return None;
    };
    let Some(total_parent_overstatement) = reduce_acc_over_u128(over_acc, input.ownership_den)
    else {
        return None;
    };
    let Some(overstatement_per_share) =
        reduce_acc_over_product(over_acc, input.ownership_den, input.parent_common_shares)
    else {
        return None;
    };

    Some(OverstatementOutputs {
        excess_payout_over_sub_reported_component,
        fictitious_revaluation_pass_through,
        total_parent_overstatement,
        overstatement_per_share,
    })
}

/// Evaluates parent stock-dividend income padding, NYSE 1929 surplus-charge
/// capping, and consolidated look-through earnings.
///
/// Strict validation precedence:
/// `ZeroCommonShares` < `InvalidOwnershipFraction` < `Overflow`.
#[allow(clippy::question_mark)]
pub fn evaluate_stock_dividend_artifice(
    input: KernelStockDividendArtificeInput,
) -> Result<KernelStockDividendArtificeAudit, StockDividendArtificeKernelError> {
    if input.parent_common_shares == 0 {
        return Err(StockDividendArtificeKernelError::ZeroCommonShares);
    }
    if input.ownership_num == 0
        || input.ownership_den == 0
        || input.ownership_num > input.ownership_den
    {
        return Err(StockDividendArtificeKernelError::InvalidOwnershipFraction);
    }

    let Some(parent) = compute_parent_reported_outputs(input) else {
        return Err(StockDividendArtificeKernelError::Overflow);
    };
    let Some(cons) = compute_consolidated_outputs(input) else {
        return Err(StockDividendArtificeKernelError::Overflow);
    };
    let Some(over) = compute_overstatement_outputs(input, cons.subsidiary_true_operating_earnings)
    else {
        return Err(StockDividendArtificeKernelError::Overflow);
    };

    let Ok(reported_eps) = reduce_rational_i128(
        parent.parent_reported_common_earnings,
        input.parent_common_shares,
    ) else {
        return Err(StockDividendArtificeKernelError::Overflow);
    };
    let Ok(nyse_capped_eps) = reduce_rational_i128(
        parent.nyse_capped_common_earnings,
        input.parent_common_shares,
    ) else {
        return Err(StockDividendArtificeKernelError::Overflow);
    };

    let stock_dividend_markup_multiple = if input.stock_dividend_subsidiary_surplus_charge == 0 {
        None
    } else {
        let Ok(mult) = reduce_rational_u128(
            input.stock_dividend_booked_income,
            input.stock_dividend_subsidiary_surplus_charge,
        ) else {
            return Err(StockDividendArtificeKernelError::Overflow);
        };
        Some(mult)
    };

    let nyse_stock_dividend_rule_violated =
        input.stock_dividend_booked_income > input.stock_dividend_subsidiary_surplus_charge;
    let subsidiary_revaluation_artifice_present =
        input.subsidiary_fictitious_revaluation_in_earnings > 0;
    let parent_overstates_consolidated_earnings = over.total_parent_overstatement.num > 0;
    let masked_consolidated_deficit = parent.parent_reported_common_earnings >= 0
        && cons.consolidated_true_common_earnings.num < 0;

    Ok(KernelStockDividendArtificeAudit {
        parent_reported_total_income: parent.parent_reported_total_income,
        parent_reported_common_earnings: parent.parent_reported_common_earnings,
        stock_dividend_markup_over_surplus: parent.stock_dividend_markup_over_surplus,
        nyse_capped_total_income: parent.nyse_capped_total_income,
        nyse_capped_common_earnings: parent.nyse_capped_common_earnings,
        subsidiary_true_operating_earnings: cons.subsidiary_true_operating_earnings,
        parent_share_of_subsidiary_reported_earnings: cons
            .parent_share_of_subsidiary_reported_earnings,
        parent_share_of_subsidiary_true_earnings: cons.parent_share_of_subsidiary_true_earnings,
        consolidated_true_total_income: cons.consolidated_true_total_income,
        consolidated_true_common_earnings: cons.consolidated_true_common_earnings,
        excess_payout_over_sub_reported_component: over.excess_payout_over_sub_reported_component,
        fictitious_revaluation_pass_through: over.fictitious_revaluation_pass_through,
        total_parent_overstatement: over.total_parent_overstatement,
        reported_eps,
        nyse_capped_eps,
        consolidated_true_eps: cons.consolidated_true_eps,
        overstatement_per_share: over.overstatement_per_share,
        stock_dividend_markup_multiple,
        nyse_stock_dividend_rule_violated,
        subsidiary_revaluation_artifice_present,
        parent_overstates_consolidated_earnings,
        masked_consolidated_deficit,
    })
}
