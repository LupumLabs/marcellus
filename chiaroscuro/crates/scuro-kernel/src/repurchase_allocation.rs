//! Share repurchase vs. pro-rata cash dividend capital-allocation and
//! continuing-vs.-selling book-value transfer audit (Graham and Dodd,
//! *Security Analysis*, Ch. 44, pp. 575-590: White Motor Co. and Westmoreland
//! Coal Co.; Ch. 29 dividend policy).
//!
//! Strictly price-free of market quotes: all inputs are accounting balance-sheet
//! stocks and historical realized cash-flow / equity-statement distributions
//! (cash dividends paid, realized repurchase cash outlay, realized shares
//! retired, normalized earning power, and explicit caller-supplied cash yield).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, add_u256, checked_sub_i128_u128,
    checked_sub_u128_to_i128, cmp_u256, div_rem_u256_by_u128, gcd_u256_u128, mul_u128_wide,
    negate_u128_to_i128, reduce_signed_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Realized distribution and repurchase accounting inputs (common-scale
/// integer units).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelRepurchaseAllocationInput {
    /// Opening tangible book equity attributable to common shares (signed).
    pub opening_common_tangible_equity: i128,
    /// Opening unrestricted cash and marketable securities (non-negative).
    pub opening_cash_assets: u128,
    /// Opening common shares outstanding (strictly positive).
    pub opening_common_shares: u128,
    /// Total pro-rata cash dividends paid across opening common shares.
    pub cash_dividend_total: u128,
    /// Total cash expended to repurchase and retire common shares.
    pub repurchase_cash_spent: u128,
    /// Number of common shares retired (`< opening_common_shares`; if zero then
    /// `repurchase_cash_spent` must also be zero).
    pub shares_repurchased: u128,
    /// Normalized annual common earning power prior to distributions (signed).
    pub normalized_earning_power: i128,
    /// Numerator of explicit caller-supplied return rate foregone on
    /// distributed cash (`<= cash_yield_den`; `0` for idle cash hoards).
    pub cash_yield_num: u128,
    /// Denominator of foregone cash yield rate (strictly positive).
    pub cash_yield_den: u128,
}

/// Complete Ch. 44 repurchase-vs.-dividend capital-allocation audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelRepurchaseAllocationAudit {
    /// Total cash distributed (`cash_dividend_total + repurchase_cash_spent`).
    pub total_cash_distributed: u128,
    /// Ending common shares outstanding (`opening_common_shares - shares_repurchased`).
    pub ending_common_shares: u128,
    /// Ending common tangible equity (`opening_common_tangible_equity - total_cash_distributed`).
    pub ending_common_tangible_equity: i128,
    /// Ending unrestricted cash position (`opening_cash_assets - total_cash_distributed`).
    pub ending_cash_position: i128,
    /// Opening tangible book value per share (`opening_common_tangible_equity / opening_common_shares`).
    pub opening_bvps: RationalI128,
    /// Ending tangible book value per share (`ending_common_tangible_equity / ending_common_shares`).
    pub ending_bvps: RationalI128,
    /// Counterfactual ending BVPS if the exact same `total_cash_distributed`
    /// were paid pro rata as a cash dividend (`ending_common_tangible_equity / opening_common_shares`).
    pub pure_dividend_ending_bvps: RationalI128,
    /// Pro-rata cash dividend per opening share (`cash_dividend_total / opening_common_shares`).
    pub cash_dividend_per_share: RationalU128,
    /// Realized average repurchase outlay per retired share
    /// (`repurchase_cash_spent / shares_repurchased`, `None` if `shares_repurchased == 0`).
    pub implied_repurchase_price_per_share: Option<RationalU128>,
    /// Continuing shareholder total tangible value per share (`ending_bvps + cash_dividend_per_share`).
    pub continuing_holder_total_value_per_share: RationalI128,
    /// Net book-value accretion per continuing share (`continuing_holder_total_value_per_share - opening_bvps`).
    pub bvps_accretion_to_continuing: RationalI128,
    /// Aggregate book-value wealth transferred from selling shareholders to
    /// continuing shareholders (`ending_common_shares * bvps_accretion_to_continuing`).
    pub aggregate_wealth_transfer_from_sellers: RationalI128,
    /// Opening normalized EPS (`normalized_earning_power / opening_common_shares`).
    pub opening_eps: RationalI128,
    /// Ending normalized annual earning power after foregone cash yield
    /// (`normalized_earning_power - (cash_yield_num / cash_yield_den) * total_cash_distributed`).
    pub ending_normalized_earning_power: RationalI128,
    /// Ending normalized EPS (`ending_normalized_earning_power / ending_common_shares`).
    pub ending_eps: RationalI128,
    /// `true` iff shares were repurchased and positive aggregate tangible book
    /// value was transferred from selling shareholders to continuing holders.
    pub white_motor_asymmetric_transfer: bool,
}

/// Rejection reasons for [`evaluate_repurchase_allocation`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RepurchaseAllocationKernelError {
    ZeroOpeningShares,
    RepurchaseExhaustsShares,
    CashSpentWithoutShares,
    InvalidCashYield,
    Overflow,
}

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
    let ord = cmp_u256(pos, neg);
    let (mag, is_neg) = match ord {
        RatioOrdering::Equal => return Some(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(m) = sub_u256(pos, neg) else {
                return None;
            };
            (m, false)
        }
        RatioOrdering::Less => {
            let Some(m) = sub_u256(neg, pos) else {
                return None;
            };
            (m, true)
        }
    };
    let Some(reduced) = reduce_u256_over_product(mag, d1, d2) else {
        return None;
    };
    let num = if is_neg {
        let Some(n) = negate_u128_to_i128(reduced.num) else {
            return None;
        };
        n
    } else {
        let Some(n) = u128_to_non_negative_i128(reduced.num) else {
            return None;
        };
        n
    };
    Some(RationalI128 {
        num,
        den: reduced.den,
    })
}

fn scale_i128_acc(value: i128, factor: u128) -> SignedAcc256 {
    let mag = abs_i128_to_u128(value);
    if value >= 0 {
        SignedAcc256 {
            pos: mul_u128_wide(mag, factor),
            neg: U256 { hi: 0, lo: 0 },
        }
    } else {
        SignedAcc256 {
            pos: U256 { hi: 0, lo: 0 },
            neg: mul_u128_wide(mag, factor),
        }
    }
}

struct TransferOutputs {
    continuing_holder_total_value_per_share: RationalI128,
    bvps_accretion_to_continuing: RationalI128,
    aggregate_wealth_transfer_from_sellers: RationalI128,
}

#[allow(clippy::question_mark)]
fn compute_transfer_outputs(
    input: KernelRepurchaseAllocationInput,
    ending_common_shares: u128,
    ending_common_tangible_equity: i128,
) -> Option<TransferOutputs> {
    // Continuing total value per share = (N0 * E1 + N1 * D) / (N0 * N1).
    let n0_e1 = scale_i128_acc(ending_common_tangible_equity, input.opening_common_shares);
    let n1_d = mul_u128_wide(ending_common_shares, input.cash_dividend_total);
    let Some(cont_pos) = add_u256(n0_e1.pos, n1_d) else {
        return None;
    };
    let Some(continuing_holder_total_value_per_share) = reduce_signed_u256_over_product(
        cont_pos,
        n0_e1.neg,
        input.opening_common_shares,
        ending_common_shares,
    ) else {
        return None;
    };

    // Numerator of aggregate wealth transfer: k * E0 - k * D - N0 * R.
    let k_e0 = scale_i128_acc(
        input.opening_common_tangible_equity,
        input.shares_repurchased,
    );
    let k_d = mul_u128_wide(input.shares_repurchased, input.cash_dividend_total);
    let n0_r = mul_u128_wide(input.opening_common_shares, input.repurchase_cash_spent);
    let Some(neg_a) = add_u256(k_e0.neg, k_d) else {
        return None;
    };
    let Some(transfer_neg) = add_u256(neg_a, n0_r) else {
        return None;
    };
    let Some((wt_num, wt_den)) =
        reduce_signed_u256_over_u128(k_e0.pos, transfer_neg, input.opening_common_shares)
    else {
        return None;
    };
    let aggregate_wealth_transfer_from_sellers = RationalI128 {
        num: wt_num,
        den: wt_den,
    };
    let Some(bvps_accretion_to_continuing) = reduce_signed_u256_over_product(
        k_e0.pos,
        transfer_neg,
        input.opening_common_shares,
        ending_common_shares,
    ) else {
        return None;
    };

    Some(TransferOutputs {
        continuing_holder_total_value_per_share,
        bvps_accretion_to_continuing,
        aggregate_wealth_transfer_from_sellers,
    })
}

struct EarningsOutputs {
    opening_eps: RationalI128,
    ending_normalized_earning_power: RationalI128,
    ending_eps: RationalI128,
}

#[allow(clippy::question_mark)]
fn compute_earnings_outputs(
    input: KernelRepurchaseAllocationInput,
    total_cash_distributed: u128,
    ending_common_shares: u128,
) -> Option<EarningsOutputs> {
    let Ok(opening_eps) =
        reduce_rational_i128(input.normalized_earning_power, input.opening_common_shares)
    else {
        return None;
    };
    let earn_scaled = scale_i128_acc(input.normalized_earning_power, input.cash_yield_den);
    let foregone = mul_u128_wide(total_cash_distributed, input.cash_yield_num);
    let Some(earn_neg) = add_u256(earn_scaled.neg, foregone) else {
        return None;
    };
    let Some((ep_num, ep_den)) =
        reduce_signed_u256_over_u128(earn_scaled.pos, earn_neg, input.cash_yield_den)
    else {
        return None;
    };
    let ending_normalized_earning_power = RationalI128 {
        num: ep_num,
        den: ep_den,
    };
    let Some(ending_eps) = reduce_signed_u256_over_product(
        earn_scaled.pos,
        earn_neg,
        input.cash_yield_den,
        ending_common_shares,
    ) else {
        return None;
    };
    Some(EarningsOutputs {
        opening_eps,
        ending_normalized_earning_power,
        ending_eps,
    })
}

/// Evaluate Ch. 44 share repurchase vs. pro-rata cash dividend capital
/// allocation, zero-sum book-value wealth transfers, and EPS-yield crossover.
#[allow(clippy::question_mark)]
pub fn evaluate_repurchase_allocation(
    input: KernelRepurchaseAllocationInput,
) -> Result<KernelRepurchaseAllocationAudit, RepurchaseAllocationKernelError> {
    if input.opening_common_shares == 0 {
        return Err(RepurchaseAllocationKernelError::ZeroOpeningShares);
    }
    if input.shares_repurchased >= input.opening_common_shares {
        return Err(RepurchaseAllocationKernelError::RepurchaseExhaustsShares);
    }
    if input.shares_repurchased == 0 && input.repurchase_cash_spent > 0 {
        return Err(RepurchaseAllocationKernelError::CashSpentWithoutShares);
    }
    if input.cash_yield_den == 0 || input.cash_yield_num > input.cash_yield_den {
        return Err(RepurchaseAllocationKernelError::InvalidCashYield);
    }

    let Some(total_cash_distributed) = input
        .cash_dividend_total
        .checked_add(input.repurchase_cash_spent)
    else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };
    let ending_common_shares = input.opening_common_shares - input.shares_repurchased;
    let Some(ending_common_tangible_equity) =
        checked_sub_i128_u128(input.opening_common_tangible_equity, total_cash_distributed)
    else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };
    let Some(ending_cash_position) =
        checked_sub_u128_to_i128(input.opening_cash_assets, total_cash_distributed)
    else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };

    let Ok(opening_bvps) = reduce_rational_i128(
        input.opening_common_tangible_equity,
        input.opening_common_shares,
    ) else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };
    let Ok(ending_bvps) = reduce_rational_i128(ending_common_tangible_equity, ending_common_shares)
    else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };
    let Ok(pure_dividend_ending_bvps) =
        reduce_rational_i128(ending_common_tangible_equity, input.opening_common_shares)
    else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };
    let Ok(cash_dividend_per_share) =
        reduce_rational_u128(input.cash_dividend_total, input.opening_common_shares)
    else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };
    let implied_repurchase_price_per_share = if input.shares_repurchased > 0 {
        let Ok(p) = reduce_rational_u128(input.repurchase_cash_spent, input.shares_repurchased)
        else {
            return Err(RepurchaseAllocationKernelError::Overflow);
        };
        Some(p)
    } else {
        None
    };

    let Some(transfers) =
        compute_transfer_outputs(input, ending_common_shares, ending_common_tangible_equity)
    else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };
    let Some(earnings) =
        compute_earnings_outputs(input, total_cash_distributed, ending_common_shares)
    else {
        return Err(RepurchaseAllocationKernelError::Overflow);
    };
    let white_motor_asymmetric_transfer =
        input.shares_repurchased > 0 && transfers.aggregate_wealth_transfer_from_sellers.num > 0;

    Ok(KernelRepurchaseAllocationAudit {
        total_cash_distributed,
        ending_common_shares,
        ending_common_tangible_equity,
        ending_cash_position,
        opening_bvps,
        ending_bvps,
        pure_dividend_ending_bvps,
        cash_dividend_per_share,
        implied_repurchase_price_per_share,
        continuing_holder_total_value_per_share: transfers.continuing_holder_total_value_per_share,
        bvps_accretion_to_continuing: transfers.bvps_accretion_to_continuing,
        aggregate_wealth_transfer_from_sellers: transfers.aggregate_wealth_transfer_from_sellers,
        opening_eps: earnings.opening_eps,
        ending_normalized_earning_power: earnings.ending_normalized_earning_power,
        ending_eps: earnings.ending_eps,
        white_motor_asymmetric_transfer,
    })
}
