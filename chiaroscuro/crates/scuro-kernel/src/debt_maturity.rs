//! Near-term debt maturity wall, bank-debt fragility, sinking-fund
//! amortization, and multi-horizon refinancing solvency audit (Graham and
//! Dodd, *Security Analysis*, Ch. 45, pp. 591-600: Stokely Brothers vs.
//! Douglas Aircraft 1936-1938, Fisk Rubber 1930, New York Central 1932,
//! Cities Service 1931, Brooklyn-Manhattan Transit 1932, and United Gas).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128,
    cmp_u256,
};

/// Maximum number of maturity horizons in one refinancing-wall audit.
pub const MAX_MATURITY_HORIZONS: usize = 16;

/// Opening liquidity and debt-structure inputs for [`evaluate_debt_maturity_wall`].
///
/// `short_term_bank_debt` and `intercompany_current_debt` enter the static
/// balance-sheet liquidity ratios (`total_reported_current_liabilities`,
/// `augmented_current_liabilities`, and `bank_debt_share_of_current_liabilities`).
/// `horizons` must list only funded-debt principal maturities and sinking-fund
/// payments excluded from `total_reported_current_liabilities`, so static
/// current liabilities are never double-counted in `augmented_current_liabilities`
/// or `total_funded_debt`. The forward cash waterfall assumes reported current
/// liabilities roll over in working capital; to stress-test an unrolled cash
/// paydown of short-term bank or intercompany debt without double-counting,
/// deduct that cash outflow from `opening_unrestricted_cash` or net of
/// `projected_operating_cash_after_capex` rather than adding it to
/// `scheduled_principal_maturing`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDebtMaturityInput {
    /// Opening unrestricted cash and cash equivalents available to meet maturities.
    pub opening_unrestricted_cash: u128,
    /// Marketable securities and receivables excluding restricted cash.
    pub other_quick_current_assets: u128,
    /// Inventory carried in current assets.
    pub inventory: u128,
    /// Other current assets.
    pub other_current_assets: u128,
    /// Ordinary trade accounts payable and accrued operating liabilities.
    pub trade_current_liabilities: u128,
    /// Short-term notes and bills payable to third-party banks.
    pub short_term_bank_debt: u128,
    /// Current open-account debt owed to a parent or affiliate (United Gas).
    pub intercompany_current_debt: u128,
    /// Long-term funded debt maturing strictly beyond the modeled horizon window.
    pub beyond_horizon_funded_debt: u128,
}

/// One horizon (e.g. one fiscal year) in the near-term maturity schedule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelMaturityHorizon {
    /// Funded-debt principal maturing in this horizon.
    pub scheduled_principal_maturing: u128,
    /// Mandatory sinking-fund debt retirement in this horizon.
    pub sinking_fund_payment: u128,
    /// Projected operating cash flow after maintenance capex and interest (signed).
    pub projected_operating_cash_after_capex: i128,
    /// Scheduled preferred and common cash dividends in this horizon.
    pub scheduled_dividends: u128,
}

/// Output of [`evaluate_debt_maturity_wall`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDebtMaturityAudit {
    /// Number of horizons evaluated (`1..=MAX_MATURITY_HORIZONS`).
    pub horizon_count: usize,
    /// Total current assets (`cash + other_quick + inventory + other_current`).
    pub total_current_assets: u128,
    /// Total reported current liabilities (`trade + bank + intercompany`).
    pub total_reported_current_liabilities: u128,
    /// Sum of `scheduled_principal_maturing` across the window.
    pub total_principal_maturing: u128,
    /// Sum of `sinking_fund_payment` across the window.
    pub total_sinking_fund_payments: u128,
    /// Total near-term debt retirements (`total_principal_maturing + total_sinking_fund_payments`).
    pub total_near_term_maturities: u128,
    /// Stokely Brothers augmented current liabilities
    /// (`total_reported_current_liabilities + total_near_term_maturities`).
    pub augmented_current_liabilities: u128,
    /// Total funded debt (`total_near_term_maturities + beyond_horizon_funded_debt`).
    pub total_funded_debt: u128,
    /// Cumulative projected operating cash flow after capex across all horizons.
    pub total_projected_operating_cash: i128,
    /// Cumulative scheduled dividends across all horizons.
    pub total_scheduled_dividends: u128,
    /// Terminal cumulative cash assuming zero dividends are paid.
    pub ending_cash_before_dividends: i128,
    /// Terminal cumulative cash if all scheduled dividends are paid.
    pub ending_cash_after_dividends: i128,
    /// Minimum cumulative cash across horizons `0..horizon_count` before dividends.
    pub min_cash_before_dividends: i128,
    /// Minimum cumulative cash across horizons `0..horizon_count` after dividends.
    pub min_cash_after_dividends: i128,
    /// First zero-based horizon index where pre-dividend cumulative cash turns
    /// negative (a refinancing wall), if any.
    pub first_refinancing_wall_horizon: Option<usize>,
    /// True iff `min_cash_before_dividends < 0` (external refinancing required
    /// even if all dividends are suspended).
    pub refinancing_required: bool,
    /// True iff `min_cash_after_dividends < 0` (scheduled dividends cannot be
    /// sustained without cash deficit).
    pub dividend_suspension_required: bool,
    /// True iff `!refinancing_required && dividend_suspension_required` (BMT /
    /// NY Water Service regime where suspending dividends cures the maturity wall).
    pub dividend_suspension_cures_shortfall: bool,
    /// Peak external refinancing shortfall (`max(0, -min_cash_before_dividends)`).
    pub peak_refinancing_shortfall: u128,
    /// Reported current ratio (`total_current_assets / total_reported_current_liabilities`), reduced.
    pub reported_current_ratio: Option<RationalU128>,
    /// Maturity-adjusted current ratio (`total_current_assets / augmented_current_liabilities`), reduced.
    pub maturity_adjusted_current_ratio: Option<RationalU128>,
    /// Third-party bank debt share of reported current liabilities, reduced.
    pub bank_debt_share_of_current_liabilities: Option<RationalU128>,
    /// Fraction of total funded debt maturing within the horizon window, reduced.
    pub near_term_maturity_concentration: Option<RationalU128>,
}

/// Validation or arithmetic failure in [`evaluate_debt_maturity_wall`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DebtMaturityKernelError {
    EmptyHorizons,
    TooManyHorizons,
    Overflow,
}

#[derive(Debug, Clone, Copy)]
struct MaturityAcc {
    total_principal: u128,
    total_sinking: u128,
    total_near_term: u128,
    ocf_acc: SignedAcc256,
    total_dividends: u128,
    pre_div_cash_acc: SignedAcc256,
    post_div_cash_acc: SignedAcc256,
    min_pre_div: SignedAcc256,
    min_post_div: SignedAcc256,
    first_wall: Option<usize>,
    initialized: bool,
}

#[allow(clippy::question_mark)]
fn add_u256(a: U256, b: U256) -> Option<U256> {
    let Some(step) = add_u256_u128(a, b.lo) else {
        return None;
    };
    let Some(hi) = step.hi.checked_add(b.hi) else {
        return None;
    };
    Some(U256 { hi, lo: step.lo })
}

#[allow(clippy::question_mark)]
fn cmp_signed_acc256(a: SignedAcc256, b: SignedAcc256) -> Option<RatioOrdering> {
    let Some(lhs) = add_u256(a.pos, b.neg) else {
        return None;
    };
    let Some(rhs) = add_u256(b.pos, a.neg) else {
        return None;
    };
    Some(cmp_u256(lhs, rhs))
}

fn update_min_acc(
    initialized: bool,
    current_min: SignedAcc256,
    candidate: SignedAcc256,
) -> Result<SignedAcc256, DebtMaturityKernelError> {
    if initialized {
        let Some(ord) = cmp_signed_acc256(candidate, current_min) else {
            return Err(DebtMaturityKernelError::Overflow);
        };
        match ord {
            RatioOrdering::Less => Ok(candidate),
            RatioOrdering::Equal | RatioOrdering::Greater => Ok(current_min),
        }
    } else {
        Ok(candidate)
    }
}

fn step_maturity_horizon(
    acc: &MaturityAcc,
    h: KernelMaturityHorizon,
    idx: usize,
) -> Result<MaturityAcc, DebtMaturityKernelError> {
    let Some(debt_service) = h
        .scheduled_principal_maturing
        .checked_add(h.sinking_fund_payment)
    else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(total_principal) = acc
        .total_principal
        .checked_add(h.scheduled_principal_maturing)
    else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(total_sinking) = acc.total_sinking.checked_add(h.sinking_fund_payment) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(total_near_term) = acc.total_near_term.checked_add(debt_service) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(ocf_acc) = acc_add_i128(acc.ocf_acc, h.projected_operating_cash_after_capex) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(total_dividends) = acc.total_dividends.checked_add(h.scheduled_dividends) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(pre0) = acc_add_i128(acc.pre_div_cash_acc, h.projected_operating_cash_after_capex)
    else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(pre_neg) = add_u256_u128(pre0.neg, debt_service) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let pre_div_cash_acc = SignedAcc256 {
        pos: pre0.pos,
        neg: pre_neg,
    };
    let Some(post0) = acc_add_i128(
        acc.post_div_cash_acc,
        h.projected_operating_cash_after_capex,
    ) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(post_neg0) = add_u256_u128(post0.neg, debt_service) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(post_neg) = add_u256_u128(post_neg0, h.scheduled_dividends) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let post_div_cash_acc = SignedAcc256 {
        pos: post0.pos,
        neg: post_neg,
    };
    let min_pre_div = update_min_acc(acc.initialized, acc.min_pre_div, pre_div_cash_acc)?;
    let min_post_div = update_min_acc(acc.initialized, acc.min_post_div, post_div_cash_acc)?;
    let first_wall = match acc.first_wall {
        Some(existing) => Some(existing),
        None => match cmp_u256(pre_div_cash_acc.pos, pre_div_cash_acc.neg) {
            RatioOrdering::Less => Some(idx),
            RatioOrdering::Equal | RatioOrdering::Greater => None,
        },
    };
    Ok(MaturityAcc {
        total_principal,
        total_sinking,
        total_near_term,
        ocf_acc,
        total_dividends,
        pre_div_cash_acc,
        post_div_cash_acc,
        min_pre_div,
        min_post_div,
        first_wall,
        initialized: true,
    })
}

fn accumulate_maturity_horizons(
    opening_cash: u128,
    horizons: &[KernelMaturityHorizon],
) -> Result<MaturityAcc, DebtMaturityKernelError> {
    let Some(init_pos) = add_u256_u128(SignedAcc256::ZERO.pos, opening_cash) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let init_cash_acc = SignedAcc256 {
        pos: init_pos,
        neg: SignedAcc256::ZERO.neg,
    };
    let mut acc = MaturityAcc {
        total_principal: 0,
        total_sinking: 0,
        total_near_term: 0,
        ocf_acc: SignedAcc256::ZERO,
        total_dividends: 0,
        pre_div_cash_acc: init_cash_acc,
        post_div_cash_acc: init_cash_acc,
        min_pre_div: SignedAcc256::ZERO,
        min_post_div: SignedAcc256::ZERO,
        first_wall: None,
        initialized: false,
    };
    let mut idx = 0usize;
    while idx < horizons.len() {
        acc = step_maturity_horizon(&acc, horizons[idx], idx)?;
        idx += 1;
    }
    Ok(acc)
}

fn optional_ratio_u128(
    num: u128,
    den: u128,
) -> Result<Option<RationalU128>, DebtMaturityKernelError> {
    if den == 0 {
        return Ok(None);
    }
    let Ok(r) = reduce_rational_u128(num, den) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    Ok(Some(r))
}

fn finalize_maturity_audit(
    input: KernelDebtMaturityInput,
    horizon_count: usize,
    acc: &MaturityAcc,
) -> Result<KernelDebtMaturityAudit, DebtMaturityKernelError> {
    let Some(ca0) = input
        .opening_unrestricted_cash
        .checked_add(input.other_quick_current_assets)
    else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(ca1) = ca0.checked_add(input.inventory) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(total_current_assets) = ca1.checked_add(input.other_current_assets) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(cl0) = input
        .trade_current_liabilities
        .checked_add(input.short_term_bank_debt)
    else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(total_reported_current_liabilities) = cl0.checked_add(input.intercompany_current_debt)
    else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(augmented_current_liabilities) =
        total_reported_current_liabilities.checked_add(acc.total_near_term)
    else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(total_funded_debt) = acc
        .total_near_term
        .checked_add(input.beyond_horizon_funded_debt)
    else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(total_projected_operating_cash) = acc_to_i128(acc.ocf_acc) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(ending_cash_before_dividends) = acc_to_i128(acc.pre_div_cash_acc) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(ending_cash_after_dividends) = acc_to_i128(acc.post_div_cash_acc) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(min_cash_before_dividends) = acc_to_i128(acc.min_pre_div) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let Some(min_cash_after_dividends) = acc_to_i128(acc.min_post_div) else {
        return Err(DebtMaturityKernelError::Overflow);
    };
    let refinancing_required = min_cash_before_dividends < 0;
    let dividend_suspension_required = min_cash_after_dividends < 0;
    let peak_refinancing_shortfall = if min_cash_before_dividends < 0 {
        abs_i128_to_u128(min_cash_before_dividends)
    } else {
        0
    };
    let reported_current_ratio =
        optional_ratio_u128(total_current_assets, total_reported_current_liabilities)?;
    let maturity_adjusted_current_ratio =
        optional_ratio_u128(total_current_assets, augmented_current_liabilities)?;
    let bank_debt_share_of_current_liabilities = optional_ratio_u128(
        input.short_term_bank_debt,
        total_reported_current_liabilities,
    )?;
    let near_term_maturity_concentration =
        optional_ratio_u128(acc.total_near_term, total_funded_debt)?;
    Ok(KernelDebtMaturityAudit {
        horizon_count,
        total_current_assets,
        total_reported_current_liabilities,
        total_principal_maturing: acc.total_principal,
        total_sinking_fund_payments: acc.total_sinking,
        total_near_term_maturities: acc.total_near_term,
        augmented_current_liabilities,
        total_funded_debt,
        total_projected_operating_cash,
        total_scheduled_dividends: acc.total_dividends,
        ending_cash_before_dividends,
        ending_cash_after_dividends,
        min_cash_before_dividends,
        min_cash_after_dividends,
        first_refinancing_wall_horizon: acc.first_wall,
        refinancing_required,
        dividend_suspension_required,
        dividend_suspension_cures_shortfall: !refinancing_required && dividend_suspension_required,
        peak_refinancing_shortfall,
        reported_current_ratio,
        maturity_adjusted_current_ratio,
        bank_debt_share_of_current_liabilities,
        near_term_maturity_concentration,
    })
}

/// Evaluates Ch. 45 near-term debt maturity walls, Stokely Brothers augmented
/// current ratios, bank-debt concentration, and multi-horizon refinancing
/// solvency across `1..=MAX_MATURITY_HORIZONS` horizons.
pub fn evaluate_debt_maturity_wall(
    input: KernelDebtMaturityInput,
    horizons: &[KernelMaturityHorizon],
) -> Result<KernelDebtMaturityAudit, DebtMaturityKernelError> {
    if horizons.is_empty() {
        return Err(DebtMaturityKernelError::EmptyHorizons);
    }
    if horizons.len() > MAX_MATURITY_HORIZONS {
        return Err(DebtMaturityKernelError::TooManyHorizons);
    }
    let acc = accumulate_maturity_horizons(input.opening_unrestricted_cash, horizons)?;
    finalize_maturity_audit(input, horizons.len(), &acc)
}
