//! Sinking-fund sufficiency for senior issues backed by wasting assets or
//! expiring leases (Graham and Dodd, *Security Analysis*, Ch. 19-20, pp.
//! 249-251: Iron Steamboat Co. General 4s due 1932, Federal Mining & Smelting
//! Co. Preferred, and Tobacco Products Corp. 6.5s due 2022).

use crate::antidilution::RationalU128;
use crate::wide::{
    RatioOrdering, U256, add_u256_u128, cmp_u256, mul_u128_wide, reduce_u256_over_u128,
};

/// Maximum number of reporting periods admitted in one wasting-asset
/// sinking-fund sufficiency audit.
pub const MAX_WASTING_SF_PERIODS: usize = 32;

/// Opening contract parameters for a senior issue backed by a wasting asset or
/// expiring lease.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWastingSinkingFundInput {
    /// Opening principal (or liquidation par) of the senior bond or preferred
    /// issue (`> 0`).
    pub senior_principal_opening: u128,
    /// Opening carrying or realizable value of the wasting asset or lease.
    pub asset_opening_value: u128,
    /// Expected terminal salvage or residual value upon full asset expiration
    /// (`<= asset_opening_value`).
    pub terminal_salvage_value: u128,
    /// Total remaining useful life of the asset or lease in periods
    /// (`>= periods.len()`).
    pub total_useful_life_periods: u128,
}

/// One period of asset decay, senior sinking-fund retirement, and junior common
/// dividend distribution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWastingSinkingFundPeriod {
    /// Physical depletion, vessel depreciation, or lease-value exhaustion
    /// incurred in this period.
    pub depletion_or_decay: u128,
    /// Senior principal retired at par through the sinking fund in this period.
    pub scheduled_sinking_fund_retirement: u128,
    /// Cash dividends distributed to junior common stockholders in this period.
    pub common_dividends_paid: u128,
    /// Operating cash earnings after senior interest/preferred dividends
    /// available for sinking-fund retirement or common dividends.
    pub net_cash_available: u128,
}

/// Evaluated wasting-asset sinking-fund sufficiency audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct KernelWastingSinkingFundAudit {
    /// Number of periods evaluated (`1..=MAX_WASTING_SF_PERIODS`).
    pub period_count: usize,
    /// Total wasting decay over the full useful life (`asset_opening_value - terminal_salvage_value`).
    pub total_wasting_decay: u128,
    /// Cumulative asset decay incurred across the evaluated periods.
    pub cumulative_decay: u128,
    /// Remaining asset value at the end of the evaluated periods
    /// (`asset_opening_value - cumulative_decay >= terminal_salvage_value`).
    pub ending_asset_value: u128,
    /// Cumulative senior principal retired across the evaluated periods.
    pub cumulative_sinking_fund_retirement: u128,
    /// Remaining senior principal at the end of the evaluated periods
    /// (`senior_principal_opening - cumulative_sinking_fund_retirement`).
    pub ending_senior_principal: u128,
    /// Cumulative cash dividends distributed to junior common stockholders.
    pub cumulative_common_dividends: u128,
    /// Cumulative operating cash available for sinking-fund retirement or
    /// common dividends.
    pub cumulative_cash_available: u128,
    /// Opening senior principal not backed by terminal salvage
    /// (`max(0, senior_principal_opening - terminal_salvage_value)`).
    pub unprotected_principal_at_salvage: u128,
    /// Ending senior principal still exposed above terminal salvage
    /// (`max(0, ending_senior_principal - terminal_salvage_value)`).
    pub ending_principal_deficiency_vs_salvage: u128,
    /// Ending senior principal uncovered by remaining asset value
    /// (`max(0, ending_senior_principal - ending_asset_value)`).
    pub ending_principal_deficiency_vs_asset: u128,
    /// Ending asset coverage of remaining senior principal (`None` iff fully retired).
    pub ending_asset_coverage: Option<RationalU128>,
    /// Terminal salvage coverage of remaining senior principal (`None` iff fully retired).
    pub terminal_salvage_coverage: Option<RationalU128>,
    /// Required average per-period sinking-fund retirement over the full useful
    /// life to leave zero principal exposed above salvage at expiration.
    pub required_average_annual_sinking_fund: RationalU128,
    /// Actual average per-period sinking-fund retirement across the evaluated
    /// periods.
    pub actual_average_sinking_fund: RationalU128,
    /// Ratio of actual sinking-fund pace to required full-life pace (`None` iff
    /// `unprotected_principal_at_salvage == 0`).
    pub sinking_fund_pace_ratio: Option<RationalU128>,
    /// Portion of remaining terminal principal deficiency that could have been
    /// eliminated by redirecting junior common dividends to senior retirement
    /// (`min(cumulative_common_dividends, ending_principal_deficiency_vs_salvage)`).
    pub divertible_common_dividends_for_retirement: u128,
    /// Pro-forma ending senior principal had cumulative common dividends been
    /// redirected to par retirement (`ending_senior_principal - min(cumulative_common_dividends, ending_senior_principal)`).
    pub pro_forma_ending_principal_if_dividends_redirected: u128,
    /// Cumulative cash shortfall where sinking-fund retirements plus common
    /// dividends exceeded operating cash available.
    pub cumulative_cash_shortfall: u128,
    /// True iff `ending_asset_value < ending_senior_principal`.
    pub senior_undercollateralized_at_end: bool,
    /// True iff `unprotected_principal_at_salvage > 0` and actual retirement
    /// pace trails the required full-life expiration pace.
    pub sinking_fund_behind_expiration_pace: bool,
    /// True iff positive remaining senior principal could have been retired in
    /// full (`pro_forma_ending_principal_if_dividends_redirected == 0`) out of
    /// cumulative junior common dividends alone (Iron Steamboat 1902-1932 verdict).
    pub iron_steamboat_full_retirement_forgone: bool,
    /// True iff any period paid junior common dividends while post-retirement
    /// senior principal in that period still exceeded `terminal_salvage_value`
    /// (Federal Mining & Smelting 1926 premature-distribution criterion).
    pub federal_mining_premature_common_dividend_detected: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_wasting_asset_sinking_fund`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WastingSinkingFundKernelError {
    /// Opening senior principal was zero.
    ZeroOpeningSeniorPrincipal,
    /// No periods were supplied.
    EmptyPeriods,
    /// More than [`MAX_WASTING_SF_PERIODS`] periods were supplied.
    TooManyPeriods,
    /// Terminal salvage value exceeded opening asset value.
    SalvageExceedsOpeningAsset,
    /// Evaluated period count exceeded total useful life of the asset or lease.
    PeriodsExceedUsefulLife,
    /// Cumulative asset decay exceeded `asset_opening_value - terminal_salvage_value`
    /// at the given 0-based period index.
    AssetOverDepleted(usize),
    /// Cumulative sinking-fund retirement exceeded `senior_principal_opening`
    /// at the given 0-based period index.
    PrincipalOverRetired(usize),
    /// Checked intermediate arithmetic overflowed.
    Overflow,
}

fn u256_of_u128(value: u128) -> U256 {
    U256 { hi: 0, lo: value }
}

fn validate_decay_and_retirement(
    total_wasting_decay: u128,
    senior_principal_opening: u128,
    terminal_salvage_value: u128,
    periods: &[KernelWastingSinkingFundPeriod],
) -> Result<(u128, u128, bool), WastingSinkingFundKernelError> {
    let decay_cap = u256_of_u128(total_wasting_decay);
    let ret_cap = u256_of_u128(senior_principal_opening);
    let mut cum_decay = U256 { hi: 0, lo: 0 };
    let mut cum_ret = U256 { hi: 0, lo: 0 };
    let mut premature_common_div = false;
    let mut idx: usize = 0;

    while idx < periods.len() {
        let p = periods[idx];
        let Some(next_decay) = add_u256_u128(cum_decay, p.depletion_or_decay) else {
            return Err(WastingSinkingFundKernelError::Overflow);
        };
        match cmp_u256(next_decay, decay_cap) {
            RatioOrdering::Greater => {
                return Err(WastingSinkingFundKernelError::AssetOverDepleted(idx));
            }
            RatioOrdering::Less | RatioOrdering::Equal => {}
        }

        let Some(next_ret) = add_u256_u128(cum_ret, p.scheduled_sinking_fund_retirement) else {
            return Err(WastingSinkingFundKernelError::Overflow);
        };
        match cmp_u256(next_ret, ret_cap) {
            RatioOrdering::Greater => {
                return Err(WastingSinkingFundKernelError::PrincipalOverRetired(idx));
            }
            RatioOrdering::Less | RatioOrdering::Equal => {}
        }

        let remaining_after_period = senior_principal_opening - next_ret.lo;
        if remaining_after_period > terminal_salvage_value && p.common_dividends_paid > 0 {
            premature_common_div = true;
        }

        cum_decay = next_decay;
        cum_ret = next_ret;
        idx += 1;
    }

    Ok((cum_decay.lo, cum_ret.lo, premature_common_div))
}

fn sum_common_dividends_and_cash(
    periods: &[KernelWastingSinkingFundPeriod],
) -> Result<(u128, u128), WastingSinkingFundKernelError> {
    let mut cum_common: u128 = 0;
    let mut cum_cash: u128 = 0;
    let mut idx: usize = 0;
    while idx < periods.len() {
        let p = periods[idx];
        let Some(next_common) = cum_common.checked_add(p.common_dividends_paid) else {
            return Err(WastingSinkingFundKernelError::Overflow);
        };
        let Some(next_cash) = cum_cash.checked_add(p.net_cash_available) else {
            return Err(WastingSinkingFundKernelError::Overflow);
        };
        cum_common = next_common;
        cum_cash = next_cash;
        idx += 1;
    }
    Ok((cum_common, cum_cash))
}

fn reduce_u128_over_u128(
    num: u128,
    den: u128,
) -> Result<RationalU128, WastingSinkingFundKernelError> {
    let Some((rnum, rden)) = reduce_u256_over_u128(u256_of_u128(num), den) else {
        return Err(WastingSinkingFundKernelError::Overflow);
    };
    Ok(RationalU128 {
        num: rnum,
        den: rden,
    })
}

/// Evaluate Graham and Dodd's Ch. 19-20 wasting-asset / expiring-lease
/// sinking-fund sufficiency audit across `1..=MAX_WASTING_SF_PERIODS` periods.
#[allow(
    clippy::implicit_saturating_sub,
    clippy::question_mark,
    clippy::too_many_lines
)]
pub fn evaluate_wasting_asset_sinking_fund(
    input: KernelWastingSinkingFundInput,
    periods: &[KernelWastingSinkingFundPeriod],
) -> Result<KernelWastingSinkingFundAudit, WastingSinkingFundKernelError> {
    if input.senior_principal_opening == 0 {
        return Err(WastingSinkingFundKernelError::ZeroOpeningSeniorPrincipal);
    }
    if periods.is_empty() {
        return Err(WastingSinkingFundKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_WASTING_SF_PERIODS {
        return Err(WastingSinkingFundKernelError::TooManyPeriods);
    }
    if input.terminal_salvage_value > input.asset_opening_value {
        return Err(WastingSinkingFundKernelError::SalvageExceedsOpeningAsset);
    }
    let period_count_u128 = periods.len() as u128;
    if input.total_useful_life_periods < period_count_u128 {
        return Err(WastingSinkingFundKernelError::PeriodsExceedUsefulLife);
    }

    let total_wasting_decay = input.asset_opening_value - input.terminal_salvage_value;
    let (
        cumulative_decay,
        cumulative_sinking_fund_retirement,
        federal_mining_premature_common_dividend_detected,
    ) = match validate_decay_and_retirement(
        total_wasting_decay,
        input.senior_principal_opening,
        input.terminal_salvage_value,
        periods,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let (cumulative_common_dividends, cumulative_cash_available) =
        match sum_common_dividends_and_cash(periods) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let ending_asset_value = input.asset_opening_value - cumulative_decay;
    let ending_senior_principal =
        input.senior_principal_opening - cumulative_sinking_fund_retirement;

    let unprotected_principal_at_salvage =
        if input.senior_principal_opening > input.terminal_salvage_value {
            input.senior_principal_opening - input.terminal_salvage_value
        } else {
            0
        };
    let ending_principal_deficiency_vs_salvage =
        if ending_senior_principal > input.terminal_salvage_value {
            ending_senior_principal - input.terminal_salvage_value
        } else {
            0
        };
    let ending_principal_deficiency_vs_asset = if ending_senior_principal > ending_asset_value {
        ending_senior_principal - ending_asset_value
    } else {
        0
    };

    let (ending_asset_coverage, terminal_salvage_coverage) = if ending_senior_principal == 0 {
        (None, None)
    } else {
        let asset_cov = match reduce_u128_over_u128(ending_asset_value, ending_senior_principal) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let salvage_cov =
            match reduce_u128_over_u128(input.terminal_salvage_value, ending_senior_principal) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
        (Some(asset_cov), Some(salvage_cov))
    };

    let required_average_annual_sinking_fund = match reduce_u128_over_u128(
        unprotected_principal_at_salvage,
        input.total_useful_life_periods,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let actual_average_sinking_fund =
        match reduce_u128_over_u128(cumulative_sinking_fund_retirement, period_count_u128) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let (sinking_fund_pace_ratio, sinking_fund_behind_expiration_pace) =
        if unprotected_principal_at_salvage == 0 {
            (None, false)
        } else {
            let pace_num = mul_u128_wide(
                cumulative_sinking_fund_retirement,
                input.total_useful_life_periods,
            );
            let Some(pace_den) = unprotected_principal_at_salvage.checked_mul(period_count_u128)
            else {
                return Err(WastingSinkingFundKernelError::Overflow);
            };
            let Some((rnum, rden)) = reduce_u256_over_u128(pace_num, pace_den) else {
                return Err(WastingSinkingFundKernelError::Overflow);
            };
            let behind = match cmp_u256(pace_num, u256_of_u128(pace_den)) {
                RatioOrdering::Less => true,
                RatioOrdering::Equal | RatioOrdering::Greater => false,
            };
            (
                Some(RationalU128 {
                    num: rnum,
                    den: rden,
                }),
                behind,
            )
        };

    let divertible_common_dividends_for_retirement =
        if cumulative_common_dividends < ending_principal_deficiency_vs_salvage {
            cumulative_common_dividends
        } else {
            ending_principal_deficiency_vs_salvage
        };
    let pro_forma_ending_principal_if_dividends_redirected =
        if cumulative_common_dividends < ending_senior_principal {
            ending_senior_principal - cumulative_common_dividends
        } else {
            0
        };

    let Some(total_cash_outflow) =
        cumulative_sinking_fund_retirement.checked_add(cumulative_common_dividends)
    else {
        return Err(WastingSinkingFundKernelError::Overflow);
    };
    let cumulative_cash_shortfall = if total_cash_outflow > cumulative_cash_available {
        total_cash_outflow - cumulative_cash_available
    } else {
        0
    };

    let senior_undercollateralized_at_end = ending_asset_value < ending_senior_principal;
    let iron_steamboat_full_retirement_forgone =
        ending_senior_principal > 0 && cumulative_common_dividends >= ending_senior_principal;

    Ok(KernelWastingSinkingFundAudit {
        period_count: periods.len(),
        total_wasting_decay,
        cumulative_decay,
        ending_asset_value,
        cumulative_sinking_fund_retirement,
        ending_senior_principal,
        cumulative_common_dividends,
        cumulative_cash_available,
        unprotected_principal_at_salvage,
        ending_principal_deficiency_vs_salvage,
        ending_principal_deficiency_vs_asset,
        ending_asset_coverage,
        terminal_salvage_coverage,
        required_average_annual_sinking_fund,
        actual_average_sinking_fund,
        sinking_fund_pace_ratio,
        divertible_common_dividends_for_retirement,
        pro_forma_ending_principal_if_dividends_redirected,
        cumulative_cash_shortfall,
        senior_undercollateralized_at_end,
        sinking_fund_behind_expiration_pace,
        iron_steamboat_full_retirement_forgone,
        federal_mining_premature_common_dividend_detected,
    })
}
