//! Trailing-twelve-month (TTM) interim alignment, seasonality distortion, and
//! Form III comparative margin/turnover decomposition (Graham and Dodd,
//! *Security Analysis*, Ch. 49, pp. 654-667: Pennsylvania Railroad 12 months
//! ended June 1939, Continental Steel vs. Granite City Steel).
//!
//! Strictly price-free of market quotes: capitalization denominators are book
//! capitalization figures (`total_book_capitalization`) rather than market
//! capitalizations.

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256,
    add_u256_u128, checked_sub_u128_to_i128, cmp_u256, mul_u128_wide, reduce_signed_u256_over_u128,
    reduce_u256_over_u128, sub_u256,
};

/// Prior full fiscal year, prior year-to-date, and current year-to-date income
/// account triplets plus book-capitalization denominators (common-scale
/// integer units).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelTtmAlignmentInput {
    /// Prior full fiscal year gross sales (non-negative).
    pub fy_prev_sales: u128,
    /// Prior year-to-date gross sales (`<= fy_prev_sales`).
    pub ytd_prev_sales: u128,
    /// Current year-to-date gross sales (non-negative).
    pub ytd_curr_sales: u128,
    /// Prior full fiscal year depreciation (non-negative).
    pub fy_prev_depreciation: u128,
    /// Prior year-to-date depreciation (`<= fy_prev_depreciation`).
    pub ytd_prev_depreciation: u128,
    /// Current year-to-date depreciation (non-negative).
    pub ytd_curr_depreciation: u128,
    /// Prior full fiscal year net available for fixed charges (signed EBIT).
    pub fy_prev_ebit: i128,
    /// Prior year-to-date net available for fixed charges (signed EBIT).
    pub ytd_prev_ebit: i128,
    /// Current year-to-date net available for fixed charges (signed EBIT).
    pub ytd_curr_ebit: i128,
    /// Prior full fiscal year fixed interest/lease charges (non-negative).
    pub fy_prev_fixed_charges: u128,
    /// Prior year-to-date fixed charges (`<= fy_prev_fixed_charges`).
    pub ytd_prev_fixed_charges: u128,
    /// Current year-to-date fixed charges (non-negative).
    pub ytd_curr_fixed_charges: u128,
    /// Prior full fiscal year preferred dividend requirements (non-negative).
    pub fy_prev_preferred_dividends: u128,
    /// Prior year-to-date preferred dividend requirements (`<= fy_prev_preferred_dividends`).
    pub ytd_prev_preferred_dividends: u128,
    /// Current year-to-date preferred dividend requirements (non-negative).
    pub ytd_curr_preferred_dividends: u128,
    /// Numerator of interim reporting fraction (e.g., `6` for 6-month interim;
    /// requires `0 < interim_fraction_num < interim_fraction_den`).
    pub interim_fraction_num: u128,
    /// Denominator of interim reporting fraction (e.g., `12`).
    pub interim_fraction_den: u128,
    /// Book total capitalization (debt + preferred + common book equity; strictly positive).
    pub total_book_capitalization: u128,
    /// Common shares outstanding (strictly positive).
    pub common_shares: u128,
}

/// Exact Ch. 49 trailing-twelve-month alignment and comparative Form III audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelTtmAlignmentAudit {
    /// Trailing stub gross sales (`fy_prev_sales - ytd_prev_sales`).
    pub trailing_stub_sales: u128,
    /// Trailing stub depreciation (`fy_prev_depreciation - ytd_prev_depreciation`).
    pub trailing_stub_depreciation: u128,
    /// Trailing stub net available for charges (`fy_prev_ebit - ytd_prev_ebit`).
    pub trailing_stub_ebit: i128,
    /// Trailing stub fixed charges (`fy_prev_fixed_charges - ytd_prev_fixed_charges`).
    pub trailing_stub_fixed_charges: u128,
    /// Trailing stub preferred dividends (`fy_prev_preferred_dividends - ytd_prev_preferred_dividends`).
    pub trailing_stub_preferred_dividends: u128,
    /// Year-over-year interim sales change (`ytd_curr_sales - ytd_prev_sales`).
    pub yoy_interim_sales_delta: i128,
    /// Year-over-year interim EBIT change (`ytd_curr_ebit - ytd_prev_ebit`).
    pub yoy_interim_ebit_delta: i128,
    /// Aligned trailing-twelve-month gross sales.
    pub ttm_sales: u128,
    /// Aligned trailing-twelve-month depreciation.
    pub ttm_depreciation: u128,
    /// Aligned trailing-twelve-month EBIT (net available for charges).
    pub ttm_ebit: i128,
    /// Aligned trailing-twelve-month fixed charges.
    pub ttm_fixed_charges: u128,
    /// Aligned trailing-twelve-month preferred dividends.
    pub ttm_preferred_dividends: u128,
    /// Aligned trailing-twelve-month balance for common
    /// (`ttm_ebit - ttm_fixed_charges - ttm_preferred_dividends`).
    pub ttm_common_balance: i128,
    /// Naive annualized current-interim sales (`ytd_curr_sales * den / num`).
    pub naive_annualized_sales: RationalU128,
    /// Naive annualized current-interim EBIT (`ytd_curr_ebit * den / num`).
    pub naive_annualized_ebit: RationalI128,
    /// Seasonality sales distortion (`naive_annualized_sales - ttm_sales`).
    pub seasonality_sales_distortion: RationalI128,
    /// Seasonality EBIT distortion (`naive_annualized_ebit - ttm_ebit`).
    pub seasonality_ebit_distortion: RationalI128,
    /// TTM operating margin (`ttm_ebit / ttm_sales`, `None` if `ttm_sales == 0`).
    pub ttm_operating_margin: Option<RationalI128>,
    /// TTM book capital turnover (`ttm_sales / total_book_capitalization`).
    pub ttm_capital_turnover: RationalU128,
    /// TTM return on total book capitalization (`ttm_ebit / total_book_capitalization`).
    pub ttm_return_on_capital: RationalI128,
    /// TTM depreciation-to-sales ratio (`ttm_depreciation / ttm_sales`, `None` if `ttm_sales == 0`).
    pub ttm_depreciation_to_sales: Option<RationalU128>,
    /// TTM bond-interest coverage (`ttm_ebit / ttm_fixed_charges`, `None` if `ttm_fixed_charges == 0`).
    pub ttm_interest_coverage: Option<RationalI128>,
    /// TTM overall-basis senior coverage (`ttm_ebit / (ttm_fixed_charges + ttm_preferred_dividends)`,
    /// `None` if combined senior charges are zero).
    pub ttm_overall_senior_coverage: Option<RationalI128>,
    /// TTM common earnings per share (`ttm_common_balance / common_shares`).
    pub ttm_common_eps: RationalI128,
}

/// Rejection reasons for [`evaluate_ttm_alignment`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TtmAlignmentKernelError {
    ZeroTotalCapital,
    ZeroCommonShares,
    InvalidInterimFraction,
    InterimExceedsFullYear,
    Overflow,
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

#[allow(clippy::question_mark)]
fn sub_i128_exact(a: i128, b: i128) -> Option<i128> {
    let mut acc = SignedAcc256::ZERO;
    let Some(a1) = acc_add_i128(acc, a) else {
        return None;
    };
    acc = a1;
    let b_mag = abs_i128_to_u128(b);
    if b >= 0 {
        let Some(new_neg) = add_u256_u128(acc.neg, b_mag) else {
            return None;
        };
        acc.neg = new_neg;
    } else {
        let Some(new_pos) = add_u256_u128(acc.pos, b_mag) else {
            return None;
        };
        acc.pos = new_pos;
    }
    acc_to_i128(acc)
}

#[allow(clippy::question_mark)]
fn add_signed_acc_diff(lhs: SignedAcc256, rhs: SignedAcc256) -> Option<(U256, U256)> {
    let Some(pos) = add_u256(lhs.pos, rhs.neg) else {
        return None;
    };
    let Some(neg) = add_u256(lhs.neg, rhs.pos) else {
        return None;
    };
    Some((pos, neg))
}

struct TtmFlowTotals {
    trailing_stub_sales: u128,
    trailing_stub_depreciation: u128,
    trailing_stub_ebit: i128,
    trailing_stub_fixed_charges: u128,
    trailing_stub_preferred_dividends: u128,
    yoy_interim_sales_delta: i128,
    yoy_interim_ebit_delta: i128,
    ttm_sales: u128,
    ttm_depreciation: u128,
    ttm_ebit: i128,
    ttm_fixed_charges: u128,
    ttm_preferred_dividends: u128,
    ttm_common_balance: i128,
    total_senior_charges: u128,
}

#[allow(clippy::question_mark)]
fn compute_ttm_flow_totals(input: &KernelTtmAlignmentInput) -> Option<TtmFlowTotals> {
    let trailing_stub_sales = input.fy_prev_sales - input.ytd_prev_sales;
    let trailing_stub_depreciation = input.fy_prev_depreciation - input.ytd_prev_depreciation;
    let trailing_stub_fixed_charges = input.fy_prev_fixed_charges - input.ytd_prev_fixed_charges;
    let trailing_stub_preferred_dividends =
        input.fy_prev_preferred_dividends - input.ytd_prev_preferred_dividends;
    let Some(trailing_stub_ebit) = sub_i128_exact(input.fy_prev_ebit, input.ytd_prev_ebit) else {
        return None;
    };
    let Some(yoy_interim_sales_delta) =
        checked_sub_u128_to_i128(input.ytd_curr_sales, input.ytd_prev_sales)
    else {
        return None;
    };
    let Some(yoy_interim_ebit_delta) = sub_i128_exact(input.ytd_curr_ebit, input.ytd_prev_ebit)
    else {
        return None;
    };
    let Some(ttm_sales) = trailing_stub_sales.checked_add(input.ytd_curr_sales) else {
        return None;
    };
    let Some(ttm_depreciation) =
        trailing_stub_depreciation.checked_add(input.ytd_curr_depreciation)
    else {
        return None;
    };
    let Some(ttm_fixed_charges) =
        trailing_stub_fixed_charges.checked_add(input.ytd_curr_fixed_charges)
    else {
        return None;
    };
    let Some(ttm_preferred_dividends) =
        trailing_stub_preferred_dividends.checked_add(input.ytd_curr_preferred_dividends)
    else {
        return None;
    };
    let Some(total_senior_charges) = ttm_fixed_charges.checked_add(ttm_preferred_dividends) else {
        return None;
    };
    let Some(ebit_acc1) = acc_add_i128(SignedAcc256::ZERO, trailing_stub_ebit) else {
        return None;
    };
    let Some(ebit_acc2) = acc_add_i128(ebit_acc1, input.ytd_curr_ebit) else {
        return None;
    };
    let Some(ttm_ebit) = acc_to_i128(ebit_acc2) else {
        return None;
    };
    let Some(cb_neg) = add_u256_u128(ebit_acc2.neg, total_senior_charges) else {
        return None;
    };
    let Some(ttm_common_balance) = acc_to_i128(SignedAcc256 {
        pos: ebit_acc2.pos,
        neg: cb_neg,
    }) else {
        return None;
    };
    Some(TtmFlowTotals {
        trailing_stub_sales,
        trailing_stub_depreciation,
        trailing_stub_ebit,
        trailing_stub_fixed_charges,
        trailing_stub_preferred_dividends,
        yoy_interim_sales_delta,
        yoy_interim_ebit_delta,
        ttm_sales,
        ttm_depreciation,
        ttm_ebit,
        ttm_fixed_charges,
        ttm_preferred_dividends,
        ttm_common_balance,
        total_senior_charges,
    })
}

struct SeasonalityOutputs {
    naive_annualized_sales: RationalU128,
    naive_annualized_ebit: RationalI128,
    seasonality_sales_distortion: RationalI128,
    seasonality_ebit_distortion: RationalI128,
}

#[allow(clippy::question_mark)]
fn compute_seasonality_outputs(
    input: &KernelTtmAlignmentInput,
    ttm_sales: u128,
    ttm_ebit: i128,
) -> Option<SeasonalityOutputs> {
    let num = input.interim_fraction_num;
    let den = input.interim_fraction_den;
    let naive_sales_wide = mul_u128_wide(input.ytd_curr_sales, den);
    let Some((sales_ann_num, sales_ann_den)) = reduce_u256_over_u128(naive_sales_wide, num) else {
        return None;
    };
    let naive_annualized_sales = RationalU128 {
        num: sales_ann_num,
        den: sales_ann_den,
    };
    let ttm_sales_scaled = mul_u128_wide(ttm_sales, num);
    let Some((sales_dist_num, sales_dist_den)) =
        reduce_signed_u256_over_u128(naive_sales_wide, ttm_sales_scaled, num)
    else {
        return None;
    };
    let seasonality_sales_distortion = RationalI128 {
        num: sales_dist_num,
        den: sales_dist_den,
    };

    let naive_ebit_acc = scale_i128_acc(input.ytd_curr_ebit, den);
    let Some((ebit_ann_num, ebit_ann_den)) =
        reduce_signed_u256_over_u128(naive_ebit_acc.pos, naive_ebit_acc.neg, num)
    else {
        return None;
    };
    let naive_annualized_ebit = RationalI128 {
        num: ebit_ann_num,
        den: ebit_ann_den,
    };
    let ttm_ebit_acc = scale_i128_acc(ttm_ebit, num);
    let Some((ed_pos, ed_neg)) = add_signed_acc_diff(naive_ebit_acc, ttm_ebit_acc) else {
        return None;
    };
    let (ed_pos_c, ed_neg_c) = match cmp_u256(ed_pos, ed_neg) {
        RatioOrdering::Equal => (U256 { hi: 0, lo: 0 }, U256 { hi: 0, lo: 0 }),
        RatioOrdering::Greater => {
            let Some(d) = sub_u256(ed_pos, ed_neg) else {
                return None;
            };
            (d, U256 { hi: 0, lo: 0 })
        }
        RatioOrdering::Less => {
            let Some(d) = sub_u256(ed_neg, ed_pos) else {
                return None;
            };
            (U256 { hi: 0, lo: 0 }, d)
        }
    };
    let Some((ebit_dist_num, ebit_dist_den)) =
        reduce_signed_u256_over_u128(ed_pos_c, ed_neg_c, num)
    else {
        return None;
    };
    let seasonality_ebit_distortion = RationalI128 {
        num: ebit_dist_num,
        den: ebit_dist_den,
    };
    Some(SeasonalityOutputs {
        naive_annualized_sales,
        naive_annualized_ebit,
        seasonality_sales_distortion,
        seasonality_ebit_distortion,
    })
}

/// Evaluate Ch. 49 trailing-twelve-month interim alignment, seasonality
/// distortion, `DuPont` margin/turnover factorization, and senior coverage.
#[allow(clippy::question_mark)]
pub fn evaluate_ttm_alignment(
    input: &KernelTtmAlignmentInput,
) -> Result<KernelTtmAlignmentAudit, TtmAlignmentKernelError> {
    if input.total_book_capitalization == 0 {
        return Err(TtmAlignmentKernelError::ZeroTotalCapital);
    }
    if input.common_shares == 0 {
        return Err(TtmAlignmentKernelError::ZeroCommonShares);
    }
    if input.interim_fraction_num == 0 || input.interim_fraction_num >= input.interim_fraction_den {
        return Err(TtmAlignmentKernelError::InvalidInterimFraction);
    }
    if input.ytd_prev_sales > input.fy_prev_sales
        || input.ytd_prev_depreciation > input.fy_prev_depreciation
        || input.ytd_prev_fixed_charges > input.fy_prev_fixed_charges
        || input.ytd_prev_preferred_dividends > input.fy_prev_preferred_dividends
    {
        return Err(TtmAlignmentKernelError::InterimExceedsFullYear);
    }

    let Some(flows) = compute_ttm_flow_totals(input) else {
        return Err(TtmAlignmentKernelError::Overflow);
    };
    let Some(seasonality) = compute_seasonality_outputs(input, flows.ttm_sales, flows.ttm_ebit)
    else {
        return Err(TtmAlignmentKernelError::Overflow);
    };

    let ttm_operating_margin = if flows.ttm_sales > 0 {
        let Ok(m) = reduce_rational_i128(flows.ttm_ebit, flows.ttm_sales) else {
            return Err(TtmAlignmentKernelError::Overflow);
        };
        Some(m)
    } else {
        None
    };
    let Ok(ttm_capital_turnover) =
        reduce_rational_u128(flows.ttm_sales, input.total_book_capitalization)
    else {
        return Err(TtmAlignmentKernelError::Overflow);
    };
    let Ok(ttm_return_on_capital) =
        reduce_rational_i128(flows.ttm_ebit, input.total_book_capitalization)
    else {
        return Err(TtmAlignmentKernelError::Overflow);
    };
    let ttm_depreciation_to_sales = if flows.ttm_sales > 0 {
        let Ok(r) = reduce_rational_u128(flows.ttm_depreciation, flows.ttm_sales) else {
            return Err(TtmAlignmentKernelError::Overflow);
        };
        Some(r)
    } else {
        None
    };
    let ttm_interest_coverage = if flows.ttm_fixed_charges > 0 {
        let Ok(c) = reduce_rational_i128(flows.ttm_ebit, flows.ttm_fixed_charges) else {
            return Err(TtmAlignmentKernelError::Overflow);
        };
        Some(c)
    } else {
        None
    };
    let ttm_overall_senior_coverage = if flows.total_senior_charges > 0 {
        let Ok(c) = reduce_rational_i128(flows.ttm_ebit, flows.total_senior_charges) else {
            return Err(TtmAlignmentKernelError::Overflow);
        };
        Some(c)
    } else {
        None
    };
    let Ok(ttm_common_eps) = reduce_rational_i128(flows.ttm_common_balance, input.common_shares)
    else {
        return Err(TtmAlignmentKernelError::Overflow);
    };

    Ok(KernelTtmAlignmentAudit {
        trailing_stub_sales: flows.trailing_stub_sales,
        trailing_stub_depreciation: flows.trailing_stub_depreciation,
        trailing_stub_ebit: flows.trailing_stub_ebit,
        trailing_stub_fixed_charges: flows.trailing_stub_fixed_charges,
        trailing_stub_preferred_dividends: flows.trailing_stub_preferred_dividends,
        yoy_interim_sales_delta: flows.yoy_interim_sales_delta,
        yoy_interim_ebit_delta: flows.yoy_interim_ebit_delta,
        ttm_sales: flows.ttm_sales,
        ttm_depreciation: flows.ttm_depreciation,
        ttm_ebit: flows.ttm_ebit,
        ttm_fixed_charges: flows.ttm_fixed_charges,
        ttm_preferred_dividends: flows.ttm_preferred_dividends,
        ttm_common_balance: flows.ttm_common_balance,
        naive_annualized_sales: seasonality.naive_annualized_sales,
        naive_annualized_ebit: seasonality.naive_annualized_ebit,
        seasonality_sales_distortion: seasonality.seasonality_sales_distortion,
        seasonality_ebit_distortion: seasonality.seasonality_ebit_distortion,
        ttm_operating_margin,
        ttm_capital_turnover,
        ttm_return_on_capital,
        ttm_depreciation_to_sales,
        ttm_interest_coverage,
        ttm_overall_senior_coverage,
        ttm_common_eps,
    })
}
