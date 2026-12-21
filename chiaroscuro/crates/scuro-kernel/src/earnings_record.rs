//! Multi-year earning-power record, modal stability vs. dispersion,
//! peak-to-trough earnings drawdown, and deficit incidence (Graham and Dodd,
//! *Security Analysis*, Ch. 37, pp. 472-481: S. H. Kress vs. Hudson Motors
//! and J. I. Case, Continental Baking vs. American Laundry Machinery, and the
//! qualitative deficit rule).

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256,
    cmp_u256, div_rem_u256_by_u128, gcd_u256_u128, mul_u128_wide, negative_i128_magnitude,
    non_negative_i128_to_u128, reduce_signed_u256_over_u128, reduce_u256_over_u128, sub_u256,
};

/// Maximum number of chronological periods in one earning-power record audit.
pub const MAX_EARNINGS_RECORD_PERIODS: usize = 32;

/// One chronological earnings observation (total adjusted net income or
/// split-adjusted earnings per share on a common scale).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelEarningsPeriod {
    /// Adjusted earnings for the period (signed).
    pub earnings: i128,
}

/// Output of [`evaluate_earnings_record`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelEarningsRecordAudit {
    /// Number of periods evaluated (`1..=MAX_EARNINGS_RECORD_PERIODS`).
    pub period_count: usize,
    /// Cumulative sum of earnings across all periods.
    pub cumulative_earnings: i128,
    /// Exact arithmetic mean (`cumulative_earnings / period_count`), reduced.
    pub average_earnings: RationalI128,
    /// Minimum single-period earnings across the record.
    pub min_earnings: i128,
    /// Maximum single-period earnings across the record.
    pub max_earnings: i128,
    /// First zero-based index attaining `min_earnings`.
    pub min_period_index: usize,
    /// First zero-based index attaining `max_earnings`.
    pub max_period_index: usize,
    /// Full-record spread (`max_earnings - min_earnings`).
    pub earnings_range: u128,
    /// Exact mean absolute deviation from the arithmetic mean
    /// (`(1 / n) * sum_k |e_k - avg|`), reduced.
    pub mean_absolute_deviation: RationalU128,
    /// Worst chronological peak-to-subsequent-trough drop
    /// (`max_{i <= j} (e_i - e_j)`).
    pub peak_to_trough_drawdown: u128,
    /// Number of strictly negative earnings periods (`e_k < 0`).
    pub deficit_period_count: usize,
    /// Number of non-positive earnings periods (`e_k <= 0`).
    pub non_positive_period_count: usize,
    /// Number of strictly positive earnings periods (`e_k > 0`).
    pub positive_period_count: usize,
    /// Longest contiguous run of strictly positive earnings periods.
    pub longest_positive_streak: usize,
    /// True iff every period is strictly positive (`min_earnings > 0`).
    pub all_periods_positive: bool,
    /// Arithmetic mean of the first `period_count / 2` periods when
    /// `period_count >= 2`, reduced.
    pub first_half_average: Option<RationalI128>,
    /// Arithmetic mean of the trailing `period_count - period_count / 2`
    /// periods when `period_count >= 2`, reduced.
    pub second_half_average: Option<RationalI128>,
    /// Relative range dispersion (`earnings_range / average_earnings`) when
    /// `cumulative_earnings > 0`, reduced; `None` when average earnings are
    /// zero or negative (Ch. 37 p. 481 qualitative deficit rule).
    pub range_to_average_ratio: Option<RationalU128>,
    /// Relative L1 dispersion (`mean_absolute_deviation / average_earnings`)
    /// when `cumulative_earnings > 0`, reduced; `None` when average earnings
    /// are zero or negative.
    pub mad_to_average_ratio: Option<RationalU128>,
}

/// Validation or arithmetic failure in [`evaluate_earnings_record`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EarningsRecordKernelError {
    EmptyPeriods,
    TooManyPeriods,
    Overflow,
}

#[derive(Debug, Clone, Copy)]
struct EarningsScanAcc {
    sum_acc: SignedAcc256,
    first_half_acc: SignedAcc256,
    second_half_acc: SignedAcc256,
    min_val: i128,
    max_val: i128,
    min_idx: usize,
    max_idx: usize,
    running_peak: i128,
    max_drawdown: u128,
    deficit_count: usize,
    non_positive_count: usize,
    positive_count: usize,
    current_pos_streak: usize,
    longest_pos_streak: usize,
}

/// Exact unsigned difference `hi - lo` when `hi >= lo`, handling the full
/// `i128::MAX - i128::MIN = u128::MAX` span without overflow.
fn sub_i128_ge_to_u128(hi: i128, lo: i128) -> u128 {
    if hi <= lo {
        return 0;
    }
    if let Some(hi_u) = non_negative_i128_to_u128(hi) {
        if let Some(lo_u) = non_negative_i128_to_u128(lo) {
            hi_u - lo_u
        } else if let Some(lo_mag) = negative_i128_magnitude(lo) {
            hi_u + lo_mag
        } else {
            0
        }
    } else if let Some(hi_mag) = negative_i128_magnitude(hi) {
        if let Some(lo_mag) = negative_i128_magnitude(lo) {
            lo_mag - hi_mag
        } else {
            0
        }
    } else {
        0
    }
}

/// Exact unsigned 256-bit magnitude `|acc|` after cancellation.
#[allow(clippy::question_mark)]
fn acc_abs_u256(acc: SignedAcc256) -> Option<U256> {
    match cmp_u256(acc.pos, acc.neg) {
        RatioOrdering::Equal => Some(U256 { hi: 0, lo: 0 }),
        RatioOrdering::Greater => sub_u256(acc.pos, acc.neg),
        RatioOrdering::Less => sub_u256(acc.neg, acc.pos),
    }
}

#[allow(clippy::question_mark)]
fn step_earnings_scan(
    acc: &EarningsScanAcc,
    e: i128,
    idx: usize,
    first_half_len: usize,
) -> Result<EarningsScanAcc, EarningsRecordKernelError> {
    let Some(sum_acc) = acc_add_i128(acc.sum_acc, e) else {
        return Err(EarningsRecordKernelError::Overflow);
    };
    let (first_half_acc, second_half_acc) = if idx < first_half_len {
        let Some(fh) = acc_add_i128(acc.first_half_acc, e) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        (fh, acc.second_half_acc)
    } else {
        let Some(sh) = acc_add_i128(acc.second_half_acc, e) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        (acc.first_half_acc, sh)
    };

    let (min_val, min_idx) = if e < acc.min_val {
        (e, idx)
    } else {
        (acc.min_val, acc.min_idx)
    };
    let (max_val, max_idx) = if e > acc.max_val {
        (e, idx)
    } else {
        (acc.max_val, acc.max_idx)
    };

    let (running_peak, max_drawdown) = if e >= acc.running_peak {
        (e, acc.max_drawdown)
    } else {
        let dd = sub_i128_ge_to_u128(acc.running_peak, e);
        let next_dd = if dd > acc.max_drawdown {
            dd
        } else {
            acc.max_drawdown
        };
        (acc.running_peak, next_dd)
    };

    let deficit_count = if e < 0 {
        acc.deficit_count + 1
    } else {
        acc.deficit_count
    };
    let non_positive_count = if e <= 0 {
        acc.non_positive_count + 1
    } else {
        acc.non_positive_count
    };
    let (positive_count, current_pos_streak, longest_pos_streak) = if e > 0 {
        let cur = acc.current_pos_streak + 1;
        let longest = if cur > acc.longest_pos_streak {
            cur
        } else {
            acc.longest_pos_streak
        };
        (acc.positive_count + 1, cur, longest)
    } else {
        (acc.positive_count, 0, acc.longest_pos_streak)
    };

    Ok(EarningsScanAcc {
        sum_acc,
        first_half_acc,
        second_half_acc,
        min_val,
        max_val,
        min_idx,
        max_idx,
        running_peak,
        max_drawdown,
        deficit_count,
        non_positive_count,
        positive_count,
        current_pos_streak,
        longest_pos_streak,
    })
}

fn scan_earnings_periods(
    periods: &[KernelEarningsPeriod],
    first_half_len: usize,
) -> Result<EarningsScanAcc, EarningsRecordKernelError> {
    let first = periods[0].earnings;
    let init = EarningsScanAcc {
        sum_acc: SignedAcc256::ZERO,
        first_half_acc: SignedAcc256::ZERO,
        second_half_acc: SignedAcc256::ZERO,
        min_val: first,
        max_val: first,
        min_idx: 0,
        max_idx: 0,
        running_peak: first,
        max_drawdown: 0,
        deficit_count: 0,
        non_positive_count: 0,
        positive_count: 0,
        current_pos_streak: 0,
        longest_pos_streak: 0,
    };
    let mut acc = step_earnings_scan(&init, first, 0, first_half_len)?;
    let mut i: usize = 1;
    while i < periods.len() {
        acc = step_earnings_scan(&acc, periods[i].earnings, i, first_half_len)?;
        i += 1;
    }
    Ok(acc)
}

/// Compute `sum_k |n * e_k - S|` in exact 256-bit arithmetic without premature
/// narrowing before division by `n^2` or `n * S`.
#[allow(clippy::question_mark)]
fn sum_scaled_abs_deviations_wide(
    periods: &[KernelEarningsPeriod],
    sum_acc: SignedAcc256,
) -> Result<U256, EarningsRecordKernelError> {
    let n_u = periods.len() as u128;
    let mut total_dev = U256 { hi: 0, lo: 0 };
    let mut i: usize = 0;
    while i < periods.len() {
        let e = periods[i].earnings;
        let mag = abs_i128_to_u128(e);
        let scaled = mul_u128_wide(n_u, mag);
        let diff_acc = if e >= 0 {
            let Some(pos) = add_u256(scaled, sum_acc.neg) else {
                return Err(EarningsRecordKernelError::Overflow);
            };
            SignedAcc256 {
                pos,
                neg: sum_acc.pos,
            }
        } else {
            let Some(neg) = add_u256(scaled, sum_acc.pos) else {
                return Err(EarningsRecordKernelError::Overflow);
            };
            SignedAcc256 {
                pos: sum_acc.neg,
                neg,
            }
        };
        let Some(dev) = acc_abs_u256(diff_acc) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        let Some(next_total) = add_u256(total_dev, dev) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        total_dev = next_total;
        i += 1;
    }
    Ok(total_dev)
}

/// Reduce `mad_num_wide / (n_u * cum_u)` in 256 bits before narrowing.
#[allow(clippy::question_mark)]
fn reduce_u256_over_product(x: U256, a: u128, b: u128) -> Option<RationalU128> {
    let Some(g1) = gcd_u256_u128(x, a) else {
        return None;
    };
    let Some((x1, _)) = div_rem_u256_by_u128(x, g1) else {
        return None;
    };
    let a1 = a / g1;

    let Some(g2) = gcd_u256_u128(x1, b) else {
        return None;
    };
    let Some((x2, _)) = div_rem_u256_by_u128(x1, g2) else {
        return None;
    };
    let b1 = b / g2;

    if x2.hi != 0 {
        return None;
    }
    let Some(den) = a1.checked_mul(b1) else {
        return None;
    };
    Some(RationalU128 { num: x2.lo, den })
}

#[allow(clippy::question_mark)]
fn finalize_earnings_record(
    period_count: usize,
    first_half_len: usize,
    scan: &EarningsScanAcc,
    mad_num_wide: U256,
) -> Result<KernelEarningsRecordAudit, EarningsRecordKernelError> {
    let Some(cumulative_earnings) = acc_to_i128(scan.sum_acc) else {
        return Err(EarningsRecordKernelError::Overflow);
    };
    let n_u = period_count as u128;
    let Ok(average_earnings) = reduce_rational_i128(cumulative_earnings, n_u) else {
        return Err(EarningsRecordKernelError::Overflow);
    };
    let earnings_range = sub_i128_ge_to_u128(scan.max_val, scan.min_val);
    let n_sq = n_u * n_u;
    let Some((mad_n, mad_d)) = reduce_u256_over_u128(mad_num_wide, n_sq) else {
        return Err(EarningsRecordKernelError::Overflow);
    };
    let mean_absolute_deviation = RationalU128 {
        num: mad_n,
        den: mad_d,
    };

    let (first_half_average, second_half_average) = if period_count >= 2 {
        let Some((fh_n, fh_d)) = reduce_signed_u256_over_u128(
            scan.first_half_acc.pos,
            scan.first_half_acc.neg,
            first_half_len as u128,
        ) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        let sh_len = period_count - first_half_len;
        let Some((sh_n, sh_d)) = reduce_signed_u256_over_u128(
            scan.second_half_acc.pos,
            scan.second_half_acc.neg,
            sh_len as u128,
        ) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        (
            Some(RationalI128 {
                num: fh_n,
                den: fh_d,
            }),
            Some(RationalI128 {
                num: sh_n,
                den: sh_d,
            }),
        )
    } else {
        (None, None)
    };

    let (range_to_average_ratio, mad_to_average_ratio) = if cumulative_earnings > 0 {
        let Some(cum_u) = non_negative_i128_to_u128(cumulative_earnings) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        let range_scaled = mul_u128_wide(earnings_range, n_u);
        let Some((rn, rd)) = reduce_u256_over_u128(range_scaled, cum_u) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        let Some(m_ratio) = reduce_u256_over_product(mad_num_wide, n_u, cum_u) else {
            return Err(EarningsRecordKernelError::Overflow);
        };
        (Some(RationalU128 { num: rn, den: rd }), Some(m_ratio))
    } else {
        (None, None)
    };

    Ok(KernelEarningsRecordAudit {
        period_count,
        cumulative_earnings,
        average_earnings,
        min_earnings: scan.min_val,
        max_earnings: scan.max_val,
        min_period_index: scan.min_idx,
        max_period_index: scan.max_idx,
        earnings_range,
        mean_absolute_deviation,
        peak_to_trough_drawdown: scan.max_drawdown,
        deficit_period_count: scan.deficit_count,
        non_positive_period_count: scan.non_positive_count,
        positive_period_count: scan.positive_count,
        longest_positive_streak: scan.longest_pos_streak,
        all_periods_positive: scan.non_positive_count == 0,
        first_half_average,
        second_half_average,
        range_to_average_ratio,
        mad_to_average_ratio,
    })
}

/// Evaluate Ch. 37 multi-year earning-power stability, dispersion, drawdown,
/// and deficit incidence across `1..=MAX_EARNINGS_RECORD_PERIODS` periods.
pub fn evaluate_earnings_record(
    periods: &[KernelEarningsPeriod],
) -> Result<KernelEarningsRecordAudit, EarningsRecordKernelError> {
    if periods.is_empty() {
        return Err(EarningsRecordKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_EARNINGS_RECORD_PERIODS {
        return Err(EarningsRecordKernelError::TooManyPeriods);
    }
    let first_half_len = periods.len() / 2;
    let scan = scan_earnings_periods(periods, first_half_len)?;
    let mad_num_wide = sum_scaled_abs_deviations_wide(periods, scan.sum_acc)?;
    finalize_earnings_record(periods.len(), first_half_len, &scan, mad_num_wide)
}
