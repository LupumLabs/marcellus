use num_bigint::{BigInt, BigUint};
use num_integer::Integer as _;
use num_traits::{Signed as _, ToPrimitive as _, Zero as _};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

use super::{
    MAX_ANNUAL_PERIOD_DAYS, MIN_ANNUAL_PERIOD_DAYS, inclusive_period_days,
    is_annual_period_duration,
};
use crate::{Currency, EconomicPeriod, Money, MoneyError, NonNegativeMoney};

/// Maximum annual periods admitted in one multi-year earning-power cycle.
pub const MAX_CYCLE_YEARS: usize = 64;

/// One annual earnings and capital-base observation for multi-year cycle
/// analysis (Graham and Dodd, Ch. 37 & Ch. 45).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnnualCapitalReturnObservation {
    pub period: EconomicPeriod,
    pub operating_earnings: Money,
    pub common_earnings: Money,
    pub total_invested_capital: NonNegativeMoney,
    pub common_equity: Money,
}

/// Multi-year earning-power stability and capital-productivity summary.
///
/// Captures Graham and Dodd's distinction between modal earning power
/// (S. H. Kress) and disconnected cyclical arithmetic averages (Hudson Motors,
/// J. I. Case) via mean absolute deviation and deficit-year frequency, paired
/// with return on total capitalization and incremental return on reinvested
/// capital (U.S. Steel 30-year analysis, Ch. 45, pp. 607-611).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct EarningPowerCycle {
    currency: Currency,
    period_count: usize,
    deficit_year_count: usize,
    operating_deficit_year_count: usize,
    average_operating_earnings: Money,
    min_operating_earnings: Money,
    max_operating_earnings: Money,
    average_common_earnings: Money,
    min_common_earnings: Money,
    max_common_earnings: Money,
    mean_absolute_deviation_common: NonNegativeMoney,
    average_invested_capital: NonNegativeMoney,
    average_return_on_total_capital: Option<Decimal>,
    incremental_return_on_reinvested_capital: Option<Decimal>,
}

impl EarningPowerCycle {
    /// Summarize a chronological, non-overlapping sequence of at least two
    /// annual observations.
    ///
    /// # Errors
    /// Returns [`InvalidEarningPowerCycle`] if fewer than 2 or more than
    /// [`MAX_CYCLE_YEARS`] periods are supplied, periods overlap or are out of
    /// order, currencies differ, or arithmetic overflows.
    pub fn try_new(
        observations: impl IntoIterator<Item = AnnualCapitalReturnObservation>,
    ) -> Result<Self, InvalidEarningPowerCycle> {
        let mut items = Vec::new();
        for obs in observations {
            if items.len() >= MAX_CYCLE_YEARS {
                return Err(InvalidEarningPowerCycle::TooManyYears {
                    limit: MAX_CYCLE_YEARS,
                });
            }
            items.push(obs);
        }
        if items.len() < 2 {
            return Err(InvalidEarningPowerCycle::InsufficientHistory);
        }

        let currency = items[0].operating_earnings.currency();
        let reference = Money::zero(currency);
        for (idx, obs) in items.iter().enumerate() {
            // Check currency across every monetary field without performing arithmetic.
            let _ = obs
                .operating_earnings
                .checked_cmp(reference)
                .map_err(MoneyError::from)?;
            let _ = obs
                .common_earnings
                .checked_cmp(reference)
                .map_err(MoneyError::from)?;
            let _ = obs
                .total_invested_capital
                .money()
                .checked_cmp(reference)
                .map_err(MoneyError::from)?;
            let _ = obs
                .common_equity
                .checked_cmp(reference)
                .map_err(MoneyError::from)?;

            let period_days = inclusive_period_days(obs.period);
            if !is_annual_period_duration(period_days) {
                return Err(InvalidEarningPowerCycle::NonAnnualPeriod {
                    period: obs.period,
                    days: period_days,
                });
            }

            if idx > 0 && obs.period.start() <= items[idx - 1].period.end() {
                return Err(InvalidEarningPowerCycle::NonAscendingPeriods {
                    previous: items[idx - 1].period,
                    next: obs.period,
                });
            }
        }

        let period_count = items.len();
        let count_bigint = BigInt::from(period_count);
        let scale_factor = BigInt::from(10_u8).pow(28);
        let avg_denominator = &count_bigint * &scale_factor;

        let sum_op = scaled_sum(items.iter().map(|o| o.operating_earnings.amount()));
        let sum_com = scaled_sum(items.iter().map(|o| o.common_earnings.amount()));
        let sum_cap = scaled_sum(items.iter().map(|o| o.total_invested_capital.amount()));

        let average_operating_earnings = Money::new(
            exact_rational_to_decimal(&sum_op, &avg_denominator, currency)?,
            currency,
        );
        let average_common_earnings = Money::new(
            exact_rational_to_decimal(&sum_com, &avg_denominator, currency)?,
            currency,
        );
        let average_invested_capital = NonNegativeMoney::try_from(Money::new(
            exact_rational_to_decimal(&sum_cap, &avg_denominator, currency)?,
            currency,
        ))
        .unwrap_or_else(|_| NonNegativeMoney::zero(currency));

        let stats = compute_dispersion_and_extrema(&items, &sum_com, currency)?;
        let average_return_on_total_capital = if sum_cap.is_zero() {
            None
        } else {
            Some(exact_rational_to_decimal(&sum_op, &sum_cap, currency)?)
        };
        let incremental_return_on_reinvested_capital =
            compute_incremental_return(&items, currency)?;

        Ok(Self {
            currency,
            period_count,
            deficit_year_count: stats.deficit_year_count,
            operating_deficit_year_count: stats.operating_deficit_year_count,
            average_operating_earnings,
            min_operating_earnings: stats.min_op,
            max_operating_earnings: stats.max_op,
            average_common_earnings,
            min_common_earnings: stats.min_com,
            max_common_earnings: stats.max_com,
            mean_absolute_deviation_common: stats.mad_common,
            average_invested_capital,
            average_return_on_total_capital,
            incremental_return_on_reinvested_capital,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn period_count(self) -> usize {
        self.period_count
    }

    #[must_use]
    pub const fn deficit_year_count(self) -> usize {
        self.deficit_year_count
    }

    #[must_use]
    pub const fn operating_deficit_year_count(self) -> usize {
        self.operating_deficit_year_count
    }

    #[must_use]
    pub const fn average_operating_earnings(self) -> Money {
        self.average_operating_earnings
    }

    #[must_use]
    pub const fn min_operating_earnings(self) -> Money {
        self.min_operating_earnings
    }

    #[must_use]
    pub const fn max_operating_earnings(self) -> Money {
        self.max_operating_earnings
    }

    #[must_use]
    pub const fn average_common_earnings(self) -> Money {
        self.average_common_earnings
    }

    #[must_use]
    pub const fn min_common_earnings(self) -> Money {
        self.min_common_earnings
    }

    #[must_use]
    pub const fn max_common_earnings(self) -> Money {
        self.max_common_earnings
    }

    #[must_use]
    pub const fn mean_absolute_deviation_common(self) -> NonNegativeMoney {
        self.mean_absolute_deviation_common
    }

    #[must_use]
    pub const fn average_invested_capital(self) -> NonNegativeMoney {
        self.average_invested_capital
    }

    #[must_use]
    pub const fn average_return_on_total_capital(self) -> Option<Decimal> {
        self.average_return_on_total_capital
    }

    #[must_use]
    pub const fn incremental_return_on_reinvested_capital(self) -> Option<Decimal> {
        self.incremental_return_on_reinvested_capital
    }
}

/// Why an earning-power cycle could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEarningPowerCycle {
    #[error("earning-power cycle requires at least two annual periods")]
    InsufficientHistory,
    #[error("earning-power cycle exceeds the limit of {limit} years")]
    TooManyYears { limit: usize },
    #[error(
        "annual observation period {period:?} spans {days} inclusive days; expected {MIN_ANNUAL_PERIOD_DAYS}..={MAX_ANNUAL_PERIOD_DAYS}"
    )]
    NonAnnualPeriod { period: EconomicPeriod, days: i64 },
    #[error(
        "annual periods must be strictly non-overlapping and ascending: {previous:?} followed by {next:?}"
    )]
    NonAscendingPeriods {
        previous: EconomicPeriod,
        next: EconomicPeriod,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

struct DispersionStats {
    min_op: Money,
    max_op: Money,
    min_com: Money,
    max_com: Money,
    deficit_year_count: usize,
    operating_deficit_year_count: usize,
    mad_common: NonNegativeMoney,
}

fn compute_dispersion_and_extrema(
    items: &[AnnualCapitalReturnObservation],
    sum_common_scaled: &BigInt,
    currency: Currency,
) -> Result<DispersionStats, MoneyError> {
    let mut min_op = items[0].operating_earnings;
    let mut max_op = items[0].operating_earnings;
    let mut min_com = items[0].common_earnings;
    let mut max_com = items[0].common_earnings;
    let mut deficit_year_count = 0usize;
    let mut operating_deficit_year_count = 0usize;
    let n = BigInt::from(items.len());
    let mut abs_dev_num = BigInt::ZERO;

    for obs in items {
        if obs.operating_earnings.amount() < min_op.amount() {
            min_op = obs.operating_earnings;
        }
        if obs.operating_earnings.amount() > max_op.amount() {
            max_op = obs.operating_earnings;
        }
        if obs.common_earnings.amount() < min_com.amount() {
            min_com = obs.common_earnings;
        }
        if obs.common_earnings.amount() > max_com.amount() {
            max_com = obs.common_earnings;
        }
        if obs.common_earnings.amount() < Decimal::ZERO {
            deficit_year_count += 1;
        }
        if obs.operating_earnings.amount() < Decimal::ZERO {
            operating_deficit_year_count += 1;
        }
        // Exact deviation against unrounded rational mean: |x_i - S/n| = |n * X_i - S| / (n * 10^28).
        let scaled_x = decimal_scaled_bigint(obs.common_earnings.amount());
        abs_dev_num += (&n * scaled_x - sum_common_scaled).abs();
    }

    let mad_denominator = &n * &n * BigInt::from(10_u8).pow(28);
    let mad_amount = exact_rational_to_decimal(&abs_dev_num, &mad_denominator, currency)?;
    let mad_common = NonNegativeMoney::try_from(Money::new(mad_amount, currency))
        .unwrap_or_else(|_| NonNegativeMoney::zero(currency));

    Ok(DispersionStats {
        min_op,
        max_op,
        min_com,
        max_com,
        deficit_year_count,
        operating_deficit_year_count,
        mad_common,
    })
}

fn compute_incremental_return(
    items: &[AnnualCapitalReturnObservation],
    currency: Currency,
) -> Result<Option<Decimal>, MoneyError> {
    let split = items.len() / 2;
    let first_half = &items[..split];
    let second_half = &items[split..];
    let n1 = BigInt::from(first_half.len());
    let n2 = BigInt::from(second_half.len());

    let first_cap_sum = scaled_sum(first_half.iter().map(|o| o.total_invested_capital.amount()));
    let second_cap_sum = scaled_sum(
        second_half
            .iter()
            .map(|o| o.total_invested_capital.amount()),
    );
    // Exact difference of half-period averages scaled by (n1 * n2 * 10^28):
    // (S2 / n2 - S1 / n1) = (n1 * S2 - n2 * S1) / (n1 * n2).
    let delta_cap_num = &n1 * &second_cap_sum - &n2 * &first_cap_sum;
    if !delta_cap_num.is_positive() {
        return Ok(None);
    }

    let first_op_sum = scaled_sum(first_half.iter().map(|o| o.operating_earnings.amount()));
    let second_op_sum = scaled_sum(second_half.iter().map(|o| o.operating_earnings.amount()));
    let delta_op_num = &n1 * &second_op_sum - &n2 * &first_op_sum;

    exact_rational_to_decimal(&delta_op_num, &delta_cap_num, currency).map(Some)
}

fn decimal_scaled_bigint(value: Decimal) -> BigInt {
    let mantissa = BigInt::from(value.mantissa());
    let shift = 28_u32.saturating_sub(value.scale());
    if shift == 0 {
        mantissa
    } else {
        mantissa * BigInt::from(10_u8).pow(shift)
    }
}

fn scaled_sum(values: impl Iterator<Item = Decimal>) -> BigInt {
    let mut sum = BigInt::ZERO;
    for value in values {
        sum += decimal_scaled_bigint(value);
    }
    sum
}

fn exact_rational_to_decimal(
    numerator: &BigInt,
    denominator: &BigInt,
    currency: Currency,
) -> Result<Decimal, MoneyError> {
    debug_assert!(denominator.is_positive());
    if numerator.is_zero() {
        return Ok(Decimal::ZERO);
    }

    let is_negative = numerator.is_negative();
    let abs_num = numerator.magnitude();
    let abs_den = denominator.magnitude();
    let divisor = abs_num.gcd(abs_den);
    let p = abs_num / &divisor;
    let q = abs_den / &divisor;

    let max_mantissa = BigUint::from(Decimal::MAX.mantissa().unsigned_abs());
    let ten = BigUint::from(10_u8);
    // Reject exact magnitudes strictly beyond Decimal::MAX before rounding, so
    // values like Decimal::MAX + 0.4 cannot round down into range.
    if p > &max_mantissa * &q {
        return Err(MoneyError::Overflow { currency });
    }

    for scale in (0_u32..=28).rev() {
        let scaled = if scale == 0 {
            p.clone()
        } else {
            &p * ten.pow(scale)
        };
        let (mut quotient, remainder) = scaled.div_rem(&q);
        let twice_remainder = &remainder << 1;
        if twice_remainder > q || (twice_remainder == q && quotient.is_odd()) {
            quotient += 1_u8;
        }
        if quotient <= max_mantissa {
            let unsigned = quotient
                .to_u128()
                .ok_or(MoneyError::Overflow { currency })?;
            let signed = i128::try_from(unsigned).map_err(|_| MoneyError::Overflow { currency })?;
            let mantissa = if is_negative { -signed } else { signed };
            return Ok(Decimal::from_i128_with_scale(mantissa, scale).normalize());
        }
    }

    Err(MoneyError::Overflow { currency })
}
