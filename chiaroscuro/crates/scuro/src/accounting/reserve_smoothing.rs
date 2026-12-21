//! Multi-period reserve-smoothing and extraordinary-item earnings
//! reconciliation (Graham and Dodd, *Security Analysis*, Ch. 32, pp. 424-434:
//! Wilson & Co. 1934, Swift & Co. 1933-1938, Goodyear & U.S. Rubber).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::reserve_smoothing::{
    KernelReservePeriod, MAX_RESERVE_PERIODS as KERNEL_MAX_RESERVE_PERIODS,
    ReserveSmoothingKernelError, evaluate_reserve_smoothing,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::gannon_quality::deserialize_exact_decimal;
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum periods admitted in one [`ReserveSmoothingAudit`].
pub const MAX_RESERVE_PERIODS: usize = KERNEL_MAX_RESERVE_PERIODS;

fn deserialize_exact_money<'de, D>(deserializer: D) -> Result<Money, D::Error>
where
    D: Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawMoney {
        #[serde(deserialize_with = "deserialize_exact_decimal")]
        amount: Decimal,
        currency: Currency,
    }
    let raw = RawMoney::deserialize(deserializer)?;
    Ok(Money::new(raw.amount, raw.currency))
}

fn deserialize_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
where
    D: Deserializer<'de>,
{
    let money = deserialize_exact_money(deserializer)?;
    NonNegativeMoney::try_from(money).map_err(D::Error::custom)
}

fn canonical_money(amount: Decimal, currency: Currency) -> Money {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    Money::new(normalized, currency)
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidReserveSmoothingAudit> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    NonNegativeMoney::new(normalized, currency)
        .map_err(|_| InvalidReserveSmoothingAudit::ArithmeticOverflow)
}

/// Single-period reserve roll-forward and reported-earnings specification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReservePeriodSpec {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_earnings: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub income_provision: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub surplus_appropriation: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub loss_charged_to_reserve: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub income_release: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub surplus_release: NonNegativeMoney,
}

fn deserialize_bounded_periods<'de, D>(deserializer: D) -> Result<Vec<ReservePeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct PeriodsVisitor;

    impl<'de> Visitor<'de> for PeriodsVisitor {
        type Value = Vec<ReservePeriodSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a non-empty sequence of at most {MAX_RESERVE_PERIODS} reserve periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut periods = Vec::new();
            while let Some(period) = seq.next_element::<ReservePeriodSpec>()? {
                if periods.len() >= MAX_RESERVE_PERIODS {
                    return Err(A::Error::custom(format!(
                        "reserve smoothing audit exceeds maximum of {MAX_RESERVE_PERIODS} periods"
                    )));
                }
                periods.push(period);
            }
            Ok(periods)
        }
    }

    deserializer.deserialize_seq(PeriodsVisitor)
}

/// Input bundle for [`ReserveSmoothingAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReserveSmoothingInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_reserve: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<ReservePeriodSpec>,
}

/// Single-period evaluated reserve balance and earnings distortion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ReservePeriodEvaluation {
    opening_reserve: NonNegativeMoney,
    ending_reserve: NonNegativeMoney,
    earnings_distortion: Money,
    true_economic_earnings: Money,
}

impl ReservePeriodEvaluation {
    #[must_use]
    pub const fn opening_reserve(&self) -> NonNegativeMoney {
        self.opening_reserve
    }

    #[must_use]
    pub const fn ending_reserve(&self) -> NonNegativeMoney {
        self.ending_reserve
    }

    /// `reported_earnings - true_economic_earnings`. Positive values indicate
    /// reported earnings were overstated by reserve draws or releases.
    #[must_use]
    pub const fn earnings_distortion(&self) -> Money {
        self.earnings_distortion
    }

    #[must_use]
    pub const fn true_economic_earnings(&self) -> Money {
        self.true_economic_earnings
    }
}

/// Multi-period reserve-smoothing reconciliation audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ReserveSmoothingAudit {
    currency: Currency,
    period_count: usize,
    opening_reserve: NonNegativeMoney,
    ending_reserve: NonNegativeMoney,
    net_reserve_change: Money,
    total_reported_earnings: Money,
    total_true_economic_earnings: Money,
    cumulative_earnings_distortion: Money,
    total_income_provisions: NonNegativeMoney,
    total_surplus_appropriations: NonNegativeMoney,
    total_losses_charged_to_reserve: NonNegativeMoney,
    total_income_releases: NonNegativeMoney,
    total_surplus_releases: NonNegativeMoney,
    net_surplus_pipeline: Money,
    max_abs_period_distortion: NonNegativeMoney,
    max_abs_period_distortion_index: usize,
    periods: Vec<ReservePeriodEvaluation>,
}

/// Rejection reasons for [`ReserveSmoothingAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReserveSmoothingAudit {
    #[error("reserve smoothing audit requires at least one period")]
    EmptyPeriods,
    #[error("reserve smoothing audit has {count} periods, exceeding maximum {max}")]
    TooManyPeriods { count: usize, max: usize },
    #[error("currency mismatch in reserve smoothing input: {0}")]
    CurrencyMismatch(#[from] MoneyError),
    #[error("reserve balance became negative in period {period_index}")]
    NegativeReserveBalance { period_index: usize },
    #[error("arithmetic overflow while computing reserve smoothing audit")]
    ArithmeticOverflow,
}

impl ReserveSmoothingAudit {
    /// Construct a multi-period reserve-smoothing reconciliation audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::reserve_smoothing` and
    /// falls back to exact `BigInt` scaled arithmetic if intermediate integer
    /// values exceed `u128`/`i128`.
    ///
    /// # Errors
    /// Returns [`InvalidReserveSmoothingAudit`] on empty or oversized period
    /// slices, currency mismatch, negative reserve balance, or arithmetic
    /// overflow of a returned monetary field.
    pub fn try_new(input: &ReserveSmoothingInput) -> Result<Self, InvalidReserveSmoothingAudit> {
        let currency = validate_input(input)?;
        if let Some(via_kernel) = try_audit_via_kernel(input, currency)? {
            return Ok(via_kernel);
        }
        evaluate_audit_bigint(input, currency)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn period_count(&self) -> usize {
        self.period_count
    }

    #[must_use]
    pub const fn opening_reserve(&self) -> NonNegativeMoney {
        self.opening_reserve
    }

    #[must_use]
    pub const fn ending_reserve(&self) -> NonNegativeMoney {
        self.ending_reserve
    }

    #[must_use]
    pub const fn net_reserve_change(&self) -> Money {
        self.net_reserve_change
    }

    #[must_use]
    pub const fn total_reported_earnings(&self) -> Money {
        self.total_reported_earnings
    }

    #[must_use]
    pub const fn total_true_economic_earnings(&self) -> Money {
        self.total_true_economic_earnings
    }

    #[must_use]
    pub const fn cumulative_earnings_distortion(&self) -> Money {
        self.cumulative_earnings_distortion
    }

    #[must_use]
    pub const fn total_income_provisions(&self) -> NonNegativeMoney {
        self.total_income_provisions
    }

    #[must_use]
    pub const fn total_surplus_appropriations(&self) -> NonNegativeMoney {
        self.total_surplus_appropriations
    }

    #[must_use]
    pub const fn total_losses_charged_to_reserve(&self) -> NonNegativeMoney {
        self.total_losses_charged_to_reserve
    }

    #[must_use]
    pub const fn total_income_releases(&self) -> NonNegativeMoney {
        self.total_income_releases
    }

    #[must_use]
    pub const fn total_surplus_releases(&self) -> NonNegativeMoney {
        self.total_surplus_releases
    }

    #[must_use]
    pub const fn net_surplus_pipeline(&self) -> Money {
        self.net_surplus_pipeline
    }

    #[must_use]
    pub const fn max_abs_period_distortion(&self) -> NonNegativeMoney {
        self.max_abs_period_distortion
    }

    #[must_use]
    pub const fn max_abs_period_distortion_index(&self) -> usize {
        self.max_abs_period_distortion_index
    }

    #[must_use]
    pub fn periods(&self) -> &[ReservePeriodEvaluation] {
        &self.periods
    }

    /// True iff no surplus appropriations or surplus releases occurred and the
    /// ending reserve equals the opening reserve (pure income-account cycle).
    #[must_use]
    pub fn is_pure_income_cycle(&self) -> bool {
        self.total_surplus_appropriations.amount().is_zero()
            && self.total_surplus_releases.amount().is_zero()
            && self.ending_reserve.amount() == self.opening_reserve.amount()
    }
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidReserveSmoothingAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(input: &ReserveSmoothingInput) -> Result<Currency, InvalidReserveSmoothingAudit> {
    if input.periods.is_empty() {
        return Err(InvalidReserveSmoothingAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_RESERVE_PERIODS {
        return Err(InvalidReserveSmoothingAudit::TooManyPeriods {
            count: input.periods.len(),
            max: MAX_RESERVE_PERIODS,
        });
    }
    let currency = input.opening_reserve.currency();
    for p in &input.periods {
        check_currency(currency, p.reported_earnings.currency())?;
        check_currency(currency, p.income_provision.currency())?;
        check_currency(currency, p.surplus_appropriation.currency())?;
        check_currency(currency, p.loss_charged_to_reserve.currency())?;
        check_currency(currency, p.income_release.currency())?;
        check_currency(currency, p.surplus_release.currency())?;
    }
    Ok(currency)
}

fn common_scale(input: &ReserveSmoothingInput) -> u32 {
    let mut scale = input.opening_reserve.amount().normalize().scale();
    for p in &input.periods {
        for d in [
            p.reported_earnings.amount(),
            p.income_provision.amount(),
            p.surplus_appropriation.amount(),
            p.loss_charged_to_reserve.amount(),
            p.income_release.amount(),
            p.surplus_release.amount(),
        ] {
            scale = scale.max(d.normalize().scale());
        }
    }
    scale
}

fn scale_reserve_periods(
    input: &ReserveSmoothingInput,
    scale: u32,
) -> Option<(u128, Vec<KernelReservePeriod>)> {
    let opening = decimal_to_scaled_u128(input.opening_reserve.amount().normalize(), scale)?;
    let mut kernel_periods = Vec::with_capacity(input.periods.len());
    for p in &input.periods {
        kernel_periods.push(KernelReservePeriod {
            reported_earnings: decimal_to_scaled_i128(
                p.reported_earnings.amount().normalize(),
                scale,
            )?,
            income_provision: decimal_to_scaled_u128(
                p.income_provision.amount().normalize(),
                scale,
            )?,
            surplus_appropriation: decimal_to_scaled_u128(
                p.surplus_appropriation.amount().normalize(),
                scale,
            )?,
            loss_charged_to_reserve: decimal_to_scaled_u128(
                p.loss_charged_to_reserve.amount().normalize(),
                scale,
            )?,
            income_release: decimal_to_scaled_u128(p.income_release.amount().normalize(), scale)?,
            surplus_release: decimal_to_scaled_u128(p.surplus_release.amount().normalize(), scale)?,
        });
    }
    Some((opening, kernel_periods))
}

fn unscale_kernel_period_evals(
    evals: &[scuro_kernel::reserve_smoothing::KernelReservePeriodEval],
    scale: u32,
    currency: Currency,
) -> Result<Option<Vec<ReservePeriodEvaluation>>, InvalidReserveSmoothingAudit> {
    let mut periods = Vec::with_capacity(evals.len());
    for eval in evals {
        let Some(open_d) = scaled_u128_to_normalized_decimal(eval.opening_reserve, scale) else {
            return Ok(None);
        };
        let Some(end_d) = scaled_u128_to_normalized_decimal(eval.ending_reserve, scale) else {
            return Ok(None);
        };
        let Some(dist_d) = scaled_i128_to_normalized_decimal(eval.earnings_distortion, scale)
        else {
            return Ok(None);
        };
        let Some(true_d) = scaled_i128_to_normalized_decimal(eval.true_economic_earnings, scale)
        else {
            return Ok(None);
        };
        periods.push(ReservePeriodEvaluation {
            opening_reserve: canonical_non_negative_money(open_d, currency)?,
            ending_reserve: canonical_non_negative_money(end_d, currency)?,
            earnings_distortion: canonical_money(dist_d, currency),
            true_economic_earnings: canonical_money(true_d, currency),
        });
    }
    Ok(Some(periods))
}

fn try_audit_via_kernel(
    input: &ReserveSmoothingInput,
    currency: Currency,
) -> Result<Option<ReserveSmoothingAudit>, InvalidReserveSmoothingAudit> {
    let scale = common_scale(input);
    let Some((opening, kernel_periods)) = scale_reserve_periods(input, scale) else {
        return Ok(None);
    };

    let audit = match evaluate_reserve_smoothing(opening, &kernel_periods) {
        Ok(audit) => audit,
        Err(ReserveSmoothingKernelError::NegativeReserveBalance(period_index)) => {
            return Err(InvalidReserveSmoothingAudit::NegativeReserveBalance { period_index });
        }
        Err(_) => return Ok(None),
    };

    let Some(periods) = unscale_kernel_period_evals(&audit.periods, scale, currency)? else {
        return Ok(None);
    };
    let Some(opening_dec) = scaled_u128_to_normalized_decimal(audit.opening_reserve, scale) else {
        return Ok(None);
    };
    let Some(ending_dec) = scaled_u128_to_normalized_decimal(audit.ending_reserve, scale) else {
        return Ok(None);
    };
    let Some(net_change_dec) = scaled_i128_to_normalized_decimal(audit.net_reserve_change, scale)
    else {
        return Ok(None);
    };
    let Some(reported_dec) =
        scaled_i128_to_normalized_decimal(audit.total_reported_earnings, scale)
    else {
        return Ok(None);
    };
    let Some(true_dec) =
        scaled_i128_to_normalized_decimal(audit.total_true_economic_earnings, scale)
    else {
        return Ok(None);
    };
    let Some(cum_dist_dec) =
        scaled_i128_to_normalized_decimal(audit.cumulative_earnings_distortion, scale)
    else {
        return Ok(None);
    };
    let Some(income_prov_dec) =
        scaled_u128_to_normalized_decimal(audit.total_income_provisions, scale)
    else {
        return Ok(None);
    };
    let Some(surplus_app_dec) =
        scaled_u128_to_normalized_decimal(audit.total_surplus_appropriations, scale)
    else {
        return Ok(None);
    };
    let Some(losses_charged_dec) =
        scaled_u128_to_normalized_decimal(audit.total_losses_charged_to_reserve, scale)
    else {
        return Ok(None);
    };
    let Some(income_rel_dec) =
        scaled_u128_to_normalized_decimal(audit.total_income_releases, scale)
    else {
        return Ok(None);
    };
    let Some(surplus_rel_dec) =
        scaled_u128_to_normalized_decimal(audit.total_surplus_releases, scale)
    else {
        return Ok(None);
    };
    let Some(net_pipe_dec) = scaled_i128_to_normalized_decimal(audit.net_surplus_pipeline, scale)
    else {
        return Ok(None);
    };
    let Some(max_dist_dec) =
        scaled_u128_to_normalized_decimal(audit.max_abs_period_distortion, scale)
    else {
        return Ok(None);
    };

    Ok(Some(ReserveSmoothingAudit {
        currency,
        period_count: audit.period_count,
        opening_reserve: canonical_non_negative_money(opening_dec, currency)?,
        ending_reserve: canonical_non_negative_money(ending_dec, currency)?,
        net_reserve_change: canonical_money(net_change_dec, currency),
        total_reported_earnings: canonical_money(reported_dec, currency),
        total_true_economic_earnings: canonical_money(true_dec, currency),
        cumulative_earnings_distortion: canonical_money(cum_dist_dec, currency),
        total_income_provisions: canonical_non_negative_money(income_prov_dec, currency)?,
        total_surplus_appropriations: canonical_non_negative_money(surplus_app_dec, currency)?,
        total_losses_charged_to_reserve: canonical_non_negative_money(
            losses_charged_dec,
            currency,
        )?,
        total_income_releases: canonical_non_negative_money(income_rel_dec, currency)?,
        total_surplus_releases: canonical_non_negative_money(surplus_rel_dec, currency)?,
        net_surplus_pipeline: canonical_money(net_pipe_dec, currency),
        max_abs_period_distortion: canonical_non_negative_money(max_dist_dec, currency)?,
        max_abs_period_distortion_index: audit.max_abs_period_distortion_index,
        periods,
    }))
}

fn decimal_to_scaled_bigint(value: Decimal, scale: u32) -> BigInt {
    let norm = value.normalize();
    let shift = scale - norm.scale();
    BigInt::from(norm.mantissa()) * BigInt::from(10u8).pow(shift)
}

fn bigint_to_decimal(
    value: &BigInt,
    mut scale: u32,
) -> Result<Decimal, InvalidReserveSmoothingAudit> {
    let zero = BigInt::from(0);
    if value == &zero {
        return Ok(Decimal::ZERO);
    }
    let ten = BigInt::from(10u8);
    let mut reduced = value.clone();
    while scale > 0 && (&reduced % &ten == zero) {
        reduced /= &ten;
        scale -= 1;
    }
    let mantissa =
        i128::try_from(&reduced).map_err(|_| InvalidReserveSmoothingAudit::ArithmeticOverflow)?;
    let mut dec = Decimal::try_from_i128_with_scale(mantissa, scale)
        .map_err(|_| InvalidReserveSmoothingAudit::ArithmeticOverflow)?
        .normalize();
    if dec.is_zero() {
        dec = Decimal::ZERO;
    }
    Ok(dec)
}

struct BigIntPeriodRaw {
    opening: BigInt,
    ending: BigInt,
    dist: BigInt,
    true_e: BigInt,
}

struct BigIntReserveAcc {
    current: BigInt,
    reported_sum: BigInt,
    true_sum: BigInt,
    distortion_sum: BigInt,
    income_provisions: BigInt,
    surplus_appropriations: BigInt,
    losses_charged: BigInt,
    income_releases: BigInt,
    surplus_releases: BigInt,
    max_abs_dist: BigInt,
    max_abs_idx: usize,
    raw_periods: Vec<BigIntPeriodRaw>,
}

fn accumulate_reserve_bigint(
    input: &ReserveSmoothingInput,
    opening_bi: &BigInt,
    scale: u32,
) -> Result<BigIntReserveAcc, InvalidReserveSmoothingAudit> {
    let mut acc = BigIntReserveAcc {
        current: opening_bi.clone(),
        reported_sum: BigInt::from(0),
        true_sum: BigInt::from(0),
        distortion_sum: BigInt::from(0),
        income_provisions: BigInt::from(0),
        surplus_appropriations: BigInt::from(0),
        losses_charged: BigInt::from(0),
        income_releases: BigInt::from(0),
        surplus_releases: BigInt::from(0),
        max_abs_dist: BigInt::from(0),
        max_abs_idx: 0,
        raw_periods: Vec::with_capacity(input.periods.len()),
    };
    for (idx, p) in input.periods.iter().enumerate() {
        let rep = decimal_to_scaled_bigint(p.reported_earnings.amount(), scale);
        let prov = decimal_to_scaled_bigint(p.income_provision.amount(), scale);
        let appr = decimal_to_scaled_bigint(p.surplus_appropriation.amount(), scale);
        let loss = decimal_to_scaled_bigint(p.loss_charged_to_reserve.amount(), scale);
        let inc_rel = decimal_to_scaled_bigint(p.income_release.amount(), scale);
        let sur_rel = decimal_to_scaled_bigint(p.surplus_release.amount(), scale);

        let ending = &acc.current + &prov + &appr - &loss - &inc_rel - &sur_rel;
        if ending < BigInt::from(0) {
            return Err(InvalidReserveSmoothingAudit::NegativeReserveBalance { period_index: idx });
        }
        let dist = &loss + &inc_rel - &prov;
        let true_e = &rep - &dist;

        acc.reported_sum += &rep;
        acc.true_sum += &true_e;
        acc.distortion_sum += &dist;
        acc.income_provisions += &prov;
        acc.surplus_appropriations += &appr;
        acc.losses_charged += &loss;
        acc.income_releases += &inc_rel;
        acc.surplus_releases += &sur_rel;

        let abs_d = if dist < BigInt::from(0) {
            -&dist
        } else {
            dist.clone()
        };
        if idx == 0 || abs_d > acc.max_abs_dist {
            acc.max_abs_dist = abs_d;
            acc.max_abs_idx = idx;
        }
        acc.raw_periods.push(BigIntPeriodRaw {
            opening: acc.current,
            ending: ending.clone(),
            dist,
            true_e,
        });
        acc.current = ending;
    }
    Ok(acc)
}

fn evaluate_audit_bigint(
    input: &ReserveSmoothingInput,
    currency: Currency,
) -> Result<ReserveSmoothingAudit, InvalidReserveSmoothingAudit> {
    let scale = common_scale(input);
    let opening_bi = decimal_to_scaled_bigint(input.opening_reserve.amount(), scale);
    let acc = accumulate_reserve_bigint(input, &opening_bi, scale)?;
    let net_reserve_change = &acc.current - &opening_bi;
    let net_surplus_pipeline = &acc.surplus_appropriations - &acc.surplus_releases;

    let mut periods = Vec::with_capacity(acc.raw_periods.len());
    for raw in &acc.raw_periods {
        periods.push(ReservePeriodEvaluation {
            opening_reserve: canonical_non_negative_money(
                bigint_to_decimal(&raw.opening, scale)?,
                currency,
            )?,
            ending_reserve: canonical_non_negative_money(
                bigint_to_decimal(&raw.ending, scale)?,
                currency,
            )?,
            earnings_distortion: canonical_money(bigint_to_decimal(&raw.dist, scale)?, currency),
            true_economic_earnings: canonical_money(
                bigint_to_decimal(&raw.true_e, scale)?,
                currency,
            ),
        });
    }

    Ok(ReserveSmoothingAudit {
        currency,
        period_count: input.periods.len(),
        opening_reserve: canonical_non_negative_money(
            bigint_to_decimal(&opening_bi, scale)?,
            currency,
        )?,
        ending_reserve: canonical_non_negative_money(
            bigint_to_decimal(&acc.current, scale)?,
            currency,
        )?,
        net_reserve_change: canonical_money(
            bigint_to_decimal(&net_reserve_change, scale)?,
            currency,
        ),
        total_reported_earnings: canonical_money(
            bigint_to_decimal(&acc.reported_sum, scale)?,
            currency,
        ),
        total_true_economic_earnings: canonical_money(
            bigint_to_decimal(&acc.true_sum, scale)?,
            currency,
        ),
        cumulative_earnings_distortion: canonical_money(
            bigint_to_decimal(&acc.distortion_sum, scale)?,
            currency,
        ),
        total_income_provisions: canonical_non_negative_money(
            bigint_to_decimal(&acc.income_provisions, scale)?,
            currency,
        )?,
        total_surplus_appropriations: canonical_non_negative_money(
            bigint_to_decimal(&acc.surplus_appropriations, scale)?,
            currency,
        )?,
        total_losses_charged_to_reserve: canonical_non_negative_money(
            bigint_to_decimal(&acc.losses_charged, scale)?,
            currency,
        )?,
        total_income_releases: canonical_non_negative_money(
            bigint_to_decimal(&acc.income_releases, scale)?,
            currency,
        )?,
        total_surplus_releases: canonical_non_negative_money(
            bigint_to_decimal(&acc.surplus_releases, scale)?,
            currency,
        )?,
        net_surplus_pipeline: canonical_money(
            bigint_to_decimal(&net_surplus_pipeline, scale)?,
            currency,
        ),
        max_abs_period_distortion: canonical_non_negative_money(
            bigint_to_decimal(&acc.max_abs_dist, scale)?,
            currency,
        )?,
        max_abs_period_distortion_index: acc.max_abs_idx,
        periods,
    })
}

#[cfg(test)]
pub(crate) fn try_reserve_audit_via_kernel_for_test(
    input: &ReserveSmoothingInput,
) -> Result<Option<ReserveSmoothingAudit>, InvalidReserveSmoothingAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_reserve_audit_fallback_for_test(
    input: &ReserveSmoothingInput,
) -> Result<ReserveSmoothingAudit, InvalidReserveSmoothingAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
