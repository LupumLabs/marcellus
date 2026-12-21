//! Cumulative and non-cumulative income-bond arrearage ledger, dividend-stopper
//! covenant, and overall-basis coverage schedule (Graham and Dodd,
//! *Security Analysis*, Ch. 16 and Ch. 18, pp. 202-208, 229-241:
//! Missouri-Kansas-Texas Adjustment 5s, Green Bay & Western, Colorado Fuel & Iron).

use std::fmt;

use rust_decimal::Decimal;
use scuro_kernel::income_bond::{
    KernelIncomeBondPeriod, MAX_INCOME_BOND_PERIODS as KERNEL_MAX_INCOME_BOND_PERIODS,
    evaluate_income_bond_schedule,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::gannon_quality::deserialize_exact_decimal;
use super::kernel_bridge::{
    decimal_add_sub_scale, decimal_to_scaled_i128, decimal_to_scaled_u128,
    scaled_i128_to_decimal_at_scale, scaled_u128_to_decimal_at_scale,
};
use super::senior_waterfall::{CoverageOutcome, classify_coverage, kernel_outcome_to_scuro};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum periods admitted in one [`IncomeBondSchedule`].
pub const MAX_INCOME_BOND_PERIODS: usize = KERNEL_MAX_INCOME_BOND_PERIODS;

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

/// Contractual accrual rule governing unpaid contingent income-bond interest.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum IncomeBondAccrualPolicy {
    /// Unpaid scheduled coupons accrue as cumulative arrears senior to junior
    /// dividends until paid in full.
    Cumulative,
    /// Unpaid coupons lapse at period end without accruing arrears.
    NonCumulative,
}

/// Caller-supplied single-period earnings and indenture terms for an income bond.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncomeBondPeriodSpec {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub earnings_before_charges: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub prior_fixed_charges: NonNegativeMoney,
    /// Indenture-permitted discretionary capex/reserve withholding deducted
    /// before computing income available for contingent interest (Ch. 16, p. 203).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub discretionary_withholding: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub scheduled_coupon: NonNegativeMoney,
}

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<IncomeBondPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct PeriodsVisitor;

    impl<'de> Visitor<'de> for PeriodsVisitor {
        type Value = Vec<IncomeBondPeriodSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a non-empty sequence of at most {MAX_INCOME_BOND_PERIODS} income-bond periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut periods = Vec::new();
            while let Some(period) = seq.next_element::<IncomeBondPeriodSpec>()? {
                if periods.len() >= MAX_INCOME_BOND_PERIODS {
                    return Err(A::Error::custom(format!(
                        "income-bond schedule exceeds maximum of {MAX_INCOME_BOND_PERIODS} periods"
                    )));
                }
                periods.push(period);
            }
            Ok(periods)
        }
    }

    deserializer.deserialize_seq(PeriodsVisitor)
}

/// Input bundle for [`IncomeBondSchedule::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncomeBondScheduleInput {
    pub accrual_policy: IncomeBondAccrualPolicy,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub initial_arrears: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<IncomeBondPeriodSpec>,
}

/// Single-period contractual payment, arrearage, dividend-stopper, and
/// overall-basis coverage outcome for an income bond.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct IncomeBondPeriodAssessment {
    available_after_fixed: Money,
    distributable_income: NonNegativeMoney,
    total_obligation: NonNegativeMoney,
    interest_paid: NonNegativeMoney,
    ending_arrears: NonNegativeMoney,
    dividend_stopper_active: bool,
    senior_fixed_coverage: CoverageOutcome,
    overall_coverage: CoverageOutcome,
}

impl IncomeBondPeriodAssessment {
    #[must_use]
    pub const fn available_after_fixed(self) -> Money {
        self.available_after_fixed
    }

    #[must_use]
    pub const fn distributable_income(self) -> NonNegativeMoney {
        self.distributable_income
    }

    #[must_use]
    pub const fn total_obligation(self) -> NonNegativeMoney {
        self.total_obligation
    }

    #[must_use]
    pub const fn interest_paid(self) -> NonNegativeMoney {
        self.interest_paid
    }

    #[must_use]
    pub const fn ending_arrears(self) -> NonNegativeMoney {
        self.ending_arrears
    }

    #[must_use]
    pub const fn dividend_stopper_active(self) -> bool {
        self.dividend_stopper_active
    }

    #[must_use]
    pub const fn senior_fixed_coverage(self) -> CoverageOutcome {
        self.senior_fixed_coverage
    }

    #[must_use]
    pub const fn overall_coverage(self) -> CoverageOutcome {
        self.overall_coverage
    }
}

/// Validated multi-period income-bond arrearage and overall-coverage schedule
/// (Graham and Dodd, *Security Analysis*, Ch. 16 and Ch. 18, pp. 202-208,
/// 229-241).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IncomeBondSchedule {
    currency: Currency,
    accrual_policy: IncomeBondAccrualPolicy,
    initial_arrears: NonNegativeMoney,
    total_scheduled_coupons: NonNegativeMoney,
    total_interest_paid: NonNegativeMoney,
    final_arrears: NonNegativeMoney,
    periods: Box<[IncomeBondPeriodAssessment]>,
}

impl IncomeBondSchedule {
    /// Evaluate a multi-period income-bond schedule.
    ///
    /// # Errors
    /// Returns [`InvalidIncomeBondSchedule`] when `periods` is empty, exceeds
    /// [`MAX_INCOME_BOND_PERIODS`], carries non-zero `initial_arrears` under
    /// [`IncomeBondAccrualPolicy::NonCumulative`], or encounters currency
    /// mismatch or arithmetic overflow.
    pub fn try_new(input: &IncomeBondScheduleInput) -> Result<Self, InvalidIncomeBondSchedule> {
        if input.periods.is_empty() {
            return Err(InvalidIncomeBondSchedule::Empty);
        }
        if input.periods.len() > MAX_INCOME_BOND_PERIODS {
            return Err(InvalidIncomeBondSchedule::TooManyPeriods {
                limit: MAX_INCOME_BOND_PERIODS,
            });
        }
        let cumulative = matches!(input.accrual_policy, IncomeBondAccrualPolicy::Cumulative);
        if !cumulative && !input.initial_arrears.amount().is_zero() {
            return Err(InvalidIncomeBondSchedule::NonZeroInitialArrearsForNonCumulative);
        }

        for p in &input.periods {
            let _ = input
                .initial_arrears
                .money()
                .checked_cmp(p.earnings_before_charges)
                .map_err(MoneyError::from)?;
            let _ = input
                .initial_arrears
                .money()
                .checked_cmp(p.prior_fixed_charges.money())
                .map_err(MoneyError::from)?;
            let _ = input
                .initial_arrears
                .money()
                .checked_cmp(p.discretionary_withholding.money())
                .map_err(MoneyError::from)?;
            let _ = input
                .initial_arrears
                .money()
                .checked_cmp(p.scheduled_coupon.money())
                .map_err(MoneyError::from)?;
        }

        // Fast path: delegate directly to the Charon/Aeneas-verified kernel
        // when all monetary values share a representable common i128/u128 scale.
        if let Some(schedule) = try_schedule_via_kernel(input, cumulative) {
            return Ok(schedule);
        }

        evaluate_schedule_money(input, cumulative)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn accrual_policy(&self) -> IncomeBondAccrualPolicy {
        self.accrual_policy
    }

    #[must_use]
    pub const fn initial_arrears(&self) -> NonNegativeMoney {
        self.initial_arrears
    }

    #[must_use]
    pub const fn total_scheduled_coupons(&self) -> NonNegativeMoney {
        self.total_scheduled_coupons
    }

    #[must_use]
    pub const fn total_interest_paid(&self) -> NonNegativeMoney {
        self.total_interest_paid
    }

    #[must_use]
    pub const fn final_arrears(&self) -> NonNegativeMoney {
        self.final_arrears
    }

    #[must_use]
    pub fn periods(&self) -> &[IncomeBondPeriodAssessment] {
        &self.periods
    }
}

/// Why an [`IncomeBondSchedule`] could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidIncomeBondSchedule {
    #[error("income-bond schedule requires at least one period")]
    Empty,
    #[error("income-bond schedule exceeds the limit of {limit} periods")]
    TooManyPeriods { limit: usize },
    #[error("non-cumulative income bond cannot begin with non-zero initial arrears")]
    NonZeroInitialArrearsForNonCumulative,
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

fn reconstruct_period_from_kernel(
    spec: &IncomeBondPeriodSpec,
    eval: scuro_kernel::income_bond::KernelIncomeBondPeriodEval,
    arrears_money: NonNegativeMoney,
    cumulative: bool,
    scale: u32,
    currency: Currency,
) -> Option<IncomeBondPeriodAssessment> {
    let avail_scale = decimal_add_sub_scale(
        spec.earnings_before_charges.amount(),
        spec.prior_fixed_charges.amount(),
    );
    let available_after_fixed = Money::new(
        scaled_i128_to_decimal_at_scale(eval.available_after_fixed, scale, avail_scale)?,
        currency,
    );

    let dist_scale = if available_after_fixed.amount() > spec.discretionary_withholding.amount() {
        decimal_add_sub_scale(
            available_after_fixed.amount(),
            spec.discretionary_withholding.amount(),
        )
    } else {
        0
    };
    let distributable_income = NonNegativeMoney::new(
        scaled_u128_to_decimal_at_scale(eval.distributable_income, scale, dist_scale)?,
        currency,
    )
    .ok()?;

    let ob_scale = if cumulative {
        decimal_add_sub_scale(spec.scheduled_coupon.amount(), arrears_money.amount())
    } else {
        spec.scheduled_coupon.amount().scale()
    };
    let total_obligation = NonNegativeMoney::new(
        scaled_u128_to_decimal_at_scale(eval.total_obligation, scale, ob_scale)?,
        currency,
    )
    .ok()?;

    let paid_scale = if distributable_income.amount() <= total_obligation.amount() {
        distributable_income.amount().scale()
    } else {
        total_obligation.amount().scale()
    };
    let interest_paid = NonNegativeMoney::new(
        scaled_u128_to_decimal_at_scale(eval.interest_paid, scale, paid_scale)?,
        currency,
    )
    .ok()?;

    let end_arr_scale = if cumulative {
        decimal_add_sub_scale(total_obligation.amount(), interest_paid.amount())
    } else {
        0
    };
    let ending_arrears = NonNegativeMoney::new(
        scaled_u128_to_decimal_at_scale(eval.ending_arrears, scale, end_arr_scale)?,
        currency,
    )
    .ok()?;

    let senior_fixed_coverage = kernel_outcome_to_scuro(
        eval.senior_fixed_coverage,
        spec.earnings_before_charges,
        spec.prior_fixed_charges,
        scale,
    )?;
    let overall_charges_scale = decimal_add_sub_scale(
        spec.prior_fixed_charges.amount(),
        spec.scheduled_coupon.amount(),
    );
    let overall_charges_u =
        decimal_to_scaled_u128(spec.prior_fixed_charges.amount(), scale)?.checked_add(
            decimal_to_scaled_u128(spec.scheduled_coupon.amount(), scale)?,
        )?;
    let overall_charges = NonNegativeMoney::new(
        scaled_u128_to_decimal_at_scale(overall_charges_u, scale, overall_charges_scale)?,
        currency,
    )
    .ok()?;
    let overall_coverage = kernel_outcome_to_scuro(
        eval.overall_coverage,
        spec.earnings_before_charges,
        overall_charges,
        scale,
    )?;

    Some(IncomeBondPeriodAssessment {
        available_after_fixed,
        distributable_income,
        total_obligation,
        interest_paid,
        ending_arrears,
        dividend_stopper_active: eval.dividend_stopper_active,
        senior_fixed_coverage,
        overall_coverage,
    })
}

pub(crate) fn try_schedule_via_kernel(
    input: &IncomeBondScheduleInput,
    cumulative: bool,
) -> Option<IncomeBondSchedule> {
    let currency = input.initial_arrears.currency();
    let mut scale = input.initial_arrears.amount().scale();
    for p in &input.periods {
        scale = scale
            .max(p.earnings_before_charges.amount().scale())
            .max(p.prior_fixed_charges.amount().scale())
            .max(p.discretionary_withholding.amount().scale())
            .max(p.scheduled_coupon.amount().scale());
    }

    let init_arrears_u = decimal_to_scaled_u128(input.initial_arrears.amount(), scale)?;
    let mut kernel_periods = Vec::with_capacity(input.periods.len());
    for p in &input.periods {
        kernel_periods.push(KernelIncomeBondPeriod {
            earnings_before_charges: decimal_to_scaled_i128(
                p.earnings_before_charges.amount(),
                scale,
            )?,
            prior_fixed_charges: decimal_to_scaled_u128(p.prior_fixed_charges.amount(), scale)?,
            discretionary_withholding: decimal_to_scaled_u128(
                p.discretionary_withholding.amount(),
                scale,
            )?,
            scheduled_coupon: decimal_to_scaled_u128(p.scheduled_coupon.amount(), scale)?,
        });
    }

    let kernel_sched =
        evaluate_income_bond_schedule(&kernel_periods, init_arrears_u, cumulative).ok()?;

    let mut arrears_money = input.initial_arrears;
    let mut total_coupons_money = NonNegativeMoney::zero(currency);
    let mut total_paid_money = NonNegativeMoney::zero(currency);
    let mut periods = Vec::with_capacity(input.periods.len());

    for (spec, &eval) in input.periods.iter().zip(kernel_sched.periods.iter()) {
        let assessment =
            reconstruct_period_from_kernel(spec, eval, arrears_money, cumulative, scale, currency)?;
        let coupons_scale =
            decimal_add_sub_scale(total_coupons_money.amount(), spec.scheduled_coupon.amount());
        let paid_scale =
            decimal_add_sub_scale(total_paid_money.amount(), assessment.interest_paid.amount());
        total_coupons_money = NonNegativeMoney::new(
            scaled_u128_to_decimal_at_scale(
                decimal_to_scaled_u128(total_coupons_money.amount(), scale)?.checked_add(
                    decimal_to_scaled_u128(spec.scheduled_coupon.amount(), scale)?,
                )?,
                scale,
                coupons_scale,
            )?,
            currency,
        )
        .ok()?;
        total_paid_money = NonNegativeMoney::new(
            scaled_u128_to_decimal_at_scale(
                decimal_to_scaled_u128(total_paid_money.amount(), scale)?
                    .checked_add(eval.interest_paid)?,
                scale,
                paid_scale,
            )?,
            currency,
        )
        .ok()?;
        arrears_money = assessment.ending_arrears;
        periods.push(assessment);
    }

    // Cross-check kernel totals against reconstructed Money totals.
    let coupons_check = decimal_to_scaled_u128(total_coupons_money.amount(), scale)?;
    let paid_check = decimal_to_scaled_u128(total_paid_money.amount(), scale)?;
    let arrears_check = decimal_to_scaled_u128(arrears_money.amount(), scale)?;
    if coupons_check != kernel_sched.total_scheduled_coupons
        || paid_check != kernel_sched.total_interest_paid
        || arrears_check != kernel_sched.final_arrears
    {
        return None;
    }

    Some(IncomeBondSchedule {
        currency,
        accrual_policy: input.accrual_policy,
        initial_arrears: input.initial_arrears,
        total_scheduled_coupons: total_coupons_money,
        total_interest_paid: total_paid_money,
        final_arrears: arrears_money,
        periods: periods.into_boxed_slice(),
    })
}

pub(crate) fn evaluate_schedule_money(
    input: &IncomeBondScheduleInput,
    cumulative: bool,
) -> Result<IncomeBondSchedule, InvalidIncomeBondSchedule> {
    let currency = input.initial_arrears.currency();
    let mut arrears = input.initial_arrears;
    let mut total_coupons = NonNegativeMoney::zero(currency);
    let mut total_paid = NonNegativeMoney::zero(currency);
    let mut periods = Vec::with_capacity(input.periods.len());

    for spec in &input.periods {
        let available_after_fixed = spec
            .earnings_before_charges
            .checked_sub(spec.prior_fixed_charges.money())?;
        let distributable_income = if available_after_fixed.amount()
            > spec.discretionary_withholding.amount()
        {
            let diff = available_after_fixed.checked_sub(spec.discretionary_withholding.money())?;
            NonNegativeMoney::try_from(diff).unwrap_or_else(|_| NonNegativeMoney::zero(currency))
        } else {
            NonNegativeMoney::zero(currency)
        };

        let total_obligation = if cumulative {
            let sum = spec.scheduled_coupon.money().checked_add(arrears.money())?;
            NonNegativeMoney::try_from(sum).unwrap_or_else(|_| NonNegativeMoney::zero(currency))
        } else {
            spec.scheduled_coupon
        };

        let interest_paid = if distributable_income.amount() <= total_obligation.amount() {
            distributable_income
        } else {
            total_obligation
        };

        let ending_arrears = if cumulative {
            let diff = total_obligation
                .money()
                .checked_sub(interest_paid.money())?;
            NonNegativeMoney::try_from(diff).unwrap_or_else(|_| NonNegativeMoney::zero(currency))
        } else {
            NonNegativeMoney::zero(currency)
        };
        let dividend_stopper_active = !ending_arrears.amount().is_zero();

        let senior_fixed_coverage =
            classify_coverage(spec.earnings_before_charges, spec.prior_fixed_charges)?;
        let overall_charges = spec
            .prior_fixed_charges
            .money()
            .checked_add(spec.scheduled_coupon.money())?;
        let overall_charges = NonNegativeMoney::try_from(overall_charges)
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        let overall_coverage = classify_coverage(spec.earnings_before_charges, overall_charges)?;

        let next_coupons = total_coupons
            .money()
            .checked_add(spec.scheduled_coupon.money())?;
        total_coupons = NonNegativeMoney::try_from(next_coupons)
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        let next_paid = total_paid.money().checked_add(interest_paid.money())?;
        total_paid = NonNegativeMoney::try_from(next_paid)
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        arrears = ending_arrears;

        periods.push(IncomeBondPeriodAssessment {
            available_after_fixed,
            distributable_income,
            total_obligation,
            interest_paid,
            ending_arrears,
            dividend_stopper_active,
            senior_fixed_coverage,
            overall_coverage,
        });
    }

    Ok(IncomeBondSchedule {
        currency,
        accrual_policy: input.accrual_policy,
        initial_arrears: input.initial_arrears,
        total_scheduled_coupons: total_coupons,
        total_interest_paid: total_paid,
        final_arrears: arrears,
        periods: periods.into_boxed_slice(),
    })
}
