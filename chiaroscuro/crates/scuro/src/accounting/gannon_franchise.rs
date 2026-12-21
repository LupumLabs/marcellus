use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;

use rust_decimal::Decimal;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::{inclusive_period_days, is_annual_period_duration};
use crate::{Currency, EconomicPeriod, Money, MoneyError, NonNegativeMoney};

/// Maximum same-customer annual expansion rate admitted in
/// [`CustomerRetentionInput`] (`5.0` = +500% expansion).
pub const MAX_SAME_CUSTOMER_EXPANSION_RATE: u32 = 5;

/// Maximum UTF-8 byte length admitted for a [`CustomerLabel`].
pub const MAX_CUSTOMER_LABEL_LEN: usize = 64;

/// Maximum disclosed major customers admitted in one
/// [`CustomerConcentrationProfile`].
pub const MAX_MAJOR_CUSTOMERS: usize = 20;

/// Minimum contiguous annual periods admitted in one [`RevenueDrawdownProfile`].
pub const MIN_RESILIENCE_YEARS: usize = 2;

/// Maximum contiguous annual periods admitted in one [`RevenueDrawdownProfile`].
pub const MAX_RESILIENCE_YEARS: usize = 20;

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

fn ensure_same_currency(expected: Currency, actual: Currency) -> Result<(), MoneyError> {
    Money::zero(expected)
        .checked_cmp(Money::zero(actual))
        .map(|_| ())
        .map_err(MoneyError::from)
}

fn exact_money(rat: &ExactRational, currency: Currency) -> Result<Money, MoneyError> {
    let amount = rat.to_exact_decimal(currency)?;
    Ok(Money::new(amount, currency))
}

fn exact_non_negative_money(
    rat: &ExactRational,
    currency: Currency,
) -> Result<NonNegativeMoney, MoneyError> {
    let amount = rat.to_exact_decimal(currency)?;
    NonNegativeMoney::new(amount, currency).map_err(|_| MoneyError::Overflow { currency })
}

fn rounded_ratio(rat: &ExactRational, currency: Currency) -> Result<Decimal, MoneyError> {
    rat.to_rounded_decimal()
        .ok_or(MoneyError::Overflow { currency })
}

/// Raw inputs for Geoff Gannon's customer-retention unit economics and
/// steady-state zero-growth operating-income adjustment.
///
/// Carries zero ambient defaults: callers supply the period's annual retention
/// rate, same-customer expansion rate, opening recurring revenue, gross new
/// revenue added, reported operating income, and total customer-acquisition
/// spend expensed through operating expenses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CustomerRetentionInput {
    pub period: EconomicPeriod,
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub annual_customer_retention_rate: Decimal,
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub same_customer_expansion_rate: Decimal,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_recurring_revenue: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub period_revenue: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub gross_new_revenue_added: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_operating_income: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub total_customer_acquisition_spend: NonNegativeMoney,
}

/// Bidirectional decomposition of expensed customer-acquisition spend relative
/// to the replacement spend required to hold the customer base flat.
///
/// * Growing franchises expense customer-acquisition growth investment through
///   SG&A, depressing reported GAAP operating income below true steady-state
///   zero-growth earning power.
/// * Harvesting businesses under-spend relative to annual customer churn,
///   inflating reported GAAP operating income above true steady-state earning
///   power by the replacement spend shortfall.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CustomerGrowthSpendDisposition {
    GrowingCustomerBase {
        maintenance_acquisition_spend: NonNegativeMoney,
        growth_acquisition_spend: NonNegativeMoney,
    },
    MaintainingCustomerBase {
        maintenance_acquisition_spend: NonNegativeMoney,
    },
    HarvestingCustomerBase {
        actual_acquisition_spend: NonNegativeMoney,
        replacement_shortfall_spend: NonNegativeMoney,
    },
    NoNewCustomerAcquisitions,
}

/// Why [`CustomerRetentionEconomics::try_new`] rejected an input.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCustomerRetention {
    #[error("retention analysis requires an annual period, got {days} days for {period:?}")]
    NonAnnualPeriod { period: EconomicPeriod, days: i64 },
    #[error("annual_customer_retention_rate must lie strictly in [0, 1)")]
    RetentionRateOutOfRange,
    #[error("same_customer_expansion_rate must lie in [-1, {MAX_SAME_CUSTOMER_EXPANSION_RATE}]")]
    ExpansionRateOutOfRange,
    #[error("opening_recurring_revenue must be strictly positive")]
    NonPositiveOpeningRecurringRevenue,
    #[error("period_revenue must be strictly positive")]
    NonPositivePeriodRevenue,
    #[error(transparent)]
    Money(#[from] MoneyError),
}

/// Exact-rational customer-retention franchise economics and steady-state
/// zero-growth operating income derived from expensed acquisition spend.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CustomerRetentionEconomics {
    period: EconomicPeriod,
    currency: Currency,
    annual_customer_retention_rate: Decimal,
    annual_churn_rate: Decimal,
    implied_average_customer_life_years: Decimal,
    same_customer_expansion_rate: Decimal,
    net_dollar_retention: Decimal,
    replacement_revenue_required: NonNegativeMoney,
    reported_operating_income: Money,
    reported_operating_margin: Decimal,
    pre_acquisition_operating_income: Money,
    pre_acquisition_operating_margin: Decimal,
    cac_per_new_revenue_dollar: Option<Decimal>,
    cac_payback_years: Option<Decimal>,
    undiscounted_ltv_to_cac: Option<Decimal>,
    growth_spend_disposition: CustomerGrowthSpendDisposition,
    steady_state_operating_income: Option<Money>,
    steady_state_operating_margin: Option<Decimal>,
}

impl CustomerRetentionEconomics {
    /// Validate retention inputs and compute exact customer lifetime, net
    /// dollar retention, CAC payback, undiscounted LTV/CAC, and steady-state
    /// zero-growth operating income.
    ///
    /// # Errors
    /// Returns [`InvalidCustomerRetention`] if the period is non-annual,
    /// retention or expansion rates fall outside valid bounds, revenues are
    /// non-positive, currencies conflict, or exact monetary arithmetic
    /// overflows or is inexact.
    pub fn try_new(input: CustomerRetentionInput) -> Result<Self, InvalidCustomerRetention> {
        let days = inclusive_period_days(input.period);
        if !is_annual_period_duration(days) {
            return Err(InvalidCustomerRetention::NonAnnualPeriod {
                period: input.period,
                days,
            });
        }
        if input.annual_customer_retention_rate < Decimal::ZERO
            || input.annual_customer_retention_rate >= Decimal::ONE
        {
            return Err(InvalidCustomerRetention::RetentionRateOutOfRange);
        }
        if input.same_customer_expansion_rate < -Decimal::ONE
            || input.same_customer_expansion_rate > Decimal::from(MAX_SAME_CUSTOMER_EXPANSION_RATE)
        {
            return Err(InvalidCustomerRetention::ExpansionRateOutOfRange);
        }

        let currency = input.opening_recurring_revenue.currency();
        ensure_same_currency(currency, input.period_revenue.currency())?;
        ensure_same_currency(currency, input.gross_new_revenue_added.currency())?;
        ensure_same_currency(currency, input.reported_operating_income.currency())?;
        ensure_same_currency(currency, input.total_customer_acquisition_spend.currency())?;

        if input.opening_recurring_revenue.amount() <= Decimal::ZERO {
            return Err(InvalidCustomerRetention::NonPositiveOpeningRecurringRevenue);
        }
        if input.period_revenue.amount() <= Decimal::ZERO {
            return Err(InvalidCustomerRetention::NonPositivePeriodRevenue);
        }

        let retention_rat = ExactRational::from_decimal(input.annual_customer_retention_rate);
        let churn_rat = ExactRational::one().sub(&retention_rat);
        let annual_churn_rate = churn_rat.to_exact_decimal(currency)?;
        let life_rat = ExactRational::one()
            .div(&churn_rat)
            .ok_or(MoneyError::Overflow { currency })?;
        let implied_average_customer_life_years = rounded_ratio(&life_rat, currency)?;

        let expansion_rat = ExactRational::from_decimal(input.same_customer_expansion_rate);
        let ndr_rat = retention_rat.mul(&ExactRational::one().add(&expansion_rat));
        let net_dollar_retention = rounded_ratio(&ndr_rat, currency)?;

        let opening_rev_rat = ExactRational::from_decimal(input.opening_recurring_revenue.amount());
        let period_rev_rat = ExactRational::from_decimal(input.period_revenue.amount());
        let gross_new_rat = ExactRational::from_decimal(input.gross_new_revenue_added.amount());
        let reported_ebit_rat =
            ExactRational::from_decimal(input.reported_operating_income.amount());
        let total_cac_rat =
            ExactRational::from_decimal(input.total_customer_acquisition_spend.amount());

        let replacement_rev_rat = opening_rev_rat.mul(&churn_rat);
        let replacement_revenue_required =
            exact_non_negative_money(&replacement_rev_rat, currency)?;

        let reported_margin_rat = reported_ebit_rat
            .div(&period_rev_rat)
            .ok_or(MoneyError::Overflow { currency })?;
        let reported_operating_margin = rounded_ratio(&reported_margin_rat, currency)?;

        let pre_acq_ebit_rat = reported_ebit_rat.add(&total_cac_rat);
        let pre_acquisition_operating_income =
            Money::new(pre_acq_ebit_rat.to_exact_decimal(currency)?, currency);
        let pre_acq_margin_rat = pre_acq_ebit_rat
            .div(&period_rev_rat)
            .ok_or(MoneyError::Overflow { currency })?;
        let pre_acquisition_operating_margin = rounded_ratio(&pre_acq_margin_rat, currency)?;

        let acq = evaluate_acquisition_spend(
            currency,
            input.total_customer_acquisition_spend,
            &gross_new_rat,
            &replacement_rev_rat,
            &total_cac_rat,
            &pre_acq_ebit_rat,
            &pre_acq_margin_rat,
            &period_rev_rat,
            &life_rat,
        )?;

        Ok(Self {
            period: input.period,
            currency,
            annual_customer_retention_rate: input.annual_customer_retention_rate.normalize(),
            annual_churn_rate,
            implied_average_customer_life_years,
            same_customer_expansion_rate: input.same_customer_expansion_rate.normalize(),
            net_dollar_retention,
            replacement_revenue_required,
            reported_operating_income: input.reported_operating_income,
            reported_operating_margin,
            pre_acquisition_operating_income,
            pre_acquisition_operating_margin,
            cac_per_new_revenue_dollar: acq.cac_per_new_revenue_dollar,
            cac_payback_years: acq.cac_payback_years,
            undiscounted_ltv_to_cac: acq.undiscounted_ltv_to_cac,
            growth_spend_disposition: acq.growth_spend_disposition,
            steady_state_operating_income: acq.steady_state_operating_income,
            steady_state_operating_margin: acq.steady_state_operating_margin,
        })
    }

    #[must_use]
    pub const fn period(&self) -> EconomicPeriod {
        self.period
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn annual_customer_retention_rate(&self) -> Decimal {
        self.annual_customer_retention_rate
    }

    #[must_use]
    pub const fn annual_churn_rate(&self) -> Decimal {
        self.annual_churn_rate
    }

    #[must_use]
    pub const fn implied_average_customer_life_years(&self) -> Decimal {
        self.implied_average_customer_life_years
    }

    #[must_use]
    pub const fn same_customer_expansion_rate(&self) -> Decimal {
        self.same_customer_expansion_rate
    }

    #[must_use]
    pub const fn net_dollar_retention(&self) -> Decimal {
        self.net_dollar_retention
    }

    #[must_use]
    pub const fn replacement_revenue_required(&self) -> NonNegativeMoney {
        self.replacement_revenue_required
    }

    #[must_use]
    pub const fn reported_operating_income(&self) -> Money {
        self.reported_operating_income
    }

    #[must_use]
    pub const fn reported_operating_margin(&self) -> Decimal {
        self.reported_operating_margin
    }

    #[must_use]
    pub const fn pre_acquisition_operating_income(&self) -> Money {
        self.pre_acquisition_operating_income
    }

    #[must_use]
    pub const fn pre_acquisition_operating_margin(&self) -> Decimal {
        self.pre_acquisition_operating_margin
    }

    #[must_use]
    pub const fn cac_per_new_revenue_dollar(&self) -> Option<Decimal> {
        self.cac_per_new_revenue_dollar
    }

    #[must_use]
    pub const fn cac_payback_years(&self) -> Option<Decimal> {
        self.cac_payback_years
    }

    #[must_use]
    pub const fn undiscounted_ltv_to_cac(&self) -> Option<Decimal> {
        self.undiscounted_ltv_to_cac
    }

    #[must_use]
    pub const fn growth_spend_disposition(&self) -> CustomerGrowthSpendDisposition {
        self.growth_spend_disposition
    }

    #[must_use]
    pub const fn steady_state_operating_income(&self) -> Option<Money> {
        self.steady_state_operating_income
    }

    #[must_use]
    pub const fn steady_state_operating_margin(&self) -> Option<Decimal> {
        self.steady_state_operating_margin
    }
}

struct AcquisitionSpendMetrics {
    cac_per_new_revenue_dollar: Option<Decimal>,
    cac_payback_years: Option<Decimal>,
    undiscounted_ltv_to_cac: Option<Decimal>,
    growth_spend_disposition: CustomerGrowthSpendDisposition,
    steady_state_operating_income: Option<Money>,
    steady_state_operating_margin: Option<Decimal>,
}

#[allow(clippy::too_many_arguments)]
fn evaluate_acquisition_spend(
    currency: Currency,
    total_cac: NonNegativeMoney,
    gross_new_rat: &ExactRational,
    replacement_rev_rat: &ExactRational,
    total_cac_rat: &ExactRational,
    pre_acq_ebit_rat: &ExactRational,
    pre_acq_margin_rat: &ExactRational,
    period_rev_rat: &ExactRational,
    life_rat: &ExactRational,
) -> Result<AcquisitionSpendMetrics, MoneyError> {
    if gross_new_rat.is_zero() {
        return Ok(AcquisitionSpendMetrics {
            cac_per_new_revenue_dollar: None,
            cac_payback_years: None,
            undiscounted_ltv_to_cac: None,
            growth_spend_disposition: CustomerGrowthSpendDisposition::NoNewCustomerAcquisitions,
            steady_state_operating_income: None,
            steady_state_operating_margin: None,
        });
    }

    let cac_per_rev_rat = total_cac_rat
        .div(gross_new_rat)
        .ok_or(MoneyError::Overflow { currency })?;
    let cac_per_rev = rounded_ratio(&cac_per_rev_rat, currency)?;

    let payback = if pre_acq_margin_rat.is_positive() {
        let payback_rat = cac_per_rev_rat
            .div(pre_acq_margin_rat)
            .ok_or(MoneyError::Overflow { currency })?;
        Some(rounded_ratio(&payback_rat, currency)?)
    } else {
        None
    };
    let ltv_to_cac = if pre_acq_margin_rat.is_positive() && total_cac_rat.is_positive() {
        let ltv_rat = pre_acq_margin_rat.mul(life_rat);
        let ratio_rat = ltv_rat
            .div(&cac_per_rev_rat)
            .ok_or(MoneyError::Overflow { currency })?;
        Some(rounded_ratio(&ratio_rat, currency)?)
    } else {
        None
    };

    let full_replacement_spend_rat = cac_per_rev_rat.mul(replacement_rev_rat);
    let steady_ebit_rat = pre_acq_ebit_rat.sub(&full_replacement_spend_rat);
    let steady_margin_rat = steady_ebit_rat
        .div(period_rev_rat)
        .ok_or(MoneyError::Overflow { currency })?;
    let steady_ebit = exact_money(&steady_ebit_rat, currency)?;
    let steady_margin = rounded_ratio(&steady_margin_rat, currency)?;

    let disposition = match gross_new_rat.cmp(replacement_rev_rat) {
        Ordering::Greater => {
            let growth_rat = total_cac_rat.sub(&full_replacement_spend_rat);
            CustomerGrowthSpendDisposition::GrowingCustomerBase {
                maintenance_acquisition_spend: exact_non_negative_money(
                    &full_replacement_spend_rat,
                    currency,
                )?,
                growth_acquisition_spend: exact_non_negative_money(&growth_rat, currency)?,
            }
        }
        Ordering::Equal => CustomerGrowthSpendDisposition::MaintainingCustomerBase {
            maintenance_acquisition_spend: total_cac,
        },
        Ordering::Less => {
            let shortfall_rat = full_replacement_spend_rat.sub(total_cac_rat);
            CustomerGrowthSpendDisposition::HarvestingCustomerBase {
                actual_acquisition_spend: total_cac,
                replacement_shortfall_spend: exact_non_negative_money(&shortfall_rat, currency)?,
            }
        }
    };

    Ok(AcquisitionSpendMetrics {
        cac_per_new_revenue_dollar: Some(cac_per_rev),
        cac_payback_years: payback,
        undiscounted_ltv_to_cac: ltv_to_cac,
        growth_spend_disposition: disposition,
        steady_state_operating_income: Some(steady_ebit),
        steady_state_operating_margin: Some(steady_margin),
    })
}

/// Bounded printable-ASCII identifier for one disclosed major customer.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct CustomerLabel(Box<str>);

impl CustomerLabel {
    /// Validate a non-empty printable ASCII customer label of at most
    /// [`MAX_CUSTOMER_LABEL_LEN`] bytes without leading or trailing spaces.
    ///
    /// # Errors
    /// Returns [`InvalidCustomerLabel`] if empty, oversized, or containing
    /// disallowed bytes.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidCustomerLabel> {
        let s = raw.into();
        if s.is_empty() {
            return Err(InvalidCustomerLabel::Empty);
        }
        if s.len() > MAX_CUSTOMER_LABEL_LEN {
            return Err(InvalidCustomerLabel::TooLong {
                limit: MAX_CUSTOMER_LABEL_LEN,
            });
        }
        if s.trim().len() != s.len() || !s.bytes().all(|b| (0x20..=0x7e).contains(&b)) {
            return Err(InvalidCustomerLabel::InvalidCharacter);
        }
        Ok(Self(s.into_boxed_str()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for CustomerLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for CustomerLabel {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct LabelVisitor;
        impl Visitor<'_> for LabelVisitor {
            type Value = CustomerLabel;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(
                    f,
                    "a printable ASCII customer label of at most {MAX_CUSTOMER_LABEL_LEN} bytes"
                )
            }

            fn visit_str<E: serde::de::Error>(self, text: &str) -> Result<Self::Value, E> {
                if text.len() > MAX_CUSTOMER_LABEL_LEN {
                    return Err(E::custom(InvalidCustomerLabel::TooLong {
                        limit: MAX_CUSTOMER_LABEL_LEN,
                    }));
                }
                CustomerLabel::try_new(text).map_err(E::custom)
            }
        }
        deserializer.deserialize_str(LabelVisitor)
    }
}

/// Why a [`CustomerLabel`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCustomerLabel {
    #[error("customer label must not be empty")]
    Empty,
    #[error("customer label exceeds the limit of {limit} bytes")]
    TooLong { limit: usize },
    #[error("customer label must be printable ASCII without leading or trailing spaces")]
    InvalidCharacter,
}

/// One disclosed major customer and its share of period revenue (`0 < share <= 1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MajorCustomerShare {
    label: CustomerLabel,
    revenue_share: Decimal,
}

impl MajorCustomerShare {
    /// Construct a validated major-customer revenue share strictly in `(0, 1]`.
    ///
    /// # Errors
    /// Returns [`InvalidCustomerConcentration::ShareOutOfRange`] if
    /// `revenue_share <= 0` or `revenue_share > 1`.
    pub fn try_new(
        label: CustomerLabel,
        revenue_share: Decimal,
    ) -> Result<Self, InvalidCustomerConcentration> {
        if revenue_share <= Decimal::ZERO || revenue_share > Decimal::ONE {
            return Err(InvalidCustomerConcentration::ShareOutOfRange);
        }
        Ok(Self {
            label,
            revenue_share: revenue_share.normalize(),
        })
    }

    #[must_use]
    pub const fn label(&self) -> &CustomerLabel {
        &self.label
    }

    #[must_use]
    pub const fn revenue_share(&self) -> Decimal {
        self.revenue_share
    }
}

impl<'de> Deserialize<'de> for MajorCustomerShare {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawShare {
            label: CustomerLabel,
            #[serde(deserialize_with = "deserialize_exact_decimal")]
            revenue_share: Decimal,
        }
        let raw = RawShare::deserialize(deserializer)?;
        Self::try_new(raw.label, raw.revenue_share).map_err(D::Error::custom)
    }
}

fn deserialize_bounded_major_customers<'de, D>(
    deserializer: D,
) -> Result<Vec<MajorCustomerShare>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedCustomersVisitor;
    impl<'de> Visitor<'de> for BoundedCustomersVisitor {
        type Value = Vec<MajorCustomerShare>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a list of at most {MAX_MAJOR_CUSTOMERS} major customer shares"
            )
        }

        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
            let mut items =
                Vec::with_capacity(seq.size_hint().unwrap_or(0).min(MAX_MAJOR_CUSTOMERS));
            while let Some(item) = seq.next_element()? {
                if items.len() >= MAX_MAJOR_CUSTOMERS {
                    return Err(A::Error::custom(
                        InvalidCustomerConcentration::TooManyCustomers {
                            limit: MAX_MAJOR_CUSTOMERS,
                        },
                    ));
                }
                items.push(item);
            }
            Ok(items)
        }
    }
    deserializer.deserialize_seq(BoundedCustomersVisitor)
}

/// Raw inputs for [`CustomerConcentrationProfile`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CustomerConcentrationInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub period_revenue: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_operating_income: Money,
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub variable_cost_ratio: Decimal,
    #[serde(deserialize_with = "deserialize_bounded_major_customers")]
    pub major_customers: Vec<MajorCustomerShare>,
}

/// Why [`CustomerConcentrationProfile::try_new`] rejected an input.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCustomerConcentration {
    #[error("period_revenue must be strictly positive")]
    NonPositivePeriodRevenue,
    #[error("variable_cost_ratio must lie in [0, 1]")]
    VariableCostRatioOutOfRange,
    #[error("major_customers must contain at least one disclosed customer")]
    EmptyCustomers,
    #[error("major_customers exceeds maximum of {limit}")]
    TooManyCustomers { limit: usize },
    #[error("duplicate customer label `{label}`")]
    DuplicateCustomer { label: CustomerLabel },
    #[error("major customer revenue_share must lie strictly in (0, 1]")]
    ShareOutOfRange,
    #[error("sum of disclosed major customer revenue shares exceeds 1")]
    TotalShareExceedsOne,
    #[error(transparent)]
    Money(#[from] MoneyError),
}

/// Operating-leverage customer concentration stress profile measuring the EBIT
/// impact of losing the largest customer or all disclosed major customers when
/// fixed operating costs remain in place.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CustomerConcentrationProfile {
    currency: Currency,
    disclosed_customer_count: usize,
    disclosed_major_revenue_share: Decimal,
    largest_customer_label: CustomerLabel,
    largest_customer_share: Decimal,
    disclosed_hhi_lower_bound: Decimal,
    contribution_margin_ratio: Decimal,
    largest_customer_contribution_margin: NonNegativeMoney,
    ebit_after_largest_customer_loss: Money,
    ebit_after_all_major_customers_loss: Money,
    largest_customer_ebit_impact_fraction: Option<Decimal>,
    revenue_loss_fraction_to_ebit_breakeven: Option<Decimal>,
    survives_largest_customer_loss: bool,
    survives_all_major_customers_loss: bool,
}

impl CustomerConcentrationProfile {
    /// Evaluate customer-concentration operating-leverage fragility.
    ///
    /// # Errors
    /// Returns [`InvalidCustomerConcentration`] if revenue is non-positive,
    /// `variable_cost_ratio` falls outside `[0, 1]`, currencies conflict,
    /// customer disclosures are empty/oversized/duplicated, or total shares
    /// exceed `1`.
    pub fn try_new(
        input: &CustomerConcentrationInput,
    ) -> Result<Self, InvalidCustomerConcentration> {
        let currency = input.period_revenue.currency();
        ensure_same_currency(currency, input.reported_operating_income.currency())?;
        if input.period_revenue.amount() <= Decimal::ZERO {
            return Err(InvalidCustomerConcentration::NonPositivePeriodRevenue);
        }
        if input.variable_cost_ratio < Decimal::ZERO || input.variable_cost_ratio > Decimal::ONE {
            return Err(InvalidCustomerConcentration::VariableCostRatioOutOfRange);
        }
        if input.major_customers.is_empty() {
            return Err(InvalidCustomerConcentration::EmptyCustomers);
        }
        if input.major_customers.len() > MAX_MAJOR_CUSTOMERS {
            return Err(InvalidCustomerConcentration::TooManyCustomers {
                limit: MAX_MAJOR_CUSTOMERS,
            });
        }

        let mut seen = BTreeSet::new();
        let mut total_share_rat = ExactRational::zero();
        let mut hhi_rat = ExactRational::zero();
        let mut largest: Option<(&CustomerLabel, ExactRational)> = None;

        for entry in &input.major_customers {
            if !seen.insert(entry.label.clone()) {
                return Err(InvalidCustomerConcentration::DuplicateCustomer {
                    label: entry.label.clone(),
                });
            }
            let share_rat = ExactRational::from_decimal(entry.revenue_share);
            total_share_rat = total_share_rat.add(&share_rat);
            hhi_rat = hhi_rat.add(&share_rat.mul(&share_rat));

            let replace = match &largest {
                None => true,
                Some((best_lbl, best_share)) => match share_rat.cmp(best_share) {
                    Ordering::Greater => true,
                    Ordering::Equal => &entry.label < *best_lbl,
                    Ordering::Less => false,
                },
            };
            if replace {
                largest = Some((&entry.label, share_rat));
            }
        }

        if total_share_rat > ExactRational::one() {
            return Err(InvalidCustomerConcentration::TotalShareExceedsOne);
        }

        let (largest_label, largest_share_rat) =
            largest.ok_or(InvalidCustomerConcentration::EmptyCustomers)?;

        let rev_rat = ExactRational::from_decimal(input.period_revenue.amount());
        let ebit_rat = ExactRational::from_decimal(input.reported_operating_income.amount());
        let var_rat = ExactRational::from_decimal(input.variable_cost_ratio);
        let cm_ratio_rat = ExactRational::one().sub(&var_rat);
        let total_cm_rat = rev_rat.mul(&cm_ratio_rat);
        let largest_cm_rat = largest_share_rat.mul(&total_cm_rat);
        let all_major_cm_rat = total_share_rat.mul(&total_cm_rat);

        let ebit_after_largest_rat = ebit_rat.sub(&largest_cm_rat);
        let ebit_after_all_rat = ebit_rat.sub(&all_major_cm_rat);

        let largest_customer_ebit_impact_fraction = if ebit_rat.is_positive() {
            let impact_rat = largest_cm_rat
                .div(&ebit_rat)
                .ok_or(MoneyError::Overflow { currency })?;
            Some(rounded_ratio(&impact_rat, currency)?)
        } else {
            None
        };
        let revenue_loss_fraction_to_ebit_breakeven =
            if ebit_rat.is_positive() && total_cm_rat.is_positive() {
                let be_rat = ebit_rat
                    .div(&total_cm_rat)
                    .ok_or(MoneyError::Overflow { currency })?;
                Some(rounded_ratio(&be_rat, currency)?)
            } else {
                None
            };

        Ok(Self {
            currency,
            disclosed_customer_count: input.major_customers.len(),
            disclosed_major_revenue_share: rounded_ratio(&total_share_rat, currency)?,
            largest_customer_label: largest_label.clone(),
            largest_customer_share: rounded_ratio(&largest_share_rat, currency)?,
            disclosed_hhi_lower_bound: rounded_ratio(&hhi_rat, currency)?,
            contribution_margin_ratio: cm_ratio_rat.to_exact_decimal(currency)?,
            largest_customer_contribution_margin: exact_non_negative_money(
                &largest_cm_rat,
                currency,
            )?,
            ebit_after_largest_customer_loss: exact_money(&ebit_after_largest_rat, currency)?,
            ebit_after_all_major_customers_loss: exact_money(&ebit_after_all_rat, currency)?,
            largest_customer_ebit_impact_fraction,
            revenue_loss_fraction_to_ebit_breakeven,
            survives_largest_customer_loss: ebit_after_largest_rat.is_positive(),
            survives_all_major_customers_loss: ebit_after_all_rat.is_positive(),
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn disclosed_customer_count(&self) -> usize {
        self.disclosed_customer_count
    }

    #[must_use]
    pub const fn disclosed_major_revenue_share(&self) -> Decimal {
        self.disclosed_major_revenue_share
    }

    #[must_use]
    pub const fn largest_customer_label(&self) -> &CustomerLabel {
        &self.largest_customer_label
    }

    #[must_use]
    pub const fn largest_customer_share(&self) -> Decimal {
        self.largest_customer_share
    }

    /// Sum of squared disclosed major-customer revenue shares (`sum(s_i^2)`),
    /// computed in exact rational arithmetic and rounded once nearest-even to
    /// `Decimal`. Provides a lower bound on full-base HHI when undisclosed
    /// customers remain.
    #[must_use]
    pub const fn disclosed_hhi_lower_bound(&self) -> Decimal {
        self.disclosed_hhi_lower_bound
    }

    #[must_use]
    pub const fn contribution_margin_ratio(&self) -> Decimal {
        self.contribution_margin_ratio
    }

    #[must_use]
    pub const fn largest_customer_contribution_margin(&self) -> NonNegativeMoney {
        self.largest_customer_contribution_margin
    }

    #[must_use]
    pub const fn ebit_after_largest_customer_loss(&self) -> Money {
        self.ebit_after_largest_customer_loss
    }

    #[must_use]
    pub const fn ebit_after_all_major_customers_loss(&self) -> Money {
        self.ebit_after_all_major_customers_loss
    }

    #[must_use]
    pub const fn largest_customer_ebit_impact_fraction(&self) -> Option<Decimal> {
        self.largest_customer_ebit_impact_fraction
    }

    #[must_use]
    pub const fn revenue_loss_fraction_to_ebit_breakeven(&self) -> Option<Decimal> {
        self.revenue_loss_fraction_to_ebit_breakeven
    }

    #[must_use]
    pub const fn survives_largest_customer_loss(&self) -> bool {
        self.survives_largest_customer_loss
    }

    #[must_use]
    pub const fn survives_all_major_customers_loss(&self) -> bool {
        self.survives_all_major_customers_loss
    }
}

/// One annual observation admitted to [`RevenueDrawdownProfile`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnnualRevenueResilienceObservation {
    pub period: EconomicPeriod,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub revenue: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub operating_income: Money,
}

/// Why [`RevenueDrawdownProfile::try_new`] rejected a history.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidRevenueDrawdownProfile {
    #[error("revenue drawdown profile requires at least {minimum} contiguous annual periods")]
    TooFewPeriods { minimum: usize },
    #[error("revenue drawdown profile exceeds maximum of {limit} periods")]
    TooManyPeriods { limit: usize },
    #[error("observation period {period:?} has {days} days, outside annual bounds")]
    NonAnnualPeriod { period: EconomicPeriod, days: i64 },
    #[error("periods are not strictly contiguous ({previous:?} vs {next:?})")]
    NonContiguousPeriods {
        previous: EconomicPeriod,
        next: EconomicPeriod,
    },
    #[error(transparent)]
    Money(#[from] MoneyError),
}

/// Multi-year peak-to-trough revenue drawdown and operating-profitability streak
/// profile across contiguous annual periods.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct RevenueDrawdownProfile {
    currency: Currency,
    years_observed: usize,
    max_peak_to_trough_revenue_drawdown: Decimal,
    drawdown_peak_period: Option<EconomicPeriod>,
    drawdown_trough_period: Option<EconomicPeriod>,
    operating_profitable_years: usize,
    max_consecutive_operating_profit_streak: usize,
    unbroken_operating_profitability: bool,
    revenue_growth_years: usize,
    max_consecutive_revenue_growth_streak: usize,
}

impl RevenueDrawdownProfile {
    /// Evaluate multi-year peak-to-trough revenue drawdown and unbroken
    /// operating-profitability streaks across `observations`.
    ///
    /// # Errors
    /// Returns [`InvalidRevenueDrawdownProfile`] when observation count is
    /// outside `MIN_RESILIENCE_YEARS..=MAX_RESILIENCE_YEARS`, any period is
    /// non-annual or non-contiguous, or currencies conflict.
    pub fn try_new(
        observations: &[AnnualRevenueResilienceObservation],
    ) -> Result<Self, InvalidRevenueDrawdownProfile> {
        if observations.len() < MIN_RESILIENCE_YEARS {
            return Err(InvalidRevenueDrawdownProfile::TooFewPeriods {
                minimum: MIN_RESILIENCE_YEARS,
            });
        }
        if observations.len() > MAX_RESILIENCE_YEARS {
            return Err(InvalidRevenueDrawdownProfile::TooManyPeriods {
                limit: MAX_RESILIENCE_YEARS,
            });
        }

        let currency = observations[0].revenue.currency();
        let mut running_peak: Option<(EconomicPeriod, ExactRational)> = None;
        let mut worst_drawdown = ExactRational::zero();
        let mut drawdown_peak_period = None;
        let mut drawdown_trough_period = None;

        let mut operating_profitable_years = 0_usize;
        let mut current_profit_streak = 0_usize;
        let mut max_profit_streak = 0_usize;

        let mut revenue_growth_years = 0_usize;
        let mut current_growth_streak = 0_usize;
        let mut max_growth_streak = 0_usize;

        for (idx, obs) in observations.iter().enumerate() {
            ensure_same_currency(currency, obs.revenue.currency())?;
            ensure_same_currency(currency, obs.operating_income.currency())?;

            let days = inclusive_period_days(obs.period);
            if !is_annual_period_duration(days) {
                return Err(InvalidRevenueDrawdownProfile::NonAnnualPeriod {
                    period: obs.period,
                    days,
                });
            }
            if idx > 0 {
                let prev = observations[idx - 1];
                if prev.period.end().next_day() != Some(obs.period.start()) {
                    return Err(InvalidRevenueDrawdownProfile::NonContiguousPeriods {
                        previous: prev.period,
                        next: obs.period,
                    });
                }
                if obs.revenue.amount() > prev.revenue.amount() {
                    revenue_growth_years += 1;
                    current_growth_streak += 1;
                    max_growth_streak = max_growth_streak.max(current_growth_streak);
                } else {
                    current_growth_streak = 0;
                }
            }

            if obs.operating_income.amount() > Decimal::ZERO {
                operating_profitable_years += 1;
                current_profit_streak += 1;
                max_profit_streak = max_profit_streak.max(current_profit_streak);
            } else {
                current_profit_streak = 0;
            }

            let rev_rat = ExactRational::from_decimal(obs.revenue.amount());
            match &running_peak {
                None => {
                    if rev_rat.is_positive() {
                        running_peak = Some((obs.period, rev_rat));
                    }
                }
                Some((peak_period, peak_rev)) => {
                    if rev_rat >= *peak_rev {
                        running_peak = Some((obs.period, rev_rat));
                    } else {
                        let dd = rev_rat
                            .sub(peak_rev)
                            .div(peak_rev)
                            .ok_or(MoneyError::Overflow { currency })?;
                        if dd < worst_drawdown {
                            worst_drawdown = dd;
                            drawdown_peak_period = Some(*peak_period);
                            drawdown_trough_period = Some(obs.period);
                        }
                    }
                }
            }
        }

        let years_observed = observations.len();
        Ok(Self {
            currency,
            years_observed,
            max_peak_to_trough_revenue_drawdown: rounded_ratio(&worst_drawdown, currency)?,
            drawdown_peak_period,
            drawdown_trough_period,
            operating_profitable_years,
            max_consecutive_operating_profit_streak: max_profit_streak,
            unbroken_operating_profitability: operating_profitable_years == years_observed,
            revenue_growth_years,
            max_consecutive_revenue_growth_streak: max_growth_streak,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn years_observed(&self) -> usize {
        self.years_observed
    }

    /// Worst peak-to-trough revenue decline `(trough - prior_peak) / prior_peak`
    /// in `[-1, 0]`, computed in exact rational arithmetic and rounded once
    /// nearest-even to `Decimal` (or `0` if revenue never fell below a prior
    /// positive peak). Peak and trough periods are selected using exact
    /// unrounded comparisons, so an extremely small genuine decline may retain
    /// populated periods even if the rounded decimal is `0`.
    #[must_use]
    pub const fn max_peak_to_trough_revenue_drawdown(&self) -> Decimal {
        self.max_peak_to_trough_revenue_drawdown
    }

    #[must_use]
    pub const fn drawdown_peak_period(&self) -> Option<EconomicPeriod> {
        self.drawdown_peak_period
    }

    #[must_use]
    pub const fn drawdown_trough_period(&self) -> Option<EconomicPeriod> {
        self.drawdown_trough_period
    }

    #[must_use]
    pub const fn operating_profitable_years(&self) -> usize {
        self.operating_profitable_years
    }

    #[must_use]
    pub const fn max_consecutive_operating_profit_streak(&self) -> usize {
        self.max_consecutive_operating_profit_streak
    }

    #[must_use]
    pub const fn unbroken_operating_profitability(&self) -> bool {
        self.unbroken_operating_profitability
    }

    #[must_use]
    pub const fn revenue_growth_years(&self) -> usize {
        self.revenue_growth_years
    }

    #[must_use]
    pub const fn max_consecutive_revenue_growth_streak(&self) -> usize {
        self.max_consecutive_revenue_growth_streak
    }
}
