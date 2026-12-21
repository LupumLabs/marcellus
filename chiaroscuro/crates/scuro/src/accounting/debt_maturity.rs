//! Near-term debt maturity wall, bank-debt fragility, sinking-fund
//! amortization, and multi-horizon refinancing solvency (Graham and Dodd,
//! *Security Analysis*, Ch. 45, pp. 591-600: Stokely Brothers vs. Douglas
//! Aircraft 1936-1938, Fisk Rubber 1930, New York Central 1932, Cities Service,
//! and Brooklyn-Manhattan Transit 1932).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::debt_maturity::{
    DebtMaturityKernelError, KernelDebtMaturityInput, KernelMaturityHorizon,
    MAX_MATURITY_HORIZONS as KERNEL_MAX_MATURITY_HORIZONS, evaluate_debt_maturity_wall,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum forward maturity horizons admitted in one Ch. 45 maturity-wall audit.
pub const MAX_MATURITY_HORIZONS: usize = KERNEL_MAX_MATURITY_HORIZONS;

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

#[allow(clippy::ref_option)] // Required by serde `serialize_with` on `Option<T>` fields.
fn serialize_opt_exact_rational<S>(
    value: &Option<ExactRational>,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    match value {
        Some(v) => serializer.serialize_some(&v.to_ratio_string()),
        None => serializer.serialize_none(),
    }
}

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn canonical_money(amount: Decimal, currency: Currency) -> Money {
    Money::new(canonical_decimal(amount), currency)
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidDebtMaturityWallAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidDebtMaturityWallAudit::Monetary(MoneyError::Overflow { currency }))
}

/// One forward horizon (e.g., annual bucket) of maturing funded debt,
/// contractual sinking-fund payments, internal cash generation, and scheduled
/// dividends.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MaturityHorizonSpec {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub scheduled_principal_maturing: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub sinking_fund_payment: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub projected_operating_cash_after_capex: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub scheduled_dividends: NonNegativeMoney,
}

fn deserialize_bounded_horizons<'de, D>(
    deserializer: D,
) -> Result<Vec<MaturityHorizonSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct HorizonsVisitor;

    impl<'de> Visitor<'de> for HorizonsVisitor {
        type Value = Vec<MaturityHorizonSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_MATURITY_HORIZONS} maturity horizons"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<MaturityHorizonSpec>()? {
                if items.len() >= MAX_MATURITY_HORIZONS {
                    return Err(A::Error::custom(format!(
                        "debt maturity audit exceeds maximum of {MAX_MATURITY_HORIZONS} horizons"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(HorizonsVisitor)
}

/// Input bundle for [`DebtMaturityWallAudit::try_new`].
///
/// `short_term_bank_debt` and `intercompany_current_debt` enter the static
/// balance-sheet liquidity ratios (`total_reported_current_liabilities`,
/// `augmented_current_liabilities`, and `bank_debt_share_of_current_liabilities`).
/// `horizons` must list only funded-debt principal maturities and sinking-fund
/// payments excluded from `total_reported_current_liabilities`, so static
/// current liabilities are never double-counted in `augmented_current_liabilities`
/// or `total_funded_debt`. The multi-horizon cash waterfall assumes reported
/// current liabilities roll over in working capital; to stress-test an unrolled
/// cash paydown of short-term bank or intercompany debt without double-counting,
/// deduct that cash outflow from `opening_unrestricted_cash` or net of
/// `projected_operating_cash_after_capex` rather than adding it to
/// `scheduled_principal_maturing`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DebtMaturityWallInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_unrestricted_cash: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub other_quick_current_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub inventory: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub other_current_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub trade_current_liabilities: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub short_term_bank_debt: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub intercompany_current_debt: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub beyond_horizon_funded_debt: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_bounded_horizons")]
    pub horizons: Vec<MaturityHorizonSpec>,
}

/// Exact Ch. 45 near-term debt maturity wall, bank-debt concentration,
/// augmented current ratio, and multi-horizon refinancing solvency audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DebtMaturityWallAudit {
    currency: Currency,
    horizon_count: usize,
    total_current_assets: NonNegativeMoney,
    total_reported_current_liabilities: NonNegativeMoney,
    total_near_term_principal_maturing: NonNegativeMoney,
    total_sinking_fund_payments: NonNegativeMoney,
    total_near_term_debt_service: NonNegativeMoney,
    augmented_current_liabilities: NonNegativeMoney,
    total_funded_debt: NonNegativeMoney,
    total_projected_operating_cash: Money,
    total_scheduled_dividends: NonNegativeMoney,
    ending_cash_before_dividends: Money,
    ending_cash_after_dividends: Money,
    min_cash_before_dividends: Money,
    min_cash_after_dividends: Money,
    first_refinancing_wall_horizon: Option<usize>,
    refinancing_required: bool,
    dividend_suspension_required: bool,
    dividend_suspension_cures_shortfall: bool,
    peak_refinancing_shortfall: NonNegativeMoney,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    reported_current_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    maturity_adjusted_current_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    bank_debt_share_of_current_liabilities: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    near_term_maturity_concentration: Option<ExactRational>,
}

/// Rejection reasons for [`DebtMaturityWallAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDebtMaturityWallAudit {
    #[error("debt maturity wall audit requires at least one forward horizon")]
    EmptyHorizons,
    #[error("debt maturity wall audit has {count} horizons, exceeding maximum {max}")]
    TooManyHorizons { count: usize, max: usize },
    #[error("monetary error in debt maturity wall audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidDebtMaturityWallAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(input: &DebtMaturityWallInput) -> Result<Currency, InvalidDebtMaturityWallAudit> {
    let currency = input.opening_unrestricted_cash.currency();
    check_currency(currency, input.other_quick_current_assets.currency())?;
    check_currency(currency, input.inventory.currency())?;
    check_currency(currency, input.other_current_assets.currency())?;
    check_currency(currency, input.trade_current_liabilities.currency())?;
    check_currency(currency, input.short_term_bank_debt.currency())?;
    check_currency(currency, input.intercompany_current_debt.currency())?;
    check_currency(currency, input.beyond_horizon_funded_debt.currency())?;
    if input.horizons.is_empty() {
        return Err(InvalidDebtMaturityWallAudit::EmptyHorizons);
    }
    if input.horizons.len() > MAX_MATURITY_HORIZONS {
        return Err(InvalidDebtMaturityWallAudit::TooManyHorizons {
            count: input.horizons.len(),
            max: MAX_MATURITY_HORIZONS,
        });
    }
    for h in &input.horizons {
        check_currency(currency, h.scheduled_principal_maturing.currency())?;
        check_currency(currency, h.sinking_fund_payment.currency())?;
        check_currency(currency, h.projected_operating_cash_after_capex.currency())?;
        check_currency(currency, h.scheduled_dividends.currency())?;
    }
    Ok(currency)
}

impl DebtMaturityWallAudit {
    /// Evaluate Ch. 45 near-term debt maturity walls, Stokely Brothers
    /// augmented current ratios, bank-debt concentration, and multi-horizon
    /// refinancing solvency across `1..=MAX_MATURITY_HORIZONS` horizons.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::debt_maturity` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidDebtMaturityWallAudit`] on empty or over-limit
    /// horizons, currency mismatch, or `Decimal` overflow/inexactness in a
    /// returned monetary summary field.
    pub fn try_new(input: &DebtMaturityWallInput) -> Result<Self, InvalidDebtMaturityWallAudit> {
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
    pub const fn horizon_count(&self) -> usize {
        self.horizon_count
    }

    #[must_use]
    pub const fn total_current_assets(&self) -> NonNegativeMoney {
        self.total_current_assets
    }

    #[must_use]
    pub const fn total_reported_current_liabilities(&self) -> NonNegativeMoney {
        self.total_reported_current_liabilities
    }

    #[must_use]
    pub const fn total_near_term_principal_maturing(&self) -> NonNegativeMoney {
        self.total_near_term_principal_maturing
    }

    #[must_use]
    pub const fn total_sinking_fund_payments(&self) -> NonNegativeMoney {
        self.total_sinking_fund_payments
    }

    #[must_use]
    pub const fn total_near_term_debt_service(&self) -> NonNegativeMoney {
        self.total_near_term_debt_service
    }

    #[must_use]
    pub const fn augmented_current_liabilities(&self) -> NonNegativeMoney {
        self.augmented_current_liabilities
    }

    #[must_use]
    pub const fn total_funded_debt(&self) -> NonNegativeMoney {
        self.total_funded_debt
    }

    #[must_use]
    pub const fn total_projected_operating_cash(&self) -> Money {
        self.total_projected_operating_cash
    }

    #[must_use]
    pub const fn total_scheduled_dividends(&self) -> NonNegativeMoney {
        self.total_scheduled_dividends
    }

    #[must_use]
    pub const fn ending_cash_before_dividends(&self) -> Money {
        self.ending_cash_before_dividends
    }

    #[must_use]
    pub const fn ending_cash_after_dividends(&self) -> Money {
        self.ending_cash_after_dividends
    }

    #[must_use]
    pub const fn min_cash_before_dividends(&self) -> Money {
        self.min_cash_before_dividends
    }

    #[must_use]
    pub const fn min_cash_after_dividends(&self) -> Money {
        self.min_cash_after_dividends
    }

    #[must_use]
    pub const fn first_refinancing_wall_horizon(&self) -> Option<usize> {
        self.first_refinancing_wall_horizon
    }

    #[must_use]
    pub const fn refinancing_required(&self) -> bool {
        self.refinancing_required
    }

    #[must_use]
    pub const fn dividend_suspension_required(&self) -> bool {
        self.dividend_suspension_required
    }

    #[must_use]
    pub const fn dividend_suspension_cures_shortfall(&self) -> bool {
        self.dividend_suspension_cures_shortfall
    }

    #[must_use]
    pub const fn peak_refinancing_shortfall(&self) -> NonNegativeMoney {
        self.peak_refinancing_shortfall
    }

    #[must_use]
    pub fn reported_current_ratio_string(&self) -> Option<String> {
        self.reported_current_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn maturity_adjusted_current_ratio_string(&self) -> Option<String> {
        self.maturity_adjusted_current_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn bank_debt_share_of_current_liabilities_ratio_string(&self) -> Option<String> {
        self.bank_debt_share_of_current_liabilities
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn near_term_maturity_concentration_ratio_string(&self) -> Option<String> {
        self.near_term_maturity_concentration
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }
}

fn common_money_scale(input: &DebtMaturityWallInput) -> u32 {
    let mut scale = input
        .opening_unrestricted_cash
        .amount()
        .normalize()
        .scale()
        .max(
            input
                .other_quick_current_assets
                .amount()
                .normalize()
                .scale(),
        )
        .max(input.inventory.amount().normalize().scale())
        .max(input.other_current_assets.amount().normalize().scale())
        .max(input.trade_current_liabilities.amount().normalize().scale())
        .max(input.short_term_bank_debt.amount().normalize().scale())
        .max(input.intercompany_current_debt.amount().normalize().scale())
        .max(
            input
                .beyond_horizon_funded_debt
                .amount()
                .normalize()
                .scale(),
        );
    for h in &input.horizons {
        scale = scale
            .max(h.scheduled_principal_maturing.amount().normalize().scale())
            .max(h.sinking_fund_payment.amount().normalize().scale())
            .max(
                h.projected_operating_cash_after_capex
                    .amount()
                    .normalize()
                    .scale(),
            )
            .max(h.scheduled_dividends.amount().normalize().scale());
    }
    scale
}

fn kernel_audit_to_scuro(
    audit: &scuro_kernel::debt_maturity::KernelDebtMaturityAudit,
    scale: u32,
    currency: Currency,
) -> Result<Option<DebtMaturityWallAudit>, InvalidDebtMaturityWallAudit> {
    let Some(ca) = scaled_u128_to_normalized_decimal(audit.total_current_assets, scale) else {
        return Ok(None);
    };
    let Some(cl) =
        scaled_u128_to_normalized_decimal(audit.total_reported_current_liabilities, scale)
    else {
        return Ok(None);
    };
    let Some(princ) = scaled_u128_to_normalized_decimal(audit.total_principal_maturing, scale)
    else {
        return Ok(None);
    };
    let Some(sf) = scaled_u128_to_normalized_decimal(audit.total_sinking_fund_payments, scale)
    else {
        return Ok(None);
    };
    let Some(ds) = scaled_u128_to_normalized_decimal(audit.total_near_term_maturities, scale)
    else {
        return Ok(None);
    };
    let Some(aug_cl) =
        scaled_u128_to_normalized_decimal(audit.augmented_current_liabilities, scale)
    else {
        return Ok(None);
    };
    let Some(fd) = scaled_u128_to_normalized_decimal(audit.total_funded_debt, scale) else {
        return Ok(None);
    };
    let Some(ocf) = scaled_i128_to_normalized_decimal(audit.total_projected_operating_cash, scale)
    else {
        return Ok(None);
    };
    let Some(divs) = scaled_u128_to_normalized_decimal(audit.total_scheduled_dividends, scale)
    else {
        return Ok(None);
    };
    let Some(end_pre) =
        scaled_i128_to_normalized_decimal(audit.ending_cash_before_dividends, scale)
    else {
        return Ok(None);
    };
    let Some(end_post) =
        scaled_i128_to_normalized_decimal(audit.ending_cash_after_dividends, scale)
    else {
        return Ok(None);
    };
    let Some(min_pre) = scaled_i128_to_normalized_decimal(audit.min_cash_before_dividends, scale)
    else {
        return Ok(None);
    };
    let Some(min_post) = scaled_i128_to_normalized_decimal(audit.min_cash_after_dividends, scale)
    else {
        return Ok(None);
    };
    let Some(peak) = scaled_u128_to_normalized_decimal(audit.peak_refinancing_shortfall, scale)
    else {
        return Ok(None);
    };

    Ok(Some(DebtMaturityWallAudit {
        currency,
        horizon_count: audit.horizon_count,
        total_current_assets: canonical_non_negative_money(ca, currency)?,
        total_reported_current_liabilities: canonical_non_negative_money(cl, currency)?,
        total_near_term_principal_maturing: canonical_non_negative_money(princ, currency)?,
        total_sinking_fund_payments: canonical_non_negative_money(sf, currency)?,
        total_near_term_debt_service: canonical_non_negative_money(ds, currency)?,
        augmented_current_liabilities: canonical_non_negative_money(aug_cl, currency)?,
        total_funded_debt: canonical_non_negative_money(fd, currency)?,
        total_projected_operating_cash: canonical_money(ocf, currency),
        total_scheduled_dividends: canonical_non_negative_money(divs, currency)?,
        ending_cash_before_dividends: canonical_money(end_pre, currency),
        ending_cash_after_dividends: canonical_money(end_post, currency),
        min_cash_before_dividends: canonical_money(min_pre, currency),
        min_cash_after_dividends: canonical_money(min_post, currency),
        first_refinancing_wall_horizon: audit.first_refinancing_wall_horizon,
        refinancing_required: audit.refinancing_required,
        dividend_suspension_required: audit.dividend_suspension_required,
        dividend_suspension_cures_shortfall: audit.dividend_suspension_cures_shortfall,
        peak_refinancing_shortfall: canonical_non_negative_money(peak, currency)?,
        reported_current_ratio: audit.reported_current_ratio.map(kernel_u128_ratio_to_exact),
        maturity_adjusted_current_ratio: audit
            .maturity_adjusted_current_ratio
            .map(kernel_u128_ratio_to_exact),
        bank_debt_share_of_current_liabilities: audit
            .bank_debt_share_of_current_liabilities
            .map(kernel_u128_ratio_to_exact),
        near_term_maturity_concentration: audit
            .near_term_maturity_concentration
            .map(kernel_u128_ratio_to_exact),
    }))
}

fn try_audit_via_kernel(
    input: &DebtMaturityWallInput,
    currency: Currency,
) -> Result<Option<DebtMaturityWallAudit>, InvalidDebtMaturityWallAudit> {
    let scale = common_money_scale(input);
    let Some(opening_unrestricted_cash) =
        decimal_to_scaled_u128(input.opening_unrestricted_cash.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(other_quick_current_assets) =
        decimal_to_scaled_u128(input.other_quick_current_assets.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(inventory) = decimal_to_scaled_u128(input.inventory.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(other_current_assets) =
        decimal_to_scaled_u128(input.other_current_assets.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(trade_current_liabilities) =
        decimal_to_scaled_u128(input.trade_current_liabilities.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(short_term_bank_debt) =
        decimal_to_scaled_u128(input.short_term_bank_debt.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(intercompany_current_debt) =
        decimal_to_scaled_u128(input.intercompany_current_debt.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(beyond_horizon_funded_debt) =
        decimal_to_scaled_u128(input.beyond_horizon_funded_debt.amount().normalize(), scale)
    else {
        return Ok(None);
    };

    let mut kernel_horizons = Vec::with_capacity(input.horizons.len());
    for h in &input.horizons {
        let Some(scheduled_principal_maturing) =
            decimal_to_scaled_u128(h.scheduled_principal_maturing.amount().normalize(), scale)
        else {
            return Ok(None);
        };
        let Some(sinking_fund_payment) =
            decimal_to_scaled_u128(h.sinking_fund_payment.amount().normalize(), scale)
        else {
            return Ok(None);
        };
        let Some(projected_operating_cash_after_capex) = decimal_to_scaled_i128(
            h.projected_operating_cash_after_capex.amount().normalize(),
            scale,
        ) else {
            return Ok(None);
        };
        let Some(scheduled_dividends) =
            decimal_to_scaled_u128(h.scheduled_dividends.amount().normalize(), scale)
        else {
            return Ok(None);
        };
        kernel_horizons.push(KernelMaturityHorizon {
            scheduled_principal_maturing,
            sinking_fund_payment,
            projected_operating_cash_after_capex,
            scheduled_dividends,
        });
    }

    let audit = match evaluate_debt_maturity_wall(
        KernelDebtMaturityInput {
            opening_unrestricted_cash,
            other_quick_current_assets,
            inventory,
            other_current_assets,
            trade_current_liabilities,
            short_term_bank_debt,
            intercompany_current_debt,
            beyond_horizon_funded_debt,
        },
        &kernel_horizons,
    ) {
        Ok(audit) => audit,
        Err(
            DebtMaturityKernelError::EmptyHorizons
            | DebtMaturityKernelError::TooManyHorizons
            | DebtMaturityKernelError::Overflow,
        ) => return Ok(None),
    };

    kernel_audit_to_scuro(&audit, scale, currency)
}

struct BigIntHorizonSummary {
    total_princ: ExactRational,
    total_sf: ExactRational,
    total_ocf: ExactRational,
    total_div: ExactRational,
    pre_cash: ExactRational,
    post_cash: ExactRational,
    min_pre: ExactRational,
    min_post: ExactRational,
    first_wall: Option<usize>,
}

fn accumulate_horizons_bigint(
    opening_cash: &ExactRational,
    horizons: &[MaturityHorizonSpec],
) -> BigIntHorizonSummary {
    let mut total_princ = ExactRational::zero();
    let mut total_sf = ExactRational::zero();
    let mut total_ocf = ExactRational::zero();
    let mut total_div = ExactRational::zero();
    let mut pre_cash = opening_cash.clone();
    let mut post_cash = opening_cash.clone();
    let mut min_pre: Option<ExactRational> = None;
    let mut min_post: Option<ExactRational> = None;
    let mut first_wall: Option<usize> = None;

    for (idx, h) in horizons.iter().enumerate() {
        let p = ExactRational::from_decimal(h.scheduled_principal_maturing.amount());
        let sf = ExactRational::from_decimal(h.sinking_fund_payment.amount());
        let ocf = ExactRational::from_decimal(h.projected_operating_cash_after_capex.amount());
        let div = ExactRational::from_decimal(h.scheduled_dividends.amount());
        let ds = p.add(&sf);

        total_princ = total_princ.add(&p);
        total_sf = total_sf.add(&sf);
        total_ocf = total_ocf.add(&ocf);
        total_div = total_div.add(&div);

        pre_cash = pre_cash.add(&ocf).sub(&ds);
        post_cash = post_cash.add(&ocf).sub(&ds).sub(&div);

        if min_pre
            .as_ref()
            .is_none_or(|cur| pre_cash.sub(cur).is_negative())
        {
            min_pre = Some(pre_cash.clone());
        }
        if min_post
            .as_ref()
            .is_none_or(|cur| post_cash.sub(cur).is_negative())
        {
            min_post = Some(post_cash.clone());
        }
        if first_wall.is_none() && pre_cash.is_negative() {
            first_wall = Some(idx);
        }
    }

    BigIntHorizonSummary {
        total_princ,
        total_sf,
        total_ocf,
        total_div,
        pre_cash,
        post_cash,
        min_pre: min_pre.unwrap_or_else(ExactRational::zero),
        min_post: min_post.unwrap_or_else(ExactRational::zero),
        first_wall,
    }
}

fn evaluate_audit_bigint(
    input: &DebtMaturityWallInput,
    currency: Currency,
) -> Result<DebtMaturityWallAudit, InvalidDebtMaturityWallAudit> {
    let cash0 = ExactRational::from_decimal(input.opening_unrestricted_cash.amount());
    let ca = cash0
        .add(&ExactRational::from_decimal(
            input.other_quick_current_assets.amount(),
        ))
        .add(&ExactRational::from_decimal(input.inventory.amount()))
        .add(&ExactRational::from_decimal(
            input.other_current_assets.amount(),
        ));
    let bank = ExactRational::from_decimal(input.short_term_bank_debt.amount());
    let cl = ExactRational::from_decimal(input.trade_current_liabilities.amount())
        .add(&bank)
        .add(&ExactRational::from_decimal(
            input.intercompany_current_debt.amount(),
        ));
    let beyond = ExactRational::from_decimal(input.beyond_horizon_funded_debt.amount());

    let h = accumulate_horizons_bigint(&cash0, &input.horizons);
    let total_ds = h.total_princ.add(&h.total_sf);
    let aug_cl = cl.add(&total_ds);
    let total_fd = total_ds.add(&beyond);

    let refinancing_required = h.min_pre.is_negative();
    let dividend_suspension_required = h.min_post.is_negative();
    let peak_shortfall = if h.min_pre.is_negative() {
        h.min_pre.abs()
    } else {
        ExactRational::zero()
    };

    let to_nn = |r: &ExactRational| -> Result<NonNegativeMoney, InvalidDebtMaturityWallAudit> {
        canonical_non_negative_money(r.to_exact_decimal(currency)?, currency)
    };
    let to_m = |r: &ExactRational| -> Result<Money, InvalidDebtMaturityWallAudit> {
        Ok(canonical_money(r.to_exact_decimal(currency)?, currency))
    };

    Ok(DebtMaturityWallAudit {
        currency,
        horizon_count: input.horizons.len(),
        total_current_assets: to_nn(&ca)?,
        total_reported_current_liabilities: to_nn(&cl)?,
        total_near_term_principal_maturing: to_nn(&h.total_princ)?,
        total_sinking_fund_payments: to_nn(&h.total_sf)?,
        total_near_term_debt_service: to_nn(&total_ds)?,
        augmented_current_liabilities: to_nn(&aug_cl)?,
        total_funded_debt: to_nn(&total_fd)?,
        total_projected_operating_cash: to_m(&h.total_ocf)?,
        total_scheduled_dividends: to_nn(&h.total_div)?,
        ending_cash_before_dividends: to_m(&h.pre_cash)?,
        ending_cash_after_dividends: to_m(&h.post_cash)?,
        min_cash_before_dividends: to_m(&h.min_pre)?,
        min_cash_after_dividends: to_m(&h.min_post)?,
        first_refinancing_wall_horizon: h.first_wall,
        refinancing_required,
        dividend_suspension_required,
        dividend_suspension_cures_shortfall: !refinancing_required && dividend_suspension_required,
        peak_refinancing_shortfall: to_nn(&peak_shortfall)?,
        reported_current_ratio: if cl.is_positive() { ca.div(&cl) } else { None },
        maturity_adjusted_current_ratio: if aug_cl.is_positive() {
            ca.div(&aug_cl)
        } else {
            None
        },
        bank_debt_share_of_current_liabilities: if cl.is_positive() {
            bank.div(&cl)
        } else {
            None
        },
        near_term_maturity_concentration: if total_fd.is_positive() {
            total_ds.div(&total_fd)
        } else {
            None
        },
    })
}

#[cfg(test)]
pub(crate) fn try_debt_maturity_via_kernel_for_test(
    input: &DebtMaturityWallInput,
) -> Result<Option<DebtMaturityWallAudit>, InvalidDebtMaturityWallAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_debt_maturity_fallback_for_test(
    input: &DebtMaturityWallInput,
) -> Result<DebtMaturityWallAudit, InvalidDebtMaturityWallAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
