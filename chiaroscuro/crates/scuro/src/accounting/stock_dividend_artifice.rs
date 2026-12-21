//! Holding-company fictitious stock-dividend valuation and consolidated
//! look-through earnings audit (Graham and Dodd, *Security Analysis*, Ch. 33,
//! pp. 442-444, and Ch. 30: Tobacco Products Corporation / United Cigar Stores
//! 1926 and the 1929 New York Stock Exchange stock-dividend rule).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::stock_dividend_artifice::{
    KernelStockDividendArtificeInput, StockDividendArtificeKernelError,
    evaluate_stock_dividend_artifice,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::decimal_to_scaled_u128;
use crate::{Currency, Money, NonNegativeMoney, ShareQuantity};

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
    NonNegativeMoney::try_from(money).map_err(serde::de::Error::custom)
}

fn deserialize_exact_share_quantity<'de, D>(deserializer: D) -> Result<ShareQuantity, D::Error>
where
    D: Deserializer<'de>,
{
    let raw = deserialize_exact_decimal(deserializer)?;
    ShareQuantity::new(raw).map_err(serde::de::Error::custom)
}

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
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

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn decimal_to_bigint_scaled(value: Decimal, target_scale: u32) -> BigInt {
    let norm = value.normalize();
    let scale = norm.scale();
    let mantissa = BigInt::from(norm.mantissa());
    if target_scale >= scale {
        mantissa * pow10_bigint(target_scale - scale)
    } else {
        mantissa / pow10_bigint(scale - target_scale)
    }
}

fn decimal_to_scaled_i128(value: Decimal, target_scale: u32) -> Option<i128> {
    let norm = value.normalize();
    let scale = norm.scale();
    if scale > target_scale {
        return None;
    }
    let factor = 10i128.checked_pow(target_scale - scale)?;
    norm.mantissa().checked_mul(factor)
}

fn kernel_scaled_i128_to_exact(value: i128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_eps_i128_to_exact(value: RationalI128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

/// Strictly price-free inputs for [`StockDividendArtificeAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StockDividendArtificeInput {
    /// Parent standalone net income after interest and taxes, excluding affiliate dividends.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub parent_standalone_net_income: Money,
    /// Parent preferred / Class A dividends and other prior distributions not already
    /// deducted from `parent_standalone_net_income` (explicitly excluding bond interest
    /// already expensed in standalone net income).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub parent_preferred_dividends: NonNegativeMoney,
    /// Parent common shares outstanding (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub parent_common_shares: ShareQuantity,
    /// Parent's ownership fraction in the subsidiary in `(0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub ownership_fraction: Decimal,
    /// Cash dividends received by the parent from the subsidiary.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_dividends_received: NonNegativeMoney,
    /// Value booked into parent income for stock dividends received from the subsidiary.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub stock_dividend_booked_income: NonNegativeMoney,
    /// Amount charged by the subsidiary against earned surplus for those stock dividends.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub stock_dividend_subsidiary_surplus_charge: NonNegativeMoney,
    /// Subsidiary's reported net earnings available for its common stock.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub subsidiary_reported_earnings: Money,
    /// Non-operating revaluation appreciation included in subsidiary reported earnings.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub subsidiary_fictitious_revaluation_in_earnings: NonNegativeMoney,
}

/// Rejection reasons for [`StockDividendArtificeAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidStockDividendArtificeAudit {
    /// Monetary inputs carried mismatched currencies.
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    /// Parent common share count must be strictly positive.
    ZeroCommonShares,
    /// Subsidiary ownership fraction must lie in `(0, 1]`.
    InvalidOwnershipFraction,
}

impl fmt::Display for InvalidStockDividendArtificeAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroCommonShares => {
                write!(f, "parent common share count must be strictly positive")
            }
            Self::InvalidOwnershipFraction => {
                write!(f, "ownership fraction must lie in (0, 1]")
            }
        }
    }
}

impl std::error::Error for InvalidStockDividendArtificeAudit {}

/// Verified holding-company stock-dividend valuation and consolidation audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StockDividendArtificeAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    parent_reported_total_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    parent_reported_common_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    stock_dividend_markup_over_surplus: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    nyse_capped_total_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    nyse_capped_common_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    subsidiary_true_operating_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    parent_share_of_subsidiary_reported_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    parent_share_of_subsidiary_true_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    consolidated_true_total_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    consolidated_true_common_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    excess_payout_over_sub_reported_component: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    fictitious_revaluation_pass_through: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_parent_overstatement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    nyse_capped_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    consolidated_true_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    overstatement_per_share: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    stock_dividend_markup_multiple: Option<ExactRational>,
    nyse_stock_dividend_rule_violated: bool,
    subsidiary_revaluation_artifice_present: bool,
    parent_overstates_consolidated_earnings: bool,
    masked_consolidated_deficit: bool,
}

impl StockDividendArtificeAudit {
    /// Evaluates parent stock-dividend income padding, NYSE 1929 surplus-charge
    /// capping, and consolidated look-through earning power.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidStockDividendArtificeAudit`] if currencies mismatch,
    /// `parent_common_shares` is zero, or `ownership_fraction` is outside `(0, 1]`.
    pub fn try_new(
        input: &StockDividendArtificeInput,
    ) -> Result<Self, InvalidStockDividendArtificeAudit> {
        let currency = input.parent_standalone_net_income.currency();
        for other in [
            input.parent_preferred_dividends.currency(),
            input.cash_dividends_received.currency(),
            input.stock_dividend_booked_income.currency(),
            input.stock_dividend_subsidiary_surplus_charge.currency(),
            input.subsidiary_reported_earnings.currency(),
            input
                .subsidiary_fictitious_revaluation_in_earnings
                .currency(),
        ] {
            if other != currency {
                return Err(InvalidStockDividendArtificeAudit::CurrencyMismatch {
                    expected: currency,
                    actual: other,
                });
            }
        }
        if input.parent_common_shares.amount().is_zero() {
            return Err(InvalidStockDividendArtificeAudit::ZeroCommonShares);
        }
        let own = canonical_decimal(input.ownership_fraction);
        if own <= Decimal::ZERO || own > Decimal::ONE {
            return Err(InvalidStockDividendArtificeAudit::InvalidOwnershipFraction);
        }

        if let Some(audit) = Self::try_kernel_fast_path(input, currency, own)? {
            return Ok(audit);
        }
        Ok(Self::evaluate_bigint(input, currency, own))
    }

    #[allow(clippy::too_many_lines)]
    fn try_kernel_fast_path(
        input: &StockDividendArtificeInput,
        currency: Currency,
        own: Decimal,
    ) -> Result<Option<Self>, InvalidStockDividendArtificeAudit> {
        let m_scale = [
            input
                .parent_standalone_net_income
                .amount()
                .normalize()
                .scale(),
            input
                .parent_preferred_dividends
                .amount()
                .normalize()
                .scale(),
            input.cash_dividends_received.amount().normalize().scale(),
            input
                .stock_dividend_booked_income
                .amount()
                .normalize()
                .scale(),
            input
                .stock_dividend_subsidiary_surplus_charge
                .amount()
                .normalize()
                .scale(),
            input
                .subsidiary_reported_earnings
                .amount()
                .normalize()
                .scale(),
            input
                .subsidiary_fictitious_revaluation_in_earnings
                .amount()
                .normalize()
                .scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);
        let s_scale = input.parent_common_shares.amount().normalize().scale();

        let (
            Some(parent_standalone_net_income),
            Some(parent_preferred_dividends),
            Some(parent_common_shares),
            Some(ownership_num),
            Some(ownership_den),
            Some(cash_dividends_received),
            Some(stock_dividend_booked_income),
            Some(stock_dividend_subsidiary_surplus_charge),
            Some(subsidiary_reported_earnings),
            Some(subsidiary_fictitious_revaluation_in_earnings),
        ) = (
            decimal_to_scaled_i128(
                input.parent_standalone_net_income.amount().normalize(),
                m_scale,
            ),
            decimal_to_scaled_u128(
                input.parent_preferred_dividends.amount().normalize(),
                m_scale,
            ),
            decimal_to_scaled_u128(input.parent_common_shares.amount().normalize(), s_scale),
            u128::try_from(own.mantissa()).ok(),
            10u128.checked_pow(own.scale()),
            decimal_to_scaled_u128(input.cash_dividends_received.amount().normalize(), m_scale),
            decimal_to_scaled_u128(
                input.stock_dividend_booked_income.amount().normalize(),
                m_scale,
            ),
            decimal_to_scaled_u128(
                input
                    .stock_dividend_subsidiary_surplus_charge
                    .amount()
                    .normalize(),
                m_scale,
            ),
            decimal_to_scaled_i128(
                input.subsidiary_reported_earnings.amount().normalize(),
                m_scale,
            ),
            decimal_to_scaled_u128(
                input
                    .subsidiary_fictitious_revaluation_in_earnings
                    .amount()
                    .normalize(),
                m_scale,
            ),
        )
        else {
            return Ok(None);
        };

        let kernel_input = KernelStockDividendArtificeInput {
            parent_standalone_net_income,
            parent_preferred_dividends,
            parent_common_shares,
            ownership_num,
            ownership_den,
            cash_dividends_received,
            stock_dividend_booked_income,
            stock_dividend_subsidiary_surplus_charge,
            subsidiary_reported_earnings,
            subsidiary_fictitious_revaluation_in_earnings,
        };

        match evaluate_stock_dividend_artifice(kernel_input) {
            Ok(k) => Ok(Some(Self {
                currency,
                parent_reported_total_income: kernel_scaled_i128_to_exact(
                    k.parent_reported_total_income,
                    m_scale,
                ),
                parent_reported_common_earnings: kernel_scaled_i128_to_exact(
                    k.parent_reported_common_earnings,
                    m_scale,
                ),
                stock_dividend_markup_over_surplus: kernel_scaled_i128_to_exact(
                    k.stock_dividend_markup_over_surplus,
                    m_scale,
                ),
                nyse_capped_total_income: kernel_scaled_i128_to_exact(
                    k.nyse_capped_total_income,
                    m_scale,
                ),
                nyse_capped_common_earnings: kernel_scaled_i128_to_exact(
                    k.nyse_capped_common_earnings,
                    m_scale,
                ),
                subsidiary_true_operating_earnings: kernel_scaled_i128_to_exact(
                    k.subsidiary_true_operating_earnings,
                    m_scale,
                ),
                parent_share_of_subsidiary_reported_earnings: kernel_scaled_i128_ratio_to_exact(
                    k.parent_share_of_subsidiary_reported_earnings,
                    m_scale,
                ),
                parent_share_of_subsidiary_true_earnings: kernel_scaled_i128_ratio_to_exact(
                    k.parent_share_of_subsidiary_true_earnings,
                    m_scale,
                ),
                consolidated_true_total_income: kernel_scaled_i128_ratio_to_exact(
                    k.consolidated_true_total_income,
                    m_scale,
                ),
                consolidated_true_common_earnings: kernel_scaled_i128_ratio_to_exact(
                    k.consolidated_true_common_earnings,
                    m_scale,
                ),
                excess_payout_over_sub_reported_component: kernel_scaled_i128_ratio_to_exact(
                    k.excess_payout_over_sub_reported_component,
                    m_scale,
                ),
                fictitious_revaluation_pass_through: kernel_scaled_u128_ratio_to_exact(
                    k.fictitious_revaluation_pass_through,
                    m_scale,
                ),
                total_parent_overstatement: kernel_scaled_i128_ratio_to_exact(
                    k.total_parent_overstatement,
                    m_scale,
                ),
                reported_eps: kernel_eps_i128_to_exact(k.reported_eps, m_scale, s_scale),
                nyse_capped_eps: kernel_eps_i128_to_exact(k.nyse_capped_eps, m_scale, s_scale),
                consolidated_true_eps: kernel_eps_i128_to_exact(
                    k.consolidated_true_eps,
                    m_scale,
                    s_scale,
                ),
                overstatement_per_share: kernel_eps_i128_to_exact(
                    k.overstatement_per_share,
                    m_scale,
                    s_scale,
                ),
                stock_dividend_markup_multiple: k
                    .stock_dividend_markup_multiple
                    .map(kernel_u128_ratio_to_exact),
                nyse_stock_dividend_rule_violated: k.nyse_stock_dividend_rule_violated,
                subsidiary_revaluation_artifice_present: k.subsidiary_revaluation_artifice_present,
                parent_overstates_consolidated_earnings: k.parent_overstates_consolidated_earnings,
                masked_consolidated_deficit: k.masked_consolidated_deficit,
            })),
            Err(StockDividendArtificeKernelError::Overflow) => Ok(None),
            Err(StockDividendArtificeKernelError::ZeroCommonShares) => {
                Err(InvalidStockDividendArtificeAudit::ZeroCommonShares)
            }
            Err(StockDividendArtificeKernelError::InvalidOwnershipFraction) => {
                Err(InvalidStockDividendArtificeAudit::InvalidOwnershipFraction)
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn evaluate_bigint(
        input: &StockDividendArtificeInput,
        currency: Currency,
        own: Decimal,
    ) -> Self {
        let m_scale = [
            input
                .parent_standalone_net_income
                .amount()
                .normalize()
                .scale(),
            input
                .parent_preferred_dividends
                .amount()
                .normalize()
                .scale(),
            input.cash_dividends_received.amount().normalize().scale(),
            input
                .stock_dividend_booked_income
                .amount()
                .normalize()
                .scale(),
            input
                .stock_dividend_subsidiary_surplus_charge
                .amount()
                .normalize()
                .scale(),
            input
                .subsidiary_reported_earnings
                .amount()
                .normalize()
                .scale(),
            input
                .subsidiary_fictitious_revaluation_in_earnings
                .amount()
                .normalize()
                .scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);
        let s_scale = input.parent_common_shares.amount().normalize().scale();
        let m_den = pow10_bigint(m_scale);
        let s_den = pow10_bigint(s_scale);

        let standalone =
            decimal_to_bigint_scaled(input.parent_standalone_net_income.amount(), m_scale);
        let preferred =
            decimal_to_bigint_scaled(input.parent_preferred_dividends.amount(), m_scale);
        let shares = decimal_to_bigint_scaled(input.parent_common_shares.amount(), s_scale);
        let own_num = BigInt::from(own.mantissa());
        let own_den = pow10_bigint(own.scale());
        let cash_div = decimal_to_bigint_scaled(input.cash_dividends_received.amount(), m_scale);
        let booked = decimal_to_bigint_scaled(input.stock_dividend_booked_income.amount(), m_scale);
        let surplus_chg = decimal_to_bigint_scaled(
            input.stock_dividend_subsidiary_surplus_charge.amount(),
            m_scale,
        );
        let sub_rep =
            decimal_to_bigint_scaled(input.subsidiary_reported_earnings.amount(), m_scale);
        let sub_reval = decimal_to_bigint_scaled(
            input.subsidiary_fictitious_revaluation_in_earnings.amount(),
            m_scale,
        );

        let rep_tot = &standalone + &cash_div + &booked;
        let rep_com = &rep_tot - &preferred;
        let markup = &booked - &surplus_chg;
        let nyse_div = if booked <= surplus_chg {
            &booked
        } else {
            &surplus_chg
        };
        let nyse_tot = &standalone + &cash_div + nyse_div;
        let nyse_com = &nyse_tot - &preferred;
        let sub_true = &sub_rep - &sub_reval;

        let own_m_den = &own_den * &m_den;
        let cons_tot_num = &standalone * &own_den + &sub_true * &own_num;
        let cons_com_num = &cons_tot_num - &preferred * &own_den;
        let excess_num = (&cash_div + &surplus_chg) * &own_den - &sub_rep * &own_num;
        let over_num = (&cash_div + &booked) * &own_den - &sub_true * &own_num;

        let stock_dividend_markup_multiple = if surplus_chg.is_zero() {
            None
        } else {
            Some(ExactRational::new_reduced(
                booked.clone(),
                surplus_chg.clone(),
            ))
        };

        let nyse_stock_dividend_rule_violated = booked > surplus_chg;
        let subsidiary_revaluation_artifice_present = !sub_reval.is_zero();
        let parent_overstates_consolidated_earnings = over_num.is_positive();
        let masked_consolidated_deficit = !rep_com.is_negative() && cons_com_num.is_negative();

        Self {
            currency,
            parent_reported_total_income: ExactRational::new_reduced(rep_tot, m_den.clone()),
            parent_reported_common_earnings: ExactRational::new_reduced(
                rep_com.clone(),
                m_den.clone(),
            ),
            stock_dividend_markup_over_surplus: ExactRational::new_reduced(markup, m_den.clone()),
            nyse_capped_total_income: ExactRational::new_reduced(nyse_tot, m_den.clone()),
            nyse_capped_common_earnings: ExactRational::new_reduced(
                nyse_com.clone(),
                m_den.clone(),
            ),
            subsidiary_true_operating_earnings: ExactRational::new_reduced(
                sub_true.clone(),
                m_den.clone(),
            ),
            parent_share_of_subsidiary_reported_earnings: ExactRational::new_reduced(
                &sub_rep * &own_num,
                own_m_den.clone(),
            ),
            parent_share_of_subsidiary_true_earnings: ExactRational::new_reduced(
                &sub_true * &own_num,
                own_m_den.clone(),
            ),
            consolidated_true_total_income: ExactRational::new_reduced(
                cons_tot_num,
                own_m_den.clone(),
            ),
            consolidated_true_common_earnings: ExactRational::new_reduced(
                cons_com_num.clone(),
                own_m_den.clone(),
            ),
            excess_payout_over_sub_reported_component: ExactRational::new_reduced(
                excess_num,
                own_m_den.clone(),
            ),
            fictitious_revaluation_pass_through: ExactRational::new_reduced(
                &sub_reval * &own_num,
                own_m_den.clone(),
            ),
            total_parent_overstatement: ExactRational::new_reduced(
                over_num.clone(),
                own_m_den.clone(),
            ),
            reported_eps: ExactRational::new_reduced(&rep_com * &s_den, &m_den * &shares),
            nyse_capped_eps: ExactRational::new_reduced(&nyse_com * &s_den, &m_den * &shares),
            consolidated_true_eps: ExactRational::new_reduced(
                cons_com_num * &s_den,
                &own_m_den * &shares,
            ),
            overstatement_per_share: ExactRational::new_reduced(
                over_num * &s_den,
                &own_m_den * &shares,
            ),
            stock_dividend_markup_multiple,
            nyse_stock_dividend_rule_violated,
            subsidiary_revaluation_artifice_present,
            parent_overstates_consolidated_earnings,
            masked_consolidated_deficit,
        }
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn parent_reported_total_income_ratio_string(&self) -> String {
        self.parent_reported_total_income.to_ratio_string()
    }

    #[must_use]
    pub fn parent_reported_common_earnings_ratio_string(&self) -> String {
        self.parent_reported_common_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn stock_dividend_markup_over_surplus_ratio_string(&self) -> String {
        self.stock_dividend_markup_over_surplus.to_ratio_string()
    }

    #[must_use]
    pub fn nyse_capped_total_income_ratio_string(&self) -> String {
        self.nyse_capped_total_income.to_ratio_string()
    }

    #[must_use]
    pub fn nyse_capped_common_earnings_ratio_string(&self) -> String {
        self.nyse_capped_common_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn subsidiary_true_operating_earnings_ratio_string(&self) -> String {
        self.subsidiary_true_operating_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn parent_share_of_subsidiary_reported_earnings_ratio_string(&self) -> String {
        self.parent_share_of_subsidiary_reported_earnings
            .to_ratio_string()
    }

    #[must_use]
    pub fn parent_share_of_subsidiary_true_earnings_ratio_string(&self) -> String {
        self.parent_share_of_subsidiary_true_earnings
            .to_ratio_string()
    }

    #[must_use]
    pub fn consolidated_true_total_income_ratio_string(&self) -> String {
        self.consolidated_true_total_income.to_ratio_string()
    }

    #[must_use]
    pub fn consolidated_true_common_earnings_ratio_string(&self) -> String {
        self.consolidated_true_common_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn excess_payout_over_sub_reported_component_ratio_string(&self) -> String {
        self.excess_payout_over_sub_reported_component
            .to_ratio_string()
    }

    #[must_use]
    pub fn fictitious_revaluation_pass_through_ratio_string(&self) -> String {
        self.fictitious_revaluation_pass_through.to_ratio_string()
    }

    #[must_use]
    pub fn total_parent_overstatement_ratio_string(&self) -> String {
        self.total_parent_overstatement.to_ratio_string()
    }

    #[must_use]
    pub fn reported_eps_ratio_string(&self) -> String {
        self.reported_eps.to_ratio_string()
    }

    #[must_use]
    pub fn nyse_capped_eps_ratio_string(&self) -> String {
        self.nyse_capped_eps.to_ratio_string()
    }

    #[must_use]
    pub fn consolidated_true_eps_ratio_string(&self) -> String {
        self.consolidated_true_eps.to_ratio_string()
    }

    #[must_use]
    pub fn overstatement_per_share_ratio_string(&self) -> String {
        self.overstatement_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn stock_dividend_markup_multiple_ratio_string(&self) -> Option<String> {
        self.stock_dividend_markup_multiple
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn nyse_stock_dividend_rule_violated(&self) -> bool {
        self.nyse_stock_dividend_rule_violated
    }

    #[must_use]
    pub const fn subsidiary_revaluation_artifice_present(&self) -> bool {
        self.subsidiary_revaluation_artifice_present
    }

    #[must_use]
    pub const fn parent_overstates_consolidated_earnings(&self) -> bool {
        self.parent_overstates_consolidated_earnings
    }

    #[must_use]
    pub const fn masked_consolidated_deficit(&self) -> bool {
        self.masked_consolidated_deficit
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn dec(s: &str) -> Decimal {
        Decimal::from_str_exact(s).expect("valid decimal literal")
    }

    fn usd(v: Decimal) -> Money {
        Money::new(v, Currency::USD)
    }

    fn nn_usd(v: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(usd(v)).expect("non-negative USD")
    }

    fn sh(v: Decimal) -> ShareQuantity {
        ShareQuantity::new(v).expect("valid shares")
    }

    #[test]
    fn tobacco_products_1926_exact_consolidation() {
        let input = StockDividendArtificeInput {
            parent_standalone_net_income: usd(dec("2100000.00")),
            parent_preferred_dividends: nn_usd(dec("3136000.00")),
            parent_common_shares: sh(dec("659455.00")),
            ownership_fraction: dec("0.80"),
            cash_dividends_received: nn_usd(dec("2950000.00")),
            stock_dividend_booked_income: nn_usd(dec("5340000.00")),
            stock_dividend_subsidiary_surplus_charge: nn_usd(dec("1840000.00")),
            subsidiary_reported_earnings: usd(dec("9722000.00")),
            subsidiary_fictitious_revaluation_in_earnings: nn_usd(dec("2437000.00")),
        };
        let audit = StockDividendArtificeAudit::try_new(&input).expect("Tobacco Products valid");
        assert_eq!(
            audit.parent_reported_common_earnings_ratio_string(),
            "7254000"
        );
        assert_eq!(
            audit.consolidated_true_common_earnings_ratio_string(),
            "4792000"
        );
        assert_eq!(audit.total_parent_overstatement_ratio_string(), "2462000");
        assert_eq!(
            audit.stock_dividend_markup_multiple_ratio_string(),
            Some("267/92".to_owned())
        );
        assert!(audit.nyse_stock_dividend_rule_violated());
        assert!(audit.subsidiary_revaluation_artifice_present());
        assert!(audit.parent_overstates_consolidated_earnings());
        assert!(!audit.masked_consolidated_deficit());

        let fast = StockDividendArtificeAudit::try_kernel_fast_path(
            &input,
            Currency::USD,
            canonical_decimal(input.ownership_fraction),
        )
        .expect("no error")
        .expect("trailing-zero fixture hits kernel fast path");
        assert_eq!(fast, audit);

        // Regression: parent bond interest already deducted from standalone net income
        // must not be re-entered in `parent_preferred_dividends`.
        let interest_already_expensed = StockDividendArtificeInput {
            parent_standalone_net_income: usd(dec("5")),
            parent_preferred_dividends: nn_usd(dec("0")),
            parent_common_shares: sh(dec("10")),
            ownership_fraction: dec("1"),
            cash_dividends_received: nn_usd(dec("10")),
            stock_dividend_booked_income: nn_usd(dec("0")),
            stock_dividend_subsidiary_surplus_charge: nn_usd(dec("0")),
            subsidiary_reported_earnings: usd(dec("0")),
            subsidiary_fictitious_revaluation_in_earnings: nn_usd(dec("0")),
        };
        let exp_audit =
            StockDividendArtificeAudit::try_new(&interest_already_expensed).expect("valid");
        assert_eq!(
            exp_audit.consolidated_true_common_earnings_ratio_string(),
            "5"
        );
        assert!(!exp_audit.masked_consolidated_deficit());

        // Demonstrable BigInt fallback: mixing Decimal::MAX and 1e-28 in the same monetary
        // scale group requires > 188 bits, so try_kernel_fast_path MUST return None.
        let fallback_input = StockDividendArtificeInput {
            parent_standalone_net_income: usd(Decimal::MAX),
            parent_preferred_dividends: nn_usd(dec("0.0000000000000000000000000001")),
            parent_common_shares: sh(dec("1")),
            ownership_fraction: dec("0.5"),
            cash_dividends_received: nn_usd(dec("0")),
            stock_dividend_booked_income: nn_usd(dec("0")),
            stock_dividend_subsidiary_surplus_charge: nn_usd(dec("0")),
            subsidiary_reported_earnings: usd(dec("0")),
            subsidiary_fictitious_revaluation_in_earnings: nn_usd(dec("0")),
        };
        assert_eq!(
            StockDividendArtificeAudit::try_kernel_fast_path(
                &fallback_input,
                Currency::USD,
                dec("0.5"),
            )
            .expect("no validation error"),
            None,
            "same-scale Decimal::MAX + 1e-28 must exercise BigInt fallback"
        );
        let fallback_audit =
            StockDividendArtificeAudit::try_new(&fallback_input).expect("BigInt fallback");
        assert_eq!(
            fallback_audit,
            StockDividendArtificeAudit::evaluate_bigint(&fallback_input, Currency::USD, dec("0.5"))
        );
        assert!(!fallback_audit.parent_overstates_consolidated_earnings());

        // Exact deserialization rejects overprecision and round-trips valid JSON.
        let json = serde_json::to_string(&input).expect("serialize");
        let rt: StockDividendArtificeInput = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(rt, input);
        let lossy = json.replace("0.80", "0.123456789012345678901234567890");
        assert!(serde_json::from_str::<StockDividendArtificeInput>(&lossy).is_err());
    }

    proptest! {
        #[test]
        fn kernel_matches_bigint_fallback(
            standalone in -2_000_000i64..=5_000_000i64,
            preferred in 0u64..=2_000_000u64,
            shares in 1u64..=1_000_000u64,
            own_pct in 1u32..=100u32,
            cash_div in 0u64..=2_000_000u64,
            booked in 0u64..=3_000_000u64,
            surplus_chg in 0u64..=2_000_000u64,
            sub_rep in -2_000_000i64..=5_000_000i64,
            sub_reval in 0u64..=2_000_000u64,
        ) {
            let input = StockDividendArtificeInput {
                parent_standalone_net_income: usd(Decimal::new(standalone, 2)),
                parent_preferred_dividends: nn_usd(Decimal::new(i64::try_from(preferred).unwrap(), 2)),
                parent_common_shares: sh(Decimal::new(i64::try_from(shares).unwrap(), 2)),
                ownership_fraction: Decimal::new(i64::from(own_pct), 2),
                cash_dividends_received: nn_usd(Decimal::new(i64::try_from(cash_div).unwrap(), 2)),
                stock_dividend_booked_income: nn_usd(Decimal::new(i64::try_from(booked).unwrap(), 2)),
                stock_dividend_subsidiary_surplus_charge: nn_usd(Decimal::new(i64::try_from(surplus_chg).unwrap(), 2)),
                subsidiary_reported_earnings: usd(Decimal::new(sub_rep, 2)),
                subsidiary_fictitious_revaluation_in_earnings: nn_usd(Decimal::new(i64::try_from(sub_reval).unwrap(), 2)),
            };
            let own = canonical_decimal(input.ownership_fraction);
            let fast = StockDividendArtificeAudit::try_kernel_fast_path(&input, Currency::USD, own)
                .expect("no validation error")
                .expect("bounded proptest must hit kernel fast path");
            let slow = StockDividendArtificeAudit::evaluate_bigint(&input, Currency::USD, own);
            prop_assert_eq!(&fast, &slow);
            prop_assert_eq!(StockDividendArtificeAudit::try_new(&input).expect("try_new"), fast);
        }
    }
}
