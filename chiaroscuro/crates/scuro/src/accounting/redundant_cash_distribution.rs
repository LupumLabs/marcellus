//! Redundant cash hoarding, return-of-capital capacity, dividend-suspension
//! vs. open-market repurchase asymmetry, and cash-hoard ROE drag (Graham and
//! Dodd, *Security Analysis*, Ch. 44, pp. 580-590: White Motor Co.,
//! Westmoreland Coal Co., and Northern Pipe Line).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::redundant_cash_distribution::{
    KernelRedundantCashAudit, KernelRedundantCashInput, evaluate_redundant_cash_distribution,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_i128, decimal_to_scaled_u128};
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

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

#[allow(clippy::ref_option)]
fn serialize_opt_exact_rational<S>(
    value: &Option<ExactRational>,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    match value {
        Some(r) => serializer.serialize_some(&r.to_ratio_string()),
        None => serializer.serialize_none(),
    }
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn decimal_to_bigint_scaled(value: Decimal, target_scale: u32) -> BigInt {
    let norm = canonical_decimal(value);
    let scale = norm.scale();
    let mantissa = BigInt::from(norm.mantissa());
    if target_scale >= scale {
        mantissa * pow10_bigint(target_scale - scale)
    } else {
        mantissa / pow10_bigint(scale - target_scale)
    }
}

fn scaled_u128_to_exact(value: u128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn scaled_i128_to_exact(value: i128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_eps_u128_to_exact(value: RationalU128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_eps_i128_to_exact(value: RationalI128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

/// Strictly price-free inputs for [`RedundantCashDistributionAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RedundantCashDistributionInput {
    /// Pre-distribution liquid cash and marketable securities.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_and_marketable_securities: NonNegativeMoney,
    /// Non-cash current assets (receivables and inventory).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub other_current_assets: NonNegativeMoney,
    /// Fixed and other tangible operating assets.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fixed_and_other_tangible_assets: NonNegativeMoney,
    /// Total current liabilities.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub current_liabilities: NonNegativeMoney,
    /// Long-term debt and senior preferred claims at par / liquidating value.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_debt_and_preferred: NonNegativeMoney,
    /// Explicit caller-supplied liquid cash required to operate the business.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub operating_cash_requirement: NonNegativeMoney,
    /// Operating earnings excluding passive yield earned on redundant cash.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub operating_earnings_before_cash_yield: Money,
    /// Passive interest / investment income earned on the cash hoard.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub redundant_cash_yield: NonNegativeMoney,
    /// Prior established annual regular common dividend.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub historical_annual_common_dividend: NonNegativeMoney,
    /// Actual pro-rata cash common dividend paid in the current period.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub current_common_dividend_paid: NonNegativeMoney,
    /// Cash spent on open-market share repurchases or insider relief purchases.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub open_market_repurchase_cash_spent: NonNegativeMoney,
    /// Common shares outstanding (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
}

/// Typed validation errors for [`RedundantCashDistributionAudit`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidRedundantCashDistributionAudit {
    /// Monetary amounts carried mismatched currencies.
    CurrencyMismatch {
        /// Currency established by `cash_and_marketable_securities`.
        expected: Currency,
        /// Conflicting currency encountered on another field.
        actual: Currency,
    },
    /// Common share count was zero.
    ZeroCommonShares,
    /// Sum of current common dividend paid and open-market repurchase cash spent
    /// exceeded `cash_and_marketable_securities`.
    CashOutflowsExceedLiquidCash,
}

impl fmt::Display for InvalidRedundantCashDistributionAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroCommonShares => {
                write!(f, "common share count must be strictly positive")
            }
            Self::CashOutflowsExceedLiquidCash => {
                write!(
                    f,
                    "current common dividend plus open-market repurchases exceed liquid cash"
                )
            }
        }
    }
}

impl std::error::Error for InvalidRedundantCashDistributionAudit {}

/// Verified Ch. 44 redundant-cash distribution, ROE-drag, and payout-asymmetry
/// audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RedundantCashDistributionAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_reported_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    tangible_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_current_assets: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_cash_over_all_claims: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cash_reserve_floor: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    distributable_redundant_cash: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_return_cash: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_return_tangible_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    remaining_cash_after_outflows: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    pro_rata_dividend_shortfall: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    hoarded_redundant_cash: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    redundant_cash_per_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cash_asset_value_per_share: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    dividend_coverage_years_from_redundant_cash: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    reported_return_on_tangible_equity: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    operating_return_on_operating_equity: Option<ExactRational>,
    has_redundant_cash: bool,
    white_motor_repurchase_over_dividend_asymmetry: bool,
    westmoreland_buyback_exceeds_dividend: bool,
    redundant_cash_masks_operating_loss: bool,
    redundant_cash_dilutes_operating_roe: bool,
}

impl RedundantCashDistributionAudit {
    /// Evaluates a Ch. 44 redundant-cash distribution audit using the verified
    /// `scuro-kernel` fast path with an exact `BigInt` fallback.
    ///
    /// # Errors
    /// Returns [`InvalidRedundantCashDistributionAudit`] on currency mismatch,
    /// zero common shares, or cash outflows exceeding liquid cash.
    pub fn try_new(
        input: &RedundantCashDistributionInput,
    ) -> Result<Self, InvalidRedundantCashDistributionAudit> {
        let currency = input.cash_and_marketable_securities.currency();
        for other in [
            input.other_current_assets.currency(),
            input.fixed_and_other_tangible_assets.currency(),
            input.current_liabilities.currency(),
            input.senior_debt_and_preferred.currency(),
            input.operating_cash_requirement.currency(),
            input.operating_earnings_before_cash_yield.currency(),
            input.redundant_cash_yield.currency(),
            input.historical_annual_common_dividend.currency(),
            input.current_common_dividend_paid.currency(),
            input.open_market_repurchase_cash_spent.currency(),
        ] {
            if other != currency {
                return Err(InvalidRedundantCashDistributionAudit::CurrencyMismatch {
                    expected: currency,
                    actual: other,
                });
            }
        }
        if input.common_shares.amount().is_zero() {
            return Err(InvalidRedundantCashDistributionAudit::ZeroCommonShares);
        }

        let cash_d = canonical_decimal(input.cash_and_marketable_securities.amount());
        let div_d = canonical_decimal(input.current_common_dividend_paid.amount());
        let rep_d = canonical_decimal(input.open_market_repurchase_cash_spent.amount());
        let outflow_scale = cash_d.scale().max(div_d.scale()).max(rep_d.scale());
        let cash_big = decimal_to_bigint_scaled(cash_d, outflow_scale);
        let outflows_big = decimal_to_bigint_scaled(div_d, outflow_scale)
            + decimal_to_bigint_scaled(rep_d, outflow_scale);
        if outflows_big > cash_big {
            return Err(InvalidRedundantCashDistributionAudit::CashOutflowsExceedLiquidCash);
        }

        if let Some(audit) = Self::try_kernel_fast_path(input, currency) {
            return Ok(audit);
        }
        Ok(Self::evaluate_bigint_fallback(input, currency))
    }

    fn try_kernel_fast_path(
        input: &RedundantCashDistributionInput,
        currency: Currency,
    ) -> Option<Self> {
        let cash_d = canonical_decimal(input.cash_and_marketable_securities.amount());
        let other_ca_d = canonical_decimal(input.other_current_assets.amount());
        let fta_d = canonical_decimal(input.fixed_and_other_tangible_assets.amount());
        let cl_d = canonical_decimal(input.current_liabilities.amount());
        let sdp_d = canonical_decimal(input.senior_debt_and_preferred.amount());
        let op_cash_d = canonical_decimal(input.operating_cash_requirement.amount());
        let op_d = canonical_decimal(input.operating_earnings_before_cash_yield.amount());
        let yld_d = canonical_decimal(input.redundant_cash_yield.amount());
        let hdiv_d = canonical_decimal(input.historical_annual_common_dividend.amount());
        let cdiv_d = canonical_decimal(input.current_common_dividend_paid.amount());
        let rep_d = canonical_decimal(input.open_market_repurchase_cash_spent.amount());

        let m_scale = [
            cash_d.scale(),
            other_ca_d.scale(),
            fta_d.scale(),
            cl_d.scale(),
            sdp_d.scale(),
            op_cash_d.scale(),
            op_d.scale(),
            yld_d.scale(),
            hdiv_d.scale(),
            cdiv_d.scale(),
            rep_d.scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);

        let shares_d = canonical_decimal(input.common_shares.amount());
        let s_scale = shares_d.scale();

        let kernel_input = KernelRedundantCashInput {
            cash_and_marketable_securities: decimal_to_scaled_u128(cash_d, m_scale)?,
            other_current_assets: decimal_to_scaled_u128(other_ca_d, m_scale)?,
            fixed_and_other_tangible_assets: decimal_to_scaled_u128(fta_d, m_scale)?,
            current_liabilities: decimal_to_scaled_u128(cl_d, m_scale)?,
            senior_debt_and_preferred: decimal_to_scaled_u128(sdp_d, m_scale)?,
            operating_cash_requirement: decimal_to_scaled_u128(op_cash_d, m_scale)?,
            operating_earnings_before_cash_yield: decimal_to_scaled_i128(op_d, m_scale)?,
            redundant_cash_yield: decimal_to_scaled_u128(yld_d, m_scale)?,
            historical_annual_common_dividend: decimal_to_scaled_u128(hdiv_d, m_scale)?,
            current_common_dividend_paid: decimal_to_scaled_u128(cdiv_d, m_scale)?,
            open_market_repurchase_cash_spent: decimal_to_scaled_u128(rep_d, m_scale)?,
            common_shares: decimal_to_scaled_u128(shares_d, s_scale)?,
        };

        let out = evaluate_redundant_cash_distribution(kernel_input).ok()?;
        Some(Self::from_kernel(currency, m_scale, s_scale, &out))
    }

    fn from_kernel(
        currency: Currency,
        m_scale: u32,
        s_scale: u32,
        out: &KernelRedundantCashAudit,
    ) -> Self {
        Self {
            currency,
            total_reported_earnings: scaled_i128_to_exact(out.total_reported_earnings, m_scale),
            tangible_common_equity: scaled_i128_to_exact(out.tangible_common_equity, m_scale),
            net_current_assets: scaled_i128_to_exact(out.net_current_assets, m_scale),
            net_cash_over_all_claims: scaled_i128_to_exact(out.net_cash_over_all_claims, m_scale),
            cash_reserve_floor: scaled_u128_to_exact(out.cash_reserve_floor, m_scale),
            distributable_redundant_cash: scaled_u128_to_exact(
                out.distributable_redundant_cash,
                m_scale,
            ),
            post_return_cash: scaled_u128_to_exact(out.post_return_cash, m_scale),
            post_return_tangible_common_equity: scaled_i128_to_exact(
                out.post_return_tangible_common_equity,
                m_scale,
            ),
            remaining_cash_after_outflows: scaled_u128_to_exact(
                out.remaining_cash_after_outflows,
                m_scale,
            ),
            pro_rata_dividend_shortfall: scaled_u128_to_exact(
                out.pro_rata_dividend_shortfall,
                m_scale,
            ),
            hoarded_redundant_cash: scaled_u128_to_exact(out.hoarded_redundant_cash, m_scale),
            redundant_cash_per_share: kernel_eps_u128_to_exact(
                out.redundant_cash_per_share,
                m_scale,
                s_scale,
            ),
            cash_asset_value_per_share: kernel_eps_i128_to_exact(
                out.cash_asset_value_per_share,
                m_scale,
                s_scale,
            ),
            dividend_coverage_years_from_redundant_cash: out
                .dividend_coverage_years_from_redundant_cash
                .map(kernel_u128_ratio_to_exact),
            reported_return_on_tangible_equity: out
                .reported_return_on_tangible_equity
                .map(kernel_i128_ratio_to_exact),
            operating_return_on_operating_equity: out
                .operating_return_on_operating_equity
                .map(kernel_i128_ratio_to_exact),
            has_redundant_cash: out.has_redundant_cash,
            white_motor_repurchase_over_dividend_asymmetry: out
                .white_motor_repurchase_over_dividend_asymmetry,
            westmoreland_buyback_exceeds_dividend: out.westmoreland_buyback_exceeds_dividend,
            redundant_cash_masks_operating_loss: out.redundant_cash_masks_operating_loss,
            redundant_cash_dilutes_operating_roe: out.redundant_cash_dilutes_operating_roe,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn evaluate_bigint_fallback(
        input: &RedundantCashDistributionInput,
        currency: Currency,
    ) -> Self {
        let m_scale = [
            canonical_decimal(input.cash_and_marketable_securities.amount()).scale(),
            canonical_decimal(input.other_current_assets.amount()).scale(),
            canonical_decimal(input.fixed_and_other_tangible_assets.amount()).scale(),
            canonical_decimal(input.current_liabilities.amount()).scale(),
            canonical_decimal(input.senior_debt_and_preferred.amount()).scale(),
            canonical_decimal(input.operating_cash_requirement.amount()).scale(),
            canonical_decimal(input.operating_earnings_before_cash_yield.amount()).scale(),
            canonical_decimal(input.redundant_cash_yield.amount()).scale(),
            canonical_decimal(input.historical_annual_common_dividend.amount()).scale(),
            canonical_decimal(input.current_common_dividend_paid.amount()).scale(),
            canonical_decimal(input.open_market_repurchase_cash_spent.amount()).scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);
        let s_scale = canonical_decimal(input.common_shares.amount()).scale();

        let m_pow = pow10_bigint(m_scale);
        let s_pow = pow10_bigint(s_scale);
        let cash = decimal_to_bigint_scaled(input.cash_and_marketable_securities.amount(), m_scale);
        let oca = decimal_to_bigint_scaled(input.other_current_assets.amount(), m_scale);
        let fta = decimal_to_bigint_scaled(input.fixed_and_other_tangible_assets.amount(), m_scale);
        let cl = decimal_to_bigint_scaled(input.current_liabilities.amount(), m_scale);
        let sdp = decimal_to_bigint_scaled(input.senior_debt_and_preferred.amount(), m_scale);
        let ocr = decimal_to_bigint_scaled(input.operating_cash_requirement.amount(), m_scale);
        let op =
            decimal_to_bigint_scaled(input.operating_earnings_before_cash_yield.amount(), m_scale);
        let yld = decimal_to_bigint_scaled(input.redundant_cash_yield.amount(), m_scale);
        let hdiv =
            decimal_to_bigint_scaled(input.historical_annual_common_dividend.amount(), m_scale);
        let cdiv = decimal_to_bigint_scaled(input.current_common_dividend_paid.amount(), m_scale);
        let rep =
            decimal_to_bigint_scaled(input.open_market_repurchase_cash_spent.amount(), m_scale);
        let share_count = decimal_to_bigint_scaled(input.common_shares.amount(), s_scale);

        let total_rep_earn = &op + &yld;
        let total_prior_claims = &cl + &sdp;
        let total_current_assets = &cash + &oca;
        let total_tangible_assets = &total_current_assets + &fta;
        let tce = &total_tangible_assets - &total_prior_claims;
        let nca = &total_current_assets - &cl;
        let net_cash_claims = &cash - &total_prior_claims;

        let floor = if ocr >= total_prior_claims {
            ocr
        } else {
            total_prior_claims
        };
        let redundant = if cash > floor {
            &cash - &floor
        } else {
            BigInt::zero()
        };
        let post_cash = &cash - &redundant;
        let post_tce = &tce - &redundant;
        let rem_cash = &cash - (&cdiv + &rep);
        let shortfall = if hdiv > cdiv {
            &hdiv - &cdiv
        } else {
            BigInt::zero()
        };
        let hoarded = if redundant > cdiv {
            &redundant - &cdiv
        } else {
            BigInt::zero()
        };

        let div_cov = if hdiv.is_positive() {
            Some(ExactRational::new_reduced(redundant.clone(), hdiv))
        } else {
            None
        };
        let rep_roe = if tce.is_positive() {
            Some(ExactRational::new_reduced(
                total_rep_earn.clone(),
                tce.clone(),
            ))
        } else {
            None
        };
        let op_roe = if post_tce.is_positive() {
            Some(ExactRational::new_reduced(op.clone(), post_tce.clone()))
        } else {
            None
        };

        let has_redundant_cash = redundant.is_positive();
        let white_motor_repurchase_over_dividend_asymmetry =
            shortfall.is_positive() && rep.is_positive() && hoarded >= shortfall;
        let westmoreland_buyback_exceeds_dividend = has_redundant_cash && rep > cdiv;
        let redundant_cash_masks_operating_loss = !total_rep_earn.is_negative() && op.is_negative();
        let redundant_cash_dilutes_operating_roe = tce.is_positive()
            && post_tce.is_positive()
            && has_redundant_cash
            && op.is_positive()
            && (&yld * &post_tce) < (&op * &redundant);

        Self {
            currency,
            total_reported_earnings: ExactRational::new_reduced(total_rep_earn, m_pow.clone()),
            tangible_common_equity: ExactRational::new_reduced(tce, m_pow.clone()),
            net_current_assets: ExactRational::new_reduced(nca, m_pow.clone()),
            net_cash_over_all_claims: ExactRational::new_reduced(
                net_cash_claims.clone(),
                m_pow.clone(),
            ),
            cash_reserve_floor: ExactRational::new_reduced(floor, m_pow.clone()),
            distributable_redundant_cash: ExactRational::new_reduced(
                redundant.clone(),
                m_pow.clone(),
            ),
            post_return_cash: ExactRational::new_reduced(post_cash, m_pow.clone()),
            post_return_tangible_common_equity: ExactRational::new_reduced(post_tce, m_pow.clone()),
            remaining_cash_after_outflows: ExactRational::new_reduced(rem_cash, m_pow.clone()),
            pro_rata_dividend_shortfall: ExactRational::new_reduced(shortfall, m_pow.clone()),
            hoarded_redundant_cash: ExactRational::new_reduced(hoarded, m_pow.clone()),
            redundant_cash_per_share: ExactRational::new_reduced(
                &redundant * &s_pow,
                &share_count * &m_pow,
            ),
            cash_asset_value_per_share: ExactRational::new_reduced(
                &net_cash_claims * &s_pow,
                &share_count * &m_pow,
            ),
            dividend_coverage_years_from_redundant_cash: div_cov,
            reported_return_on_tangible_equity: rep_roe,
            operating_return_on_operating_equity: op_roe,
            has_redundant_cash,
            white_motor_repurchase_over_dividend_asymmetry,
            westmoreland_buyback_exceeds_dividend,
            redundant_cash_masks_operating_loss,
            redundant_cash_dilutes_operating_roe,
        }
    }

    /// Reporting currency for all monetary amounts in this audit.
    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    /// Total reported earnings (`operating + cash yield`) as an exact rational string.
    #[must_use]
    pub fn total_reported_earnings_ratio_string(&self) -> String {
        self.total_reported_earnings.to_ratio_string()
    }

    /// Tangible common equity as an exact rational string.
    #[must_use]
    pub fn tangible_common_equity_ratio_string(&self) -> String {
        self.tangible_common_equity.to_ratio_string()
    }

    /// Net current assets as an exact rational string.
    #[must_use]
    pub fn net_current_assets_ratio_string(&self) -> String {
        self.net_current_assets.to_ratio_string()
    }

    /// Net cash over all creditor and senior claims as an exact rational string.
    #[must_use]
    pub fn net_cash_over_all_claims_ratio_string(&self) -> String {
        self.net_cash_over_all_claims.to_ratio_string()
    }

    /// Protective cash reserve floor as an exact rational string.
    #[must_use]
    pub fn cash_reserve_floor_ratio_string(&self) -> String {
        self.cash_reserve_floor.to_ratio_string()
    }

    /// Safely distributable redundant cash as an exact rational string.
    #[must_use]
    pub fn distributable_redundant_cash_ratio_string(&self) -> String {
        self.distributable_redundant_cash.to_ratio_string()
    }

    /// Post-return liquid cash as an exact rational string.
    #[must_use]
    pub fn post_return_cash_ratio_string(&self) -> String {
        self.post_return_cash.to_ratio_string()
    }

    /// Post-return operating tangible common equity as an exact rational string.
    #[must_use]
    pub fn post_return_tangible_common_equity_ratio_string(&self) -> String {
        self.post_return_tangible_common_equity.to_ratio_string()
    }

    /// Remaining liquid cash after actual outflows as an exact rational string.
    #[must_use]
    pub fn remaining_cash_after_outflows_ratio_string(&self) -> String {
        self.remaining_cash_after_outflows.to_ratio_string()
    }

    /// Pro-rata dividend shortfall relative to historical dividend as an exact rational string.
    #[must_use]
    pub fn pro_rata_dividend_shortfall_ratio_string(&self) -> String {
        self.pro_rata_dividend_shortfall.to_ratio_string()
    }

    /// Hoarded redundant cash not paid as pro-rata common dividends as an exact rational string.
    #[must_use]
    pub fn hoarded_redundant_cash_ratio_string(&self) -> String {
        self.hoarded_redundant_cash.to_ratio_string()
    }

    /// Distributable redundant cash per common share as an exact rational string.
    #[must_use]
    pub fn redundant_cash_per_share_ratio_string(&self) -> String {
        self.redundant_cash_per_share.to_ratio_string()
    }

    /// Cash-asset value per common share as an exact rational string.
    #[must_use]
    pub fn cash_asset_value_per_share_ratio_string(&self) -> String {
        self.cash_asset_value_per_share.to_ratio_string()
    }

    /// Years of historical dividend covered by redundant cash, or `None` when historical dividend is 0.
    #[must_use]
    pub fn dividend_coverage_years_from_redundant_cash_ratio_string(&self) -> Option<String> {
        self.dividend_coverage_years_from_redundant_cash
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Reported return on tangible equity, or `None` when tangible equity is non-positive.
    #[must_use]
    pub fn reported_return_on_tangible_equity_ratio_string(&self) -> Option<String> {
        self.reported_return_on_tangible_equity
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Operating return on operating tangible equity ex redundant cash, or `None` when non-positive.
    #[must_use]
    pub fn operating_return_on_operating_equity_ratio_string(&self) -> Option<String> {
        self.operating_return_on_operating_equity
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// True iff `distributable_redundant_cash > 0`.
    #[must_use]
    pub const fn has_redundant_cash(&self) -> bool {
        self.has_redundant_cash
    }

    /// True iff management cut the regular dividend while spending cash on
    /// open-market repurchases despite holding enough remaining hoarded
    /// redundant cash to restore the full historical dividend without breaching
    /// the reserve floor (White Motor, 1931).
    #[must_use]
    pub const fn white_motor_repurchase_over_dividend_asymmetry(&self) -> bool {
        self.white_motor_repurchase_over_dividend_asymmetry
    }

    /// True iff `has_redundant_cash` and open-market repurchases exceed
    /// pro-rata common dividends (Westmoreland Coal, 1929-1938).
    #[must_use]
    pub const fn westmoreland_buyback_exceeds_dividend(&self) -> bool {
        self.westmoreland_buyback_exceeds_dividend
    }

    /// True iff passive cash yield masks a negative operating earnings line.
    #[must_use]
    pub const fn redundant_cash_masks_operating_loss(&self) -> bool {
        self.redundant_cash_masks_operating_loss
    }

    /// True iff hoarding redundant cash strictly dilutes operating ROE
    /// (Northern Pipe Line).
    #[must_use]
    pub const fn redundant_cash_dilutes_operating_roe(&self) -> bool {
        self.redundant_cash_dilutes_operating_roe
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd(value: i64) -> Money {
        Money::new(Decimal::from(value), Currency::USD)
    }

    fn nn_usd(value: u64) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(Decimal::from(value), Currency::USD)).unwrap()
    }

    fn shares(value: u64) -> ShareQuantity {
        ShareQuantity::new(Decimal::from(value)).unwrap()
    }

    #[test]
    fn white_motor_1931_asymmetry_and_masked_loss() {
        let input = RedundantCashDistributionInput {
            cash_and_marketable_securities: nn_usd(10_000_000),
            other_current_assets: nn_usd(14_000_000),
            fixed_and_other_tangible_assets: nn_usd(12_000_000),
            current_liabilities: nn_usd(2_000_000),
            senior_debt_and_preferred: nn_usd(0),
            operating_cash_requirement: nn_usd(3_000_000),
            operating_earnings_before_cash_yield: usd(-200_000),
            redundant_cash_yield: nn_usd(300_000),
            historical_annual_common_dividend: nn_usd(1_600_000),
            current_common_dividend_paid: nn_usd(0),
            open_market_repurchase_cash_spent: nn_usd(2_500_000),
            common_shares: shares(800_000),
        };
        let audit = RedundantCashDistributionAudit::try_new(&input).unwrap();
        assert_eq!(audit.total_reported_earnings_ratio_string(), "100000");
        assert_eq!(audit.tangible_common_equity_ratio_string(), "34000000");
        assert_eq!(audit.net_current_assets_ratio_string(), "22000000");
        assert_eq!(audit.net_cash_over_all_claims_ratio_string(), "8000000");
        assert_eq!(audit.cash_reserve_floor_ratio_string(), "3000000");
        assert_eq!(audit.distributable_redundant_cash_ratio_string(), "7000000");
        assert_eq!(audit.post_return_cash_ratio_string(), "3000000");
        assert_eq!(
            audit.post_return_tangible_common_equity_ratio_string(),
            "27000000"
        );
        assert_eq!(
            audit.remaining_cash_after_outflows_ratio_string(),
            "7500000"
        );
        assert_eq!(audit.pro_rata_dividend_shortfall_ratio_string(), "1600000");
        assert_eq!(audit.hoarded_redundant_cash_ratio_string(), "7000000");
        assert_eq!(audit.redundant_cash_per_share_ratio_string(), "35/4");
        assert_eq!(audit.cash_asset_value_per_share_ratio_string(), "10");
        assert_eq!(
            audit
                .dividend_coverage_years_from_redundant_cash_ratio_string()
                .as_deref(),
            Some("35/8")
        );
        assert!(audit.has_redundant_cash());
        assert!(audit.white_motor_repurchase_over_dividend_asymmetry());
        assert!(audit.westmoreland_buyback_exceeds_dividend());
        assert!(audit.redundant_cash_masks_operating_loss());
        assert!(!audit.redundant_cash_dilutes_operating_roe());
    }

    #[test]
    fn northern_pipe_line_cash_hoard_dilutes_operating_roe() {
        let input = RedundantCashDistributionInput {
            cash_and_marketable_securities: nn_usd(3_200_000),
            other_current_assets: nn_usd(300_000),
            fixed_and_other_tangible_assets: nn_usd(1_500_000),
            current_liabilities: nn_usd(200_000),
            senior_debt_and_preferred: nn_usd(0),
            operating_cash_requirement: nn_usd(400_000),
            operating_earnings_before_cash_yield: usd(300_000),
            redundant_cash_yield: nn_usd(100_000),
            historical_annual_common_dividend: nn_usd(240_000),
            current_common_dividend_paid: nn_usd(240_000),
            open_market_repurchase_cash_spent: nn_usd(0),
            common_shares: shares(40_000),
        };
        let audit = RedundantCashDistributionAudit::try_new(&input).unwrap();
        assert_eq!(audit.distributable_redundant_cash_ratio_string(), "2800000");
        assert_eq!(
            audit
                .reported_return_on_tangible_equity_ratio_string()
                .as_deref(),
            Some("1/12")
        );
        assert_eq!(
            audit
                .operating_return_on_operating_equity_ratio_string()
                .as_deref(),
            Some("3/20")
        );
        assert!(audit.has_redundant_cash());
        assert!(!audit.white_motor_repurchase_over_dividend_asymmetry());
        assert!(!audit.westmoreland_buyback_exceeds_dividend());
        assert!(!audit.redundant_cash_masks_operating_loss());
        assert!(audit.redundant_cash_dilutes_operating_roe());
    }

    #[test]
    fn rejects_outflows_exceeding_cash_and_lossy_json() {
        let overdrawn = RedundantCashDistributionInput {
            cash_and_marketable_securities: nn_usd(1_000),
            other_current_assets: nn_usd(500),
            fixed_and_other_tangible_assets: nn_usd(500),
            current_liabilities: nn_usd(100),
            senior_debt_and_preferred: nn_usd(0),
            operating_cash_requirement: nn_usd(100),
            operating_earnings_before_cash_yield: usd(50),
            redundant_cash_yield: nn_usd(10),
            historical_annual_common_dividend: nn_usd(500),
            current_common_dividend_paid: nn_usd(600),
            open_market_repurchase_cash_spent: nn_usd(401),
            common_shares: shares(100),
        };
        assert_eq!(
            RedundantCashDistributionAudit::try_new(&overdrawn),
            Err(InvalidRedundantCashDistributionAudit::CashOutflowsExceedLiquidCash)
        );

        let lossy = r#"{
            "cash_and_marketable_securities": {"amount": "100.00000000000000000000000000001", "currency": "USD"},
            "other_current_assets": {"amount": "10", "currency": "USD"},
            "fixed_and_other_tangible_assets": {"amount": "10", "currency": "USD"},
            "current_liabilities": {"amount": "5", "currency": "USD"},
            "senior_debt_and_preferred": {"amount": "0", "currency": "USD"},
            "operating_cash_requirement": {"amount": "10", "currency": "USD"},
            "operating_earnings_before_cash_yield": {"amount": "5", "currency": "USD"},
            "redundant_cash_yield": {"amount": "1", "currency": "USD"},
            "historical_annual_common_dividend": {"amount": "2", "currency": "USD"},
            "current_common_dividend_paid": {"amount": "2", "currency": "USD"},
            "open_market_repurchase_cash_spent": {"amount": "0", "currency": "USD"},
            "common_shares": "10"
        }"#;
        assert!(serde_json::from_str::<RedundantCashDistributionInput>(lossy).is_err());
    }

    #[test]
    fn partial_dividend_cut_asymmetry_boundary_and_bigint_fallback() {
        let partial = RedundantCashDistributionInput {
            cash_and_marketable_securities: nn_usd(100),
            other_current_assets: nn_usd(50),
            fixed_and_other_tangible_assets: nn_usd(50),
            current_liabilities: nn_usd(40),
            senior_debt_and_preferred: nn_usd(0),
            operating_cash_requirement: nn_usd(90),
            operating_earnings_before_cash_yield: usd(10),
            redundant_cash_yield: nn_usd(1),
            historical_annual_common_dividend: nn_usd(15),
            current_common_dividend_paid: nn_usd(8),
            open_market_repurchase_cash_spent: nn_usd(2),
            common_shares: shares(10),
        };
        let insuff = RedundantCashDistributionAudit::try_new(&partial).unwrap();
        assert_eq!(insuff.distributable_redundant_cash_ratio_string(), "10");
        assert_eq!(insuff.hoarded_redundant_cash_ratio_string(), "2");
        assert_eq!(insuff.pro_rata_dividend_shortfall_ratio_string(), "7");
        assert!(!insuff.white_motor_repurchase_over_dividend_asymmetry());

        let exact = RedundantCashDistributionInput {
            cash_and_marketable_securities: nn_usd(105),
            ..partial
        };
        let exact_audit = RedundantCashDistributionAudit::try_new(&exact).unwrap();
        assert_eq!(exact_audit.hoarded_redundant_cash_ratio_string(), "7");
        assert!(exact_audit.white_motor_repurchase_over_dividend_asymmetry());

        // Mixed-scale high-magnitude input overflows u128 scaling and exercises
        // automatic BigInt fallback through try_new.
        let huge = NonNegativeMoney::try_from(Money::new(
            Decimal::from_str_exact("1000000000000000000000000000").unwrap(),
            Currency::USD,
        ))
        .unwrap();
        let tiny = NonNegativeMoney::try_from(Money::new(
            Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
            Currency::USD,
        ))
        .unwrap();
        let fallback_input = RedundantCashDistributionInput {
            cash_and_marketable_securities: huge,
            other_current_assets: nn_usd(0),
            fixed_and_other_tangible_assets: huge,
            current_liabilities: nn_usd(0),
            senior_debt_and_preferred: nn_usd(0),
            operating_cash_requirement: tiny,
            operating_earnings_before_cash_yield: usd(0),
            redundant_cash_yield: tiny,
            historical_annual_common_dividend: nn_usd(0),
            current_common_dividend_paid: nn_usd(0),
            open_market_repurchase_cash_spent: nn_usd(0),
            common_shares: shares(1),
        };
        assert!(
            RedundantCashDistributionAudit::try_kernel_fast_path(&fallback_input, Currency::USD)
                .is_none()
        );
        let fb = RedundantCashDistributionAudit::try_new(&fallback_input).unwrap();
        assert_eq!(
            fb.tangible_common_equity_ratio_string(),
            "2000000000000000000000000000"
        );
        assert_eq!(
            fb.post_return_cash_ratio_string(),
            "1/10000000000000000000000000000"
        );
        assert!(fb.has_redundant_cash());
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            cash in 0u64..500_000_000,
            oca in 0u64..200_000_000,
            fta in 0u64..200_000_000,
            cl in 0u64..200_000_000,
            sdp in 0u64..200_000_000,
            ocr in 0u64..200_000_000,
            op in -100_000_000i64..100_000_000,
            yld in 0u64..50_000_000,
            hdiv in 0u64..100_000_000,
            cdiv_frac in 0u64..=100,
            rep_frac in 0u64..=100,
            csh in 1u64..100_000_000,
        ) {
            let cdiv = u64::try_from(u128::from(cash) * u128::from(cdiv_frac) / 200).unwrap();
            let rem = cash.saturating_sub(cdiv);
            let rep = u64::try_from(u128::from(rem) * u128::from(rep_frac) / 100).unwrap();
            let input = RedundantCashDistributionInput {
                cash_and_marketable_securities: nn_usd(cash),
                other_current_assets: nn_usd(oca),
                fixed_and_other_tangible_assets: nn_usd(fta),
                current_liabilities: nn_usd(cl),
                senior_debt_and_preferred: nn_usd(sdp),
                operating_cash_requirement: nn_usd(ocr),
                operating_earnings_before_cash_yield: usd(op),
                redundant_cash_yield: nn_usd(yld),
                historical_annual_common_dividend: nn_usd(hdiv),
                current_common_dividend_paid: nn_usd(cdiv),
                open_market_repurchase_cash_spent: nn_usd(rep),
                common_shares: shares(csh),
            };
            let fast = RedundantCashDistributionAudit::try_kernel_fast_path(&input, Currency::USD)
                .expect("bounded inputs must hit verified kernel fast path");
            let fallback = RedundantCashDistributionAudit::evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, fallback);
        }
    }
}
