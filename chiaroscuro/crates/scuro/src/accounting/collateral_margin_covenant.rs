//! Investment-trust and collateralized-portfolio asset-margin maintenance
//! covenants, forced-liquidation debt-retirement amplification (`1 / (m - 1)`),
//! insolvency liquidation impossibility, and dual dividend / new-debt issuance
//! ceilings (Graham and Dodd, *Security Analysis*, Ch. 19, pp. 247-248:
//! Affiliated Fund, General Public Service, American European Securities,
//! General American Investors, Niagara Shares, Domestic and Foreign Investors,
//! Central States Electric, Reynolds Investing, Guardian Investors).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::collateral_margin_covenant::{
    CollateralMarginKernelError, KernelCollateralMarginInput, evaluate_collateral_margin_covenant,
};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::decimal_to_scaled_u128;
use crate::{Currency, Money, NonNegativeMoney};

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

fn decimal_ratio_u128(value: Decimal) -> Option<(u128, u128)> {
    let norm = canonical_decimal(value);
    if norm.is_sign_negative() {
        return None;
    }
    let scale = norm.scale();
    let num = u128::try_from(norm.mantissa()).ok()?;
    let den = 10u128.checked_pow(scale)?;
    Some((num, den))
}

fn decimal_ratio_bigint(value: Decimal) -> (BigInt, BigInt) {
    let norm = canonical_decimal(value);
    (BigInt::from(norm.mantissa()), pow10_bigint(norm.scale()))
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

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

/// Strictly price-free inputs for [`CollateralMarginCovenantAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CollateralMarginCovenantInput {
    /// Appraised or reported portfolio asset value `A`.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub portfolio_asset_value: NonNegativeMoney,
    /// Aggregate outstanding funded debt `D`.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub funded_debt: NonNegativeMoney,
    /// Maintenance asset-to-debt coverage ratio (`> 1`, e.g., `1.25` for Affiliated Fund).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub maintenance_ratio: Decimal,
    /// Dividend-gating asset-to-debt coverage ratio (`>= maintenance_ratio`, e.g., `1.75`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub dividend_ratio: Decimal,
    /// Additional-debt issuance coverage ratio (`>= maintenance_ratio`, e.g., `2.50`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub issuance_ratio: Decimal,
}

/// Rejection reasons for [`CollateralMarginCovenantAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidCollateralMarginCovenantAudit {
    /// Monetary inputs carried mismatched currencies.
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    /// Maintenance ratio must be strictly greater than `1`.
    InvalidMaintenanceRatio,
    /// Dividend-gating ratio must be at least `maintenance_ratio`.
    InvalidDividendRatio,
    /// New-debt issuance ratio must be at least `maintenance_ratio`.
    InvalidIssuanceRatio,
}

impl fmt::Display for InvalidCollateralMarginCovenantAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::InvalidMaintenanceRatio => {
                write!(f, "maintenance asset-to-debt ratio must exceed 1")
            }
            Self::InvalidDividendRatio => {
                write!(
                    f,
                    "dividend-gating ratio must be at least maintenance ratio"
                )
            }
            Self::InvalidIssuanceRatio => {
                write!(
                    f,
                    "new-debt issuance ratio must be at least maintenance ratio"
                )
            }
        }
    }
}

impl std::error::Error for InvalidCollateralMarginCovenantAudit {}

/// Verified Ch. 19 collateralized-portfolio asset-margin covenant audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CollateralMarginCovenantAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_asset_equity: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    current_asset_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    maintenance_shortfall_equity_cure: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    required_liquidation_debt_retirement: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    post_liquidation_assets: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    post_liquidation_debt: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_safe_dividend: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_new_debt_issuance: ExactRational,
    maintenance_breached: bool,
    underwater_insolvent: bool,
    liquidation_cure_feasible: bool,
    dividend_distribution_blocked: bool,
    new_debt_issuance_blocked: bool,
}

impl CollateralMarginCovenantAudit {
    /// Evaluates Ch. 19 collateralized-portfolio asset-margin covenants using the
    /// verified `scuro-kernel` fast path with an exact `BigInt` fallback for
    /// wide decimal scales.
    ///
    /// # Errors
    /// Returns [`InvalidCollateralMarginCovenantAudit`] on currency mismatch or
    /// invalid maintenance, dividend-gating, or new-debt issuance ratios.
    pub fn try_new(
        input: &CollateralMarginCovenantInput,
    ) -> Result<Self, InvalidCollateralMarginCovenantAudit> {
        let currency = input.portfolio_asset_value.currency();
        if input.funded_debt.currency() != currency {
            return Err(InvalidCollateralMarginCovenantAudit::CurrencyMismatch {
                expected: currency,
                actual: input.funded_debt.currency(),
            });
        }
        let m_maint = canonical_decimal(input.maintenance_ratio);
        let m_div = canonical_decimal(input.dividend_ratio);
        let m_iss = canonical_decimal(input.issuance_ratio);
        if m_maint <= Decimal::ONE {
            return Err(InvalidCollateralMarginCovenantAudit::InvalidMaintenanceRatio);
        }
        if m_div < m_maint {
            return Err(InvalidCollateralMarginCovenantAudit::InvalidDividendRatio);
        }
        if m_iss < m_maint {
            return Err(InvalidCollateralMarginCovenantAudit::InvalidIssuanceRatio);
        }

        let a_dec = canonical_decimal(input.portfolio_asset_value.amount());
        let d_dec = canonical_decimal(input.funded_debt.amount());
        let m_scale = a_dec.scale().max(d_dec.scale());

        if let Some(audit) =
            Self::try_kernel_fast_path(currency, a_dec, d_dec, m_scale, m_maint, m_div, m_iss)?
        {
            return Ok(audit);
        }

        Ok(Self::evaluate_bigint_fallback(
            currency, a_dec, d_dec, m_scale, m_maint, m_div, m_iss,
        ))
    }

    fn try_kernel_fast_path(
        currency: Currency,
        a_dec: Decimal,
        d_dec: Decimal,
        m_scale: u32,
        m_maint: Decimal,
        m_div: Decimal,
        m_iss: Decimal,
    ) -> Result<Option<Self>, InvalidCollateralMarginCovenantAudit> {
        let (Some(a_u128), Some(d_u128)) = (
            decimal_to_scaled_u128(a_dec, m_scale),
            decimal_to_scaled_u128(d_dec, m_scale),
        ) else {
            return Ok(None);
        };
        let (Some((mn, md)), Some((dn, dd)), Some((in_, id))) = (
            decimal_ratio_u128(m_maint),
            decimal_ratio_u128(m_div),
            decimal_ratio_u128(m_iss),
        ) else {
            return Ok(None);
        };

        let kernel_input = KernelCollateralMarginInput {
            portfolio_asset_value: a_u128,
            funded_debt: d_u128,
            maintenance_ratio_num: mn,
            maintenance_ratio_den: md,
            dividend_ratio_num: dn,
            dividend_ratio_den: dd,
            issuance_ratio_num: in_,
            issuance_ratio_den: id,
        };

        match evaluate_collateral_margin_covenant(kernel_input) {
            Ok(out) => Ok(Some(Self {
                currency,
                net_asset_equity: kernel_scaled_i128_to_exact(out.net_asset_equity, m_scale),
                current_asset_coverage: out.current_asset_coverage.map(kernel_u128_ratio_to_exact),
                maintenance_shortfall_equity_cure: kernel_scaled_u128_ratio_to_exact(
                    out.maintenance_shortfall_equity_cure,
                    m_scale,
                ),
                required_liquidation_debt_retirement: out
                    .required_liquidation_debt_retirement
                    .map(|r| kernel_scaled_u128_ratio_to_exact(r, m_scale)),
                post_liquidation_assets: out
                    .post_liquidation_assets
                    .map(|r| kernel_scaled_u128_ratio_to_exact(r, m_scale)),
                post_liquidation_debt: out
                    .post_liquidation_debt
                    .map(|r| kernel_scaled_u128_ratio_to_exact(r, m_scale)),
                max_safe_dividend: kernel_scaled_u128_ratio_to_exact(
                    out.max_safe_dividend,
                    m_scale,
                ),
                max_new_debt_issuance: kernel_scaled_u128_ratio_to_exact(
                    out.max_new_debt_issuance,
                    m_scale,
                ),
                maintenance_breached: out.maintenance_breached,
                underwater_insolvent: out.underwater_insolvent,
                liquidation_cure_feasible: out.liquidation_cure_feasible,
                dividend_distribution_blocked: out.dividend_distribution_blocked,
                new_debt_issuance_blocked: out.new_debt_issuance_blocked,
            })),
            Err(CollateralMarginKernelError::InvalidMaintenanceRatio) => {
                Err(InvalidCollateralMarginCovenantAudit::InvalidMaintenanceRatio)
            }
            Err(CollateralMarginKernelError::InvalidDividendRatio) => {
                Err(InvalidCollateralMarginCovenantAudit::InvalidDividendRatio)
            }
            Err(CollateralMarginKernelError::InvalidIssuanceRatio) => {
                Err(InvalidCollateralMarginCovenantAudit::InvalidIssuanceRatio)
            }
            Err(CollateralMarginKernelError::Overflow) => Ok(None),
        }
    }

    fn evaluate_bigint_fallback(
        currency: Currency,
        a_dec: Decimal,
        d_dec: Decimal,
        m_scale: u32,
        m_maint: Decimal,
        m_div: Decimal,
        m_iss: Decimal,
    ) -> Self {
        let a = decimal_to_bigint_scaled(a_dec, m_scale);
        let d = decimal_to_bigint_scaled(d_dec, m_scale);
        let m_factor = pow10_bigint(m_scale);
        let (mn, md) = decimal_ratio_bigint(m_maint);
        let (dn, dd) = decimal_ratio_bigint(m_div);
        let (in_, id) = decimal_ratio_bigint(m_iss);

        let equity = &a - &d;
        let net_asset_equity = ExactRational::new_reduced(equity.clone(), m_factor.clone());
        let current_asset_coverage = if d.is_zero() {
            None
        } else {
            Some(ExactRational::new_reduced(a.clone(), d.clone()))
        };

        let asset_scaled = &a * &md;
        let req_scaled = &d * &mn;
        let maintenance_breached = asset_scaled < req_scaled;
        let underwater_insolvent = a < d;

        let (
            maintenance_shortfall_equity_cure,
            required_liquidation_debt_retirement,
            post_liquidation_assets,
            post_liquidation_debt,
        ) = if maintenance_breached {
            let shortfall_num = &req_scaled - &asset_scaled;
            let shortfall = ExactRational::new_reduced(shortfall_num.clone(), &md * &m_factor);
            if a <= d {
                (shortfall, None, None, None)
            } else {
                let excess_den = &mn - &md;
                let liq = ExactRational::new_reduced(shortfall_num, &excess_den * &m_factor);
                let pa = ExactRational::new_reduced(&equity * &mn, &excess_den * &m_factor);
                let pd = ExactRational::new_reduced(&equity * &md, &excess_den * &m_factor);
                (shortfall, Some(liq), Some(pa), Some(pd))
            }
        } else {
            (
                ExactRational::zero(),
                Some(ExactRational::zero()),
                Some(ExactRational::new_reduced(a.clone(), m_factor.clone())),
                Some(ExactRational::new_reduced(d.clone(), m_factor.clone())),
            )
        };

        let div_excess = &a * &dd - &d * &dn;
        let max_safe_dividend = if div_excess.is_positive() {
            ExactRational::new_reduced(div_excess, &dd * &m_factor)
        } else {
            ExactRational::zero()
        };

        let iss_excess = &a * &id - &d * &in_;
        let max_new_debt_issuance = if iss_excess.is_positive() {
            let iss_den = &in_ - &id;
            ExactRational::new_reduced(iss_excess, &iss_den * &m_factor)
        } else {
            ExactRational::zero()
        };

        let liquidation_cure_feasible = required_liquidation_debt_retirement.is_some();
        let dividend_distribution_blocked = max_safe_dividend.numerator().is_zero();
        let new_debt_issuance_blocked = max_new_debt_issuance.numerator().is_zero();

        Self {
            currency,
            net_asset_equity,
            current_asset_coverage,
            maintenance_shortfall_equity_cure,
            required_liquidation_debt_retirement,
            post_liquidation_assets,
            post_liquidation_debt,
            max_safe_dividend,
            max_new_debt_issuance,
            maintenance_breached,
            underwater_insolvent,
            liquidation_cure_feasible,
            dividend_distribution_blocked,
            new_debt_issuance_blocked,
        }
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn net_asset_equity_ratio_string(&self) -> String {
        self.net_asset_equity.to_ratio_string()
    }

    #[must_use]
    pub fn current_asset_coverage_ratio_string(&self) -> Option<String> {
        self.current_asset_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn maintenance_shortfall_equity_cure_ratio_string(&self) -> String {
        self.maintenance_shortfall_equity_cure.to_ratio_string()
    }

    #[must_use]
    pub fn required_liquidation_debt_retirement_ratio_string(&self) -> Option<String> {
        self.required_liquidation_debt_retirement
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn post_liquidation_assets_ratio_string(&self) -> Option<String> {
        self.post_liquidation_assets
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn post_liquidation_debt_ratio_string(&self) -> Option<String> {
        self.post_liquidation_debt
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn max_safe_dividend_ratio_string(&self) -> String {
        self.max_safe_dividend.to_ratio_string()
    }

    #[must_use]
    pub fn max_new_debt_issuance_ratio_string(&self) -> String {
        self.max_new_debt_issuance.to_ratio_string()
    }

    #[must_use]
    pub const fn maintenance_breached(&self) -> bool {
        self.maintenance_breached
    }

    #[must_use]
    pub const fn underwater_insolvent(&self) -> bool {
        self.underwater_insolvent
    }

    #[must_use]
    pub const fn liquidation_cure_feasible(&self) -> bool {
        self.liquidation_cure_feasible
    }

    #[must_use]
    pub const fn dividend_distribution_blocked(&self) -> bool {
        self.dividend_distribution_blocked
    }

    #[must_use]
    pub const fn new_debt_issuance_blocked(&self) -> bool {
        self.new_debt_issuance_blocked
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd_nn(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(amount, Currency::USD)).expect("non-negative USD")
    }

    fn eur_nn(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(amount, Currency::EUR)).expect("non-negative EUR")
    }

    #[test]
    fn affiliated_fund_reynolds_and_niagara_cases() {
        let af = CollateralMarginCovenantInput {
            portfolio_asset_value: usd_nn(Decimal::new(115, 0)),
            funded_debt: usd_nn(Decimal::new(100, 0)),
            maintenance_ratio: Decimal::new(125, 2),
            dividend_ratio: Decimal::new(150, 2),
            issuance_ratio: Decimal::new(150, 2),
        };
        let audit = CollateralMarginCovenantAudit::try_new(&af).expect("Affiliated Fund");
        assert_eq!(audit.net_asset_equity_ratio_string(), "15");
        assert_eq!(
            audit
                .current_asset_coverage_ratio_string()
                .expect("levered"),
            "23/20"
        );
        assert_eq!(audit.maintenance_shortfall_equity_cure_ratio_string(), "10");
        assert_eq!(
            audit
                .required_liquidation_debt_retirement_ratio_string()
                .expect("curable"),
            "40"
        );
        assert_eq!(
            audit
                .post_liquidation_assets_ratio_string()
                .expect("curable"),
            "75"
        );
        assert_eq!(
            audit.post_liquidation_debt_ratio_string().expect("curable"),
            "60"
        );
        assert!(audit.maintenance_breached());
        assert!(!audit.underwater_insolvent());
        assert!(audit.liquidation_cure_feasible());
        assert!(audit.dividend_distribution_blocked());
        assert!(audit.new_debt_issuance_blocked());

        // Underwater cliff: Reynolds Investing / Guardian Investors (fn. 6).
        let underwater = CollateralMarginCovenantAudit::try_new(&CollateralMarginCovenantInput {
            portfolio_asset_value: usd_nn(Decimal::new(90, 0)),
            ..af.clone()
        })
        .expect("underwater");
        assert_eq!(underwater.net_asset_equity_ratio_string(), "-10");
        assert_eq!(
            underwater.maintenance_shortfall_equity_cure_ratio_string(),
            "35"
        );
        assert!(
            underwater
                .required_liquidation_debt_retirement_ratio_string()
                .is_none()
        );
        assert!(underwater.underwater_insolvent());
        assert!(!underwater.liquidation_cure_feasible());

        // Currency mismatch and validation precedence.
        assert_eq!(
            CollateralMarginCovenantAudit::try_new(&CollateralMarginCovenantInput {
                funded_debt: eur_nn(Decimal::new(100, 0)),
                maintenance_ratio: Decimal::ONE,
                ..af.clone()
            }),
            Err(InvalidCollateralMarginCovenantAudit::CurrencyMismatch {
                expected: Currency::USD,
                actual: Currency::EUR,
            })
        );
        assert_eq!(
            CollateralMarginCovenantAudit::try_new(&CollateralMarginCovenantInput {
                maintenance_ratio: Decimal::ONE,
                dividend_ratio: Decimal::ZERO,
                ..af
            }),
            Err(InvalidCollateralMarginCovenantAudit::InvalidMaintenanceRatio)
        );
    }

    #[test]
    fn kernel_and_bigint_fallback_parity_and_representation_invariance() {
        let base = CollateralMarginCovenantInput {
            portfolio_asset_value: usd_nn(Decimal::new(1_150_000, 4)),
            funded_debt: usd_nn(Decimal::new(100, 0)),
            maintenance_ratio: Decimal::new(12_500, 4),
            dividend_ratio: Decimal::new(17_500, 4),
            issuance_ratio: Decimal::new(25_000, 4),
        };
        let compact = CollateralMarginCovenantInput {
            portfolio_asset_value: usd_nn(Decimal::new(115, 0)),
            funded_debt: usd_nn(Decimal::new(100, 0)),
            maintenance_ratio: Decimal::new(125, 2),
            dividend_ratio: Decimal::new(175, 2),
            issuance_ratio: Decimal::new(25, 1),
        };
        let a1 = CollateralMarginCovenantAudit::try_new(&base).expect("scaled");
        let a2 = CollateralMarginCovenantAudit::try_new(&compact).expect("compact");
        assert_eq!(a1, a2);

        // Compare kernel fast path directly against BigInt fallback.
        let fb = CollateralMarginCovenantAudit::evaluate_bigint_fallback(
            Currency::USD,
            Decimal::new(115, 0),
            Decimal::new(100, 0),
            0,
            Decimal::new(125, 2),
            Decimal::new(175, 2),
            Decimal::new(25, 1),
        );
        assert_eq!(a2, fb);

        // Force automatic BigInt fallback via mixed monetary scales (10^12 paired with 10^-28 => 10^40 > u128::MAX).
        let huge_assets = Decimal::new(1_000_000_000_000, 0);
        let tiny_debt = Decimal::new(1, 28);
        let m_scale = canonical_decimal(huge_assets)
            .scale()
            .max(canonical_decimal(tiny_debt).scale());
        assert_eq!(m_scale, 28);
        assert_eq!(
            CollateralMarginCovenantAudit::try_kernel_fast_path(
                Currency::USD,
                canonical_decimal(huge_assets),
                canonical_decimal(tiny_debt),
                m_scale,
                Decimal::new(125, 2),
                Decimal::new(150, 2),
                Decimal::new(200, 2),
            ),
            Ok(None),
            "mixed 10^12 / 10^-28 monetary scales must overflow u128 fast path and fall back to BigInt"
        );
        let wide_input = CollateralMarginCovenantInput {
            portfolio_asset_value: usd_nn(huge_assets),
            funded_debt: usd_nn(tiny_debt),
            maintenance_ratio: Decimal::new(125, 2),
            dividend_ratio: Decimal::new(150, 2),
            issuance_ratio: Decimal::new(200, 2),
        };
        let wide_audit =
            CollateralMarginCovenantAudit::try_new(&wide_input).expect("automatic BigInt fallback");
        let wide_fb = CollateralMarginCovenantAudit::evaluate_bigint_fallback(
            Currency::USD,
            canonical_decimal(huge_assets),
            canonical_decimal(tiny_debt),
            m_scale,
            Decimal::new(125, 2),
            Decimal::new(150, 2),
            Decimal::new(200, 2),
        );
        assert_eq!(wide_audit, wide_fb);
        assert!(!wide_audit.maintenance_breached());
        assert!(!wide_audit.dividend_distribution_blocked());
        assert!(!wide_audit.new_debt_issuance_blocked());
    }

    #[test]
    fn json_rejects_lossy_decimals() {
        let json = r#"{
            "portfolio_asset_value": {"amount": "115.000000000000000000000000000001", "currency": "USD"},
            "funded_debt": {"amount": "100", "currency": "USD"},
            "maintenance_ratio": "1.25",
            "dividend_ratio": "1.50",
            "issuance_ratio": "1.50"
        }"#;
        assert!(serde_json::from_str::<CollateralMarginCovenantInput>(json).is_err());
    }

    proptest! {
        #[test]
        fn proptest_par_deleveraging_conservation_and_fallback_parity(
            a in 0i64..=1_000_000i64,
            d in 0i64..=1_000_000i64,
            m_bps in 10_001i64..=30_000i64,
            div_extra in 0i64..=10_000i64,
            iss_extra in 0i64..=10_000i64,
        ) {
            let m_maint = Decimal::new(m_bps, 4);
            let m_div = Decimal::new(m_bps + div_extra, 4);
            let m_iss = Decimal::new(m_bps + iss_extra, 4);
            let input = CollateralMarginCovenantInput {
                portfolio_asset_value: usd_nn(Decimal::new(a, 2)),
                funded_debt: usd_nn(Decimal::new(d, 2)),
                maintenance_ratio: m_maint,
                dividend_ratio: m_div,
                issuance_ratio: m_iss,
            };
            let a_dec = canonical_decimal(Decimal::new(a, 2));
            let d_dec = canonical_decimal(Decimal::new(d, 2));
            let m_scale = a_dec.scale().max(d_dec.scale());
            let audit = CollateralMarginCovenantAudit::try_new(&input).expect("valid");
            let fast = CollateralMarginCovenantAudit::try_kernel_fast_path(
                Currency::USD,
                a_dec,
                d_dec,
                m_scale,
                canonical_decimal(m_maint),
                canonical_decimal(m_div),
                canonical_decimal(m_iss),
            )
            .expect("fast path ok")
            .expect("bounded proptest inputs fit kernel fast path");
            let fb = CollateralMarginCovenantAudit::evaluate_bigint_fallback(
                Currency::USD,
                a_dec,
                d_dec,
                m_scale,
                canonical_decimal(m_maint),
                canonical_decimal(m_div),
                canonical_decimal(m_iss),
            );
            prop_assert_eq!(&audit, &fast);
            prop_assert_eq!(&fast, &fb);
            if audit.maintenance_breached() && audit.liquidation_cure_feasible() {
                let pa = audit.post_liquidation_assets.as_ref().expect("pa");
                let pd = audit.post_liquidation_debt.as_ref().expect("pd");
                let s = audit.required_liquidation_debt_retirement.as_ref().expect("s");
                // Post-liquidation net equity == initial net equity.
                let post_eq_num = pa.numerator() * pd.denominator() - pd.numerator() * pa.denominator();
                let post_eq_den = pa.denominator() * pd.denominator();
                prop_assert_eq!(
                    post_eq_num * audit.net_asset_equity.denominator(),
                    audit.net_asset_equity.numerator() * post_eq_den
                );
                // S * (m - 1) == E_min.
                let (mn, md) = decimal_ratio_bigint(m_maint);
                let e = &audit.maintenance_shortfall_equity_cure;
                prop_assert_eq!(
                    s.numerator() * (&mn - &md) * e.denominator(),
                    e.numerator() * s.denominator() * &md
                );
            }
        }
    }
}
