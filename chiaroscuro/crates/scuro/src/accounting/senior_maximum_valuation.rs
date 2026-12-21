//! Graham and Dodd's "Rule of Maximum Valuation for Senior Issues" on a
//! communized basis, unpaid dividend-arrears illusion, zero-sum enterprise
//! conservation, and NCAV par-coverage floor (Graham and Dodd,
//! *Security Analysis*, Ch. 26, pp. 328-336: American Zinc Preferred,
//! American Hide and Leather Preferred, Crucible Steel 5s, Belding Heminway 6s).

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::senior_maximum_valuation::{
    KernelSeniorMaxValInput, SeniorMaxValKernelError, evaluate_senior_maximum_valuation,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney, ShareQuantity};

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

fn deserialize_exact_share_quantity<'de, D>(deserializer: D) -> Result<ShareQuantity, D::Error>
where
    D: Deserializer<'de>,
{
    let value = deserialize_exact_decimal(deserializer)?;
    ShareQuantity::new(value).map_err(D::Error::custom)
}

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidSeniorMaxValAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidSeniorMaxValAudit::Monetary(MoneyError::Overflow { currency }))
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidSeniorMaxValAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// Input parameters for [`SeniorMaxValAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SeniorMaxValInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub enterprise_net_tangible_assets: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub enterprise_net_current_assets: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub enterprise_earning_power: Money,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub senior_units: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_par_per_unit: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_arrears_per_unit: NonNegativeMoney,
    /// Caller-supplied strictly positive capitalization rate (e.g., `0.10` for
    /// a 10% capitalization rate / 10x earnings multiplier).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub cap_rate: Decimal,
    /// Optional junior common-stock carveout fraction in `[0, 1)` (Ch. 26, p. 335).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub common_carveout_fraction: Decimal,
}

/// Exact Ch. 26 senior maximum valuation audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SeniorMaxValAudit {
    currency: Currency,
    contractual_claim_per_unit: NonNegativeMoney,
    total_par_claim: NonNegativeMoney,
    total_contractual_claim: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    enterprise_capitalized_value: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    communized_earning_power_per_unit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    communized_earnings_value_per_unit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    communized_tangible_assets_per_unit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    communized_ncav_per_unit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ncav_to_par_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_senior_value_per_unit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_senior_value_per_unit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    unbacked_claim_illusion_per_unit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    implied_common_residual_value: ExactRational,
    communized_cap_binding: bool,
    ncav_covers_par_in_full: bool,
}

/// Validation or arithmetic failure when constructing [`SeniorMaxValAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSeniorMaxValAudit {
    #[error("senior units must be strictly positive")]
    ZeroSeniorUnits,
    #[error("senior par per unit must be strictly positive")]
    ZeroSeniorPar,
    #[error("capitalization rate must be strictly positive")]
    NonPositiveCapRate,
    #[error("common carveout fraction must lie in [0, 1)")]
    InvalidCommonCarveout,
    #[error("monetary error in senior maximum valuation audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(input: &SeniorMaxValInput) -> Result<Currency, InvalidSeniorMaxValAudit> {
    let currency = input.enterprise_net_tangible_assets.currency();
    for c in [
        input.enterprise_net_current_assets.currency(),
        input.enterprise_earning_power.currency(),
        input.senior_par_per_unit.currency(),
        input.senior_arrears_per_unit.currency(),
    ] {
        check_currency(currency, c)?;
    }
    if input.senior_units.amount().is_zero() {
        return Err(InvalidSeniorMaxValAudit::ZeroSeniorUnits);
    }
    if input.senior_par_per_unit.amount().is_zero() {
        return Err(InvalidSeniorMaxValAudit::ZeroSeniorPar);
    }
    if input.cap_rate <= Decimal::ZERO {
        return Err(InvalidSeniorMaxValAudit::NonPositiveCapRate);
    }
    if input.common_carveout_fraction < Decimal::ZERO
        || input.common_carveout_fraction >= Decimal::ONE
    {
        return Err(InvalidSeniorMaxValAudit::InvalidCommonCarveout);
    }
    Ok(currency)
}

struct ScaledSeniorMaxValInputs {
    p_scale: u32,
    e_scale: u32,
    kernel_input: KernelSeniorMaxValInput,
}

fn build_kernel_input(input: &SeniorMaxValInput) -> Option<ScaledSeniorMaxValInputs> {
    let units_norm = canonical_decimal(input.senior_units.amount());
    let u_scale = units_norm.scale();
    let unit_price_scale = canonical_decimal(input.senior_par_per_unit.amount())
        .scale()
        .max(canonical_decimal(input.senior_arrears_per_unit.amount()).scale());
    let enterprise_raw_scale = [
        input.enterprise_net_tangible_assets.amount(),
        input.enterprise_net_current_assets.amount(),
        input.enterprise_earning_power.amount(),
    ]
    .into_iter()
    .map(|d| canonical_decimal(d).scale())
    .max()
    .unwrap_or(0);

    // Ensure `e_scale == u_scale + p_scale` so `senior_units * per_unit` shares
    // the exact scale of enterprise totals in the integer kernel.
    let e_scale = enterprise_raw_scale.max(u_scale.checked_add(unit_price_scale)?);
    let p_scale = e_scale.checked_sub(u_scale)?;

    let cap_norm = canonical_decimal(input.cap_rate);
    let cap_scale = cap_norm.scale();
    let cap_rate_num = decimal_to_scaled_u128(cap_norm, cap_scale)?;
    let cap_rate_den = 10u128.checked_pow(cap_scale)?;

    let carve_norm = canonical_decimal(input.common_carveout_fraction);
    let carve_scale = carve_norm.scale();
    let common_carveout_num = decimal_to_scaled_u128(carve_norm, carve_scale)?;
    let common_carveout_den = 10u128.checked_pow(carve_scale)?;

    Some(ScaledSeniorMaxValInputs {
        p_scale,
        e_scale,
        kernel_input: KernelSeniorMaxValInput {
            enterprise_net_tangible_assets: decimal_to_scaled_i128(
                canonical_decimal(input.enterprise_net_tangible_assets.amount()),
                e_scale,
            )?,
            enterprise_net_current_assets: decimal_to_scaled_i128(
                canonical_decimal(input.enterprise_net_current_assets.amount()),
                e_scale,
            )?,
            enterprise_earning_power: decimal_to_scaled_i128(
                canonical_decimal(input.enterprise_earning_power.amount()),
                e_scale,
            )?,
            senior_units: decimal_to_scaled_u128(units_norm, u_scale)?,
            senior_par_per_unit: decimal_to_scaled_u128(
                canonical_decimal(input.senior_par_per_unit.amount()),
                p_scale,
            )?,
            senior_arrears_per_unit: decimal_to_scaled_u128(
                canonical_decimal(input.senior_arrears_per_unit.amount()),
                p_scale,
            )?,
            cap_rate_num,
            cap_rate_den,
            common_carveout_num,
            common_carveout_den,
        },
    })
}

fn try_audit_via_kernel(
    input: &SeniorMaxValInput,
    currency: Currency,
) -> Result<Option<SeniorMaxValAudit>, InvalidSeniorMaxValAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_senior_maximum_valuation(scaled.kernel_input) {
        Ok(out) => out,
        Err(SeniorMaxValKernelError::Overflow) => return Ok(None),
        Err(
            SeniorMaxValKernelError::ZeroSeniorUnits
            | SeniorMaxValKernelError::ZeroSeniorPar
            | SeniorMaxValKernelError::ZeroCapRate
            | SeniorMaxValKernelError::InvalidCommonCarveout,
        ) => unreachable!("validated before invoking kernel"),
    };

    let p = scaled.p_scale;
    let e = scaled.e_scale;
    let Some(claim_unit_dec) =
        scaled_u128_to_normalized_decimal(k_out.contractual_claim_per_unit, p)
    else {
        return Ok(None);
    };
    let Some(tot_par_dec) = scaled_u128_to_normalized_decimal(k_out.total_par_claim, e) else {
        return Ok(None);
    };
    let Some(tot_claim_dec) = scaled_u128_to_normalized_decimal(k_out.total_contractual_claim, e)
    else {
        return Ok(None);
    };

    Ok(Some(SeniorMaxValAudit {
        currency,
        contractual_claim_per_unit: canonical_non_negative_money(claim_unit_dec, currency)?,
        total_par_claim: canonical_non_negative_money(tot_par_dec, currency)?,
        total_contractual_claim: canonical_non_negative_money(tot_claim_dec, currency)?,
        enterprise_capitalized_value: kernel_scaled_i128_ratio_to_exact(
            k_out.enterprise_capitalized_value,
            e,
        ),
        communized_earning_power_per_unit: kernel_scaled_i128_ratio_to_exact(
            k_out.communized_earning_power_per_unit,
            p,
        ),
        communized_earnings_value_per_unit: kernel_scaled_i128_ratio_to_exact(
            k_out.communized_earnings_value_per_unit,
            p,
        ),
        communized_tangible_assets_per_unit: kernel_scaled_i128_ratio_to_exact(
            k_out.communized_tangible_assets_per_unit,
            p,
        ),
        communized_ncav_per_unit: kernel_scaled_i128_ratio_to_exact(
            k_out.communized_ncav_per_unit,
            p,
        ),
        ncav_to_par_coverage: kernel_i128_ratio_to_exact(k_out.ncav_to_par_coverage),
        max_senior_value_per_unit: kernel_scaled_i128_ratio_to_exact(
            k_out.max_senior_value_per_unit,
            p,
        ),
        net_senior_value_per_unit: kernel_scaled_i128_ratio_to_exact(
            k_out.net_senior_value_per_unit,
            p,
        ),
        unbacked_claim_illusion_per_unit: kernel_scaled_u128_ratio_to_exact(
            k_out.unbacked_claim_illusion_per_unit,
            p,
        ),
        implied_common_residual_value: kernel_scaled_u128_ratio_to_exact(
            k_out.implied_common_residual_value,
            e,
        ),
        communized_cap_binding: k_out.communized_cap_binding,
        ncav_covers_par_in_full: k_out.ncav_covers_par_in_full,
    }))
}

fn evaluate_audit_bigint(
    input: &SeniorMaxValInput,
    currency: Currency,
) -> Result<SeniorMaxValAudit, InvalidSeniorMaxValAudit> {
    let q = |d: Decimal| ExactRational::from_decimal(canonical_decimal(d));
    let one = ExactRational::from_decimal(Decimal::ONE);
    let nta = q(input.enterprise_net_tangible_assets.amount());
    let ncav = q(input.enterprise_net_current_assets.amount());
    let ep = q(input.enterprise_earning_power.amount());
    let units = q(input.senior_units.amount());
    let par = q(input.senior_par_per_unit.amount());
    let arrears = q(input.senior_arrears_per_unit.amount());
    let cap_rate = q(input.cap_rate);
    let carveout = q(input.common_carveout_fraction);

    let claim_unit = par.add(&arrears);
    let total_par = units.mul(&par);
    let total_claim = units.mul(&claim_unit);

    let ev = ep
        .div(&cap_rate)
        .ok_or(InvalidSeniorMaxValAudit::NonPositiveCapRate)?;
    let communized_ep = ep
        .div(&units)
        .ok_or(InvalidSeniorMaxValAudit::ZeroSeniorUnits)?;
    let communized_val = ev
        .div(&units)
        .ok_or(InvalidSeniorMaxValAudit::ZeroSeniorUnits)?;
    let comm_nta = nta
        .div(&units)
        .ok_or(InvalidSeniorMaxValAudit::ZeroSeniorUnits)?;
    let comm_ncav = ncav
        .div(&units)
        .ok_or(InvalidSeniorMaxValAudit::ZeroSeniorUnits)?;
    let ncav_cov = ncav
        .div(&total_par)
        .ok_or(InvalidSeniorMaxValAudit::ZeroSeniorPar)?;

    let (max_val, illusion, residual, cap_binding) = if communized_val < claim_unit {
        (
            communized_val.clone(),
            claim_unit.sub(&communized_val),
            ExactRational::zero(),
            true,
        )
    } else {
        (
            claim_unit.clone(),
            ExactRational::zero(),
            ev.sub(&total_claim),
            false,
        )
    };

    let net_val = if ep.is_negative() {
        communized_val.clone()
    } else {
        let after_carve = one.sub(&carveout).mul(&communized_val);
        if after_carve < claim_unit {
            after_carve
        } else {
            claim_unit.clone()
        }
    };
    let ncav_covers_par_in_full = ncav >= total_par;

    Ok(SeniorMaxValAudit {
        currency,
        contractual_claim_per_unit: canonical_non_negative_money(
            claim_unit.to_exact_decimal(currency)?,
            currency,
        )?,
        total_par_claim: canonical_non_negative_money(
            total_par.to_exact_decimal(currency)?,
            currency,
        )?,
        total_contractual_claim: canonical_non_negative_money(
            total_claim.to_exact_decimal(currency)?,
            currency,
        )?,
        enterprise_capitalized_value: ev,
        communized_earning_power_per_unit: communized_ep,
        communized_earnings_value_per_unit: communized_val,
        communized_tangible_assets_per_unit: comm_nta,
        communized_ncav_per_unit: comm_ncav,
        ncav_to_par_coverage: ncav_cov,
        max_senior_value_per_unit: max_val,
        net_senior_value_per_unit: net_val,
        unbacked_claim_illusion_per_unit: illusion,
        implied_common_residual_value: residual,
        communized_cap_binding: cap_binding,
        ncav_covers_par_in_full,
    })
}

impl SeniorMaxValAudit {
    /// Construct a validated Ch. 26 senior maximum valuation audit.
    ///
    /// # Errors
    /// Returns [`InvalidSeniorMaxValAudit`] on currency mismatch, zero senior
    /// units, zero senior par, non-positive capitalization rate, out-of-range
    /// common carveout fraction, or exact `Decimal` overflow/inexactness.
    pub fn try_new(input: &SeniorMaxValInput) -> Result<Self, InvalidSeniorMaxValAudit> {
        let currency = validate_input(input)?;
        if let Some(audit) = try_audit_via_kernel(input, currency)? {
            return Ok(audit);
        }
        evaluate_audit_bigint(input, currency)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn contractual_claim_per_unit(&self) -> NonNegativeMoney {
        self.contractual_claim_per_unit
    }

    #[must_use]
    pub const fn total_par_claim(&self) -> NonNegativeMoney {
        self.total_par_claim
    }

    #[must_use]
    pub const fn total_contractual_claim(&self) -> NonNegativeMoney {
        self.total_contractual_claim
    }

    #[must_use]
    pub fn enterprise_capitalized_value_ratio_string(&self) -> String {
        self.enterprise_capitalized_value.to_ratio_string()
    }

    #[must_use]
    pub fn communized_earning_power_per_unit_ratio_string(&self) -> String {
        self.communized_earning_power_per_unit.to_ratio_string()
    }

    #[must_use]
    pub fn communized_earnings_value_per_unit_ratio_string(&self) -> String {
        self.communized_earnings_value_per_unit.to_ratio_string()
    }

    #[must_use]
    pub fn communized_tangible_assets_per_unit_ratio_string(&self) -> String {
        self.communized_tangible_assets_per_unit.to_ratio_string()
    }

    #[must_use]
    pub fn communized_ncav_per_unit_ratio_string(&self) -> String {
        self.communized_ncav_per_unit.to_ratio_string()
    }

    #[must_use]
    pub fn ncav_to_par_coverage_ratio_string(&self) -> String {
        self.ncav_to_par_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn max_senior_value_per_unit_ratio_string(&self) -> String {
        self.max_senior_value_per_unit.to_ratio_string()
    }

    #[must_use]
    pub fn net_senior_value_per_unit_ratio_string(&self) -> String {
        self.net_senior_value_per_unit.to_ratio_string()
    }

    #[must_use]
    pub fn unbacked_claim_illusion_per_unit_ratio_string(&self) -> String {
        self.unbacked_claim_illusion_per_unit.to_ratio_string()
    }

    #[must_use]
    pub fn implied_common_residual_value_ratio_string(&self) -> String {
        self.implied_common_residual_value.to_ratio_string()
    }

    #[must_use]
    pub const fn communized_cap_binding(&self) -> bool {
        self.communized_cap_binding
    }

    #[must_use]
    pub const fn ncav_covers_par_in_full(&self) -> bool {
        self.ncav_covers_par_in_full
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn usd(v: Decimal) -> Money {
        Money::new(v, Currency::USD)
    }

    fn nn_usd(v: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::new(v, Currency::USD).unwrap()
    }

    #[test]
    fn american_hide_and_crucible_steel_cases() {
        // American Hide & Leather Preferred (Ch. 26, p. 334):
        // $2/sh communized earning power at 10% = $20/sh ceiling regardless of arrears.
        let base = SeniorMaxValInput {
            enterprise_net_tangible_assets: usd(Decimal::from_str_exact("5000000").unwrap()),
            enterprise_net_current_assets: usd(Decimal::from_str_exact("3000000").unwrap()),
            enterprise_earning_power: usd(Decimal::from_str_exact("200000").unwrap()),
            senior_units: ShareQuantity::new(Decimal::from_str_exact("100000").unwrap()).unwrap(),
            senior_par_per_unit: nn_usd(Decimal::from_str_exact("100").unwrap()),
            senior_arrears_per_unit: nn_usd(Decimal::from_str_exact("120").unwrap()),
            cap_rate: Decimal::from_str_exact("0.10").unwrap(),
            common_carveout_fraction: Decimal::from_str_exact("0.10").unwrap(),
        };
        let a1 = SeniorMaxValAudit::try_new(&base).unwrap();
        let a2 = SeniorMaxValAudit::try_new(&SeniorMaxValInput {
            senior_arrears_per_unit: nn_usd(Decimal::from_str_exact("175").unwrap()),
            ..base
        })
        .unwrap();
        assert_eq!(a1.communized_earnings_value_per_unit_ratio_string(), "20");
        assert_eq!(a1.max_senior_value_per_unit_ratio_string(), "20");
        assert_eq!(a2.max_senior_value_per_unit_ratio_string(), "20");
        assert_eq!(a1.net_senior_value_per_unit_ratio_string(), "18");
        assert_eq!(a1.unbacked_claim_illusion_per_unit_ratio_string(), "200");
        assert_eq!(a2.unbacked_claim_illusion_per_unit_ratio_string(), "255");
        assert!(a1.communized_cap_binding());
        assert!(!a1.ncav_covers_par_in_full());
        assert_eq!(a1, evaluate_audit_bigint(&base, Currency::USD).unwrap());

        // Crucible Steel 5s (Ch. 26, p. 330): NCAV exceeds par claim.
        let crucible = SeniorMaxValAudit::try_new(&SeniorMaxValInput {
            enterprise_net_current_assets: usd(Decimal::from_str_exact("15000000").unwrap()),
            enterprise_earning_power: usd(Decimal::from_str_exact("2500000").unwrap()),
            senior_arrears_per_unit: nn_usd(Decimal::ZERO),
            common_carveout_fraction: Decimal::ZERO,
            ..base
        })
        .unwrap();
        assert!(crucible.ncav_covers_par_in_full());
        assert!(!crucible.communized_cap_binding());
        assert_eq!(crucible.ncav_to_par_coverage_ratio_string(), "3/2");
        assert_eq!(
            crucible.implied_common_residual_value_ratio_string(),
            "15000000"
        );

        // Extreme scale forces kernel None and exercises BigInt fallback cleanly.
        let huge = SeniorMaxValInput {
            enterprise_net_tangible_assets: usd(Decimal::from_str_exact(
                "1000000000000000000000000000",
            )
            .unwrap()),
            enterprise_net_current_assets: usd(Decimal::from_str_exact(
                "1000000000000000000000000000",
            )
            .unwrap()),
            enterprise_earning_power: usd(
                Decimal::from_str_exact("0.00000000000000000001").unwrap()
            ),
            senior_units: ShareQuantity::new(Decimal::from_str_exact("100").unwrap()).unwrap(),
            senior_par_per_unit: nn_usd(Decimal::from_str_exact("100").unwrap()),
            senior_arrears_per_unit: nn_usd(Decimal::ZERO),
            cap_rate: Decimal::from_str_exact("0.10").unwrap(),
            common_carveout_fraction: Decimal::ZERO,
        };
        assert!(
            try_audit_via_kernel(&huge, Currency::USD)
                .unwrap()
                .is_none()
        );
        let fallback = SeniorMaxValAudit::try_new(&huge).unwrap();
        assert!(fallback.communized_cap_binding());
        assert!(fallback.ncav_covers_par_in_full());
    }

    #[test]
    fn rejects_invalid_senior_max_val_inputs() {
        let base = SeniorMaxValInput {
            enterprise_net_tangible_assets: usd(Decimal::from_str_exact("1000").unwrap()),
            enterprise_net_current_assets: usd(Decimal::from_str_exact("500").unwrap()),
            enterprise_earning_power: usd(Decimal::from_str_exact("100").unwrap()),
            senior_units: ShareQuantity::new(Decimal::from_str_exact("10").unwrap()).unwrap(),
            senior_par_per_unit: nn_usd(Decimal::from_str_exact("100").unwrap()),
            senior_arrears_per_unit: nn_usd(Decimal::ZERO),
            cap_rate: Decimal::from_str_exact("0.10").unwrap(),
            common_carveout_fraction: Decimal::ZERO,
        };
        assert!(matches!(
            SeniorMaxValAudit::try_new(&SeniorMaxValInput {
                senior_units: ShareQuantity::new(Decimal::ZERO).unwrap(),
                ..base
            }),
            Err(InvalidSeniorMaxValAudit::ZeroSeniorUnits)
        ));
        assert!(matches!(
            SeniorMaxValAudit::try_new(&SeniorMaxValInput {
                senior_par_per_unit: nn_usd(Decimal::ZERO),
                ..base
            }),
            Err(InvalidSeniorMaxValAudit::ZeroSeniorPar)
        ));
        assert!(matches!(
            SeniorMaxValAudit::try_new(&SeniorMaxValInput {
                cap_rate: Decimal::ZERO,
                ..base
            }),
            Err(InvalidSeniorMaxValAudit::NonPositiveCapRate)
        ));
        assert!(matches!(
            SeniorMaxValAudit::try_new(&SeniorMaxValInput {
                common_carveout_fraction: Decimal::ONE,
                ..base
            }),
            Err(InvalidSeniorMaxValAudit::InvalidCommonCarveout)
        ));
    }

    proptest! {
        #[test]
        fn prop_kernel_matches_bigint_and_enterprise_conserves(
            nta in -100_000_i64..=500_000,
            ncav in -100_000_i64..=500_000,
            ep in -50_000_i64..=100_000,
            units in 1_i64..=5_000,
            par in 1_i64..=20_000,
            arrears in 0_i64..=20_000,
            cap_bps in 100_i64..=5_000,
            carve_bps in 0_i64..=9_900,
        ) {
            let input = SeniorMaxValInput {
                enterprise_net_tangible_assets: usd(Decimal::new(nta, 2)),
                enterprise_net_current_assets: usd(Decimal::new(ncav, 2)),
                enterprise_earning_power: usd(Decimal::new(ep, 2)),
                senior_units: ShareQuantity::new(Decimal::new(units, 1)).unwrap(),
                senior_par_per_unit: nn_usd(Decimal::new(par, 2)),
                senior_arrears_per_unit: nn_usd(Decimal::new(arrears, 2)),
                cap_rate: Decimal::new(cap_bps, 4),
                common_carveout_fraction: Decimal::new(carve_bps, 4),
            };
            let fast = try_audit_via_kernel(&input, Currency::USD).unwrap().unwrap();
            let slow = evaluate_audit_bigint(&input, Currency::USD).unwrap();
            prop_assert_eq!(&fast, &slow);
            prop_assert_eq!(SeniorMaxValAudit::try_new(&input).unwrap(), fast);

            // Zero-sum enterprise conservation:
            // units * max_senior_value + implied_common_residual = enterprise_capitalized_value.
            let q_units = ExactRational::from_decimal(canonical_decimal(input.senior_units.amount()));
            let lhs = q_units
                .mul(&slow.max_senior_value_per_unit)
                .add(&slow.implied_common_residual_value);
            prop_assert_eq!(lhs, slow.enterprise_capitalized_value);
            prop_assert!(slow.net_senior_value_per_unit <= slow.max_senior_value_per_unit);
        }
    }
}
