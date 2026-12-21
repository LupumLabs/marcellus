//! Mortgaged-property bond coverage, equipment-trust amortization-vs.-depreciation
//! cushion, and utility/railroad combined maintenance-and-depreciation audit
//! (Graham and Dodd, *Security Analysis*, Ch. 10, pp. 180-189; Ch. 49 Form II,
//! p. 660).

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::property_lien_coverage::{
    KernelPropertyLienInput, PropertyLienKernelError, evaluate_property_lien_coverage,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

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

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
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
) -> Result<NonNegativeMoney, InvalidPropertyLienCoverageAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidPropertyLienCoverageAudit::Monetary(MoneyError::Overflow { currency }))
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidPropertyLienCoverageAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// Mortgaged-property lien and combined upkeep inputs for
/// [`PropertyLienCoverageAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PropertyLienCoverageInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub gross_revenues: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub reported_maintenance: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub reported_depreciation: NonNegativeMoney,
    /// Caller-supplied standard combined `(maintenance + depreciation) /
    /// gross_revenues` ratio in `[0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub standard_upkeep_rate: Decimal,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_ebit: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub annual_fixed_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub net_mortgaged_property_cost: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub funded_debt_principal: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub annual_principal_amortization: NonNegativeMoney,
}

/// Exact Ch. 10 & Ch. 49 Form II mortgaged-property asset coverage and
/// combined upkeep audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PropertyLienCoverageAudit {
    currency: Currency,
    combined_upkeep: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    combined_upkeep_ratio: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    standard_upkeep_required: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    upkeep_shortfall: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    upkeep_adjusted_ebit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_interest_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    upkeep_adjusted_interest_coverage: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    debt_to_property_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    property_to_debt_coverage: ExactRational,
    property_excess_cushion: Money,
    amortization_minus_depreciation: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    amortization_rate: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    depreciation_rate_on_property: Option<ExactRational>,
    under_maintained: bool,
    debt_retires_faster_than_depreciation: bool,
}

/// Validation or arithmetic failure when constructing
/// [`PropertyLienCoverageAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidPropertyLienCoverageAudit {
    #[error("gross revenues must be strictly positive")]
    ZeroGrossRevenues,
    #[error("standard upkeep rate must lie within [0, 1]")]
    InvalidUpkeepRate,
    #[error("annual fixed charges must be strictly positive")]
    ZeroFixedCharges,
    #[error("funded debt principal must be strictly positive")]
    ZeroFundedDebt,
    #[error("monetary error in property-lien coverage audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(
    input: &PropertyLienCoverageInput,
) -> Result<Currency, InvalidPropertyLienCoverageAudit> {
    let currency = input.gross_revenues.currency();
    for c in [
        input.reported_maintenance.currency(),
        input.reported_depreciation.currency(),
        input.reported_ebit.currency(),
        input.annual_fixed_charges.currency(),
        input.net_mortgaged_property_cost.currency(),
        input.funded_debt_principal.currency(),
        input.annual_principal_amortization.currency(),
    ] {
        check_currency(currency, c)?;
    }
    if input.gross_revenues.amount().is_zero() {
        return Err(InvalidPropertyLienCoverageAudit::ZeroGrossRevenues);
    }
    if input.standard_upkeep_rate < Decimal::ZERO || input.standard_upkeep_rate > Decimal::ONE {
        return Err(InvalidPropertyLienCoverageAudit::InvalidUpkeepRate);
    }
    if input.annual_fixed_charges.amount().is_zero() {
        return Err(InvalidPropertyLienCoverageAudit::ZeroFixedCharges);
    }
    if input.funded_debt_principal.amount().is_zero() {
        return Err(InvalidPropertyLienCoverageAudit::ZeroFundedDebt);
    }
    Ok(currency)
}

struct ScaledPropertyLienInputs {
    m_scale: u32,
    kernel_input: KernelPropertyLienInput,
}

fn build_kernel_input(input: &PropertyLienCoverageInput) -> Option<ScaledPropertyLienInputs> {
    let m_scale = [
        input.gross_revenues.amount(),
        input.reported_maintenance.amount(),
        input.reported_depreciation.amount(),
        input.reported_ebit.amount(),
        input.annual_fixed_charges.amount(),
        input.net_mortgaged_property_cost.amount(),
        input.funded_debt_principal.amount(),
        input.annual_principal_amortization.amount(),
    ]
    .into_iter()
    .map(|d| canonical_decimal(d).scale())
    .max()
    .unwrap_or(0);
    let rate_norm = canonical_decimal(input.standard_upkeep_rate);
    let r_scale = rate_norm.scale();
    let standard_upkeep_rate_num = decimal_to_scaled_u128(rate_norm, r_scale)?;
    let standard_upkeep_rate_den = 10u128.checked_pow(r_scale)?;

    Some(ScaledPropertyLienInputs {
        m_scale,
        kernel_input: KernelPropertyLienInput {
            gross_revenues: decimal_to_scaled_u128(
                canonical_decimal(input.gross_revenues.amount()),
                m_scale,
            )?,
            reported_maintenance: decimal_to_scaled_u128(
                canonical_decimal(input.reported_maintenance.amount()),
                m_scale,
            )?,
            reported_depreciation: decimal_to_scaled_u128(
                canonical_decimal(input.reported_depreciation.amount()),
                m_scale,
            )?,
            standard_upkeep_rate_num,
            standard_upkeep_rate_den,
            reported_ebit: decimal_to_scaled_i128(
                canonical_decimal(input.reported_ebit.amount()),
                m_scale,
            )?,
            annual_fixed_charges: decimal_to_scaled_u128(
                canonical_decimal(input.annual_fixed_charges.amount()),
                m_scale,
            )?,
            net_mortgaged_property_cost: decimal_to_scaled_u128(
                canonical_decimal(input.net_mortgaged_property_cost.amount()),
                m_scale,
            )?,
            funded_debt_principal: decimal_to_scaled_u128(
                canonical_decimal(input.funded_debt_principal.amount()),
                m_scale,
            )?,
            annual_principal_amortization: decimal_to_scaled_u128(
                canonical_decimal(input.annual_principal_amortization.amount()),
                m_scale,
            )?,
        },
    })
}

fn try_audit_via_kernel(
    input: &PropertyLienCoverageInput,
    currency: Currency,
) -> Result<Option<PropertyLienCoverageAudit>, InvalidPropertyLienCoverageAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_property_lien_coverage(scaled.kernel_input) {
        Ok(out) => out,
        Err(PropertyLienKernelError::Overflow) => return Ok(None),
        Err(
            PropertyLienKernelError::ZeroGrossRevenues
            | PropertyLienKernelError::InvalidUpkeepRate
            | PropertyLienKernelError::ZeroFixedCharges
            | PropertyLienKernelError::ZeroFundedDebt,
        ) => unreachable!("validated before invoking kernel"),
    };

    let m = scaled.m_scale;
    let Some(comb_upkeep) = scaled_u128_to_normalized_decimal(k_out.combined_upkeep, m) else {
        return Ok(None);
    };
    let Some(prop_cushion) = scaled_i128_to_normalized_decimal(k_out.property_excess_cushion, m)
    else {
        return Ok(None);
    };
    let Some(amort_diff) =
        scaled_i128_to_normalized_decimal(k_out.amortization_minus_depreciation, m)
    else {
        return Ok(None);
    };

    Ok(Some(PropertyLienCoverageAudit {
        currency,
        combined_upkeep: canonical_non_negative_money(comb_upkeep, currency)?,
        combined_upkeep_ratio: kernel_u128_ratio_to_exact(k_out.combined_upkeep_ratio),
        standard_upkeep_required: kernel_scaled_u128_ratio_to_exact(
            k_out.standard_upkeep_required,
            m,
        ),
        upkeep_shortfall: kernel_scaled_i128_ratio_to_exact(k_out.upkeep_shortfall, m),
        upkeep_adjusted_ebit: kernel_scaled_i128_ratio_to_exact(k_out.upkeep_adjusted_ebit, m),
        reported_interest_coverage: kernel_i128_ratio_to_exact(k_out.reported_interest_coverage),
        upkeep_adjusted_interest_coverage: kernel_i128_ratio_to_exact(
            k_out.upkeep_adjusted_interest_coverage,
        ),
        debt_to_property_ratio: k_out.debt_to_property_ratio.map(kernel_u128_ratio_to_exact),
        property_to_debt_coverage: kernel_u128_ratio_to_exact(k_out.property_to_debt_coverage),
        property_excess_cushion: canonical_money(prop_cushion, currency),
        amortization_minus_depreciation: canonical_money(amort_diff, currency),
        amortization_rate: kernel_u128_ratio_to_exact(k_out.amortization_rate),
        depreciation_rate_on_property: k_out
            .depreciation_rate_on_property
            .map(kernel_u128_ratio_to_exact),
        under_maintained: k_out.under_maintained,
        debt_retires_faster_than_depreciation: k_out.debt_retires_faster_than_depreciation,
    }))
}

fn evaluate_audit_bigint(
    input: &PropertyLienCoverageInput,
    currency: Currency,
) -> Result<PropertyLienCoverageAudit, InvalidPropertyLienCoverageAudit> {
    let q = |d: Decimal| ExactRational::from_decimal(canonical_decimal(d));
    let rev = q(input.gross_revenues.amount());
    let maint = q(input.reported_maintenance.amount());
    let dep = q(input.reported_depreciation.amount());
    let norm = q(input.standard_upkeep_rate);
    let ebit = q(input.reported_ebit.amount());
    let fc = q(input.annual_fixed_charges.amount());
    let prop = q(input.net_mortgaged_property_cost.amount());
    let debt = q(input.funded_debt_principal.amount());
    let amort = q(input.annual_principal_amortization.amount());

    let comb = maint.add(&dep);
    let comb_ratio = comb
        .div(&rev)
        .ok_or(InvalidPropertyLienCoverageAudit::ZeroGrossRevenues)?;
    let std_req = rev.mul(&norm);
    let shortfall = std_req.sub(&comb);
    let adj_ebit = ebit.sub(&shortfall);
    let rep_cov = ebit
        .div(&fc)
        .ok_or(InvalidPropertyLienCoverageAudit::ZeroFixedCharges)?;
    let adj_cov = adj_ebit
        .div(&fc)
        .ok_or(InvalidPropertyLienCoverageAudit::ZeroFixedCharges)?;
    let ltv = if prop.is_zero() {
        None
    } else {
        debt.div(&prop)
    };
    let prop_cov = prop
        .div(&debt)
        .ok_or(InvalidPropertyLienCoverageAudit::ZeroFundedDebt)?;
    let prop_cushion = prop.sub(&debt);
    let amort_diff = amort.sub(&dep);
    let amort_rate = amort
        .div(&debt)
        .ok_or(InvalidPropertyLienCoverageAudit::ZeroFundedDebt)?;
    let dep_rate = if prop.is_zero() { None } else { dep.div(&prop) };
    let under_maintained = shortfall.is_positive();
    let debt_retires_faster_than_depreciation = dep < amort;

    Ok(PropertyLienCoverageAudit {
        currency,
        combined_upkeep: canonical_non_negative_money(comb.to_exact_decimal(currency)?, currency)?,
        combined_upkeep_ratio: comb_ratio,
        standard_upkeep_required: std_req,
        upkeep_shortfall: shortfall,
        upkeep_adjusted_ebit: adj_ebit,
        reported_interest_coverage: rep_cov,
        upkeep_adjusted_interest_coverage: adj_cov,
        debt_to_property_ratio: ltv,
        property_to_debt_coverage: prop_cov,
        property_excess_cushion: canonical_money(
            prop_cushion.to_exact_decimal(currency)?,
            currency,
        ),
        amortization_minus_depreciation: canonical_money(
            amort_diff.to_exact_decimal(currency)?,
            currency,
        ),
        amortization_rate: amort_rate,
        depreciation_rate_on_property: dep_rate,
        under_maintained,
        debt_retires_faster_than_depreciation,
    })
}

impl PropertyLienCoverageAudit {
    /// Construct a validated Ch. 10 & Ch. 49 Form II mortgaged-property bond
    /// coverage and combined upkeep audit.
    ///
    /// # Errors
    /// Returns [`InvalidPropertyLienCoverageAudit`] on currency mismatch, zero
    /// gross revenues, out-of-range standard upkeep rate, zero fixed charges,
    /// zero funded debt, or exact `Decimal` overflow.
    pub fn try_new(
        input: &PropertyLienCoverageInput,
    ) -> Result<Self, InvalidPropertyLienCoverageAudit> {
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
    pub const fn combined_upkeep(&self) -> NonNegativeMoney {
        self.combined_upkeep
    }

    #[must_use]
    pub fn combined_upkeep_ratio_string(&self) -> String {
        self.combined_upkeep_ratio.to_ratio_string()
    }

    #[must_use]
    pub fn standard_upkeep_required_ratio_string(&self) -> String {
        self.standard_upkeep_required.to_ratio_string()
    }

    #[must_use]
    pub fn upkeep_shortfall_ratio_string(&self) -> String {
        self.upkeep_shortfall.to_ratio_string()
    }

    #[must_use]
    pub fn upkeep_adjusted_ebit_ratio_string(&self) -> String {
        self.upkeep_adjusted_ebit.to_ratio_string()
    }

    #[must_use]
    pub fn reported_interest_coverage_ratio_string(&self) -> String {
        self.reported_interest_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn upkeep_adjusted_interest_coverage_ratio_string(&self) -> String {
        self.upkeep_adjusted_interest_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn debt_to_property_ratio_string(&self) -> Option<String> {
        self.debt_to_property_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn property_to_debt_coverage_ratio_string(&self) -> String {
        self.property_to_debt_coverage.to_ratio_string()
    }

    #[must_use]
    pub const fn property_excess_cushion(&self) -> Money {
        self.property_excess_cushion
    }

    #[must_use]
    pub const fn amortization_minus_depreciation(&self) -> Money {
        self.amortization_minus_depreciation
    }

    #[must_use]
    pub fn amortization_rate_ratio_string(&self) -> String {
        self.amortization_rate.to_ratio_string()
    }

    #[must_use]
    pub fn depreciation_rate_on_property_ratio_string(&self) -> Option<String> {
        self.depreciation_rate_on_property
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn under_maintained(&self) -> bool {
        self.under_maintained
    }

    #[must_use]
    pub const fn debt_retires_faster_than_depreciation(&self) -> bool {
        self.debt_retires_faster_than_depreciation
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
    fn trinity_buildings_and_equipment_trust_lien_coverage() {
        // Trinity Buildings Corp. First 5.5s (Ch. 10, p. 189 fn. 8):
        // $4.3M bond secured by $13M assessed land & buildings (> 3x property coverage, LTV ~ 33.1%).
        let input = PropertyLienCoverageInput {
            gross_revenues: nn_usd(Decimal::from_str_exact("1500000").unwrap()),
            reported_maintenance: nn_usd(Decimal::from_str_exact("120000").unwrap()),
            reported_depreciation: nn_usd(Decimal::from_str_exact("105000").unwrap()),
            standard_upkeep_rate: Decimal::from_str_exact("0.15").unwrap(),
            reported_ebit: usd(Decimal::from_str_exact("709500").unwrap()),
            annual_fixed_charges: nn_usd(Decimal::from_str_exact("236500").unwrap()),
            net_mortgaged_property_cost: nn_usd(Decimal::from_str_exact("13000000").unwrap()),
            funded_debt_principal: nn_usd(Decimal::from_str_exact("4300000").unwrap()),
            annual_principal_amortization: nn_usd(Decimal::from_str_exact("286666.67").unwrap()),
        };
        let audit = PropertyLienCoverageAudit::try_new(&input).unwrap();
        assert!(!audit.under_maintained());
        assert_eq!(audit.upkeep_shortfall, ExactRational::zero());
        assert_eq!(
            audit.upkeep_adjusted_interest_coverage,
            audit.reported_interest_coverage
        );
        assert_eq!(
            audit.reported_interest_coverage,
            ExactRational::from_decimal(Decimal::from_str_exact("3").unwrap())
        );
        assert_eq!(audit.reported_interest_coverage_ratio_string(), "3");
        assert!(audit.debt_retires_faster_than_depreciation());
        assert!(audit.depreciation_rate_on_property.as_ref().unwrap() < &audit.amortization_rate);
        assert_eq!(
            audit
                .debt_to_property_ratio
                .as_ref()
                .unwrap()
                .mul(&audit.property_to_debt_coverage),
            ExactRational::from_decimal(Decimal::from_str_exact("1").unwrap())
        );
        let fast = try_audit_via_kernel(&input, Currency::USD)
            .unwrap()
            .unwrap();
        assert_eq!(audit, fast);
        assert_eq!(audit, evaluate_audit_bigint(&input, Currency::USD).unwrap());

        // Zero mortgaged property yields None for debt_to_property_ratio and depreciation_rate_on_property.
        let zero_prop = PropertyLienCoverageAudit::try_new(&PropertyLienCoverageInput {
            net_mortgaged_property_cost: nn_usd(Decimal::ZERO),
            ..input
        })
        .unwrap();
        assert!(zero_prop.debt_to_property_ratio_string().is_none());
        assert!(
            zero_prop
                .depreciation_rate_on_property_ratio_string()
                .is_none()
        );

        // Extreme monetary scale forces kernel None and exercises BigInt fallback cleanly.
        let huge_scale = PropertyLienCoverageInput {
            gross_revenues: nn_usd(
                Decimal::from_str_exact("1000000000000000000000000000").unwrap(),
            ),
            reported_maintenance: nn_usd(
                Decimal::from_str_exact("0.00000000000000000001").unwrap(),
            ),
            ..input
        };
        assert!(
            try_audit_via_kernel(&huge_scale, Currency::USD)
                .unwrap()
                .is_none()
        );
        assert!(
            PropertyLienCoverageAudit::try_new(&huge_scale)
                .unwrap()
                .under_maintained()
        );
    }

    #[test]
    fn rejects_invalid_property_lien_inputs() {
        let base = PropertyLienCoverageInput {
            gross_revenues: nn_usd(Decimal::from_str_exact("1000").unwrap()),
            reported_maintenance: nn_usd(Decimal::from_str_exact("80").unwrap()),
            reported_depreciation: nn_usd(Decimal::from_str_exact("70").unwrap()),
            standard_upkeep_rate: Decimal::from_str_exact("0.15").unwrap(),
            reported_ebit: usd(Decimal::from_str_exact("200").unwrap()),
            annual_fixed_charges: nn_usd(Decimal::from_str_exact("50").unwrap()),
            net_mortgaged_property_cost: nn_usd(Decimal::from_str_exact("2000").unwrap()),
            funded_debt_principal: nn_usd(Decimal::from_str_exact("1000").unwrap()),
            annual_principal_amortization: nn_usd(Decimal::from_str_exact("100").unwrap()),
        };
        assert!(matches!(
            PropertyLienCoverageAudit::try_new(&PropertyLienCoverageInput {
                gross_revenues: nn_usd(Decimal::from_str_exact("0").unwrap()),
                ..base
            }),
            Err(InvalidPropertyLienCoverageAudit::ZeroGrossRevenues)
        ));
        assert!(matches!(
            PropertyLienCoverageAudit::try_new(&PropertyLienCoverageInput {
                standard_upkeep_rate: Decimal::from_str_exact("1.05").unwrap(),
                ..base
            }),
            Err(InvalidPropertyLienCoverageAudit::InvalidUpkeepRate)
        ));
        assert!(matches!(
            PropertyLienCoverageAudit::try_new(&PropertyLienCoverageInput {
                annual_fixed_charges: nn_usd(Decimal::from_str_exact("0").unwrap()),
                ..base
            }),
            Err(InvalidPropertyLienCoverageAudit::ZeroFixedCharges)
        ));
        assert!(matches!(
            PropertyLienCoverageAudit::try_new(&PropertyLienCoverageInput {
                funded_debt_principal: nn_usd(Decimal::from_str_exact("0").unwrap()),
                ..base
            }),
            Err(InvalidPropertyLienCoverageAudit::ZeroFundedDebt)
        ));
    }

    proptest! {
        #[test]
        fn prop_kernel_matches_bigint_and_substitution_invariance_holds(
            rev in 1_i64..=500_000,
            maint in 0_i64..=100_000,
            dep in 0_i64..=100_000,
            shift in 0_i64..=100_000,
            norm_bps in 0_i64..=10_000,
            ebit in -200_000_i64..=200_000,
            fc in 1_i64..=50_000,
            prop_cost in 0_i64..=1_000_000,
            debt in 1_i64..=500_000,
            amort in 0_i64..=100_000,
        ) {
            let s = shift.min(maint);
            let input1 = PropertyLienCoverageInput {
                gross_revenues: nn_usd(Decimal::new(rev, 2)),
                reported_maintenance: nn_usd(Decimal::new(maint, 2)),
                reported_depreciation: nn_usd(Decimal::new(dep, 2)),
                standard_upkeep_rate: Decimal::new(norm_bps, 4),
                reported_ebit: usd(Decimal::new(ebit, 2)),
                annual_fixed_charges: nn_usd(Decimal::new(fc, 2)),
                net_mortgaged_property_cost: nn_usd(Decimal::new(prop_cost, 2)),
                funded_debt_principal: nn_usd(Decimal::new(debt, 2)),
                annual_principal_amortization: nn_usd(Decimal::new(amort, 2)),
            };
            let input2 = PropertyLienCoverageInput {
                reported_maintenance: nn_usd(Decimal::new(maint - s, 2)),
                reported_depreciation: nn_usd(Decimal::new(dep + s, 2)),
                ..input1
            };
            let a1 = try_audit_via_kernel(&input1, Currency::USD).unwrap().unwrap();
            let a2 = try_audit_via_kernel(&input2, Currency::USD).unwrap().unwrap();
            let slow = evaluate_audit_bigint(&input1, Currency::USD).unwrap();
            prop_assert_eq!(&a1, &slow);
            prop_assert_eq!(PropertyLienCoverageAudit::try_new(&input1).unwrap(), a1);
            // Maintenance-depreciation substitution invariance.
            prop_assert_eq!(slow.combined_upkeep(), a2.combined_upkeep());
            prop_assert_eq!(&slow.upkeep_shortfall, &a2.upkeep_shortfall);
            prop_assert_eq!(&slow.upkeep_adjusted_ebit, &a2.upkeep_adjusted_ebit);
            prop_assert_eq!(
                &slow.upkeep_adjusted_interest_coverage,
                &a2.upkeep_adjusted_interest_coverage
            );
            prop_assert_eq!(slow.under_maintained(), a2.under_maintained());
        }
    }
}
