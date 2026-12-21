//! Guaranteed obligations, joint-and-several vs. several pro-rata guarantees,
//! consolidated vs. standalone double-barreled coverage, and unguaranteed
//! subsidiary asymmetry (Graham and Dodd, *Security Analysis*, Ch. 16-17,
//! pp. 208-228: Indiana Harbor Belt Railway, Anacostia and Potomac River
//! Railroad, Kansas City Terminal Railway 12-railroad guaranty, Federal Land
//! Banks, and United Drug / Drug, Inc.).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::guaranteed_obligations::{
    GuaranteedObligationKernelError, KernelGuaranteedObligationInput, KernelGuarantorSpec,
    KernelGuarantyRegime, MAX_GUARANTORS as KERNEL_MAX_GUARANTORS, evaluate_guaranteed_obligations,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum number of guarantors admitted in one Ch. 16-17 obligation audit.
pub const MAX_GUARANTORS: usize = KERNEL_MAX_GUARANTORS;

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

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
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
) -> Result<NonNegativeMoney, InvalidGuaranteedObligationAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidGuaranteedObligationAudit::Monetary(MoneyError::Overflow { currency }))
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidGuaranteedObligationAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// Contractual guaranty regime governing an obligation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum GuarantyRegime {
    /// No legal parent or affiliate guaranty (United Drug / Drug, Inc., pp. 227-228).
    Unguaranteed,
    /// Joint-and-several guaranty (single guarantor or syndicate such as Kansas
    /// City Terminal Railway, pp. 209-214).
    JointAndSeveral,
    /// Several pro-rata guaranty: each guarantor backs only its fractional
    /// weight `several_weight_j / sum_k several_weight_k` of the obligation.
    SeveralProRata,
}

impl From<GuarantyRegime> for KernelGuarantyRegime {
    fn from(regime: GuarantyRegime) -> Self {
        match regime {
            GuarantyRegime::Unguaranteed => Self::Unguaranteed,
            GuarantyRegime::JointAndSeveral => Self::JointAndSeveral,
            GuarantyRegime::SeveralProRata => Self::SeveralProRata,
        }
    }
}

/// Standalone financial profile of one guarantor (or unguaranteed parent).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GuarantorSpec {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub guarantor_ebit: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub guarantor_own_fixed_charges: NonNegativeMoney,
    /// Fractional pro-rata weight (must be strictly positive under
    /// [`GuarantyRegime::SeveralProRata`] and non-negative in all regimes).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub several_weight: Decimal,
}

fn deserialize_bounded_guarantors<'de, D>(deserializer: D) -> Result<Vec<GuarantorSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct GuarantorsVisitor;

    impl<'de> Visitor<'de> for GuarantorsVisitor {
        type Value = Vec<GuarantorSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "a sequence of at most {MAX_GUARANTORS} guarantors")
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<GuarantorSpec>()? {
                if items.len() >= MAX_GUARANTORS {
                    return Err(A::Error::custom(format!(
                        "guaranteed-obligation audit exceeds maximum of {MAX_GUARANTORS} guarantors"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(GuarantorsVisitor)
}

/// Input bundle for [`GuaranteedObligationAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GuaranteedObligationInput {
    pub regime: GuarantyRegime,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub issuer_ebit: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub issuer_fixed_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_bounded_guarantors")]
    pub guarantors: Vec<GuarantorSpec>,
}

/// Exact Ch. 16-17 guaranteed-obligation coverage audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GuaranteedObligationAudit {
    currency: Currency,
    regime: GuarantyRegime,
    guarantor_count: usize,
    total_guarantor_ebit: Money,
    total_guarantor_fixed_charges: NonNegativeMoney,
    total_syndicate_excess_cushion: NonNegativeMoney,
    solvent_guarantor_count: usize,
    issuer_charge_shortfall: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    standalone_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    naive_consolidated_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_guarantor_support: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_backed_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    shortfall_covered_by_guarantors: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    uncovered_charge_shortfall: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    double_barreled_consolidated_coverage: ExactRational,
    guaranty_adds_value: bool,
    guarantor_distress_masked: bool,
}

/// Validation or arithmetic failure when constructing [`GuaranteedObligationAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidGuaranteedObligationAudit {
    #[error("issuer fixed charges must be strictly positive")]
    ZeroIssuerFixedCharges,
    #[error("guarantor count {count} exceeds maximum {max}")]
    TooManyGuarantors { count: usize, max: usize },
    #[error("guaranteed regime requires at least one guarantor")]
    MissingGuarantors,
    #[error("guarantor at index {0} has invalid several weight")]
    InvalidSeveralWeight(usize),
    #[error("monetary error in guaranteed-obligation audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(
    input: &GuaranteedObligationInput,
) -> Result<Currency, InvalidGuaranteedObligationAudit> {
    if input.issuer_fixed_charges.amount().is_zero() {
        return Err(InvalidGuaranteedObligationAudit::ZeroIssuerFixedCharges);
    }
    if input.guarantors.len() > MAX_GUARANTORS {
        return Err(InvalidGuaranteedObligationAudit::TooManyGuarantors {
            count: input.guarantors.len(),
            max: MAX_GUARANTORS,
        });
    }
    if input.regime != GuarantyRegime::Unguaranteed && input.guarantors.is_empty() {
        return Err(InvalidGuaranteedObligationAudit::MissingGuarantors);
    }
    let currency = input.issuer_ebit.currency();
    check_currency(currency, input.issuer_fixed_charges.currency())?;
    for (idx, g) in input.guarantors.iter().enumerate() {
        check_currency(currency, g.guarantor_ebit.currency())?;
        check_currency(currency, g.guarantor_own_fixed_charges.currency())?;
        if g.several_weight < Decimal::ZERO
            || (input.regime == GuarantyRegime::SeveralProRata && g.several_weight.is_zero())
        {
            return Err(InvalidGuaranteedObligationAudit::InvalidSeveralWeight(idx));
        }
    }
    Ok(currency)
}

struct ScaledGuaranteedInputs {
    m_scale: u32,
    kernel_input: KernelGuaranteedObligationInput,
    guarantors: Vec<KernelGuarantorSpec>,
}

fn build_kernel_input(input: &GuaranteedObligationInput) -> Option<ScaledGuaranteedInputs> {
    let mut m_scale = canonical_decimal(input.issuer_ebit.amount())
        .scale()
        .max(canonical_decimal(input.issuer_fixed_charges.amount()).scale());
    let mut w_scale = 0u32;
    for g in &input.guarantors {
        m_scale = m_scale
            .max(canonical_decimal(g.guarantor_ebit.amount()).scale())
            .max(canonical_decimal(g.guarantor_own_fixed_charges.amount()).scale());
        if input.regime == GuarantyRegime::SeveralProRata {
            w_scale = w_scale.max(canonical_decimal(g.several_weight).scale());
        }
    }

    let kernel_input = KernelGuaranteedObligationInput {
        regime: input.regime.into(),
        issuer_ebit: decimal_to_scaled_i128(
            canonical_decimal(input.issuer_ebit.amount()),
            m_scale,
        )?,
        issuer_fixed_charges: decimal_to_scaled_u128(
            canonical_decimal(input.issuer_fixed_charges.amount()),
            m_scale,
        )?,
    };

    let mut guarantors = Vec::with_capacity(input.guarantors.len());
    for g in &input.guarantors {
        let several_weight = if input.regime == GuarantyRegime::SeveralProRata {
            decimal_to_scaled_u128(canonical_decimal(g.several_weight), w_scale)?
        } else {
            0
        };
        guarantors.push(KernelGuarantorSpec {
            guarantor_ebit: decimal_to_scaled_i128(
                canonical_decimal(g.guarantor_ebit.amount()),
                m_scale,
            )?,
            guarantor_own_fixed_charges: decimal_to_scaled_u128(
                canonical_decimal(g.guarantor_own_fixed_charges.amount()),
                m_scale,
            )?,
            several_weight,
        });
    }

    Some(ScaledGuaranteedInputs {
        m_scale,
        kernel_input,
        guarantors,
    })
}

fn try_audit_via_kernel(
    input: &GuaranteedObligationInput,
    currency: Currency,
) -> Result<Option<GuaranteedObligationAudit>, InvalidGuaranteedObligationAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_guaranteed_obligations(scaled.kernel_input, &scaled.guarantors) {
        Ok(out) => out,
        Err(GuaranteedObligationKernelError::Overflow) => return Ok(None),
        Err(
            GuaranteedObligationKernelError::ZeroIssuerFixedCharges
            | GuaranteedObligationKernelError::TooManyGuarantors
            | GuaranteedObligationKernelError::MissingGuarantors
            | GuaranteedObligationKernelError::ZeroSeveralWeight(_),
        ) => unreachable!("validated before invoking kernel"),
    };

    let m = scaled.m_scale;
    let Some(tot_g_ebit) = scaled_i128_to_normalized_decimal(k_out.total_guarantor_ebit, m) else {
        return Ok(None);
    };
    let Some(tot_g_fc) = scaled_u128_to_normalized_decimal(k_out.total_guarantor_fixed_charges, m)
    else {
        return Ok(None);
    };
    let Some(tot_cush) = scaled_u128_to_normalized_decimal(k_out.total_syndicate_excess_cushion, m)
    else {
        return Ok(None);
    };
    let Some(shortfall) = scaled_u128_to_normalized_decimal(k_out.issuer_charge_shortfall, m)
    else {
        return Ok(None);
    };

    Ok(Some(GuaranteedObligationAudit {
        currency,
        regime: input.regime,
        guarantor_count: k_out.guarantor_count,
        total_guarantor_ebit: canonical_money(tot_g_ebit, currency),
        total_guarantor_fixed_charges: canonical_non_negative_money(tot_g_fc, currency)?,
        total_syndicate_excess_cushion: canonical_non_negative_money(tot_cush, currency)?,
        solvent_guarantor_count: k_out.solvent_guarantor_count,
        issuer_charge_shortfall: canonical_non_negative_money(shortfall, currency)?,
        standalone_coverage: kernel_i128_ratio_to_exact(k_out.standalone_coverage),
        naive_consolidated_coverage: kernel_i128_ratio_to_exact(k_out.naive_consolidated_coverage),
        effective_guarantor_support: kernel_scaled_u128_ratio_to_exact(
            k_out.effective_guarantor_support,
            m,
        ),
        effective_backed_coverage: kernel_i128_ratio_to_exact(k_out.effective_backed_coverage),
        shortfall_covered_by_guarantors: kernel_scaled_u128_ratio_to_exact(
            k_out.shortfall_covered_by_guarantors,
            m,
        ),
        uncovered_charge_shortfall: kernel_scaled_u128_ratio_to_exact(
            k_out.uncovered_charge_shortfall,
            m,
        ),
        double_barreled_consolidated_coverage: kernel_i128_ratio_to_exact(
            k_out.double_barreled_consolidated_coverage,
        ),
        guaranty_adds_value: k_out.guaranty_adds_value,
        guarantor_distress_masked: k_out.guarantor_distress_masked,
    }))
}

fn compute_regime_support_bigint(
    regime: GuarantyRegime,
    issuer_fc: &ExactRational,
    shortfall: &ExactRational,
    total_cushion: &ExactRational,
    total_weight: &ExactRational,
    cushions: &[(ExactRational, ExactRational)],
) -> Result<(ExactRational, ExactRational), InvalidGuaranteedObligationAudit> {
    match regime {
        GuarantyRegime::Unguaranteed => Ok((ExactRational::zero(), ExactRational::zero())),
        GuarantyRegime::JointAndSeveral => {
            let cov = if total_cushion < shortfall {
                total_cushion.clone()
            } else {
                shortfall.clone()
            };
            Ok((total_cushion.clone(), cov))
        }
        GuarantyRegime::SeveralProRata => {
            let capped_shortfall = if shortfall < issuer_fc {
                shortfall
            } else {
                issuer_fc
            };
            let mut sup = ExactRational::zero();
            let mut sf_cov = ExactRational::zero();
            for (cush, w) in cushions {
                let share = w
                    .div(total_weight)
                    .ok_or(InvalidGuaranteedObligationAudit::InvalidSeveralWeight(0))?;
                let charge_slice = issuer_fc.mul(&share);
                let sf_slice = capped_shortfall.mul(&share);
                sup = sup.add(if cush < &charge_slice {
                    cush
                } else {
                    &charge_slice
                });
                sf_cov = sf_cov.add(if cush < &sf_slice { cush } else { &sf_slice });
            }
            Ok((sup, sf_cov))
        }
    }
}

fn evaluate_audit_bigint(
    input: &GuaranteedObligationInput,
    currency: Currency,
) -> Result<GuaranteedObligationAudit, InvalidGuaranteedObligationAudit> {
    let q = |d: Decimal| ExactRational::from_decimal(canonical_decimal(d));
    let zero = ExactRational::zero();
    let issuer_ebit = q(input.issuer_ebit.amount());
    let issuer_fc = q(input.issuer_fixed_charges.amount());

    let mut total_g_ebit = ExactRational::zero();
    let mut total_g_fc = ExactRational::zero();
    let mut total_cushion = ExactRational::zero();
    let mut solvent_count = 0usize;
    let mut cushions = Vec::with_capacity(input.guarantors.len());
    let mut total_weight = ExactRational::zero();

    for g in &input.guarantors {
        let ge = q(g.guarantor_ebit.amount());
        let gfc = q(g.guarantor_own_fixed_charges.amount());
        total_g_ebit = total_g_ebit.add(&ge);
        total_g_fc = total_g_fc.add(&gfc);
        let diff = ge.sub(&gfc);
        let cushion = if diff.is_positive() {
            solvent_count += 1;
            total_cushion = total_cushion.add(&diff);
            diff
        } else {
            ExactRational::zero()
        };
        cushions.push((cushion, q(g.several_weight)));
        if input.regime == GuarantyRegime::SeveralProRata {
            total_weight = total_weight.add(&q(g.several_weight));
        }
    }

    let shortfall = if issuer_ebit < issuer_fc {
        issuer_fc.sub(&issuer_ebit)
    } else {
        ExactRational::zero()
    };

    let standalone_coverage = issuer_ebit
        .div(&issuer_fc)
        .ok_or(InvalidGuaranteedObligationAudit::ZeroIssuerFixedCharges)?;
    let total_sys_ebit = issuer_ebit.add(&total_g_ebit);
    let total_sys_fc = issuer_fc.add(&total_g_fc);
    let naive_consolidated_coverage = total_sys_ebit
        .div(&total_sys_fc)
        .ok_or(InvalidGuaranteedObligationAudit::ZeroIssuerFixedCharges)?;

    let (support, sf_covered) = compute_regime_support_bigint(
        input.regime,
        &issuer_fc,
        &shortfall,
        &total_cushion,
        &total_weight,
        &cushions,
    )?;

    let uncovered = shortfall.sub(&sf_covered);
    let effective_backed_coverage = issuer_ebit
        .add(&support)
        .div(&issuer_fc)
        .ok_or(InvalidGuaranteedObligationAudit::ZeroIssuerFixedCharges)?;
    let (double_barreled, distress_masked) = match input.regime {
        GuarantyRegime::Unguaranteed => (standalone_coverage.clone(), false),
        GuarantyRegime::JointAndSeveral | GuarantyRegime::SeveralProRata => {
            if naive_consolidated_coverage < standalone_coverage {
                (standalone_coverage.clone(), true)
            } else {
                (naive_consolidated_coverage.clone(), false)
            }
        }
    };
    let guaranty_adds_value = zero < support;

    Ok(GuaranteedObligationAudit {
        currency,
        regime: input.regime,
        guarantor_count: input.guarantors.len(),
        total_guarantor_ebit: canonical_money(total_g_ebit.to_exact_decimal(currency)?, currency),
        total_guarantor_fixed_charges: canonical_non_negative_money(
            total_g_fc.to_exact_decimal(currency)?,
            currency,
        )?,
        total_syndicate_excess_cushion: canonical_non_negative_money(
            total_cushion.to_exact_decimal(currency)?,
            currency,
        )?,
        solvent_guarantor_count: solvent_count,
        issuer_charge_shortfall: canonical_non_negative_money(
            shortfall.to_exact_decimal(currency)?,
            currency,
        )?,
        standalone_coverage,
        naive_consolidated_coverage,
        effective_guarantor_support: support,
        effective_backed_coverage,
        shortfall_covered_by_guarantors: sf_covered,
        uncovered_charge_shortfall: uncovered,
        double_barreled_consolidated_coverage: double_barreled,
        guaranty_adds_value,
        guarantor_distress_masked: distress_masked,
    })
}

impl GuaranteedObligationAudit {
    /// Construct a validated Ch. 16-17 guaranteed-obligation coverage audit.
    ///
    /// # Errors
    /// Returns [`InvalidGuaranteedObligationAudit`] on currency mismatch, zero
    /// issuer fixed charges, excess guarantors, missing guarantors under a
    /// binding regime, invalid several weights, or exact `Decimal` overflow.
    pub fn try_new(
        input: &GuaranteedObligationInput,
    ) -> Result<Self, InvalidGuaranteedObligationAudit> {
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
    pub const fn regime(&self) -> GuarantyRegime {
        self.regime
    }

    #[must_use]
    pub const fn guarantor_count(&self) -> usize {
        self.guarantor_count
    }

    #[must_use]
    pub const fn total_guarantor_ebit(&self) -> Money {
        self.total_guarantor_ebit
    }

    #[must_use]
    pub const fn total_guarantor_fixed_charges(&self) -> NonNegativeMoney {
        self.total_guarantor_fixed_charges
    }

    #[must_use]
    pub const fn total_syndicate_excess_cushion(&self) -> NonNegativeMoney {
        self.total_syndicate_excess_cushion
    }

    #[must_use]
    pub const fn solvent_guarantor_count(&self) -> usize {
        self.solvent_guarantor_count
    }

    #[must_use]
    pub const fn issuer_charge_shortfall(&self) -> NonNegativeMoney {
        self.issuer_charge_shortfall
    }

    #[must_use]
    pub fn standalone_coverage_ratio_string(&self) -> String {
        self.standalone_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn naive_consolidated_coverage_ratio_string(&self) -> String {
        self.naive_consolidated_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn effective_guarantor_support_ratio_string(&self) -> String {
        self.effective_guarantor_support.to_ratio_string()
    }

    #[must_use]
    pub fn effective_backed_coverage_ratio_string(&self) -> String {
        self.effective_backed_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn shortfall_covered_by_guarantors_ratio_string(&self) -> String {
        self.shortfall_covered_by_guarantors.to_ratio_string()
    }

    #[must_use]
    pub fn uncovered_charge_shortfall_ratio_string(&self) -> String {
        self.uncovered_charge_shortfall.to_ratio_string()
    }

    #[must_use]
    pub fn double_barreled_consolidated_coverage_ratio_string(&self) -> String {
        self.double_barreled_consolidated_coverage.to_ratio_string()
    }

    #[must_use]
    pub const fn guaranty_adds_value(&self) -> bool {
        self.guaranty_adds_value
    }

    #[must_use]
    pub const fn guarantor_distress_masked(&self) -> bool {
        self.guarantor_distress_masked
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
    fn indiana_harbor_kansas_city_and_united_drug_cases() {
        // Indiana Harbor Belt / New York Central (Ch. 17, p. 226).
        let ihb_in = GuaranteedObligationInput {
            regime: GuarantyRegime::JointAndSeveral,
            issuer_ebit: usd(Decimal::from_str_exact("300").unwrap()),
            issuer_fixed_charges: nn_usd(Decimal::from_str_exact("100").unwrap()),
            guarantors: vec![GuarantorSpec {
                guarantor_ebit: usd(Decimal::from_str_exact("500").unwrap()),
                guarantor_own_fixed_charges: nn_usd(Decimal::from_str_exact("1000").unwrap()),
                several_weight: Decimal::ONE,
            }],
        };
        let ihb = GuaranteedObligationAudit::try_new(&ihb_in).unwrap();
        assert_eq!(ihb.standalone_coverage_ratio_string(), "3");
        assert_eq!(ihb.naive_consolidated_coverage_ratio_string(), "8/11");
        assert_eq!(
            ihb.double_barreled_consolidated_coverage_ratio_string(),
            "3"
        );
        assert_eq!(ihb.effective_backed_coverage_ratio_string(), "3");
        assert!(!ihb.guaranty_adds_value());
        assert!(ihb.guarantor_distress_masked());
        assert_eq!(ihb, evaluate_audit_bigint(&ihb_in, Currency::USD).unwrap());

        // Kansas City Terminal: joint-and-several strictly dominates several pro-rata.
        let kct_guars = vec![
            GuarantorSpec {
                guarantor_ebit: usd(Decimal::from_str_exact("300").unwrap()),
                guarantor_own_fixed_charges: nn_usd(Decimal::from_str_exact("100").unwrap()),
                several_weight: Decimal::from_str_exact("1.5").unwrap(),
            },
            GuarantorSpec {
                guarantor_ebit: usd(Decimal::from_str_exact("50").unwrap()),
                guarantor_own_fixed_charges: nn_usd(Decimal::from_str_exact("100").unwrap()),
                several_weight: Decimal::from_str_exact("1.5").unwrap(),
            },
        ];
        let joint = GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
            regime: GuarantyRegime::JointAndSeveral,
            issuer_ebit: usd(Decimal::ZERO),
            issuer_fixed_charges: nn_usd(Decimal::from_str_exact("100").unwrap()),
            guarantors: kct_guars.clone(),
        })
        .unwrap();
        let several = GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
            regime: GuarantyRegime::SeveralProRata,
            issuer_ebit: usd(Decimal::ZERO),
            issuer_fixed_charges: nn_usd(Decimal::from_str_exact("100").unwrap()),
            guarantors: kct_guars.clone(),
        })
        .unwrap();
        assert_eq!(joint.uncovered_charge_shortfall_ratio_string(), "0");
        assert_eq!(several.uncovered_charge_shortfall_ratio_string(), "50");
        assert_eq!(joint.effective_backed_coverage_ratio_string(), "2");
        assert_eq!(several.effective_backed_coverage_ratio_string(), "1/2");

        // United Drug / Drug, Inc. (Ch. 17, pp. 227-228): unguaranteed parent excluded.
        let unguar = GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
            regime: GuarantyRegime::Unguaranteed,
            issuer_ebit: usd(Decimal::ZERO),
            issuer_fixed_charges: nn_usd(Decimal::from_str_exact("100").unwrap()),
            guarantors: kct_guars,
        })
        .unwrap();
        assert_eq!(unguar.effective_guarantor_support_ratio_string(), "0");
        assert_eq!(unguar.uncovered_charge_shortfall_ratio_string(), "100");
        assert!(!unguar.guaranty_adds_value());
        assert!(!unguar.guarantor_distress_masked());

        // Extreme monetary scale forces kernel None and exercises BigInt fallback cleanly.
        let huge = GuaranteedObligationInput {
            regime: GuarantyRegime::JointAndSeveral,
            issuer_ebit: usd(Decimal::from_str_exact("1000000000000000000000000000").unwrap()),
            issuer_fixed_charges: nn_usd(
                Decimal::from_str_exact("0.00000000000000000001").unwrap(),
            ),
            guarantors: vec![GuarantorSpec {
                guarantor_ebit: usd(Decimal::from_str_exact("100").unwrap()),
                guarantor_own_fixed_charges: nn_usd(Decimal::from_str_exact("50").unwrap()),
                several_weight: Decimal::ONE,
            }],
        };
        assert!(
            try_audit_via_kernel(&huge, Currency::USD)
                .unwrap()
                .is_none()
        );
        let fallback = GuaranteedObligationAudit::try_new(&huge).unwrap();
        assert!(fallback.guaranty_adds_value());
        assert!(fallback.guarantor_distress_masked());
    }

    #[test]
    fn rejects_invalid_and_oversized_guarantor_inputs() {
        let g = GuarantorSpec {
            guarantor_ebit: usd(Decimal::from_str_exact("100").unwrap()),
            guarantor_own_fixed_charges: nn_usd(Decimal::from_str_exact("50").unwrap()),
            several_weight: Decimal::ONE,
        };
        assert!(matches!(
            GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
                regime: GuarantyRegime::JointAndSeveral,
                issuer_ebit: usd(Decimal::ZERO),
                issuer_fixed_charges: nn_usd(Decimal::ZERO),
                guarantors: vec![g],
            }),
            Err(InvalidGuaranteedObligationAudit::ZeroIssuerFixedCharges)
        ));
        assert!(matches!(
            GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
                regime: GuarantyRegime::JointAndSeveral,
                issuer_ebit: usd(Decimal::ZERO),
                issuer_fixed_charges: nn_usd(Decimal::ONE),
                guarantors: vec![],
            }),
            Err(InvalidGuaranteedObligationAudit::MissingGuarantors)
        ));
        assert!(matches!(
            GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
                regime: GuarantyRegime::SeveralProRata,
                issuer_ebit: usd(Decimal::ZERO),
                issuer_fixed_charges: nn_usd(Decimal::ONE),
                guarantors: vec![GuarantorSpec {
                    several_weight: Decimal::ZERO,
                    ..g
                }],
            }),
            Err(InvalidGuaranteedObligationAudit::InvalidSeveralWeight(0))
        ));
        assert!(matches!(
            GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
                regime: GuarantyRegime::JointAndSeveral,
                issuer_ebit: usd(Decimal::ZERO),
                issuer_fixed_charges: nn_usd(Decimal::ONE),
                guarantors: vec![g; MAX_GUARANTORS + 1],
            }),
            Err(InvalidGuaranteedObligationAudit::TooManyGuarantors { .. })
        ));
        // Bounded JSON deserialization rejects > MAX_GUARANTORS before allocating.
        let oversized_json = serde_json::json!({
            "regime": "JointAndSeveral",
            "issuer_ebit": {"amount": "10", "currency": "USD"},
            "issuer_fixed_charges": {"amount": "10", "currency": "USD"},
            "guarantors": vec![serde_json::json!({
                "guarantor_ebit": {"amount": "20", "currency": "USD"},
                "guarantor_own_fixed_charges": {"amount": "10", "currency": "USD"},
                "several_weight": "1"
            }); MAX_GUARANTORS + 1]
        });
        assert!(serde_json::from_value::<GuaranteedObligationInput>(oversized_json).is_err());
    }

    #[test]
    fn negative_ebit_several_cap_and_signed_zero_weights() {
        let g = GuarantorSpec {
            guarantor_ebit: usd(Decimal::from_str_exact("100").unwrap()),
            guarantor_own_fixed_charges: nn_usd(Decimal::from_str_exact("50").unwrap()),
            several_weight: Decimal::ONE,
        };
        // Negative-EBIT SeveralProRata cap: covered shortfall cannot exceed creditable support.
        let neg_ebit_in = GuaranteedObligationInput {
            regime: GuarantyRegime::SeveralProRata,
            issuer_ebit: usd(Decimal::from_str_exact("-50").unwrap()),
            issuer_fixed_charges: nn_usd(Decimal::from_str_exact("100").unwrap()),
            guarantors: vec![GuarantorSpec {
                guarantor_ebit: usd(Decimal::from_str_exact("200").unwrap()),
                guarantor_own_fixed_charges: nn_usd(Decimal::from_str_exact("50").unwrap()),
                several_weight: Decimal::ONE,
            }],
        };
        let neg_ebit = GuaranteedObligationAudit::try_new(&neg_ebit_in).unwrap();
        assert_eq!(neg_ebit.effective_guarantor_support_ratio_string(), "100");
        assert_eq!(neg_ebit.effective_backed_coverage_ratio_string(), "1/2");
        assert_eq!(
            neg_ebit.shortfall_covered_by_guarantors_ratio_string(),
            "100"
        );
        assert_eq!(neg_ebit.uncovered_charge_shortfall_ratio_string(), "50");
        assert_eq!(
            neg_ebit,
            evaluate_audit_bigint(&neg_ebit_in, Currency::USD).unwrap()
        );

        // Positive and negative zero several_weight behave identically across all regimes.
        let neg_zero = Decimal::from_str_exact("-0.0").unwrap();
        for w in [Decimal::ZERO, neg_zero] {
            for regime in [
                GuarantyRegime::Unguaranteed,
                GuarantyRegime::JointAndSeveral,
            ] {
                assert!(
                    GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
                        regime,
                        issuer_ebit: usd(Decimal::from_str_exact("100").unwrap()),
                        issuer_fixed_charges: nn_usd(Decimal::from_str_exact("50").unwrap()),
                        guarantors: vec![GuarantorSpec {
                            several_weight: w,
                            ..g
                        }],
                    })
                    .is_ok()
                );
            }
            assert!(matches!(
                GuaranteedObligationAudit::try_new(&GuaranteedObligationInput {
                    regime: GuarantyRegime::SeveralProRata,
                    issuer_ebit: usd(Decimal::from_str_exact("100").unwrap()),
                    issuer_fixed_charges: nn_usd(Decimal::from_str_exact("50").unwrap()),
                    guarantors: vec![GuarantorSpec {
                        several_weight: w,
                        ..g
                    }],
                }),
                Err(InvalidGuaranteedObligationAudit::InvalidSeveralWeight(0))
            ));
        }
    }

    proptest! {
        #[test]
        fn prop_kernel_matches_bigint_and_joint_dominates_several(
            issuer_ebit in -100_000_i64..=100_000,
            issuer_fc in 1_i64..=50_000,
            g1_ebit in -100_000_i64..=100_000,
            g1_fc in 0_i64..=50_000,
            g1_w in 1_i64..=1_000,
            g2_ebit in -100_000_i64..=100_000,
            g2_fc in 0_i64..=50_000,
            g2_w in 1_i64..=1_000,
        ) {
            let guars = vec![
                GuarantorSpec {
                    guarantor_ebit: usd(Decimal::new(g1_ebit, 2)),
                    guarantor_own_fixed_charges: nn_usd(Decimal::new(g1_fc, 2)),
                    several_weight: Decimal::new(g1_w, 2),
                },
                GuarantorSpec {
                    guarantor_ebit: usd(Decimal::new(g2_ebit, 2)),
                    guarantor_own_fixed_charges: nn_usd(Decimal::new(g2_fc, 2)),
                    several_weight: Decimal::new(g2_w, 2),
                },
            ];
            let joint_in = GuaranteedObligationInput {
                regime: GuarantyRegime::JointAndSeveral,
                issuer_ebit: usd(Decimal::new(issuer_ebit, 2)),
                issuer_fixed_charges: nn_usd(Decimal::new(issuer_fc, 2)),
                guarantors: guars.clone(),
            };
            let sev_in = GuaranteedObligationInput {
                regime: GuarantyRegime::SeveralProRata,
                ..joint_in.clone()
            };
            let unguar_in = GuaranteedObligationInput {
                regime: GuarantyRegime::Unguaranteed,
                ..joint_in.clone()
            };
            for inp in [&joint_in, &sev_in, &unguar_in] {
                let fast = try_audit_via_kernel(inp, Currency::USD).unwrap().unwrap();
                let slow = evaluate_audit_bigint(inp, Currency::USD).unwrap();
                prop_assert_eq!(&fast, &slow);
                prop_assert_eq!(GuaranteedObligationAudit::try_new(inp).unwrap(), fast);
            }
            let joint = GuaranteedObligationAudit::try_new(&joint_in).unwrap();
            let sev = GuaranteedObligationAudit::try_new(&sev_in).unwrap();
            // Non-detraction, support-cap on covered shortfall, and joint-and-several dominance.
            prop_assert!(joint.standalone_coverage <= joint.effective_backed_coverage);
            prop_assert!(sev.standalone_coverage <= sev.effective_backed_coverage);
            prop_assert!(sev.effective_backed_coverage <= joint.effective_backed_coverage);
            prop_assert!(joint.shortfall_covered_by_guarantors <= joint.effective_guarantor_support);
            prop_assert!(sev.shortfall_covered_by_guarantors <= sev.effective_guarantor_support);
            prop_assert!(joint.uncovered_charge_shortfall <= sev.uncovered_charge_shortfall);
        }
    }
}
