//! Effective par value of preferred stock and multi-tier senior preferred
//! book-value waterfall (Graham and Dodd, *Security Analysis*, Ch. 42,
//! pp. 550-553: Island Creek Coal, Capital Administration Co., Coca-Cola
//! Class A, and Tubize Chatillon).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::effective_par::{
    EffectiveParKernelError, KernelEffectiveParInput, KernelPreferredTier,
    MAX_PREFERRED_TIERS as KERNEL_MAX_PREFERRED_TIERS, evaluate_effective_par,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney, ShareQuantity};

/// Maximum senior preferred tiers admitted in one Ch. 42 effective-par audit.
pub const MAX_PREFERRED_TIERS: usize = KERNEL_MAX_PREFERRED_TIERS;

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

fn deserialize_opt_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<Option<NonNegativeMoney>, D::Error>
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
    let raw = Option::<RawMoney>::deserialize(deserializer)?;
    match raw {
        None => Ok(None),
        Some(r) => {
            let m = Money::new(r.amount, r.currency);
            NonNegativeMoney::try_from(m)
                .map(Some)
                .map_err(D::Error::custom)
        }
    }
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

fn canonical_money(amount: Decimal, currency: Currency) -> Money {
    Money::new(canonical_decimal(amount), currency)
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidEffectiveParAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidEffectiveParAudit::Monetary(MoneyError::Overflow { currency }))
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidEffectiveParAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// One senior preferred stock tier ordered senior-to-junior ahead of common.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreferredTierSpec {
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub stated_par_per_share: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub annual_dividend_per_share: NonNegativeMoney,
    #[serde(default, deserialize_with = "deserialize_opt_exact_non_negative_money")]
    pub call_price_per_share: Option<NonNegativeMoney>,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cumulative_arrears_per_share: NonNegativeMoney,
}

fn deserialize_bounded_tiers<'de, D>(deserializer: D) -> Result<Vec<PreferredTierSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct TiersVisitor;

    impl<'de> Visitor<'de> for TiersVisitor {
        type Value = Vec<PreferredTierSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_PREFERRED_TIERS} preferred tiers"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<PreferredTierSpec>()? {
                if items.len() >= MAX_PREFERRED_TIERS {
                    return Err(A::Error::custom(format!(
                        "effective-par audit exceeds maximum of {MAX_PREFERRED_TIERS} tiers"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(TiersVisitor)
}

/// Input bundle for [`EffectiveParAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EffectiveParInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub net_tangible_assets_before_preferred: Money,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
    /// Caller-supplied uniform dividend capitalization rate (strictly positive,
    /// e.g., `0.05` for a 5% basis or `0.06` for a 6% basis).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub dividend_capitalization_rate: Decimal,
    #[serde(deserialize_with = "deserialize_bounded_tiers")]
    pub preferred_tiers: Vec<PreferredTierSpec>,
}

/// Per-tier effective-par valuation and Tubize Chatillon residual book value.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PreferredTierValuation {
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_par_per_share: ExactRational,
    call_cap_binding: bool,
    stated_par_claim: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_par_claim: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    tier_residual_tangible_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    tier_book_value_per_share: ExactRational,
}

impl PreferredTierValuation {
    #[must_use]
    pub fn effective_par_per_share_ratio_string(&self) -> String {
        self.effective_par_per_share.to_ratio_string()
    }

    #[must_use]
    pub const fn call_cap_binding(&self) -> bool {
        self.call_cap_binding
    }

    #[must_use]
    pub const fn stated_par_claim(&self) -> NonNegativeMoney {
        self.stated_par_claim
    }

    #[must_use]
    pub fn effective_par_claim_ratio_string(&self) -> String {
        self.effective_par_claim.to_ratio_string()
    }

    #[must_use]
    pub fn tier_residual_tangible_equity_ratio_string(&self) -> String {
        self.tier_residual_tangible_equity.to_ratio_string()
    }

    #[must_use]
    pub fn tier_book_value_per_share_ratio_string(&self) -> String {
        self.tier_book_value_per_share.to_ratio_string()
    }
}

/// Exact Ch. 42 effective-par and Tubize Chatillon preferred waterfall audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EffectiveParAudit {
    currency: Currency,
    total_stated_par_claims: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_effective_par_claims: ExactRational,
    stated_par_common_equity: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    stated_par_common_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_par_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_par_common_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    common_equity_overstatement: ExactRational,
    nominal_equity_illusion: bool,
    tiers: Vec<PreferredTierValuation>,
}

/// Validation or arithmetic failure when constructing [`EffectiveParAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEffectiveParAudit {
    #[error("effective-par audit requires at least one preferred tier")]
    EmptyTiers,
    #[error("effective-par audit has {count} tiers, exceeding maximum {max}")]
    TooManyTiers { count: usize, max: usize },
    #[error("dividend capitalization rate must be strictly positive")]
    NonPositiveCapitalizationRate,
    #[error("common shares must be strictly positive")]
    ZeroCommonShares,
    #[error("preferred tier {tier_index} shares must be strictly positive")]
    ZeroTierShares { tier_index: usize },
    #[error("monetary error in effective-par audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(input: &EffectiveParInput) -> Result<Currency, InvalidEffectiveParAudit> {
    if input.preferred_tiers.is_empty() {
        return Err(InvalidEffectiveParAudit::EmptyTiers);
    }
    if input.preferred_tiers.len() > MAX_PREFERRED_TIERS {
        return Err(InvalidEffectiveParAudit::TooManyTiers {
            count: input.preferred_tiers.len(),
            max: MAX_PREFERRED_TIERS,
        });
    }
    if input.dividend_capitalization_rate <= Decimal::ZERO {
        return Err(InvalidEffectiveParAudit::NonPositiveCapitalizationRate);
    }
    if input.common_shares.amount().is_zero() {
        return Err(InvalidEffectiveParAudit::ZeroCommonShares);
    }
    let currency = input.net_tangible_assets_before_preferred.currency();
    for (idx, tier) in input.preferred_tiers.iter().enumerate() {
        check_currency(currency, tier.stated_par_per_share.currency())?;
        check_currency(currency, tier.annual_dividend_per_share.currency())?;
        if let Some(call) = tier.call_price_per_share {
            check_currency(currency, call.currency())?;
        }
        check_currency(currency, tier.cumulative_arrears_per_share.currency())?;
        if tier.shares.amount().is_zero() {
            return Err(InvalidEffectiveParAudit::ZeroTierShares { tier_index: idx });
        }
    }
    Ok(currency)
}

struct ScaledEffectiveParInputs {
    ps_scale: u32,
    agg_scale: u32,
    kernel_input: KernelEffectiveParInput,
    kernel_tiers: Vec<KernelPreferredTier>,
}

fn build_kernel_input(input: &EffectiveParInput) -> Option<ScaledEffectiveParInputs> {
    let mut sh_scale = canonical_decimal(input.common_shares.amount()).scale();
    let mut ps_scale = 0u32;
    for t in &input.preferred_tiers {
        sh_scale = sh_scale.max(canonical_decimal(t.shares.amount()).scale());
        ps_scale = ps_scale
            .max(canonical_decimal(t.stated_par_per_share.amount()).scale())
            .max(canonical_decimal(t.annual_dividend_per_share.amount()).scale())
            .max(canonical_decimal(t.cumulative_arrears_per_share.amount()).scale());
        if let Some(c) = t.call_price_per_share {
            ps_scale = ps_scale.max(canonical_decimal(c.amount()).scale());
        }
    }
    let agg_raw_scale =
        canonical_decimal(input.net_tangible_assets_before_preferred.amount()).scale();
    ps_scale = ps_scale.max(agg_raw_scale.saturating_sub(sh_scale));
    let agg_scale = ps_scale.checked_add(sh_scale)?;

    let cap_norm = canonical_decimal(input.dividend_capitalization_rate);
    let cap_scale = cap_norm.scale();
    let cap_rate_num = decimal_to_scaled_u128(cap_norm, cap_scale)?;
    let cap_rate_den = 10u128.checked_pow(cap_scale)?;
    let net_tangible = decimal_to_scaled_i128(
        canonical_decimal(input.net_tangible_assets_before_preferred.amount()),
        agg_scale,
    )?;
    let common_shares =
        decimal_to_scaled_u128(canonical_decimal(input.common_shares.amount()), sh_scale)?;

    let mut kernel_tiers = Vec::with_capacity(input.preferred_tiers.len());
    for t in &input.preferred_tiers {
        let call = match t.call_price_per_share {
            None => None,
            Some(c) => Some(decimal_to_scaled_u128(
                canonical_decimal(c.amount()),
                ps_scale,
            )?),
        };
        kernel_tiers.push(KernelPreferredTier {
            shares: decimal_to_scaled_u128(canonical_decimal(t.shares.amount()), sh_scale)?,
            stated_par_per_share: decimal_to_scaled_u128(
                canonical_decimal(t.stated_par_per_share.amount()),
                ps_scale,
            )?,
            annual_dividend_per_share: decimal_to_scaled_u128(
                canonical_decimal(t.annual_dividend_per_share.amount()),
                ps_scale,
            )?,
            call_price_per_share: call,
            cumulative_arrears_per_share: decimal_to_scaled_u128(
                canonical_decimal(t.cumulative_arrears_per_share.amount()),
                ps_scale,
            )?,
        });
    }

    Some(ScaledEffectiveParInputs {
        ps_scale,
        agg_scale,
        kernel_input: KernelEffectiveParInput {
            net_tangible_assets_before_preferred: net_tangible,
            common_shares,
            cap_rate_num,
            cap_rate_den,
        },
        kernel_tiers,
    })
}

fn try_audit_via_kernel(
    input: &EffectiveParInput,
    currency: Currency,
) -> Result<Option<EffectiveParAudit>, InvalidEffectiveParAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_effective_par(scaled.kernel_input, &scaled.kernel_tiers) {
        Ok(out) => out,
        Err(EffectiveParKernelError::Overflow) => return Ok(None),
        Err(
            EffectiveParKernelError::EmptyTiers
            | EffectiveParKernelError::TooManyTiers
            | EffectiveParKernelError::ZeroCapRate
            | EffectiveParKernelError::ZeroCommonShares
            | EffectiveParKernelError::ZeroTierShares(_),
        ) => unreachable!("validated before invoking kernel"),
    };

    let Some(tot_stated_dec) =
        scaled_u128_to_normalized_decimal(k_out.total_stated_par_claims, scaled.agg_scale)
    else {
        return Ok(None);
    };
    let Some(stated_eq_dec) =
        scaled_i128_to_normalized_decimal(k_out.stated_par_common_equity, scaled.agg_scale)
    else {
        return Ok(None);
    };

    let mut tiers_out = Vec::with_capacity(k_out.tiers.len());
    for kt in k_out.tiers {
        let Some(st_dec) = scaled_u128_to_normalized_decimal(kt.stated_par_claim, scaled.agg_scale)
        else {
            return Ok(None);
        };
        tiers_out.push(PreferredTierValuation {
            effective_par_per_share: kernel_scaled_u128_ratio_to_exact(
                kt.effective_par_per_share,
                scaled.ps_scale,
            ),
            call_cap_binding: kt.call_cap_binding,
            stated_par_claim: canonical_non_negative_money(st_dec, currency)?,
            effective_par_claim: kernel_scaled_u128_ratio_to_exact(
                kt.effective_par_claim,
                scaled.agg_scale,
            ),
            tier_residual_tangible_equity: kernel_scaled_i128_ratio_to_exact(
                kt.tier_residual_tangible_equity,
                scaled.agg_scale,
            ),
            tier_book_value_per_share: kernel_scaled_i128_ratio_to_exact(
                kt.tier_book_value_per_share,
                scaled.ps_scale,
            ),
        });
    }

    Ok(Some(EffectiveParAudit {
        currency,
        total_stated_par_claims: canonical_non_negative_money(tot_stated_dec, currency)?,
        total_effective_par_claims: kernel_scaled_u128_ratio_to_exact(
            k_out.total_effective_par_claims,
            scaled.agg_scale,
        ),
        stated_par_common_equity: canonical_money(stated_eq_dec, currency),
        stated_par_common_bvps: kernel_scaled_i128_ratio_to_exact(
            k_out.stated_par_common_bvps,
            scaled.ps_scale,
        ),
        effective_par_common_equity: kernel_scaled_i128_ratio_to_exact(
            k_out.effective_par_common_equity,
            scaled.agg_scale,
        ),
        effective_par_common_bvps: kernel_scaled_i128_ratio_to_exact(
            k_out.effective_par_common_bvps,
            scaled.ps_scale,
        ),
        common_equity_overstatement: kernel_scaled_i128_ratio_to_exact(
            k_out.common_equity_overstatement,
            scaled.agg_scale,
        ),
        nominal_equity_illusion: k_out.nominal_equity_illusion,
        tiers: tiers_out,
    }))
}

fn evaluate_audit_bigint(
    input: &EffectiveParInput,
    currency: Currency,
) -> Result<EffectiveParAudit, InvalidEffectiveParAudit> {
    let cap_q = ExactRational::from_decimal(canonical_decimal(input.dividend_capitalization_rate));
    let net_tangible_q = ExactRational::from_decimal(canonical_decimal(
        input.net_tangible_assets_before_preferred.amount(),
    ));
    let common_sh_q = ExactRational::from_decimal(canonical_decimal(input.common_shares.amount()));
    let mut total_stated_q = ExactRational::zero();
    let mut total_eff_q = ExactRational::zero();
    let mut residual_q = net_tangible_q.clone();
    let mut tiers_out = Vec::with_capacity(input.preferred_tiers.len());

    for t in &input.preferred_tiers {
        let sh_q = ExactRational::from_decimal(canonical_decimal(t.shares.amount()));
        let div_q =
            ExactRational::from_decimal(canonical_decimal(t.annual_dividend_per_share.amount()));
        let div_cap_q = div_q
            .div(&cap_q)
            .ok_or(InvalidEffectiveParAudit::NonPositiveCapitalizationRate)?;
        let (base_q, call_cap_binding) = match t.call_price_per_share {
            None => (div_cap_q, false),
            Some(c) => {
                let cq = ExactRational::from_decimal(canonical_decimal(c.amount()));
                if cq < div_cap_q {
                    (cq, true)
                } else {
                    (div_cap_q, false)
                }
            }
        };
        let arr_q =
            ExactRational::from_decimal(canonical_decimal(t.cumulative_arrears_per_share.amount()));
        let eff_par_q = base_q.add(&arr_q);
        let eff_claim_q = sh_q.mul(&eff_par_q);
        let stated_par_q =
            ExactRational::from_decimal(canonical_decimal(t.stated_par_per_share.amount()));
        let stated_claim_q = sh_q.mul(&stated_par_q);
        let stated_claim_dec = stated_claim_q.to_exact_decimal(currency)?;
        total_stated_q = total_stated_q.add(&stated_claim_q);

        let tier_res_q = residual_q.clone();
        let tier_bvps_q = tier_res_q
            .div(&sh_q)
            .ok_or(InvalidEffectiveParAudit::ZeroTierShares { tier_index: 0 })?;
        residual_q = residual_q.sub(&eff_claim_q);
        total_eff_q = total_eff_q.add(&eff_claim_q);

        tiers_out.push(PreferredTierValuation {
            effective_par_per_share: eff_par_q,
            call_cap_binding,
            stated_par_claim: canonical_non_negative_money(stated_claim_dec, currency)?,
            effective_par_claim: eff_claim_q,
            tier_residual_tangible_equity: tier_res_q,
            tier_book_value_per_share: tier_bvps_q,
        });
    }

    let total_stated_dec = total_stated_q.to_exact_decimal(currency)?;
    let stated_common_q = net_tangible_q.sub(&total_stated_q);
    let stated_common_dec = stated_common_q.to_exact_decimal(currency)?;
    let stated_common_bvps = stated_common_q
        .div(&common_sh_q)
        .ok_or(InvalidEffectiveParAudit::ZeroCommonShares)?;
    let eff_common_q = residual_q;
    let eff_common_bvps = eff_common_q
        .div(&common_sh_q)
        .ok_or(InvalidEffectiveParAudit::ZeroCommonShares)?;
    let overstatement_q = total_eff_q.sub(&total_stated_q);
    let nominal_equity_illusion = stated_common_q.is_positive() && !eff_common_q.is_positive();

    Ok(EffectiveParAudit {
        currency,
        total_stated_par_claims: canonical_non_negative_money(total_stated_dec, currency)?,
        total_effective_par_claims: total_eff_q,
        stated_par_common_equity: canonical_money(stated_common_dec, currency),
        stated_par_common_bvps: stated_common_bvps,
        effective_par_common_equity: eff_common_q,
        effective_par_common_bvps: eff_common_bvps,
        common_equity_overstatement: overstatement_q,
        nominal_equity_illusion,
        tiers: tiers_out,
    })
}

impl EffectiveParAudit {
    /// Construct a validated Ch. 42 effective-par and Tubize Chatillon preferred
    /// book-value waterfall audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::effective_par` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidEffectiveParAudit`] on empty or over-limit tiers,
    /// non-positive dividend capitalization rate, zero common or tier shares,
    /// currency mismatch, or `MoneyError::Inexact` / `MoneyError::Overflow` in
    /// a returned monetary summary field.
    pub fn try_new(input: &EffectiveParInput) -> Result<Self, InvalidEffectiveParAudit> {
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
    pub const fn total_stated_par_claims(&self) -> NonNegativeMoney {
        self.total_stated_par_claims
    }

    #[must_use]
    pub fn total_effective_par_claims_ratio_string(&self) -> String {
        self.total_effective_par_claims.to_ratio_string()
    }

    #[must_use]
    pub const fn stated_par_common_equity(&self) -> Money {
        self.stated_par_common_equity
    }

    #[must_use]
    pub fn stated_par_common_bvps_ratio_string(&self) -> String {
        self.stated_par_common_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn effective_par_common_equity_ratio_string(&self) -> String {
        self.effective_par_common_equity.to_ratio_string()
    }

    #[must_use]
    pub fn effective_par_common_bvps_ratio_string(&self) -> String {
        self.effective_par_common_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn common_equity_overstatement_ratio_string(&self) -> String {
        self.common_equity_overstatement.to_ratio_string()
    }

    #[must_use]
    pub const fn nominal_equity_illusion(&self) -> bool {
        self.nominal_equity_illusion
    }

    #[must_use]
    pub fn tiers(&self) -> &[PreferredTierValuation] {
        &self.tiers
    }
}

#[cfg(test)]
pub(super) fn try_effective_par_via_kernel_for_test(
    input: &EffectiveParInput,
) -> Result<Option<EffectiveParAudit>, InvalidEffectiveParAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(super) fn evaluate_effective_par_fallback_for_test(
    input: &EffectiveParInput,
) -> Result<EffectiveParAudit, InvalidEffectiveParAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
