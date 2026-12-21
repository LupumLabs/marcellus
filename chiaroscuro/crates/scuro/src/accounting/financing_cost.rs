//! New-issue financing cost and three-way public investor dilution audit
//! (Graham and Dodd, *Security Analysis*, Ch. 47, pp. 633-641: Petroleum
//! Corp. of America, American Bantam Car Corp., and Aeronautical Corp. of
//! America).

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::financing_cost::{
    FinancingCostKernelError, KernelFinancingCostInput, evaluate_financing_cost,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{
    Currency, Money, MoneyError, NonNegativeMoney, ShareQuantity, ShareQuantityArithmeticError,
};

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
) -> Result<NonNegativeMoney, InvalidFinancingCostAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidFinancingCostAudit::Monetary(MoneyError::Overflow { currency }))
}

fn canonical_shares(value: Decimal) -> Result<ShareQuantity, InvalidFinancingCostAudit> {
    ShareQuantity::new(canonical_decimal(value)).map_err(|_| {
        InvalidFinancingCostAudit::ShareArithmetic(ShareQuantityArithmeticError::Negative)
    })
}

fn exact_rational_to_shares(
    value: &ExactRational,
    currency: Currency,
) -> Result<ShareQuantity, InvalidFinancingCostAudit> {
    let dec = value.to_exact_decimal(currency).map_err(|err| match err {
        MoneyError::Inexact { .. } => {
            InvalidFinancingCostAudit::ShareArithmetic(ShareQuantityArithmeticError::Inexact)
        }
        MoneyError::Overflow { .. } | MoneyError::CurrencyMismatch(_) => {
            InvalidFinancingCostAudit::ShareArithmetic(ShareQuantityArithmeticError::Overflow)
        }
    })?;
    canonical_shares(dec)
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidFinancingCostAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// Contractual new-issue financing inputs for [`FinancingCostAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FinancingCostInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub prior_net_tangible_assets: Money,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub promoter_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub public_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub offering_price_per_share: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_commission_total: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub underwriter_bonus_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub warrant_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub warrant_strike_per_share: NonNegativeMoney,
    /// Caller-supplied fundamental success-value multiple of post-offering
    /// tangible assets (strictly positive; e.g., `2` for Aeronca p. 640).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub success_value_multiple: Decimal,
}

/// Exact Ch. 47 three-way public dilution and warrant-siphon audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FinancingCostAudit {
    currency: Currency,
    gross_public_proceeds: NonNegativeMoney,
    net_cash_proceeds: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    cash_commission_rate: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    pre_offering_bvps: Option<ExactRational>,
    post_offering_basic_shares: ShareQuantity,
    post_offering_fully_diluted_shares: ShareQuantity,
    post_offering_tangible_assets: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_offering_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    public_immediate_dilution_per_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    public_immediate_book_loss: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    promoter_book_value_gain: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    underwriter_bonus_book_value: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    public_ownership_share_basic: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    public_ownership_share_diluted: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    pre_warrant_success_value_per_share: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    post_warrant_success_value_per_share: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    warrant_siphon_per_share: Option<ExactRational>,
    warrants_dilutive_at_success_value: bool,
}

/// Validation or arithmetic failure when constructing [`FinancingCostAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFinancingCostAudit {
    #[error("public shares must be strictly positive")]
    ZeroPublicShares,
    #[error("offering price per share must be strictly positive")]
    ZeroOfferingPrice,
    #[error("fundamental success value multiple must be strictly positive")]
    NonPositiveSuccessMultiple,
    #[error("cash underwriting commission exceeds gross public proceeds")]
    CommissionExceedsProceeds,
    #[error("share quantity arithmetic error in financing-cost audit: {0}")]
    ShareArithmetic(#[from] ShareQuantityArithmeticError),
    #[error("monetary error in financing-cost audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(input: &FinancingCostInput) -> Result<Currency, InvalidFinancingCostAudit> {
    let currency = input.prior_net_tangible_assets.currency();
    check_currency(currency, input.offering_price_per_share.currency())?;
    check_currency(currency, input.cash_commission_total.currency())?;
    check_currency(currency, input.warrant_strike_per_share.currency())?;
    if input.public_shares.amount().is_zero() {
        return Err(InvalidFinancingCostAudit::ZeroPublicShares);
    }
    if input.offering_price_per_share.amount().is_zero() {
        return Err(InvalidFinancingCostAudit::ZeroOfferingPrice);
    }
    if input.success_value_multiple <= Decimal::ZERO {
        return Err(InvalidFinancingCostAudit::NonPositiveSuccessMultiple);
    }
    let gross_q = ExactRational::from_decimal(canonical_decimal(input.public_shares.amount())).mul(
        &ExactRational::from_decimal(canonical_decimal(input.offering_price_per_share.amount())),
    );
    let comm_q =
        ExactRational::from_decimal(canonical_decimal(input.cash_commission_total.amount()));
    if gross_q < comm_q {
        return Err(InvalidFinancingCostAudit::CommissionExceedsProceeds);
    }
    Ok(currency)
}

struct ScaledFinancingInputs {
    sh_scale: u32,
    ps_scale: u32,
    agg_scale: u32,
    kernel_input: KernelFinancingCostInput,
}

fn build_kernel_input(input: &FinancingCostInput) -> Option<ScaledFinancingInputs> {
    let sh_scale = canonical_decimal(input.promoter_shares.amount())
        .scale()
        .max(canonical_decimal(input.public_shares.amount()).scale())
        .max(canonical_decimal(input.underwriter_bonus_shares.amount()).scale())
        .max(canonical_decimal(input.warrant_shares.amount()).scale());
    let ps_raw = canonical_decimal(input.offering_price_per_share.amount())
        .scale()
        .max(canonical_decimal(input.warrant_strike_per_share.amount()).scale());
    let agg_raw = canonical_decimal(input.prior_net_tangible_assets.amount())
        .scale()
        .max(canonical_decimal(input.cash_commission_total.amount()).scale());
    let ps_scale = ps_raw.max(agg_raw.saturating_sub(sh_scale));
    let agg_scale = ps_scale.checked_add(sh_scale)?;

    let mult_norm = canonical_decimal(input.success_value_multiple);
    let mult_scale = mult_norm.scale();
    let success_value_multiple_num = decimal_to_scaled_u128(mult_norm, mult_scale)?;
    let success_value_multiple_den = 10u128.checked_pow(mult_scale)?;

    Some(ScaledFinancingInputs {
        sh_scale,
        ps_scale,
        agg_scale,
        kernel_input: KernelFinancingCostInput {
            prior_net_tangible_assets: decimal_to_scaled_i128(
                canonical_decimal(input.prior_net_tangible_assets.amount()),
                agg_scale,
            )?,
            promoter_shares: decimal_to_scaled_u128(
                canonical_decimal(input.promoter_shares.amount()),
                sh_scale,
            )?,
            public_shares: decimal_to_scaled_u128(
                canonical_decimal(input.public_shares.amount()),
                sh_scale,
            )?,
            offering_price_per_share: decimal_to_scaled_u128(
                canonical_decimal(input.offering_price_per_share.amount()),
                ps_scale,
            )?,
            cash_commission_total: decimal_to_scaled_u128(
                canonical_decimal(input.cash_commission_total.amount()),
                agg_scale,
            )?,
            underwriter_bonus_shares: decimal_to_scaled_u128(
                canonical_decimal(input.underwriter_bonus_shares.amount()),
                sh_scale,
            )?,
            warrant_shares: decimal_to_scaled_u128(
                canonical_decimal(input.warrant_shares.amount()),
                sh_scale,
            )?,
            warrant_strike_per_share: decimal_to_scaled_u128(
                canonical_decimal(input.warrant_strike_per_share.amount()),
                ps_scale,
            )?,
            success_value_multiple_num,
            success_value_multiple_den,
        },
    })
}

fn try_audit_via_kernel(
    input: &FinancingCostInput,
    currency: Currency,
) -> Result<Option<FinancingCostAudit>, InvalidFinancingCostAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_financing_cost(scaled.kernel_input) {
        Ok(out) => out,
        Err(FinancingCostKernelError::Overflow) => return Ok(None),
        Err(
            FinancingCostKernelError::ZeroPublicShares
            | FinancingCostKernelError::ZeroOfferingPrice
            | FinancingCostKernelError::ZeroSuccessMultiple
            | FinancingCostKernelError::CommissionExceedsProceeds,
        ) => unreachable!("validated before invoking kernel"),
    };

    let Some(gross_dec) =
        scaled_u128_to_normalized_decimal(k_out.gross_public_proceeds, scaled.agg_scale)
    else {
        return Ok(None);
    };
    let Some(net_dec) =
        scaled_u128_to_normalized_decimal(k_out.net_cash_proceeds, scaled.agg_scale)
    else {
        return Ok(None);
    };
    let Some(basic_sh_dec) =
        scaled_u128_to_normalized_decimal(k_out.post_offering_basic_shares, scaled.sh_scale)
    else {
        return Ok(None);
    };
    let Some(dil_sh_dec) = scaled_u128_to_normalized_decimal(
        k_out.post_offering_fully_diluted_shares,
        scaled.sh_scale,
    ) else {
        return Ok(None);
    };
    let Some(post_assets_dec) =
        scaled_i128_to_normalized_decimal(k_out.post_offering_tangible_assets, scaled.agg_scale)
    else {
        return Ok(None);
    };

    Ok(Some(FinancingCostAudit {
        currency,
        gross_public_proceeds: canonical_non_negative_money(gross_dec, currency)?,
        net_cash_proceeds: canonical_non_negative_money(net_dec, currency)?,
        cash_commission_rate: kernel_u128_ratio_to_exact(k_out.cash_commission_rate),
        pre_offering_bvps: k_out
            .pre_offering_bvps
            .map(|r| kernel_scaled_i128_ratio_to_exact(r, scaled.ps_scale)),
        post_offering_basic_shares: canonical_shares(basic_sh_dec)?,
        post_offering_fully_diluted_shares: canonical_shares(dil_sh_dec)?,
        post_offering_tangible_assets: canonical_money(post_assets_dec, currency),
        post_offering_bvps: kernel_scaled_i128_ratio_to_exact(
            k_out.post_offering_bvps,
            scaled.ps_scale,
        ),
        public_immediate_dilution_per_share: kernel_scaled_i128_ratio_to_exact(
            k_out.public_immediate_dilution_per_share,
            scaled.ps_scale,
        ),
        public_immediate_book_loss: kernel_scaled_i128_ratio_to_exact(
            k_out.public_immediate_book_loss,
            scaled.agg_scale,
        ),
        promoter_book_value_gain: kernel_scaled_i128_ratio_to_exact(
            k_out.promoter_book_value_gain,
            scaled.agg_scale,
        ),
        underwriter_bonus_book_value: kernel_scaled_i128_ratio_to_exact(
            k_out.underwriter_bonus_book_value,
            scaled.agg_scale,
        ),
        public_ownership_share_basic: kernel_u128_ratio_to_exact(
            k_out.public_ownership_share_basic,
        ),
        public_ownership_share_diluted: kernel_u128_ratio_to_exact(
            k_out.public_ownership_share_diluted,
        ),
        pre_warrant_success_value_per_share: k_out
            .pre_warrant_success_value_per_share
            .map(|r| kernel_scaled_i128_ratio_to_exact(r, scaled.ps_scale)),
        post_warrant_success_value_per_share: k_out
            .post_warrant_success_value_per_share
            .map(|r| kernel_scaled_i128_ratio_to_exact(r, scaled.ps_scale)),
        warrant_siphon_per_share: k_out
            .warrant_siphon_per_share
            .map(|r| kernel_scaled_u128_ratio_to_exact(r, scaled.ps_scale)),
        warrants_dilutive_at_success_value: k_out.warrants_dilutive_at_success_value,
    }))
}

fn evaluate_audit_bigint(
    input: &FinancingCostInput,
    currency: Currency,
) -> Result<FinancingCostAudit, InvalidFinancingCostAudit> {
    let prior_q =
        ExactRational::from_decimal(canonical_decimal(input.prior_net_tangible_assets.amount()));
    let prom_sh_q = ExactRational::from_decimal(canonical_decimal(input.promoter_shares.amount()));
    let pub_sh_q = ExactRational::from_decimal(canonical_decimal(input.public_shares.amount()));
    let bonus_sh_q =
        ExactRational::from_decimal(canonical_decimal(input.underwriter_bonus_shares.amount()));
    let war_sh_q = ExactRational::from_decimal(canonical_decimal(input.warrant_shares.amount()));
    let off_q =
        ExactRational::from_decimal(canonical_decimal(input.offering_price_per_share.amount()));
    let comm_q =
        ExactRational::from_decimal(canonical_decimal(input.cash_commission_total.amount()));
    let strike_q =
        ExactRational::from_decimal(canonical_decimal(input.warrant_strike_per_share.amount()));
    let mult_q = ExactRational::from_decimal(canonical_decimal(input.success_value_multiple));

    let gross_q = pub_sh_q.mul(&off_q);
    let net_q = gross_q.sub(&comm_q);
    let basic_sh_q = prom_sh_q.add(&pub_sh_q).add(&bonus_sh_q);
    let dil_sh_q = basic_sh_q.add(&war_sh_q);
    let post_assets_q = prior_q.add(&net_q);

    let gross_dec = gross_q.to_exact_decimal(currency)?;
    let net_dec = net_q.to_exact_decimal(currency)?;
    let post_assets_dec = post_assets_q.to_exact_decimal(currency)?;
    let post_offering_basic_shares = exact_rational_to_shares(&basic_sh_q, currency)?;
    let post_offering_fully_diluted_shares = exact_rational_to_shares(&dil_sh_q, currency)?;

    let post_bvps_q = post_assets_q
        .div(&basic_sh_q)
        .ok_or(InvalidFinancingCostAudit::ZeroPublicShares)?;
    let pre_bvps_q = if prom_sh_q.is_zero() {
        None
    } else {
        prior_q.div(&prom_sh_q)
    };
    let pub_dil_ps = off_q.sub(&post_bvps_q);
    let pub_loss = gross_q.sub(&pub_sh_q.mul(&post_bvps_q));
    let prom_gain = prom_sh_q.mul(&post_bvps_q).sub(&prior_q);
    let bonus_val = bonus_sh_q.mul(&post_bvps_q);
    let comm_rate = comm_q
        .div(&gross_q)
        .ok_or(InvalidFinancingCostAudit::ZeroOfferingPrice)?;
    let pub_own_basic = pub_sh_q
        .div(&basic_sh_q)
        .ok_or(InvalidFinancingCostAudit::ZeroPublicShares)?;
    let pub_own_dil = pub_sh_q
        .div(&dil_sh_q)
        .ok_or(InvalidFinancingCostAudit::ZeroPublicShares)?;

    let (pre_sv, post_sv, siphon, war_dil) = if post_assets_q.is_positive() {
        let sv = post_assets_q.mul(&mult_q);
        let pre = sv
            .div(&basic_sh_q)
            .ok_or(InvalidFinancingCostAudit::ZeroPublicShares)?;
        if !war_sh_q.is_zero() && strike_q < pre {
            let total_sv = sv.add(&war_sh_q.mul(&strike_q));
            let post = total_sv
                .div(&dil_sh_q)
                .ok_or(InvalidFinancingCostAudit::ZeroPublicShares)?;
            let s = pre.sub(&post);
            (Some(pre), Some(post), Some(s), true)
        } else {
            (
                Some(pre.clone()),
                Some(pre),
                Some(ExactRational::zero()),
                false,
            )
        }
    } else {
        (None, None, None, false)
    };

    Ok(FinancingCostAudit {
        currency,
        gross_public_proceeds: canonical_non_negative_money(gross_dec, currency)?,
        net_cash_proceeds: canonical_non_negative_money(net_dec, currency)?,
        cash_commission_rate: comm_rate,
        pre_offering_bvps: pre_bvps_q,
        post_offering_basic_shares,
        post_offering_fully_diluted_shares,
        post_offering_tangible_assets: canonical_money(post_assets_dec, currency),
        post_offering_bvps: post_bvps_q,
        public_immediate_dilution_per_share: pub_dil_ps,
        public_immediate_book_loss: pub_loss,
        promoter_book_value_gain: prom_gain,
        underwriter_bonus_book_value: bonus_val,
        public_ownership_share_basic: pub_own_basic,
        public_ownership_share_diluted: pub_own_dil,
        pre_warrant_success_value_per_share: pre_sv,
        post_warrant_success_value_per_share: post_sv,
        warrant_siphon_per_share: siphon,
        warrants_dilutive_at_success_value: war_dil,
    })
}

impl FinancingCostAudit {
    /// Construct a validated Ch. 47 financing-cost and three-way public dilution
    /// audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::financing_cost` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidFinancingCostAudit`] on currency mismatch, zero public
    /// shares or offering price, non-positive success multiple, cash commission
    /// exceeding gross public proceeds, share-quantity overflow, or
    /// `MoneyError::Inexact` / `MoneyError::Overflow` in a returned monetary
    /// summary field.
    pub fn try_new(input: &FinancingCostInput) -> Result<Self, InvalidFinancingCostAudit> {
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
    pub const fn gross_public_proceeds(&self) -> NonNegativeMoney {
        self.gross_public_proceeds
    }

    #[must_use]
    pub const fn net_cash_proceeds(&self) -> NonNegativeMoney {
        self.net_cash_proceeds
    }

    #[must_use]
    pub fn cash_commission_rate_ratio_string(&self) -> String {
        self.cash_commission_rate.to_ratio_string()
    }

    #[must_use]
    pub fn pre_offering_bvps_ratio_string(&self) -> Option<String> {
        self.pre_offering_bvps
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn post_offering_basic_shares(&self) -> ShareQuantity {
        self.post_offering_basic_shares
    }

    #[must_use]
    pub const fn post_offering_fully_diluted_shares(&self) -> ShareQuantity {
        self.post_offering_fully_diluted_shares
    }

    #[must_use]
    pub const fn post_offering_tangible_assets(&self) -> Money {
        self.post_offering_tangible_assets
    }

    #[must_use]
    pub fn post_offering_bvps_ratio_string(&self) -> String {
        self.post_offering_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn public_immediate_dilution_per_share_ratio_string(&self) -> String {
        self.public_immediate_dilution_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn public_immediate_book_loss_ratio_string(&self) -> String {
        self.public_immediate_book_loss.to_ratio_string()
    }

    #[must_use]
    pub fn promoter_book_value_gain_ratio_string(&self) -> String {
        self.promoter_book_value_gain.to_ratio_string()
    }

    #[must_use]
    pub fn underwriter_bonus_book_value_ratio_string(&self) -> String {
        self.underwriter_bonus_book_value.to_ratio_string()
    }

    #[must_use]
    pub fn public_ownership_share_basic_ratio_string(&self) -> String {
        self.public_ownership_share_basic.to_ratio_string()
    }

    #[must_use]
    pub fn public_ownership_share_diluted_ratio_string(&self) -> String {
        self.public_ownership_share_diluted.to_ratio_string()
    }

    #[must_use]
    pub fn pre_warrant_success_value_per_share_ratio_string(&self) -> Option<String> {
        self.pre_warrant_success_value_per_share
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn post_warrant_success_value_per_share_ratio_string(&self) -> Option<String> {
        self.post_warrant_success_value_per_share
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn warrant_siphon_per_share_ratio_string(&self) -> Option<String> {
        self.warrant_siphon_per_share
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn warrants_dilutive_at_success_value(&self) -> bool {
        self.warrants_dilutive_at_success_value
    }
}

#[cfg(test)]
pub(super) fn try_financing_cost_via_kernel_for_test(
    input: &FinancingCostInput,
) -> Result<Option<FinancingCostAudit>, InvalidFinancingCostAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(super) fn evaluate_financing_cost_fallback_for_test(
    input: &FinancingCostInput,
) -> Result<FinancingCostAudit, InvalidFinancingCostAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
