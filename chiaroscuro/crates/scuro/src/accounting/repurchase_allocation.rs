//! Share repurchase vs. pro-rata cash dividend capital-allocation and
//! continuing-vs.-selling book-value transfer audit (Graham and Dodd,
//! *Security Analysis*, Ch. 44, pp. 575-590: White Motor Co. and Westmoreland
//! Coal Co.; Ch. 29 dividend policy).

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::repurchase_allocation::{
    KernelRepurchaseAllocationInput, RepurchaseAllocationKernelError,
    evaluate_repurchase_allocation,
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

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_per_share_u128_ratio_to_exact(
    value: RationalU128,
    m_scale: u32,
    s_scale: u32,
) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_per_share_i128_ratio_to_exact(
    value: RationalI128,
    m_scale: u32,
    s_scale: u32,
) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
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
) -> Result<NonNegativeMoney, InvalidRepurchaseAllocationAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidRepurchaseAllocationAudit::Monetary(MoneyError::Overflow { currency }))
}

fn canonical_shares(value: Decimal) -> Result<ShareQuantity, InvalidRepurchaseAllocationAudit> {
    ShareQuantity::new(canonical_decimal(value)).map_err(|_| {
        InvalidRepurchaseAllocationAudit::ShareArithmetic(ShareQuantityArithmeticError::Negative)
    })
}

fn exact_rational_to_shares(
    value: &ExactRational,
    currency: Currency,
) -> Result<ShareQuantity, InvalidRepurchaseAllocationAudit> {
    let dec = value.to_exact_decimal(currency).map_err(|err| match err {
        MoneyError::Inexact { .. } => {
            InvalidRepurchaseAllocationAudit::ShareArithmetic(ShareQuantityArithmeticError::Inexact)
        }
        MoneyError::Overflow { .. } | MoneyError::CurrencyMismatch(_) => {
            InvalidRepurchaseAllocationAudit::ShareArithmetic(
                ShareQuantityArithmeticError::Overflow,
            )
        }
    })?;
    canonical_shares(dec)
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidRepurchaseAllocationAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// Realized distribution and share-repurchase inputs for
/// [`RepurchaseAllocationAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RepurchaseAllocationInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub opening_common_tangible_equity: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_cash_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub opening_common_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_dividend_total: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub repurchase_cash_spent: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub shares_repurchased: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub normalized_earning_power: Money,
    /// Caller-supplied annual return rate foregone on distributed cash, in
    /// `[0, 1]` (e.g., `0` for idle cash hoards or `0.02` for Treasury bills).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub cash_yield_rate: Decimal,
}

/// Exact Ch. 44 share repurchase vs. pro-rata cash dividend capital-allocation
/// audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RepurchaseAllocationAudit {
    currency: Currency,
    total_cash_distributed: NonNegativeMoney,
    ending_common_shares: ShareQuantity,
    ending_common_tangible_equity: Money,
    ending_cash_position: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    pure_dividend_ending_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cash_dividend_per_share: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    implied_repurchase_price_per_share: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    continuing_holder_total_value_per_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    bvps_accretion_to_continuing: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    aggregate_wealth_transfer_from_sellers: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_normalized_earning_power: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_eps: ExactRational,
    white_motor_asymmetric_transfer: bool,
}

/// Validation or arithmetic failure when constructing
/// [`RepurchaseAllocationAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidRepurchaseAllocationAudit {
    #[error("opening common shares must be strictly positive")]
    ZeroOpeningShares,
    #[error("shares repurchased must be strictly less than opening common shares")]
    RepurchaseExhaustsShares,
    #[error("repurchase cash outlay must be zero when zero shares are repurchased")]
    CashSpentWithoutShares,
    #[error("foregone cash yield rate must lie within [0, 1]")]
    InvalidCashYieldRate,
    #[error("share quantity arithmetic error in repurchase allocation audit: {0}")]
    ShareArithmetic(#[from] ShareQuantityArithmeticError),
    #[error("monetary error in repurchase allocation audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(
    input: &RepurchaseAllocationInput,
) -> Result<Currency, InvalidRepurchaseAllocationAudit> {
    let currency = input.opening_common_tangible_equity.currency();
    check_currency(currency, input.opening_cash_assets.currency())?;
    check_currency(currency, input.cash_dividend_total.currency())?;
    check_currency(currency, input.repurchase_cash_spent.currency())?;
    check_currency(currency, input.normalized_earning_power.currency())?;
    if input.opening_common_shares.amount().is_zero() {
        return Err(InvalidRepurchaseAllocationAudit::ZeroOpeningShares);
    }
    if input.shares_repurchased.amount() >= input.opening_common_shares.amount() {
        return Err(InvalidRepurchaseAllocationAudit::RepurchaseExhaustsShares);
    }
    if input.shares_repurchased.amount().is_zero()
        && !input.repurchase_cash_spent.amount().is_zero()
    {
        return Err(InvalidRepurchaseAllocationAudit::CashSpentWithoutShares);
    }
    if input.cash_yield_rate < Decimal::ZERO || input.cash_yield_rate > Decimal::ONE {
        return Err(InvalidRepurchaseAllocationAudit::InvalidCashYieldRate);
    }
    Ok(currency)
}

struct ScaledRepurchaseInputs {
    m_scale: u32,
    s_scale: u32,
    kernel_input: KernelRepurchaseAllocationInput,
}

fn build_kernel_input(input: &RepurchaseAllocationInput) -> Option<ScaledRepurchaseInputs> {
    let m_scale = [
        input.opening_common_tangible_equity.amount(),
        input.opening_cash_assets.amount(),
        input.cash_dividend_total.amount(),
        input.repurchase_cash_spent.amount(),
        input.normalized_earning_power.amount(),
    ]
    .into_iter()
    .map(|d| canonical_decimal(d).scale())
    .max()
    .unwrap_or(0);
    let s_scale = canonical_decimal(input.opening_common_shares.amount())
        .scale()
        .max(canonical_decimal(input.shares_repurchased.amount()).scale());
    let yield_norm = canonical_decimal(input.cash_yield_rate);
    let y_scale = yield_norm.scale();
    let cash_yield_num = decimal_to_scaled_u128(yield_norm, y_scale)?;
    let cash_yield_den = 10u128.checked_pow(y_scale)?;

    Some(ScaledRepurchaseInputs {
        m_scale,
        s_scale,
        kernel_input: KernelRepurchaseAllocationInput {
            opening_common_tangible_equity: decimal_to_scaled_i128(
                canonical_decimal(input.opening_common_tangible_equity.amount()),
                m_scale,
            )?,
            opening_cash_assets: decimal_to_scaled_u128(
                canonical_decimal(input.opening_cash_assets.amount()),
                m_scale,
            )?,
            opening_common_shares: decimal_to_scaled_u128(
                canonical_decimal(input.opening_common_shares.amount()),
                s_scale,
            )?,
            cash_dividend_total: decimal_to_scaled_u128(
                canonical_decimal(input.cash_dividend_total.amount()),
                m_scale,
            )?,
            repurchase_cash_spent: decimal_to_scaled_u128(
                canonical_decimal(input.repurchase_cash_spent.amount()),
                m_scale,
            )?,
            shares_repurchased: decimal_to_scaled_u128(
                canonical_decimal(input.shares_repurchased.amount()),
                s_scale,
            )?,
            normalized_earning_power: decimal_to_scaled_i128(
                canonical_decimal(input.normalized_earning_power.amount()),
                m_scale,
            )?,
            cash_yield_num,
            cash_yield_den,
        },
    })
}

fn try_audit_via_kernel(
    input: &RepurchaseAllocationInput,
    currency: Currency,
) -> Result<Option<RepurchaseAllocationAudit>, InvalidRepurchaseAllocationAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_repurchase_allocation(scaled.kernel_input) {
        Ok(out) => out,
        Err(RepurchaseAllocationKernelError::Overflow) => return Ok(None),
        Err(
            RepurchaseAllocationKernelError::ZeroOpeningShares
            | RepurchaseAllocationKernelError::RepurchaseExhaustsShares
            | RepurchaseAllocationKernelError::CashSpentWithoutShares
            | RepurchaseAllocationKernelError::InvalidCashYield,
        ) => unreachable!("validated before invoking kernel"),
    };

    let m = scaled.m_scale;
    let s = scaled.s_scale;
    let Some(tot_cash) = scaled_u128_to_normalized_decimal(k_out.total_cash_distributed, m) else {
        return Ok(None);
    };
    let Some(end_sh) = scaled_u128_to_normalized_decimal(k_out.ending_common_shares, s) else {
        return Ok(None);
    };
    let Some(end_eq) = scaled_i128_to_normalized_decimal(k_out.ending_common_tangible_equity, m)
    else {
        return Ok(None);
    };
    let Some(end_cash) = scaled_i128_to_normalized_decimal(k_out.ending_cash_position, m) else {
        return Ok(None);
    };

    Ok(Some(RepurchaseAllocationAudit {
        currency,
        total_cash_distributed: canonical_non_negative_money(tot_cash, currency)?,
        ending_common_shares: canonical_shares(end_sh)?,
        ending_common_tangible_equity: canonical_money(end_eq, currency),
        ending_cash_position: canonical_money(end_cash, currency),
        opening_bvps: kernel_per_share_i128_ratio_to_exact(k_out.opening_bvps, m, s),
        ending_bvps: kernel_per_share_i128_ratio_to_exact(k_out.ending_bvps, m, s),
        pure_dividend_ending_bvps: kernel_per_share_i128_ratio_to_exact(
            k_out.pure_dividend_ending_bvps,
            m,
            s,
        ),
        cash_dividend_per_share: kernel_per_share_u128_ratio_to_exact(
            k_out.cash_dividend_per_share,
            m,
            s,
        ),
        implied_repurchase_price_per_share: k_out
            .implied_repurchase_price_per_share
            .map(|r| kernel_per_share_u128_ratio_to_exact(r, m, s)),
        continuing_holder_total_value_per_share: kernel_per_share_i128_ratio_to_exact(
            k_out.continuing_holder_total_value_per_share,
            m,
            s,
        ),
        bvps_accretion_to_continuing: kernel_per_share_i128_ratio_to_exact(
            k_out.bvps_accretion_to_continuing,
            m,
            s,
        ),
        aggregate_wealth_transfer_from_sellers: kernel_scaled_i128_ratio_to_exact(
            k_out.aggregate_wealth_transfer_from_sellers,
            m,
        ),
        opening_eps: kernel_per_share_i128_ratio_to_exact(k_out.opening_eps, m, s),
        ending_normalized_earning_power: kernel_scaled_i128_ratio_to_exact(
            k_out.ending_normalized_earning_power,
            m,
        ),
        ending_eps: kernel_per_share_i128_ratio_to_exact(k_out.ending_eps, m, s),
        white_motor_asymmetric_transfer: k_out.white_motor_asymmetric_transfer,
    }))
}

fn evaluate_audit_bigint(
    input: &RepurchaseAllocationInput,
    currency: Currency,
) -> Result<RepurchaseAllocationAudit, InvalidRepurchaseAllocationAudit> {
    let q = |d: Decimal| ExactRational::from_decimal(canonical_decimal(d));
    let eq0 = q(input.opening_common_tangible_equity.amount());
    let cash0 = q(input.opening_cash_assets.amount());
    let n0 = q(input.opening_common_shares.amount());
    let div_tot = q(input.cash_dividend_total.amount());
    let rep_cash = q(input.repurchase_cash_spent.amount());
    let k = q(input.shares_repurchased.amount());
    let earn0 = q(input.normalized_earning_power.amount());
    let y_rate = q(input.cash_yield_rate);

    let tot_dist = div_tot.add(&rep_cash);
    let n1 = n0.sub(&k);
    let eq1 = eq0.sub(&tot_dist);
    let cash1 = cash0.sub(&tot_dist);

    let opening_bvps = eq0
        .div(&n0)
        .ok_or(InvalidRepurchaseAllocationAudit::ZeroOpeningShares)?;
    let ending_bvps = eq1
        .div(&n1)
        .ok_or(InvalidRepurchaseAllocationAudit::RepurchaseExhaustsShares)?;
    let pure_dividend_ending_bvps = eq1
        .div(&n0)
        .ok_or(InvalidRepurchaseAllocationAudit::ZeroOpeningShares)?;
    let cash_dividend_per_share = div_tot
        .div(&n0)
        .ok_or(InvalidRepurchaseAllocationAudit::ZeroOpeningShares)?;
    let implied_repurchase_price_per_share = if k.is_zero() { None } else { rep_cash.div(&k) };
    let continuing_holder_total_value_per_share = ending_bvps.add(&cash_dividend_per_share);
    let bvps_accretion_to_continuing = continuing_holder_total_value_per_share.sub(&opening_bvps);
    let aggregate_wealth_transfer_from_sellers = n1.mul(&bvps_accretion_to_continuing);

    let opening_eps = earn0
        .div(&n0)
        .ok_or(InvalidRepurchaseAllocationAudit::ZeroOpeningShares)?;
    let ending_normalized_earning_power = earn0.sub(&tot_dist.mul(&y_rate));
    let ending_eps = ending_normalized_earning_power
        .div(&n1)
        .ok_or(InvalidRepurchaseAllocationAudit::RepurchaseExhaustsShares)?;
    let white_motor_asymmetric_transfer =
        !k.is_zero() && aggregate_wealth_transfer_from_sellers.is_positive();

    Ok(RepurchaseAllocationAudit {
        currency,
        total_cash_distributed: canonical_non_negative_money(
            tot_dist.to_exact_decimal(currency)?,
            currency,
        )?,
        ending_common_shares: exact_rational_to_shares(&n1, currency)?,
        ending_common_tangible_equity: canonical_money(eq1.to_exact_decimal(currency)?, currency),
        ending_cash_position: canonical_money(cash1.to_exact_decimal(currency)?, currency),
        opening_bvps,
        ending_bvps,
        pure_dividend_ending_bvps,
        cash_dividend_per_share,
        implied_repurchase_price_per_share,
        continuing_holder_total_value_per_share,
        bvps_accretion_to_continuing,
        aggregate_wealth_transfer_from_sellers,
        opening_eps,
        ending_normalized_earning_power,
        ending_eps,
        white_motor_asymmetric_transfer,
    })
}

impl RepurchaseAllocationAudit {
    /// Construct a validated Ch. 44 share repurchase vs. pro-rata cash dividend
    /// capital-allocation audit.
    ///
    /// # Errors
    /// Returns [`InvalidRepurchaseAllocationAudit`] on currency mismatch, zero
    /// opening shares, repurchases exhausting opening shares, cash spent
    /// without retired shares, out-of-range cash yield, or exact `Decimal`
    /// overflow.
    pub fn try_new(
        input: &RepurchaseAllocationInput,
    ) -> Result<Self, InvalidRepurchaseAllocationAudit> {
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
    pub const fn total_cash_distributed(&self) -> NonNegativeMoney {
        self.total_cash_distributed
    }

    #[must_use]
    pub const fn ending_common_shares(&self) -> ShareQuantity {
        self.ending_common_shares
    }

    #[must_use]
    pub const fn ending_common_tangible_equity(&self) -> Money {
        self.ending_common_tangible_equity
    }

    #[must_use]
    pub const fn ending_cash_position(&self) -> Money {
        self.ending_cash_position
    }

    #[must_use]
    pub fn opening_bvps_ratio_string(&self) -> String {
        self.opening_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn ending_bvps_ratio_string(&self) -> String {
        self.ending_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn pure_dividend_ending_bvps_ratio_string(&self) -> String {
        self.pure_dividend_ending_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn cash_dividend_per_share_ratio_string(&self) -> String {
        self.cash_dividend_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn implied_repurchase_price_per_share_ratio_string(&self) -> Option<String> {
        self.implied_repurchase_price_per_share
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn continuing_holder_total_value_per_share_ratio_string(&self) -> String {
        self.continuing_holder_total_value_per_share
            .to_ratio_string()
    }

    #[must_use]
    pub fn bvps_accretion_to_continuing_ratio_string(&self) -> String {
        self.bvps_accretion_to_continuing.to_ratio_string()
    }

    #[must_use]
    pub fn aggregate_wealth_transfer_from_sellers_ratio_string(&self) -> String {
        self.aggregate_wealth_transfer_from_sellers
            .to_ratio_string()
    }

    #[must_use]
    pub fn opening_eps_ratio_string(&self) -> String {
        self.opening_eps.to_ratio_string()
    }

    #[must_use]
    pub fn ending_normalized_earning_power_ratio_string(&self) -> String {
        self.ending_normalized_earning_power.to_ratio_string()
    }

    #[must_use]
    pub fn ending_eps_ratio_string(&self) -> String {
        self.ending_eps.to_ratio_string()
    }

    #[must_use]
    pub const fn white_motor_asymmetric_transfer(&self) -> bool {
        self.white_motor_asymmetric_transfer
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

    fn sh(v: Decimal) -> ShareQuantity {
        ShareQuantity::new(v).unwrap()
    }

    #[test]
    fn white_motor_below_book_transfer_and_pro_rata_dividend_neutrality() {
        // White Motor Co. (Ch. 44, pp. 586-588): 1926 subscription at $50/sh,
        // subsequent depression buybacks at $10/sh (1/5 of subscription price).
        let input = RepurchaseAllocationInput {
            opening_common_tangible_equity: usd(Decimal::from_str_exact("10000000").unwrap()),
            opening_cash_assets: nn_usd(Decimal::from_str_exact("4000000").unwrap()),
            opening_common_shares: sh(Decimal::from_str_exact("200000").unwrap()),
            cash_dividend_total: nn_usd(Decimal::from_str_exact("0").unwrap()),
            repurchase_cash_spent: nn_usd(Decimal::from_str_exact("500000").unwrap()),
            shares_repurchased: sh(Decimal::from_str_exact("50000").unwrap()),
            normalized_earning_power: usd(Decimal::from_str_exact("600000").unwrap()),
            cash_yield_rate: Decimal::from_str_exact("0.02").unwrap(),
        };
        let wm = RepurchaseAllocationAudit::try_new(&input).unwrap();
        assert!(wm.white_motor_asymmetric_transfer());
        assert_eq!(
            wm.aggregate_wealth_transfer_from_sellers,
            ExactRational::from_decimal(Decimal::from_str_exact("2000000").unwrap())
        );
        assert_eq!(
            wm.aggregate_wealth_transfer_from_sellers_ratio_string(),
            "2000000"
        );
        assert_eq!(
            wm.implied_repurchase_price_per_share.as_ref().unwrap(),
            &ExactRational::from_decimal(Decimal::from_str_exact("10").unwrap())
        );
        assert!(wm.ending_bvps > wm.pure_dividend_ending_bvps);
        let fast = try_audit_via_kernel(&input, Currency::USD)
            .unwrap()
            .unwrap();
        assert_eq!(wm, fast);
        assert_eq!(wm, evaluate_audit_bigint(&input, Currency::USD).unwrap());

        // Extreme cross-field scale forces kernel None while exact Decimal outputs succeed.
        let huge_scale = RepurchaseAllocationInput {
            opening_common_tangible_equity: usd(Decimal::from_str_exact(
                "1000000000000000000000000000",
            )
            .unwrap()),
            normalized_earning_power: usd(
                Decimal::from_str_exact("0.00000000000000000001").unwrap()
            ),
            cash_dividend_total: nn_usd(Decimal::ZERO),
            repurchase_cash_spent: nn_usd(Decimal::ZERO),
            shares_repurchased: sh(Decimal::ZERO),
            ..input
        };
        assert!(
            try_audit_via_kernel(&huge_scale, Currency::USD)
                .unwrap()
                .is_none()
        );
        let fb = RepurchaseAllocationAudit::try_new(&huge_scale).unwrap();
        assert!(
            fb.implied_repurchase_price_per_share_ratio_string()
                .is_none()
        );
        assert_eq!(fb.bvps_accretion_to_continuing, ExactRational::zero());

        // Exact Decimal representation failure when ending equity needs > 29 digits.
        let inexact = RepurchaseAllocationInput {
            opening_common_tangible_equity: usd(Decimal::from_str_exact(
                "1000000000000000000000000000",
            )
            .unwrap()),
            cash_dividend_total: nn_usd(Decimal::from_str_exact("0.00000000000000000001").unwrap()),
            repurchase_cash_spent: nn_usd(Decimal::ZERO),
            shares_repurchased: sh(Decimal::ZERO),
            ..input
        };
        assert!(matches!(
            RepurchaseAllocationAudit::try_new(&inexact),
            Err(InvalidRepurchaseAllocationAudit::Monetary(
                MoneyError::Inexact { .. }
            ))
        ));

        // Pro-rata cash dividend only (Westmoreland Coal distribution alternative): zero transfer.
        let div_only = RepurchaseAllocationAudit::try_new(&RepurchaseAllocationInput {
            cash_dividend_total: nn_usd(Decimal::from_str_exact("500000").unwrap()),
            repurchase_cash_spent: nn_usd(Decimal::from_str_exact("0").unwrap()),
            shares_repurchased: sh(Decimal::from_str_exact("0").unwrap()),
            ..input
        })
        .unwrap();
        assert!(!div_only.white_motor_asymmetric_transfer());
        assert_eq!(div_only.bvps_accretion_to_continuing, ExactRational::zero());
        assert_eq!(
            div_only.aggregate_wealth_transfer_from_sellers,
            ExactRational::zero()
        );
        assert_eq!(
            div_only.continuing_holder_total_value_per_share,
            div_only.opening_bvps
        );
    }

    #[test]
    fn rejects_invalid_repurchase_inputs() {
        let base = RepurchaseAllocationInput {
            opening_common_tangible_equity: usd(Decimal::from_str_exact("1000").unwrap()),
            opening_cash_assets: nn_usd(Decimal::from_str_exact("500").unwrap()),
            opening_common_shares: sh(Decimal::from_str_exact("100").unwrap()),
            cash_dividend_total: nn_usd(Decimal::from_str_exact("50").unwrap()),
            repurchase_cash_spent: nn_usd(Decimal::from_str_exact("100").unwrap()),
            shares_repurchased: sh(Decimal::from_str_exact("10").unwrap()),
            normalized_earning_power: usd(Decimal::from_str_exact("100").unwrap()),
            cash_yield_rate: Decimal::from_str_exact("0.03").unwrap(),
        };
        assert!(matches!(
            RepurchaseAllocationAudit::try_new(&RepurchaseAllocationInput {
                opening_common_shares: sh(Decimal::from_str_exact("0").unwrap()),
                ..base
            }),
            Err(InvalidRepurchaseAllocationAudit::ZeroOpeningShares)
        ));
        assert!(matches!(
            RepurchaseAllocationAudit::try_new(&RepurchaseAllocationInput {
                shares_repurchased: sh(Decimal::from_str_exact("100").unwrap()),
                ..base
            }),
            Err(InvalidRepurchaseAllocationAudit::RepurchaseExhaustsShares)
        ));
        assert!(matches!(
            RepurchaseAllocationAudit::try_new(&RepurchaseAllocationInput {
                shares_repurchased: sh(Decimal::from_str_exact("0").unwrap()),
                ..base
            }),
            Err(InvalidRepurchaseAllocationAudit::CashSpentWithoutShares)
        ));
        assert!(matches!(
            RepurchaseAllocationAudit::try_new(&RepurchaseAllocationInput {
                cash_yield_rate: Decimal::from_str_exact("1.01").unwrap(),
                ..base
            }),
            Err(InvalidRepurchaseAllocationAudit::InvalidCashYieldRate)
        ));
    }

    proptest! {
        #[test]
        fn prop_kernel_matches_bigint_and_zero_sum_transfer_conserves(
            eq0 in -500_000_i64..=500_000,
            cash0 in 0_i64..=500_000,
            n1 in 1_i64..=100_000,
            k in 0_i64..=50_000,
            div_tot in 0_i64..=100_000,
            rep_cash in 0_i64..=100_000,
            earn0 in -100_000_i64..=100_000,
            y_bps in 0_i64..=1_000,
        ) {
            let eff_rep_cash = if k == 0 { 0 } else { rep_cash };
            let input = RepurchaseAllocationInput {
                opening_common_tangible_equity: usd(Decimal::new(eq0, 2)),
                opening_cash_assets: nn_usd(Decimal::new(cash0, 2)),
                opening_common_shares: sh(Decimal::new(n1 + k, 3)),
                cash_dividend_total: nn_usd(Decimal::new(div_tot, 2)),
                repurchase_cash_spent: nn_usd(Decimal::new(eff_rep_cash, 2)),
                shares_repurchased: sh(Decimal::new(k, 3)),
                normalized_earning_power: usd(Decimal::new(earn0, 2)),
                cash_yield_rate: Decimal::new(y_bps, 4),
            };
            let fast = try_audit_via_kernel(&input, Currency::USD).unwrap().unwrap();
            let slow = evaluate_audit_bigint(&input, Currency::USD).unwrap();
            prop_assert_eq!(&fast, &slow);
            prop_assert_eq!(RepurchaseAllocationAudit::try_new(&input).unwrap(), fast);
            let n1_q = ExactRational::from_decimal(canonical_decimal(slow.ending_common_shares().amount()));
            prop_assert_eq!(
                n1_q.mul(&slow.bvps_accretion_to_continuing),
                slow.aggregate_wealth_transfer_from_sellers
            );
        }
    }
}
