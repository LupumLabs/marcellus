//! Trailing-twelve-month (TTM) interim alignment, seasonality distortion, and
//! Form III comparative margin/turnover decomposition (Graham and Dodd,
//! *Security Analysis*, Ch. 49, pp. 654-667: Pennsylvania Railroad 12 months
//! ended June 1939, Continental Steel vs. Granite City Steel).

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::subsidiary_earnings::RationalI128;
use scuro_kernel::ttm_alignment::{
    KernelTtmAlignmentInput, TtmAlignmentKernelError, evaluate_ttm_alignment,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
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
) -> Result<NonNegativeMoney, InvalidTtmAlignmentAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidTtmAlignmentAudit::Monetary(MoneyError::Overflow { currency }))
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidTtmAlignmentAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// Prior full fiscal year, prior year-to-date, and current year-to-date
/// income-statement lines plus book-capitalization denominators for
/// [`TtmAlignmentAudit::try_new`].
///
/// This input carries no reporting calendar dates; callers must establish
/// calendar alignment of `(fy_prev, ytd_prev, ytd_curr)` (for example via
/// [`crate::TrailingTwelveMonthFlow`]) before supplying the triplets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TtmAlignmentInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fy_prev_sales: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ytd_prev_sales: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ytd_curr_sales: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fy_prev_depreciation: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ytd_prev_depreciation: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ytd_curr_depreciation: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub fy_prev_ebit: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub ytd_prev_ebit: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub ytd_curr_ebit: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fy_prev_fixed_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ytd_prev_fixed_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ytd_curr_fixed_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fy_prev_preferred_dividends: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ytd_prev_preferred_dividends: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ytd_curr_preferred_dividends: NonNegativeMoney,
    /// Numerator of interim reporting fraction (strictly between `0` and
    /// `interim_fraction_den`; e.g., `6` for a 6-month interim).
    pub interim_fraction_num: u64,
    /// Denominator of interim reporting fraction (e.g., `12`).
    pub interim_fraction_den: u64,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub total_book_capitalization: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
}

/// Exact Ch. 49 trailing-twelve-month interim alignment and comparative Form
/// III audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TtmAlignmentAudit {
    currency: Currency,
    trailing_stub_sales: NonNegativeMoney,
    trailing_stub_depreciation: NonNegativeMoney,
    trailing_stub_ebit: Money,
    trailing_stub_fixed_charges: NonNegativeMoney,
    trailing_stub_preferred_dividends: NonNegativeMoney,
    yoy_interim_sales_delta: Money,
    yoy_interim_ebit_delta: Money,
    ttm_sales: NonNegativeMoney,
    ttm_depreciation: NonNegativeMoney,
    ttm_ebit: Money,
    ttm_fixed_charges: NonNegativeMoney,
    ttm_preferred_dividends: NonNegativeMoney,
    ttm_common_balance: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    naive_annualized_sales: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    naive_annualized_ebit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    seasonality_sales_distortion: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    seasonality_ebit_distortion: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    ttm_operating_margin: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    ttm_capital_turnover: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ttm_return_on_capital: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    ttm_depreciation_to_sales: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    ttm_interest_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    ttm_overall_senior_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    ttm_common_eps: ExactRational,
}

/// Validation or arithmetic failure when constructing [`TtmAlignmentAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidTtmAlignmentAudit {
    #[error("total book capitalization must be strictly positive")]
    ZeroTotalCapital,
    #[error("common shares must be strictly positive")]
    ZeroCommonShares,
    #[error("interim fraction must satisfy 0 < numerator < denominator")]
    InvalidInterimFraction,
    #[error("prior year-to-date non-negative flow exceeds prior full fiscal year")]
    InterimExceedsFullYear,
    #[error("monetary error in TTM alignment audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(input: &TtmAlignmentInput) -> Result<Currency, InvalidTtmAlignmentAudit> {
    let currency = input.fy_prev_sales.currency();
    for c in [
        input.ytd_prev_sales.currency(),
        input.ytd_curr_sales.currency(),
        input.fy_prev_depreciation.currency(),
        input.ytd_prev_depreciation.currency(),
        input.ytd_curr_depreciation.currency(),
        input.fy_prev_ebit.currency(),
        input.ytd_prev_ebit.currency(),
        input.ytd_curr_ebit.currency(),
        input.fy_prev_fixed_charges.currency(),
        input.ytd_prev_fixed_charges.currency(),
        input.ytd_curr_fixed_charges.currency(),
        input.fy_prev_preferred_dividends.currency(),
        input.ytd_prev_preferred_dividends.currency(),
        input.ytd_curr_preferred_dividends.currency(),
        input.total_book_capitalization.currency(),
    ] {
        check_currency(currency, c)?;
    }
    if input.total_book_capitalization.amount().is_zero() {
        return Err(InvalidTtmAlignmentAudit::ZeroTotalCapital);
    }
    if input.common_shares.amount().is_zero() {
        return Err(InvalidTtmAlignmentAudit::ZeroCommonShares);
    }
    if input.interim_fraction_num == 0 || input.interim_fraction_num >= input.interim_fraction_den {
        return Err(InvalidTtmAlignmentAudit::InvalidInterimFraction);
    }
    if input.ytd_prev_sales.amount() > input.fy_prev_sales.amount()
        || input.ytd_prev_depreciation.amount() > input.fy_prev_depreciation.amount()
        || input.ytd_prev_fixed_charges.amount() > input.fy_prev_fixed_charges.amount()
        || input.ytd_prev_preferred_dividends.amount() > input.fy_prev_preferred_dividends.amount()
    {
        return Err(InvalidTtmAlignmentAudit::InterimExceedsFullYear);
    }
    Ok(currency)
}

struct ScaledTtmInputs {
    m_scale: u32,
    s_scale: u32,
    kernel_input: KernelTtmAlignmentInput,
}

fn build_kernel_input(input: &TtmAlignmentInput) -> Option<ScaledTtmInputs> {
    let m_scale = [
        input.fy_prev_sales.amount(),
        input.ytd_prev_sales.amount(),
        input.ytd_curr_sales.amount(),
        input.fy_prev_depreciation.amount(),
        input.ytd_prev_depreciation.amount(),
        input.ytd_curr_depreciation.amount(),
        input.fy_prev_ebit.amount(),
        input.ytd_prev_ebit.amount(),
        input.ytd_curr_ebit.amount(),
        input.fy_prev_fixed_charges.amount(),
        input.ytd_prev_fixed_charges.amount(),
        input.ytd_curr_fixed_charges.amount(),
        input.fy_prev_preferred_dividends.amount(),
        input.ytd_prev_preferred_dividends.amount(),
        input.ytd_curr_preferred_dividends.amount(),
        input.total_book_capitalization.amount(),
    ]
    .into_iter()
    .map(|d| canonical_decimal(d).scale())
    .max()
    .unwrap_or(0);
    let s_scale = canonical_decimal(input.common_shares.amount()).scale();

    Some(ScaledTtmInputs {
        m_scale,
        s_scale,
        kernel_input: KernelTtmAlignmentInput {
            fy_prev_sales: decimal_to_scaled_u128(
                canonical_decimal(input.fy_prev_sales.amount()),
                m_scale,
            )?,
            ytd_prev_sales: decimal_to_scaled_u128(
                canonical_decimal(input.ytd_prev_sales.amount()),
                m_scale,
            )?,
            ytd_curr_sales: decimal_to_scaled_u128(
                canonical_decimal(input.ytd_curr_sales.amount()),
                m_scale,
            )?,
            fy_prev_depreciation: decimal_to_scaled_u128(
                canonical_decimal(input.fy_prev_depreciation.amount()),
                m_scale,
            )?,
            ytd_prev_depreciation: decimal_to_scaled_u128(
                canonical_decimal(input.ytd_prev_depreciation.amount()),
                m_scale,
            )?,
            ytd_curr_depreciation: decimal_to_scaled_u128(
                canonical_decimal(input.ytd_curr_depreciation.amount()),
                m_scale,
            )?,
            fy_prev_ebit: decimal_to_scaled_i128(
                canonical_decimal(input.fy_prev_ebit.amount()),
                m_scale,
            )?,
            ytd_prev_ebit: decimal_to_scaled_i128(
                canonical_decimal(input.ytd_prev_ebit.amount()),
                m_scale,
            )?,
            ytd_curr_ebit: decimal_to_scaled_i128(
                canonical_decimal(input.ytd_curr_ebit.amount()),
                m_scale,
            )?,
            fy_prev_fixed_charges: decimal_to_scaled_u128(
                canonical_decimal(input.fy_prev_fixed_charges.amount()),
                m_scale,
            )?,
            ytd_prev_fixed_charges: decimal_to_scaled_u128(
                canonical_decimal(input.ytd_prev_fixed_charges.amount()),
                m_scale,
            )?,
            ytd_curr_fixed_charges: decimal_to_scaled_u128(
                canonical_decimal(input.ytd_curr_fixed_charges.amount()),
                m_scale,
            )?,
            fy_prev_preferred_dividends: decimal_to_scaled_u128(
                canonical_decimal(input.fy_prev_preferred_dividends.amount()),
                m_scale,
            )?,
            ytd_prev_preferred_dividends: decimal_to_scaled_u128(
                canonical_decimal(input.ytd_prev_preferred_dividends.amount()),
                m_scale,
            )?,
            ytd_curr_preferred_dividends: decimal_to_scaled_u128(
                canonical_decimal(input.ytd_curr_preferred_dividends.amount()),
                m_scale,
            )?,
            interim_fraction_num: u128::from(input.interim_fraction_num),
            interim_fraction_den: u128::from(input.interim_fraction_den),
            total_book_capitalization: decimal_to_scaled_u128(
                canonical_decimal(input.total_book_capitalization.amount()),
                m_scale,
            )?,
            common_shares: decimal_to_scaled_u128(
                canonical_decimal(input.common_shares.amount()),
                s_scale,
            )?,
        },
    })
}

fn try_audit_via_kernel(
    input: &TtmAlignmentInput,
    currency: Currency,
) -> Result<Option<TtmAlignmentAudit>, InvalidTtmAlignmentAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_ttm_alignment(&scaled.kernel_input) {
        Ok(out) => out,
        Err(TtmAlignmentKernelError::Overflow) => return Ok(None),
        Err(
            TtmAlignmentKernelError::ZeroTotalCapital
            | TtmAlignmentKernelError::ZeroCommonShares
            | TtmAlignmentKernelError::InvalidInterimFraction
            | TtmAlignmentKernelError::InterimExceedsFullYear,
        ) => unreachable!("validated before invoking kernel"),
    };

    let m = scaled.m_scale;
    let s = scaled.s_scale;
    let Some(stub_sales) = scaled_u128_to_normalized_decimal(k_out.trailing_stub_sales, m) else {
        return Ok(None);
    };
    let Some(stub_dep) = scaled_u128_to_normalized_decimal(k_out.trailing_stub_depreciation, m)
    else {
        return Ok(None);
    };
    let Some(stub_ebit) = scaled_i128_to_normalized_decimal(k_out.trailing_stub_ebit, m) else {
        return Ok(None);
    };
    let Some(stub_fc) = scaled_u128_to_normalized_decimal(k_out.trailing_stub_fixed_charges, m)
    else {
        return Ok(None);
    };
    let Some(stub_pd) =
        scaled_u128_to_normalized_decimal(k_out.trailing_stub_preferred_dividends, m)
    else {
        return Ok(None);
    };
    let Some(yoy_sales) = scaled_i128_to_normalized_decimal(k_out.yoy_interim_sales_delta, m)
    else {
        return Ok(None);
    };
    let Some(yoy_ebit) = scaled_i128_to_normalized_decimal(k_out.yoy_interim_ebit_delta, m) else {
        return Ok(None);
    };
    let Some(ttm_sales) = scaled_u128_to_normalized_decimal(k_out.ttm_sales, m) else {
        return Ok(None);
    };
    let Some(ttm_dep) = scaled_u128_to_normalized_decimal(k_out.ttm_depreciation, m) else {
        return Ok(None);
    };
    let Some(ttm_ebit) = scaled_i128_to_normalized_decimal(k_out.ttm_ebit, m) else {
        return Ok(None);
    };
    let Some(ttm_fc) = scaled_u128_to_normalized_decimal(k_out.ttm_fixed_charges, m) else {
        return Ok(None);
    };
    let Some(ttm_pd) = scaled_u128_to_normalized_decimal(k_out.ttm_preferred_dividends, m) else {
        return Ok(None);
    };
    let Some(ttm_cb) = scaled_i128_to_normalized_decimal(k_out.ttm_common_balance, m) else {
        return Ok(None);
    };

    Ok(Some(TtmAlignmentAudit {
        currency,
        trailing_stub_sales: canonical_non_negative_money(stub_sales, currency)?,
        trailing_stub_depreciation: canonical_non_negative_money(stub_dep, currency)?,
        trailing_stub_ebit: canonical_money(stub_ebit, currency),
        trailing_stub_fixed_charges: canonical_non_negative_money(stub_fc, currency)?,
        trailing_stub_preferred_dividends: canonical_non_negative_money(stub_pd, currency)?,
        yoy_interim_sales_delta: canonical_money(yoy_sales, currency),
        yoy_interim_ebit_delta: canonical_money(yoy_ebit, currency),
        ttm_sales: canonical_non_negative_money(ttm_sales, currency)?,
        ttm_depreciation: canonical_non_negative_money(ttm_dep, currency)?,
        ttm_ebit: canonical_money(ttm_ebit, currency),
        ttm_fixed_charges: canonical_non_negative_money(ttm_fc, currency)?,
        ttm_preferred_dividends: canonical_non_negative_money(ttm_pd, currency)?,
        ttm_common_balance: canonical_money(ttm_cb, currency),
        naive_annualized_sales: kernel_scaled_u128_ratio_to_exact(k_out.naive_annualized_sales, m),
        naive_annualized_ebit: kernel_scaled_i128_ratio_to_exact(k_out.naive_annualized_ebit, m),
        seasonality_sales_distortion: kernel_scaled_i128_ratio_to_exact(
            k_out.seasonality_sales_distortion,
            m,
        ),
        seasonality_ebit_distortion: kernel_scaled_i128_ratio_to_exact(
            k_out.seasonality_ebit_distortion,
            m,
        ),
        ttm_operating_margin: k_out.ttm_operating_margin.map(kernel_i128_ratio_to_exact),
        ttm_capital_turnover: kernel_u128_ratio_to_exact(k_out.ttm_capital_turnover),
        ttm_return_on_capital: kernel_i128_ratio_to_exact(k_out.ttm_return_on_capital),
        ttm_depreciation_to_sales: k_out
            .ttm_depreciation_to_sales
            .map(kernel_u128_ratio_to_exact),
        ttm_interest_coverage: k_out.ttm_interest_coverage.map(kernel_i128_ratio_to_exact),
        ttm_overall_senior_coverage: k_out
            .ttm_overall_senior_coverage
            .map(kernel_i128_ratio_to_exact),
        ttm_common_eps: kernel_per_share_i128_ratio_to_exact(k_out.ttm_common_eps, m, s),
    }))
}

fn ttm_line_pair(fy: Decimal, prev: Decimal, curr: Decimal) -> (ExactRational, ExactRational) {
    let fy_q = ExactRational::from_decimal(canonical_decimal(fy));
    let prev_q = ExactRational::from_decimal(canonical_decimal(prev));
    let curr_q = ExactRational::from_decimal(canonical_decimal(curr));
    let stub = fy_q.sub(&prev_q);
    let ttm = stub.add(&curr_q);
    (stub, ttm)
}

fn evaluate_audit_bigint(
    input: &TtmAlignmentInput,
    currency: Currency,
) -> Result<TtmAlignmentAudit, InvalidTtmAlignmentAudit> {
    let to_q = |d: Decimal| ExactRational::from_decimal(canonical_decimal(d));
    let (stub_sales, ttm_sales) = ttm_line_pair(
        input.fy_prev_sales.amount(),
        input.ytd_prev_sales.amount(),
        input.ytd_curr_sales.amount(),
    );
    let (stub_dep, ttm_dep) = ttm_line_pair(
        input.fy_prev_depreciation.amount(),
        input.ytd_prev_depreciation.amount(),
        input.ytd_curr_depreciation.amount(),
    );
    let (stub_ebit, ttm_ebit) = ttm_line_pair(
        input.fy_prev_ebit.amount(),
        input.ytd_prev_ebit.amount(),
        input.ytd_curr_ebit.amount(),
    );
    let (stub_charges, ttm_charges) = ttm_line_pair(
        input.fy_prev_fixed_charges.amount(),
        input.ytd_prev_fixed_charges.amount(),
        input.ytd_curr_fixed_charges.amount(),
    );
    let (stub_pref, ttm_pref) = ttm_line_pair(
        input.fy_prev_preferred_dividends.amount(),
        input.ytd_prev_preferred_dividends.amount(),
        input.ytd_curr_preferred_dividends.amount(),
    );
    let curr_sales = to_q(input.ytd_curr_sales.amount());
    let curr_ebit = to_q(input.ytd_curr_ebit.amount());
    let yoy_sales = curr_sales.sub(&to_q(input.ytd_prev_sales.amount()));
    let yoy_ebit = curr_ebit.sub(&to_q(input.ytd_prev_ebit.amount()));

    let tot_senior = ttm_charges.add(&ttm_pref);
    let ttm_common = ttm_ebit.sub(&tot_senior);
    let cap_q = to_q(input.total_book_capitalization.amount());
    let sh_q = to_q(input.common_shares.amount());
    let inv_frac = ExactRational::new_reduced(
        BigInt::from(input.interim_fraction_den),
        BigInt::from(input.interim_fraction_num),
    );
    let naive_sales = curr_sales.mul(&inv_frac);
    let naive_ebit = curr_ebit.mul(&inv_frac);
    let seas_sales = naive_sales.sub(&ttm_sales);
    let seas_ebit = naive_ebit.sub(&ttm_ebit);

    let to_nn = |r: &ExactRational| -> Result<NonNegativeMoney, InvalidTtmAlignmentAudit> {
        canonical_non_negative_money(r.to_exact_decimal(currency)?, currency)
    };
    let to_m = |r: &ExactRational| -> Result<Money, InvalidTtmAlignmentAudit> {
        Ok(canonical_money(r.to_exact_decimal(currency)?, currency))
    };

    Ok(TtmAlignmentAudit {
        currency,
        trailing_stub_sales: to_nn(&stub_sales)?,
        trailing_stub_depreciation: to_nn(&stub_dep)?,
        trailing_stub_ebit: to_m(&stub_ebit)?,
        trailing_stub_fixed_charges: to_nn(&stub_charges)?,
        trailing_stub_preferred_dividends: to_nn(&stub_pref)?,
        yoy_interim_sales_delta: to_m(&yoy_sales)?,
        yoy_interim_ebit_delta: to_m(&yoy_ebit)?,
        ttm_sales: to_nn(&ttm_sales)?,
        ttm_depreciation: to_nn(&ttm_dep)?,
        ttm_ebit: to_m(&ttm_ebit)?,
        ttm_fixed_charges: to_nn(&ttm_charges)?,
        ttm_preferred_dividends: to_nn(&ttm_pref)?,
        ttm_common_balance: to_m(&ttm_common)?,
        naive_annualized_sales: naive_sales,
        naive_annualized_ebit: naive_ebit,
        seasonality_sales_distortion: seas_sales,
        seasonality_ebit_distortion: seas_ebit,
        ttm_operating_margin: (!ttm_sales.is_zero())
            .then(|| ttm_ebit.div(&ttm_sales))
            .flatten(),
        ttm_capital_turnover: ttm_sales
            .div(&cap_q)
            .ok_or(InvalidTtmAlignmentAudit::ZeroTotalCapital)?,
        ttm_return_on_capital: ttm_ebit
            .div(&cap_q)
            .ok_or(InvalidTtmAlignmentAudit::ZeroTotalCapital)?,
        ttm_depreciation_to_sales: (!ttm_sales.is_zero())
            .then(|| ttm_dep.div(&ttm_sales))
            .flatten(),
        ttm_interest_coverage: (!ttm_charges.is_zero())
            .then(|| ttm_ebit.div(&ttm_charges))
            .flatten(),
        ttm_overall_senior_coverage: (!tot_senior.is_zero())
            .then(|| ttm_ebit.div(&tot_senior))
            .flatten(),
        ttm_common_eps: ttm_common
            .div(&sh_q)
            .ok_or(InvalidTtmAlignmentAudit::ZeroCommonShares)?,
    })
}

impl TtmAlignmentAudit {
    /// Construct a validated Ch. 49 trailing-twelve-month interim alignment and
    /// comparative Form III audit.
    ///
    /// # Errors
    /// Returns [`InvalidTtmAlignmentAudit`] on currency mismatch, zero
    /// capitalization or common shares, invalid interim fraction, prior YTD
    /// exceeding prior full year, or exact `Decimal` representation overflow.
    pub fn try_new(input: &TtmAlignmentInput) -> Result<Self, InvalidTtmAlignmentAudit> {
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
    pub const fn trailing_stub_sales(&self) -> NonNegativeMoney {
        self.trailing_stub_sales
    }

    #[must_use]
    pub const fn trailing_stub_depreciation(&self) -> NonNegativeMoney {
        self.trailing_stub_depreciation
    }

    #[must_use]
    pub const fn trailing_stub_ebit(&self) -> Money {
        self.trailing_stub_ebit
    }

    #[must_use]
    pub const fn trailing_stub_fixed_charges(&self) -> NonNegativeMoney {
        self.trailing_stub_fixed_charges
    }

    #[must_use]
    pub const fn trailing_stub_preferred_dividends(&self) -> NonNegativeMoney {
        self.trailing_stub_preferred_dividends
    }

    #[must_use]
    pub const fn yoy_interim_sales_delta(&self) -> Money {
        self.yoy_interim_sales_delta
    }

    #[must_use]
    pub const fn yoy_interim_ebit_delta(&self) -> Money {
        self.yoy_interim_ebit_delta
    }

    #[must_use]
    pub const fn ttm_sales(&self) -> NonNegativeMoney {
        self.ttm_sales
    }

    #[must_use]
    pub const fn ttm_depreciation(&self) -> NonNegativeMoney {
        self.ttm_depreciation
    }

    #[must_use]
    pub const fn ttm_ebit(&self) -> Money {
        self.ttm_ebit
    }

    #[must_use]
    pub const fn ttm_fixed_charges(&self) -> NonNegativeMoney {
        self.ttm_fixed_charges
    }

    #[must_use]
    pub const fn ttm_preferred_dividends(&self) -> NonNegativeMoney {
        self.ttm_preferred_dividends
    }

    #[must_use]
    pub const fn ttm_common_balance(&self) -> Money {
        self.ttm_common_balance
    }

    #[must_use]
    pub fn naive_annualized_sales_ratio_string(&self) -> String {
        self.naive_annualized_sales.to_ratio_string()
    }

    #[must_use]
    pub fn naive_annualized_ebit_ratio_string(&self) -> String {
        self.naive_annualized_ebit.to_ratio_string()
    }

    #[must_use]
    pub fn seasonality_sales_distortion_ratio_string(&self) -> String {
        self.seasonality_sales_distortion.to_ratio_string()
    }

    #[must_use]
    pub fn seasonality_ebit_distortion_ratio_string(&self) -> String {
        self.seasonality_ebit_distortion.to_ratio_string()
    }

    #[must_use]
    pub fn ttm_operating_margin_ratio_string(&self) -> Option<String> {
        self.ttm_operating_margin
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn ttm_capital_turnover_ratio_string(&self) -> String {
        self.ttm_capital_turnover.to_ratio_string()
    }

    #[must_use]
    pub fn ttm_return_on_capital_ratio_string(&self) -> String {
        self.ttm_return_on_capital.to_ratio_string()
    }

    #[must_use]
    pub fn ttm_depreciation_to_sales_ratio_string(&self) -> Option<String> {
        self.ttm_depreciation_to_sales
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn ttm_interest_coverage_ratio_string(&self) -> Option<String> {
        self.ttm_interest_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn ttm_overall_senior_coverage_ratio_string(&self) -> Option<String> {
        self.ttm_overall_senior_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn ttm_common_eps_ratio_string(&self) -> String {
        self.ttm_common_eps.to_ratio_string()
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
    fn continental_steel_and_granite_city_form_iii_ttm_alignment() {
        // Continental Steel vs. Granite City Steel (Ch. 49, pp. 664-666):
        // Continental year ended June 30, 1938: sales 13,989, dep 445, EBIT 559,
        // interest 67, pref div 171 -> common balance 321 across 200.625 shares ($1.60 EPS).
        let input = TtmAlignmentInput {
            fy_prev_sales: nn_usd(Decimal::from_str_exact("14500").unwrap()),
            ytd_prev_sales: nn_usd(Decimal::from_str_exact("7200").unwrap()),
            ytd_curr_sales: nn_usd(Decimal::from_str_exact("6689").unwrap()),
            fy_prev_depreciation: nn_usd(Decimal::from_str_exact("450").unwrap()),
            ytd_prev_depreciation: nn_usd(Decimal::from_str_exact("225").unwrap()),
            ytd_curr_depreciation: nn_usd(Decimal::from_str_exact("220").unwrap()),
            fy_prev_ebit: usd(Decimal::from_str_exact("640").unwrap()),
            ytd_prev_ebit: usd(Decimal::from_str_exact("350").unwrap()),
            ytd_curr_ebit: usd(Decimal::from_str_exact("269").unwrap()),
            fy_prev_fixed_charges: nn_usd(Decimal::from_str_exact("68").unwrap()),
            ytd_prev_fixed_charges: nn_usd(Decimal::from_str_exact("34").unwrap()),
            ytd_curr_fixed_charges: nn_usd(Decimal::from_str_exact("33").unwrap()),
            fy_prev_preferred_dividends: nn_usd(Decimal::from_str_exact("171").unwrap()),
            ytd_prev_preferred_dividends: nn_usd(Decimal::from_str_exact("85.5").unwrap()),
            ytd_curr_preferred_dividends: nn_usd(Decimal::from_str_exact("85.5").unwrap()),
            interim_fraction_num: 6,
            interim_fraction_den: 12,
            total_book_capitalization: nn_usd(Decimal::from_str_exact("7062").unwrap()),
            common_shares: sh(Decimal::from_str_exact("200.625").unwrap()),
        };
        let audit = TtmAlignmentAudit::try_new(&input).unwrap();
        assert_eq!(
            audit.ttm_sales().amount(),
            Decimal::from_str_exact("13989").unwrap()
        );
        assert_eq!(
            audit.ttm_depreciation().amount(),
            Decimal::from_str_exact("445").unwrap()
        );
        assert_eq!(
            audit.ttm_ebit().amount(),
            Decimal::from_str_exact("559").unwrap()
        );
        assert_eq!(
            audit.ttm_common_balance().amount(),
            Decimal::from_str_exact("321").unwrap()
        );
        assert_eq!(
            audit.ttm_common_eps,
            ExactRational::from_decimal(Decimal::from_str_exact("1.6").unwrap())
        );
        assert_eq!(audit.ttm_common_eps_ratio_string(), "8/5");
        // Exact DuPont factorization: ROIC == Operating Margin * Capital Turnover.
        assert_eq!(
            audit
                .ttm_operating_margin
                .as_ref()
                .unwrap()
                .mul(&audit.ttm_capital_turnover),
            audit.ttm_return_on_capital
        );
        // Overall senior coverage strictly below interest-only coverage because pref div > 0.
        assert!(
            audit.ttm_overall_senior_coverage.as_ref().unwrap()
                < audit.ttm_interest_coverage.as_ref().unwrap()
        );
        // Exact parity between kernel fast path and BigInt fallback.
        let fast = try_audit_via_kernel(&input, Currency::USD)
            .unwrap()
            .unwrap();
        let fallback = evaluate_audit_bigint(&input, Currency::USD).unwrap();
        assert_eq!(audit, fast);
        assert_eq!(audit, fallback);
    }

    #[test]
    fn ttm_alignment_zero_denominators_fallback_and_inexact_decimal() {
        let input = TtmAlignmentInput {
            fy_prev_sales: nn_usd(Decimal::from_str_exact("100").unwrap()),
            ytd_prev_sales: nn_usd(Decimal::from_str_exact("50").unwrap()),
            ytd_curr_sales: nn_usd(Decimal::from_str_exact("60").unwrap()),
            fy_prev_depreciation: nn_usd(Decimal::from_str_exact("10").unwrap()),
            ytd_prev_depreciation: nn_usd(Decimal::from_str_exact("5").unwrap()),
            ytd_curr_depreciation: nn_usd(Decimal::from_str_exact("5").unwrap()),
            fy_prev_ebit: usd(Decimal::from_str_exact("20").unwrap()),
            ytd_prev_ebit: usd(Decimal::from_str_exact("10").unwrap()),
            ytd_curr_ebit: usd(Decimal::from_str_exact("12").unwrap()),
            fy_prev_fixed_charges: nn_usd(Decimal::from_str_exact("4").unwrap()),
            ytd_prev_fixed_charges: nn_usd(Decimal::from_str_exact("2").unwrap()),
            ytd_curr_fixed_charges: nn_usd(Decimal::from_str_exact("2").unwrap()),
            fy_prev_preferred_dividends: nn_usd(Decimal::from_str_exact("2").unwrap()),
            ytd_prev_preferred_dividends: nn_usd(Decimal::from_str_exact("1").unwrap()),
            ytd_curr_preferred_dividends: nn_usd(Decimal::from_str_exact("1").unwrap()),
            interim_fraction_num: 6,
            interim_fraction_den: 12,
            total_book_capitalization: nn_usd(Decimal::from_str_exact("200").unwrap()),
            common_shares: sh(Decimal::from_str_exact("10").unwrap()),
        };

        let zero_sales = TtmAlignmentAudit::try_new(&TtmAlignmentInput {
            fy_prev_sales: nn_usd(Decimal::ZERO),
            ytd_prev_sales: nn_usd(Decimal::ZERO),
            ytd_curr_sales: nn_usd(Decimal::ZERO),
            fy_prev_fixed_charges: nn_usd(Decimal::ZERO),
            ytd_prev_fixed_charges: nn_usd(Decimal::ZERO),
            ytd_curr_fixed_charges: nn_usd(Decimal::ZERO),
            fy_prev_preferred_dividends: nn_usd(Decimal::ZERO),
            ytd_prev_preferred_dividends: nn_usd(Decimal::ZERO),
            ytd_curr_preferred_dividends: nn_usd(Decimal::ZERO),
            ..input
        })
        .unwrap();
        assert!(zero_sales.ttm_operating_margin_ratio_string().is_none());
        assert!(
            zero_sales
                .ttm_depreciation_to_sales_ratio_string()
                .is_none()
        );
        assert!(zero_sales.ttm_interest_coverage_ratio_string().is_none());
        assert!(
            zero_sales
                .ttm_overall_senior_coverage_ratio_string()
                .is_none()
        );

        let huge_scale = TtmAlignmentInput {
            fy_prev_sales: nn_usd(Decimal::from_str_exact("1000000000000000000000000000").unwrap()),
            ytd_prev_sales: nn_usd(Decimal::ZERO),
            ytd_curr_sales: nn_usd(Decimal::ZERO),
            fy_prev_depreciation: nn_usd(
                Decimal::from_str_exact("0.00000000000000000001").unwrap(),
            ),
            ytd_prev_depreciation: nn_usd(Decimal::ZERO),
            ytd_curr_depreciation: nn_usd(Decimal::ZERO),
            ..input
        };
        assert!(
            try_audit_via_kernel(&huge_scale, Currency::USD)
                .unwrap()
                .is_none()
        );
        assert_eq!(
            TtmAlignmentAudit::try_new(&huge_scale)
                .unwrap()
                .ttm_sales()
                .amount(),
            Decimal::from_str_exact("1000000000000000000000000000").unwrap()
        );

        let inexact = TtmAlignmentInput {
            fy_prev_sales: nn_usd(Decimal::from_str_exact("1000000000000000000000000000").unwrap()),
            ytd_prev_sales: nn_usd(Decimal::from_str_exact("0.00000000000000000001").unwrap()),
            ytd_curr_sales: nn_usd(Decimal::from_str_exact("0.00000000000000000001").unwrap()),
            ..input
        };
        assert!(matches!(
            TtmAlignmentAudit::try_new(&inexact),
            Err(InvalidTtmAlignmentAudit::Monetary(
                MoneyError::Inexact { .. }
            ))
        ));
    }

    #[test]
    fn rejects_invalid_inputs_and_currency_mismatch() {
        let base = TtmAlignmentInput {
            fy_prev_sales: nn_usd(Decimal::from_str_exact("100").unwrap()),
            ytd_prev_sales: nn_usd(Decimal::from_str_exact("50").unwrap()),
            ytd_curr_sales: nn_usd(Decimal::from_str_exact("60").unwrap()),
            fy_prev_depreciation: nn_usd(Decimal::from_str_exact("10").unwrap()),
            ytd_prev_depreciation: nn_usd(Decimal::from_str_exact("5").unwrap()),
            ytd_curr_depreciation: nn_usd(Decimal::from_str_exact("5").unwrap()),
            fy_prev_ebit: usd(Decimal::from_str_exact("20").unwrap()),
            ytd_prev_ebit: usd(Decimal::from_str_exact("10").unwrap()),
            ytd_curr_ebit: usd(Decimal::from_str_exact("12").unwrap()),
            fy_prev_fixed_charges: nn_usd(Decimal::from_str_exact("4").unwrap()),
            ytd_prev_fixed_charges: nn_usd(Decimal::from_str_exact("2").unwrap()),
            ytd_curr_fixed_charges: nn_usd(Decimal::from_str_exact("2").unwrap()),
            fy_prev_preferred_dividends: nn_usd(Decimal::from_str_exact("2").unwrap()),
            ytd_prev_preferred_dividends: nn_usd(Decimal::from_str_exact("1").unwrap()),
            ytd_curr_preferred_dividends: nn_usd(Decimal::from_str_exact("1").unwrap()),
            interim_fraction_num: 6,
            interim_fraction_den: 12,
            total_book_capitalization: nn_usd(Decimal::from_str_exact("200").unwrap()),
            common_shares: sh(Decimal::from_str_exact("10").unwrap()),
        };
        assert!(matches!(
            TtmAlignmentAudit::try_new(&TtmAlignmentInput {
                total_book_capitalization: nn_usd(Decimal::from_str_exact("0").unwrap()),
                ..base
            }),
            Err(InvalidTtmAlignmentAudit::ZeroTotalCapital)
        ));
        assert!(matches!(
            TtmAlignmentAudit::try_new(&TtmAlignmentInput {
                common_shares: sh(Decimal::from_str_exact("0").unwrap()),
                ..base
            }),
            Err(InvalidTtmAlignmentAudit::ZeroCommonShares)
        ));
        assert!(matches!(
            TtmAlignmentAudit::try_new(&TtmAlignmentInput {
                interim_fraction_num: 12,
                ..base
            }),
            Err(InvalidTtmAlignmentAudit::InvalidInterimFraction)
        ));
        assert!(matches!(
            TtmAlignmentAudit::try_new(&TtmAlignmentInput {
                ytd_prev_sales: nn_usd(Decimal::from_str_exact("101").unwrap()),
                ..base
            }),
            Err(InvalidTtmAlignmentAudit::InterimExceedsFullYear)
        ));
        assert!(matches!(
            TtmAlignmentAudit::try_new(&TtmAlignmentInput {
                ytd_curr_ebit: Money::new(Decimal::from_str_exact("12").unwrap(), Currency::EUR),
                ..base
            }),
            Err(InvalidTtmAlignmentAudit::Monetary(
                MoneyError::CurrencyMismatch(_)
            ))
        ));
    }

    proptest! {
        #[test]
        fn prop_kernel_matches_bigint_and_dupont_holds(
            stub_s in 0_i64..=100_000,
            yp_s in 0_i64..=100_000,
            yc_s in 1_i64..=100_000,
            fy_e in -50_000_i64..=50_000,
            yp_e in -50_000_i64..=50_000,
            yc_e in -50_000_i64..=50_000,
            cap in 1_i64..=500_000,
            shares in 1_i64..=100_000,
            num in 1_u64..=11,
        ) {
            let input = TtmAlignmentInput {
                fy_prev_sales: nn_usd(Decimal::new(stub_s + yp_s, 2)),
                ytd_prev_sales: nn_usd(Decimal::new(yp_s, 2)),
                ytd_curr_sales: nn_usd(Decimal::new(yc_s, 2)),
                fy_prev_depreciation: nn_usd(Decimal::from_str_exact("10.50").unwrap()),
                ytd_prev_depreciation: nn_usd(Decimal::from_str_exact("5.25").unwrap()),
                ytd_curr_depreciation: nn_usd(Decimal::from_str_exact("5.50").unwrap()),
                fy_prev_ebit: usd(Decimal::new(fy_e, 2)),
                ytd_prev_ebit: usd(Decimal::new(yp_e, 2)),
                ytd_curr_ebit: usd(Decimal::new(yc_e, 2)),
                fy_prev_fixed_charges: nn_usd(Decimal::from_str_exact("20").unwrap()),
                ytd_prev_fixed_charges: nn_usd(Decimal::from_str_exact("10").unwrap()),
                ytd_curr_fixed_charges: nn_usd(Decimal::from_str_exact("10").unwrap()),
                fy_prev_preferred_dividends: nn_usd(Decimal::from_str_exact("4").unwrap()),
                ytd_prev_preferred_dividends: nn_usd(Decimal::from_str_exact("2").unwrap()),
                ytd_curr_preferred_dividends: nn_usd(Decimal::from_str_exact("2").unwrap()),
                interim_fraction_num: num,
                interim_fraction_den: 12,
                total_book_capitalization: nn_usd(Decimal::new(cap, 2)),
                common_shares: sh(Decimal::new(shares, 3)),
            };
            let fast = try_audit_via_kernel(&input, Currency::USD).unwrap().unwrap();
            let slow = evaluate_audit_bigint(&input, Currency::USD).unwrap();
            prop_assert_eq!(&fast, &slow);
            prop_assert_eq!(TtmAlignmentAudit::try_new(&input).unwrap(), fast);
            prop_assert_eq!(
                slow.ttm_operating_margin
                    .as_ref()
                    .unwrap()
                    .mul(&slow.ttm_capital_turnover),
                slow.ttm_return_on_capital
            );
        }
    }
}
