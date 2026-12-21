//! Long-range study of earning power and capital resources across multi-year
//! eras (Graham and Dodd, *Security Analysis*, Ch. 45, pp. 607-619: United
//! States Steel Corporation 1903-1932 and Corn Products Refining Company
//! 1906-1935).

use std::fmt;

use num_bigint::BigInt;
use num_traits::Zero as _;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::long_range_capital_productivity::{
    KernelCapitalEraSpec, KernelLongRangeCapitalAudit, KernelLongRangeCapitalInput,
    LongRangeCapitalKernelError, MAX_CAPITAL_ERAS as KERNEL_MAX_CAPITAL_ERAS,
    evaluate_long_range_capital_productivity,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_i128, decimal_to_scaled_u128};
use crate::{Currency, Money, NonNegativeMoney};

/// Maximum number of consecutive multi-year eras admitted in one long-range
/// capital productivity study.
pub const MAX_CAPITAL_ERAS: usize = KERNEL_MAX_CAPITAL_ERAS;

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

fn deserialize_bounded_eras<'de, D>(deserializer: D) -> Result<Vec<CapitalEraSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedErasVisitor;

    impl<'de> Visitor<'de> for BoundedErasVisitor {
        type Value = Vec<CapitalEraSpec>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of at most {MAX_CAPITAL_ERAS} capital eras"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let cap = seq.size_hint().unwrap_or(0).min(MAX_CAPITAL_ERAS);
            let mut items = Vec::with_capacity(cap);
            while let Some(item) = seq.next_element::<CapitalEraSpec>()? {
                if items.len() == MAX_CAPITAL_ERAS {
                    return Err(A::Error::custom(format!(
                        "long-range capital study accepts at most {MAX_CAPITAL_ERAS} eras"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(BoundedErasVisitor)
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

fn scaled_u128_to_exact(value: u128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn scaled_i128_to_exact(value: i128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn kernel_rat_u128_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_rat_i128_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn scaled_kernel_rat_u128_to_exact(value: RationalU128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

/// One consecutive multi-year era in a long-range capital productivity study.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapitalEraSpec {
    /// Number of years spanned by this era (`> 0`).
    pub years: u64,
    /// Total capitalization at the close of this era.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ending_total_capital: NonNegativeMoney,
    /// Common-stock equity at the close of this era (`<= ending_total_capital`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ending_common_equity: NonNegativeMoney,
    /// Aggregate net earnings available for total capitalization across this
    /// era (after depreciation, before deducting bond interest and preferred
    /// dividends, matching Graham and Dodd's U.S. Steel Table A, p. 608).
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub net_earnings: Money,
    /// Aggregate bond interest paid across this era.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub bond_interest: NonNegativeMoney,
    /// Aggregate preferred dividends paid across this era.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub preferred_dividends: NonNegativeMoney,
    /// Aggregate cash dividends paid on common stock (excluding stock dividends).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_common_dividends: NonNegativeMoney,
    /// Nominal stock dividends issued in this era (excluded from cash distributions).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub stock_dividends_nominal: NonNegativeMoney,
}

/// Input specification for a Ch. 45 long-range capital productivity study.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LongRangeCapitalProductivityInput {
    /// Opening total capitalization at the start of era 0.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub initial_total_capital: NonNegativeMoney,
    /// Opening common-stock equity at the start of era 0 (`<= initial_total_capital`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub initial_common_equity: NonNegativeMoney,
    /// Consecutive multi-year eras (`1..=MAX_CAPITAL_ERAS`).
    #[serde(deserialize_with = "deserialize_bounded_eras")]
    pub eras: Vec<CapitalEraSpec>,
}

/// Typed validation errors for [`LongRangeCapitalProductivityAudit`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidLongRangeCapitalProductivityAudit {
    /// Monetary amounts used inconsistent currencies.
    CurrencyMismatch {
        /// Currency established by `initial_total_capital`.
        expected: Currency,
        /// Conflicting currency encountered on another field.
        actual: Currency,
    },
    /// No eras were supplied.
    EmptyEras,
    /// More than [`MAX_CAPITAL_ERAS`] eras were supplied.
    TooManyEras {
        /// Maximum supported era count.
        max: usize,
        /// Supplied era count.
        actual: usize,
    },
    /// Opening common equity exceeded opening total capitalization.
    InitialCommonEquityExceedsTotalCapital,
    /// Era at the given 0-based index carried zero years.
    ZeroEraYears(usize),
    /// Era at the given 0-based index had ending common equity above ending total capital.
    CommonEquityExceedsTotalCapital(usize),
    /// Era at the given 0-based index had zero average total capitalization.
    ZeroAverageCapital(usize),
    /// Era at the given 0-based index had zero average common-stock equity.
    ZeroAverageCommonEquity(usize),
}

impl fmt::Display for InvalidLongRangeCapitalProductivityAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::EmptyEras => write!(f, "long-range capital study requires at least one era"),
            Self::TooManyEras { max, actual } => {
                write!(
                    f,
                    "long-range capital study accepts at most {max} eras, got {actual}"
                )
            }
            Self::InitialCommonEquityExceedsTotalCapital => {
                write!(
                    f,
                    "initial common equity cannot exceed initial total capital"
                )
            }
            Self::ZeroEraYears(idx) => write!(f, "era {idx} must span at least one year"),
            Self::CommonEquityExceedsTotalCapital(idx) => {
                write!(
                    f,
                    "era {idx} ending common equity cannot exceed ending total capital"
                )
            }
            Self::ZeroAverageCapital(idx) => {
                write!(
                    f,
                    "era {idx} average total capitalization must be strictly positive"
                )
            }
            Self::ZeroAverageCommonEquity(idx) => {
                write!(
                    f,
                    "era {idx} average common-stock equity must be strictly positive"
                )
            }
        }
    }
}

impl std::error::Error for InvalidLongRangeCapitalProductivityAudit {}

/// Verified Ch. 45 multi-era long-range capital productivity audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LongRangeCapitalProductivityAudit {
    currency: Currency,
    era_count: usize,
    total_years: u128,
    #[serde(serialize_with = "serialize_exact_rational")]
    initial_total_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    final_total_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_total_capital_added: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    initial_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    final_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_common_equity_added: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_net_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_common_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_cash_distributions: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_cash_common_dividends: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_retained_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_stock_dividends_nominal: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    clean_surplus_equity_gap: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    weighted_avg_total_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    weighted_avg_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    earned_on_avg_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    paid_on_avg_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    retained_on_avg_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    earned_on_avg_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    paid_on_avg_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    retained_on_avg_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    min_era_return_on_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_era_return_on_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    min_era_roe: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_era_roe: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    first_era_return_on_capital: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    final_era_return_on_capital: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    incremental_return_on_added_capital: Option<ExactRational>,
    capital_productivity_eroded: bool,
    reinvestment_earnings_destructive: bool,
}

impl LongRangeCapitalProductivityAudit {
    /// Evaluates a Ch. 45 multi-era long-range capital productivity study using
    /// the verified `scuro-kernel` fast path with an exact `BigInt` fallback.
    ///
    /// # Errors
    /// Returns [`InvalidLongRangeCapitalProductivityAudit`] on currency
    /// mismatch, empty or oversized era schedules, zero-year eras, common
    /// equity exceeding total capital, or zero average capital/equity.
    pub fn try_new(
        input: &LongRangeCapitalProductivityInput,
    ) -> Result<Self, InvalidLongRangeCapitalProductivityAudit> {
        let currency = input.initial_total_capital.currency();
        if input.initial_common_equity.currency() != currency {
            return Err(InvalidLongRangeCapitalProductivityAudit::CurrencyMismatch {
                expected: currency,
                actual: input.initial_common_equity.currency(),
            });
        }
        if input.eras.is_empty() {
            return Err(InvalidLongRangeCapitalProductivityAudit::EmptyEras);
        }
        if input.eras.len() > MAX_CAPITAL_ERAS {
            return Err(InvalidLongRangeCapitalProductivityAudit::TooManyEras {
                max: MAX_CAPITAL_ERAS,
                actual: input.eras.len(),
            });
        }
        for era in &input.eras {
            for actual in [
                era.ending_total_capital.currency(),
                era.ending_common_equity.currency(),
                era.net_earnings.currency(),
                era.bond_interest.currency(),
                era.preferred_dividends.currency(),
                era.cash_common_dividends.currency(),
                era.stock_dividends_nominal.currency(),
            ] {
                if actual != currency {
                    return Err(InvalidLongRangeCapitalProductivityAudit::CurrencyMismatch {
                        expected: currency,
                        actual,
                    });
                }
            }
        }

        let init_cap_dec = canonical_decimal(input.initial_total_capital.amount());
        let init_eq_dec = canonical_decimal(input.initial_common_equity.amount());
        let mut m_scale = init_cap_dec.scale().max(init_eq_dec.scale());
        for era in &input.eras {
            m_scale = m_scale
                .max(canonical_decimal(era.ending_total_capital.amount()).scale())
                .max(canonical_decimal(era.ending_common_equity.amount()).scale())
                .max(canonical_decimal(era.net_earnings.amount()).scale())
                .max(canonical_decimal(era.bond_interest.amount()).scale())
                .max(canonical_decimal(era.preferred_dividends.amount()).scale())
                .max(canonical_decimal(era.cash_common_dividends.amount()).scale())
                .max(canonical_decimal(era.stock_dividends_nominal.amount()).scale());
        }

        if let Some(audit) =
            Self::try_kernel_fast_path(currency, init_cap_dec, init_eq_dec, m_scale, &input.eras)?
        {
            return Ok(audit);
        }

        Self::evaluate_bigint_fallback(currency, init_cap_dec, init_eq_dec, m_scale, &input.eras)
    }

    fn try_kernel_fast_path(
        currency: Currency,
        init_cap_dec: Decimal,
        init_eq_dec: Decimal,
        m_scale: u32,
        eras: &[CapitalEraSpec],
    ) -> Result<Option<Self>, InvalidLongRangeCapitalProductivityAudit> {
        let Some(init_cap_u128) = decimal_to_scaled_u128(init_cap_dec, m_scale) else {
            return Ok(None);
        };
        let Some(init_eq_u128) = decimal_to_scaled_u128(init_eq_dec, m_scale) else {
            return Ok(None);
        };

        let mut kernel_eras = Vec::with_capacity(eras.len());
        for era in eras {
            let Some(end_cap) = decimal_to_scaled_u128(
                canonical_decimal(era.ending_total_capital.amount()),
                m_scale,
            ) else {
                return Ok(None);
            };
            let Some(end_eq) = decimal_to_scaled_u128(
                canonical_decimal(era.ending_common_equity.amount()),
                m_scale,
            ) else {
                return Ok(None);
            };
            let Some(net_earn) =
                decimal_to_scaled_i128(canonical_decimal(era.net_earnings.amount()), m_scale)
            else {
                return Ok(None);
            };
            let Some(interest) =
                decimal_to_scaled_u128(canonical_decimal(era.bond_interest.amount()), m_scale)
            else {
                return Ok(None);
            };
            let Some(pfd) = decimal_to_scaled_u128(
                canonical_decimal(era.preferred_dividends.amount()),
                m_scale,
            ) else {
                return Ok(None);
            };
            let Some(cash_div) = decimal_to_scaled_u128(
                canonical_decimal(era.cash_common_dividends.amount()),
                m_scale,
            ) else {
                return Ok(None);
            };
            let Some(stock_div) = decimal_to_scaled_u128(
                canonical_decimal(era.stock_dividends_nominal.amount()),
                m_scale,
            ) else {
                return Ok(None);
            };

            kernel_eras.push(KernelCapitalEraSpec {
                years: u128::from(era.years),
                ending_total_capital: end_cap,
                ending_common_equity: end_eq,
                net_earnings: net_earn,
                bond_interest: interest,
                preferred_dividends: pfd,
                cash_common_dividends: cash_div,
                stock_dividends_nominal: stock_div,
            });
        }

        let kernel_input = KernelLongRangeCapitalInput {
            initial_total_capital: init_cap_u128,
            initial_common_equity: init_eq_u128,
        };

        match evaluate_long_range_capital_productivity(kernel_input, &kernel_eras) {
            Ok(out) => Ok(Some(Self::from_kernel_output(currency, &out, m_scale))),
            Err(LongRangeCapitalKernelError::EmptyEras) => {
                Err(InvalidLongRangeCapitalProductivityAudit::EmptyEras)
            }
            Err(LongRangeCapitalKernelError::TooManyEras) => {
                Err(InvalidLongRangeCapitalProductivityAudit::TooManyEras {
                    max: MAX_CAPITAL_ERAS,
                    actual: eras.len(),
                })
            }
            Err(LongRangeCapitalKernelError::InitialCommonEquityExceedsTotalCapital) => Err(
                InvalidLongRangeCapitalProductivityAudit::InitialCommonEquityExceedsTotalCapital,
            ),
            Err(LongRangeCapitalKernelError::ZeroEraYears(idx)) => {
                Err(InvalidLongRangeCapitalProductivityAudit::ZeroEraYears(idx))
            }
            Err(LongRangeCapitalKernelError::CommonEquityExceedsTotalCapital(idx)) => {
                Err(InvalidLongRangeCapitalProductivityAudit::CommonEquityExceedsTotalCapital(idx))
            }
            Err(LongRangeCapitalKernelError::ZeroAverageCapital(idx)) => {
                Err(InvalidLongRangeCapitalProductivityAudit::ZeroAverageCapital(idx))
            }
            Err(LongRangeCapitalKernelError::ZeroAverageCommonEquity(idx)) => {
                Err(InvalidLongRangeCapitalProductivityAudit::ZeroAverageCommonEquity(idx))
            }
            Err(LongRangeCapitalKernelError::Overflow) => Ok(None),
        }
    }

    fn from_kernel_output(
        currency: Currency,
        out: &KernelLongRangeCapitalAudit,
        m_scale: u32,
    ) -> Self {
        Self {
            currency,
            era_count: out.era_count,
            total_years: out.total_years,
            initial_total_capital: scaled_u128_to_exact(out.initial_total_capital, m_scale),
            final_total_capital: scaled_u128_to_exact(out.final_total_capital, m_scale),
            net_total_capital_added: scaled_i128_to_exact(out.net_total_capital_added, m_scale),
            initial_common_equity: scaled_u128_to_exact(out.initial_common_equity, m_scale),
            final_common_equity: scaled_u128_to_exact(out.final_common_equity, m_scale),
            net_common_equity_added: scaled_i128_to_exact(out.net_common_equity_added, m_scale),
            cumulative_net_earnings: scaled_i128_to_exact(out.cumulative_net_earnings, m_scale),
            cumulative_common_earnings: scaled_i128_to_exact(
                out.cumulative_common_earnings,
                m_scale,
            ),
            cumulative_cash_distributions: scaled_u128_to_exact(
                out.cumulative_cash_distributions,
                m_scale,
            ),
            cumulative_cash_common_dividends: scaled_u128_to_exact(
                out.cumulative_cash_common_dividends,
                m_scale,
            ),
            cumulative_retained_earnings: scaled_i128_to_exact(
                out.cumulative_retained_earnings,
                m_scale,
            ),
            cumulative_stock_dividends_nominal: scaled_u128_to_exact(
                out.cumulative_stock_dividends_nominal,
                m_scale,
            ),
            clean_surplus_equity_gap: scaled_i128_to_exact(out.clean_surplus_equity_gap, m_scale),
            weighted_avg_total_capital: scaled_kernel_rat_u128_to_exact(
                out.weighted_avg_total_capital,
                m_scale,
            ),
            weighted_avg_common_equity: scaled_kernel_rat_u128_to_exact(
                out.weighted_avg_common_equity,
                m_scale,
            ),
            earned_on_avg_capital: kernel_rat_i128_to_exact(out.earned_on_avg_capital),
            paid_on_avg_capital: kernel_rat_u128_to_exact(out.paid_on_avg_capital),
            retained_on_avg_capital: kernel_rat_i128_to_exact(out.retained_on_avg_capital),
            earned_on_avg_common_equity: kernel_rat_i128_to_exact(out.earned_on_avg_common_equity),
            paid_on_avg_common_equity: kernel_rat_u128_to_exact(out.paid_on_avg_common_equity),
            retained_on_avg_common_equity: kernel_rat_i128_to_exact(
                out.retained_on_avg_common_equity,
            ),
            min_era_return_on_capital: kernel_rat_i128_to_exact(out.min_era_return_on_capital),
            max_era_return_on_capital: kernel_rat_i128_to_exact(out.max_era_return_on_capital),
            min_era_roe: kernel_rat_i128_to_exact(out.min_era_roe),
            max_era_roe: kernel_rat_i128_to_exact(out.max_era_roe),
            first_era_return_on_capital: kernel_rat_i128_to_exact(out.first_era_return_on_capital),
            final_era_return_on_capital: kernel_rat_i128_to_exact(out.final_era_return_on_capital),
            incremental_return_on_added_capital: out
                .incremental_return_on_added_capital
                .map(kernel_rat_i128_to_exact),
            capital_productivity_eroded: out.capital_productivity_eroded,
            reinvestment_earnings_destructive: out.reinvestment_earnings_destructive,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn evaluate_bigint_fallback(
        currency: Currency,
        init_cap_dec: Decimal,
        init_eq_dec: Decimal,
        m_scale: u32,
        eras: &[CapitalEraSpec],
    ) -> Result<Self, InvalidLongRangeCapitalProductivityAudit> {
        let init_cap = decimal_to_bigint_scaled(init_cap_dec, m_scale);
        let init_eq = decimal_to_bigint_scaled(init_eq_dec, m_scale);
        if init_eq > init_cap {
            return Err(
                InvalidLongRangeCapitalProductivityAudit::InitialCommonEquityExceedsTotalCapital,
            );
        }

        let m_den = pow10_bigint(m_scale);
        let two = BigInt::from(2u8);

        let mut prev_cap = init_cap.clone();
        let mut prev_eq = init_eq.clone();
        let mut total_years: u128 = 0;
        let mut cap_years_2 = BigInt::zero();
        let mut eq_years_2 = BigInt::zero();
        let mut cum_net = BigInt::zero();
        let mut cum_common = BigInt::zero();
        let mut cum_cash_dist = BigInt::zero();
        let mut cum_cash_common = BigInt::zero();
        let mut cum_retained = BigInt::zero();
        let mut cum_stock_div = BigInt::zero();

        let mut first_cap_sum = BigInt::zero();
        let mut first_years = BigInt::zero();
        let mut first_earn = BigInt::zero();
        let mut final_cap_sum = BigInt::zero();
        let mut final_years = BigInt::zero();
        let mut final_earn = BigInt::zero();

        let mut first_cap_rate: Option<ExactRational> = None;
        let mut final_cap_rate: Option<ExactRational> = None;
        let mut min_cap_rate: Option<ExactRational> = None;
        let mut max_cap_rate: Option<ExactRational> = None;
        let mut min_eq_rate: Option<ExactRational> = None;
        let mut max_eq_rate: Option<ExactRational> = None;

        for (idx, era) in eras.iter().enumerate() {
            if era.years == 0 {
                return Err(InvalidLongRangeCapitalProductivityAudit::ZeroEraYears(idx));
            }
            let end_cap = decimal_to_bigint_scaled(era.ending_total_capital.amount(), m_scale);
            let end_eq = decimal_to_bigint_scaled(era.ending_common_equity.amount(), m_scale);
            if end_eq > end_cap {
                return Err(
                    InvalidLongRangeCapitalProductivityAudit::CommonEquityExceedsTotalCapital(idx),
                );
            }
            let cap_sum = &prev_cap + &end_cap;
            if cap_sum.is_zero() {
                return Err(InvalidLongRangeCapitalProductivityAudit::ZeroAverageCapital(idx));
            }
            let eq_sum = &prev_eq + &end_eq;
            if eq_sum.is_zero() {
                return Err(InvalidLongRangeCapitalProductivityAudit::ZeroAverageCommonEquity(idx));
            }

            let y_u128 = u128::from(era.years);
            let y_bi = BigInt::from(y_u128);
            let era_cap_y2 = &y_bi * &cap_sum;
            let era_eq_y2 = &y_bi * &eq_sum;

            let net = decimal_to_bigint_scaled(era.net_earnings.amount(), m_scale);
            let interest = decimal_to_bigint_scaled(era.bond_interest.amount(), m_scale);
            let pfd = decimal_to_bigint_scaled(era.preferred_dividends.amount(), m_scale);
            let cash_div = decimal_to_bigint_scaled(era.cash_common_dividends.amount(), m_scale);
            let stock_div = decimal_to_bigint_scaled(era.stock_dividends_nominal.amount(), m_scale);

            let common = &net - &interest - &pfd;
            let retained = &common - &cash_div;
            let dist = &interest + &pfd + &cash_div;

            let era_cap_rate = ExactRational::new_reduced(&two * &net, era_cap_y2.clone());
            let era_eq_rate = ExactRational::new_reduced(&two * &common, era_eq_y2.clone());

            if idx == 0 {
                first_cap_sum.clone_from(&cap_sum);
                first_years.clone_from(&y_bi);
                first_earn.clone_from(&net);
                first_cap_rate = Some(era_cap_rate.clone());
                min_cap_rate = Some(era_cap_rate.clone());
                max_cap_rate = Some(era_cap_rate.clone());
                min_eq_rate = Some(era_eq_rate.clone());
                max_eq_rate = Some(era_eq_rate.clone());
            } else {
                if min_cap_rate.as_ref().is_some_and(|m| era_cap_rate < *m) {
                    min_cap_rate = Some(era_cap_rate.clone());
                }
                if max_cap_rate.as_ref().is_some_and(|m| era_cap_rate > *m) {
                    max_cap_rate = Some(era_cap_rate.clone());
                }
                if min_eq_rate.as_ref().is_some_and(|m| era_eq_rate < *m) {
                    min_eq_rate = Some(era_eq_rate.clone());
                }
                if max_eq_rate.as_ref().is_some_and(|m| era_eq_rate > *m) {
                    max_eq_rate = Some(era_eq_rate.clone());
                }
            }
            final_cap_sum = cap_sum;
            final_years = y_bi;
            final_earn.clone_from(&net);
            final_cap_rate = Some(era_cap_rate);

            total_years += y_u128;
            cap_years_2 += era_cap_y2;
            eq_years_2 += era_eq_y2;
            cum_net += net;
            cum_common += common;
            cum_cash_dist += dist;
            cum_cash_common += cash_div;
            cum_retained += retained;
            cum_stock_div += stock_div;
            prev_cap = end_cap;
            prev_eq = end_eq;
        }

        let net_cap_added = &prev_cap - &init_cap;
        let net_eq_added = &prev_eq - &init_eq;
        let clean_surplus_gap = &net_eq_added - &cum_retained;
        let two_total_years = &two * BigInt::from(total_years);

        let first_cap_rate = first_cap_rate.unwrap_or_else(ExactRational::zero);
        let final_cap_rate = final_cap_rate.unwrap_or_else(ExactRational::zero);
        let (incremental_return_on_added_capital, reinvestment_earnings_destructive) =
            if final_cap_sum > first_cap_sum {
                let delta_cap_sum = &final_cap_sum - &first_cap_sum;
                let num = &two * (&final_earn * &first_years - &first_earn * &final_years);
                let den = &first_years * &final_years * delta_cap_sum;
                let destructive = &final_earn * &first_years <= &first_earn * &final_years;
                (Some(ExactRational::new_reduced(num, den)), destructive)
            } else {
                (None, false)
            };
        let capital_productivity_eroded =
            final_cap_sum > first_cap_sum && final_cap_rate < first_cap_rate;

        Ok(Self {
            currency,
            era_count: eras.len(),
            total_years,
            initial_total_capital: ExactRational::new_reduced(init_cap, m_den.clone()),
            final_total_capital: ExactRational::new_reduced(prev_cap, m_den.clone()),
            net_total_capital_added: ExactRational::new_reduced(net_cap_added, m_den.clone()),
            initial_common_equity: ExactRational::new_reduced(init_eq, m_den.clone()),
            final_common_equity: ExactRational::new_reduced(prev_eq, m_den.clone()),
            net_common_equity_added: ExactRational::new_reduced(net_eq_added, m_den.clone()),
            cumulative_net_earnings: ExactRational::new_reduced(cum_net.clone(), m_den.clone()),
            cumulative_common_earnings: ExactRational::new_reduced(
                cum_common.clone(),
                m_den.clone(),
            ),
            cumulative_cash_distributions: ExactRational::new_reduced(
                cum_cash_dist.clone(),
                m_den.clone(),
            ),
            cumulative_cash_common_dividends: ExactRational::new_reduced(
                cum_cash_common.clone(),
                m_den.clone(),
            ),
            cumulative_retained_earnings: ExactRational::new_reduced(
                cum_retained.clone(),
                m_den.clone(),
            ),
            cumulative_stock_dividends_nominal: ExactRational::new_reduced(
                cum_stock_div,
                m_den.clone(),
            ),
            clean_surplus_equity_gap: ExactRational::new_reduced(clean_surplus_gap, m_den.clone()),
            weighted_avg_total_capital: ExactRational::new_reduced(
                cap_years_2.clone(),
                &two_total_years * &m_den,
            ),
            weighted_avg_common_equity: ExactRational::new_reduced(
                eq_years_2.clone(),
                &two_total_years * &m_den,
            ),
            earned_on_avg_capital: ExactRational::new_reduced(&two * &cum_net, cap_years_2.clone()),
            paid_on_avg_capital: ExactRational::new_reduced(
                &two * &cum_cash_dist,
                cap_years_2.clone(),
            ),
            retained_on_avg_capital: ExactRational::new_reduced(&two * &cum_retained, cap_years_2),
            earned_on_avg_common_equity: ExactRational::new_reduced(
                &two * &cum_common,
                eq_years_2.clone(),
            ),
            paid_on_avg_common_equity: ExactRational::new_reduced(
                &two * &cum_cash_common,
                eq_years_2.clone(),
            ),
            retained_on_avg_common_equity: ExactRational::new_reduced(
                &two * &cum_retained,
                eq_years_2,
            ),
            min_era_return_on_capital: min_cap_rate.unwrap_or_else(ExactRational::zero),
            max_era_return_on_capital: max_cap_rate.unwrap_or_else(ExactRational::zero),
            min_era_roe: min_eq_rate.unwrap_or_else(ExactRational::zero),
            max_era_roe: max_eq_rate.unwrap_or_else(ExactRational::zero),
            first_era_return_on_capital: first_cap_rate,
            final_era_return_on_capital: final_cap_rate,
            incremental_return_on_added_capital,
            capital_productivity_eroded,
            reinvestment_earnings_destructive,
        })
    }

    /// Reporting currency shared by all monetary inputs and outputs.
    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    /// Number of consecutive eras evaluated.
    #[must_use]
    pub const fn era_count(&self) -> usize {
        self.era_count
    }

    /// Total number of years across all eras.
    #[must_use]
    pub const fn total_years(&self) -> u128 {
        self.total_years
    }

    /// Opening total capitalization as a reduced ratio string.
    #[must_use]
    pub fn initial_total_capital_ratio_string(&self) -> String {
        self.initial_total_capital.to_ratio_string()
    }

    /// Ending total capitalization as a reduced ratio string.
    #[must_use]
    pub fn final_total_capital_ratio_string(&self) -> String {
        self.final_total_capital.to_ratio_string()
    }

    /// Net total capital added across the full span as a reduced ratio string.
    #[must_use]
    pub fn net_total_capital_added_ratio_string(&self) -> String {
        self.net_total_capital_added.to_ratio_string()
    }

    /// Opening common-stock equity as a reduced ratio string.
    #[must_use]
    pub fn initial_common_equity_ratio_string(&self) -> String {
        self.initial_common_equity.to_ratio_string()
    }

    /// Ending common-stock equity as a reduced ratio string.
    #[must_use]
    pub fn final_common_equity_ratio_string(&self) -> String {
        self.final_common_equity.to_ratio_string()
    }

    /// Net common-stock equity added across the full span as a reduced ratio string.
    #[must_use]
    pub fn net_common_equity_added_ratio_string(&self) -> String {
        self.net_common_equity_added.to_ratio_string()
    }

    /// Cumulative net earnings across all eras as a reduced ratio string.
    #[must_use]
    pub fn cumulative_net_earnings_ratio_string(&self) -> String {
        self.cumulative_net_earnings.to_ratio_string()
    }

    /// Cumulative earnings available for common stock as a reduced ratio string.
    #[must_use]
    pub fn cumulative_common_earnings_ratio_string(&self) -> String {
        self.cumulative_common_earnings.to_ratio_string()
    }

    /// Cumulative cash distributions to all capital providers as a reduced ratio string.
    #[must_use]
    pub fn cumulative_cash_distributions_ratio_string(&self) -> String {
        self.cumulative_cash_distributions.to_ratio_string()
    }

    /// Cumulative cash common dividends (excluding stock dividends) as a reduced ratio string.
    #[must_use]
    pub fn cumulative_cash_common_dividends_ratio_string(&self) -> String {
        self.cumulative_cash_common_dividends.to_ratio_string()
    }

    /// Cumulative retained earnings across all eras as a reduced ratio string.
    #[must_use]
    pub fn cumulative_retained_earnings_ratio_string(&self) -> String {
        self.cumulative_retained_earnings.to_ratio_string()
    }

    /// Cumulative nominal stock dividends disclosed across all eras as a reduced ratio string.
    #[must_use]
    pub fn cumulative_stock_dividends_nominal_ratio_string(&self) -> String {
        self.cumulative_stock_dividends_nominal.to_ratio_string()
    }

    /// Clean-surplus equity gap (`net_common_equity_added - cumulative_retained_earnings`).
    #[must_use]
    pub fn clean_surplus_equity_gap_ratio_string(&self) -> String {
        self.clean_surplus_equity_gap.to_ratio_string()
    }

    /// Time-weighted average total capitalization as a reduced ratio string.
    #[must_use]
    pub fn weighted_avg_total_capital_ratio_string(&self) -> String {
        self.weighted_avg_total_capital.to_ratio_string()
    }

    /// Time-weighted average common-stock equity as a reduced ratio string.
    #[must_use]
    pub fn weighted_avg_common_equity_ratio_string(&self) -> String {
        self.weighted_avg_common_equity.to_ratio_string()
    }

    /// Annualized return earned on average total capitalization as a reduced ratio string.
    #[must_use]
    pub fn earned_on_avg_capital_ratio_string(&self) -> String {
        self.earned_on_avg_capital.to_ratio_string()
    }

    /// Annualized cash payout rate on average total capitalization as a reduced ratio string.
    #[must_use]
    pub fn paid_on_avg_capital_ratio_string(&self) -> String {
        self.paid_on_avg_capital.to_ratio_string()
    }

    /// Annualized retention rate on average total capitalization as a reduced ratio string.
    #[must_use]
    pub fn retained_on_avg_capital_ratio_string(&self) -> String {
        self.retained_on_avg_capital.to_ratio_string()
    }

    /// Annualized return earned on average common-stock equity as a reduced ratio string.
    #[must_use]
    pub fn earned_on_avg_common_equity_ratio_string(&self) -> String {
        self.earned_on_avg_common_equity.to_ratio_string()
    }

    /// Annualized cash dividend rate paid on average common-stock equity.
    #[must_use]
    pub fn paid_on_avg_common_equity_ratio_string(&self) -> String {
        self.paid_on_avg_common_equity.to_ratio_string()
    }

    /// Annualized retention rate on average common-stock equity.
    #[must_use]
    pub fn retained_on_avg_common_equity_ratio_string(&self) -> String {
        self.retained_on_avg_common_equity.to_ratio_string()
    }

    /// Minimum per-era return on average total capital as a reduced ratio string.
    #[must_use]
    pub fn min_era_return_on_capital_ratio_string(&self) -> String {
        self.min_era_return_on_capital.to_ratio_string()
    }

    /// Maximum per-era return on average total capital as a reduced ratio string.
    #[must_use]
    pub fn max_era_return_on_capital_ratio_string(&self) -> String {
        self.max_era_return_on_capital.to_ratio_string()
    }

    /// Minimum per-era return on average common equity as a reduced ratio string.
    #[must_use]
    pub fn min_era_roe_ratio_string(&self) -> String {
        self.min_era_roe.to_ratio_string()
    }

    /// Maximum per-era return on average common equity as a reduced ratio string.
    #[must_use]
    pub fn max_era_roe_ratio_string(&self) -> String {
        self.max_era_roe.to_ratio_string()
    }

    /// Return on average total capital in era 0 as a reduced ratio string.
    #[must_use]
    pub fn first_era_return_on_capital_ratio_string(&self) -> String {
        self.first_era_return_on_capital.to_ratio_string()
    }

    /// Return on average total capital in the final era as a reduced ratio string.
    #[must_use]
    pub fn final_era_return_on_capital_ratio_string(&self) -> String {
        self.final_era_return_on_capital.to_ratio_string()
    }

    /// Incremental annualized return on added average total capital (`None` iff
    /// final average capital does not exceed first-era average capital).
    #[must_use]
    pub fn incremental_return_on_added_capital_ratio_string(&self) -> Option<String> {
        self.incremental_return_on_added_capital
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// True iff final-era average capital expanded while return on capital fell.
    #[must_use]
    pub const fn capital_productivity_eroded(&self) -> bool {
        self.capital_productivity_eroded
    }

    /// True iff final-era average capital expanded while annualized earnings failed
    /// to rise (`incremental_return_on_added_capital <= 0`).
    #[must_use]
    pub const fn reinvestment_earnings_destructive(&self) -> bool {
        self.reinvestment_earnings_destructive
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd(n: i64) -> Money {
        Money::new(Decimal::from(n), Currency::USD)
    }

    fn nn_usd(n: u64) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(Decimal::from(n), Currency::USD)).unwrap()
    }

    #[test]
    fn us_steel_1903_1932_and_corn_products_exhibits() {
        let input = LongRangeCapitalProductivityInput {
            initial_total_capital: nn_usd(987),
            initial_common_equity: nn_usd(150),
            eras: vec![
                CapitalEraSpec {
                    years: 10,
                    ending_total_capital: nn_usd(1_416),
                    ending_common_equity: nn_usd(324),
                    net_earnings: usd(979),
                    bond_interest: nn_usd(303),
                    preferred_dividends: nn_usd(257),
                    cash_common_dividends: nn_usd(140),
                    stock_dividends_nominal: nn_usd(0),
                },
                CapitalEraSpec {
                    years: 10,
                    ending_total_capital: nn_usd(2_072),
                    ending_common_equity: nn_usd(916),
                    net_earnings: usd(1_674),
                    bond_interest: nn_usd(301),
                    preferred_dividends: nn_usd(252),
                    cash_common_dividends: nn_usd(356),
                    stock_dividends_nominal: nn_usd(0),
                },
                CapitalEraSpec {
                    years: 10,
                    ending_total_capital: nn_usd(2_112),
                    ending_common_equity: nn_usd(1_862),
                    net_earnings: usd(1_096),
                    bond_interest: nn_usd(184),
                    preferred_dividends: nn_usd(252),
                    cash_common_dividends: nn_usd(405),
                    stock_dividends_nominal: nn_usd(204),
                },
            ],
        };

        let audit = LongRangeCapitalProductivityAudit::try_new(&input).expect("US Steel valid");
        assert_eq!(audit.currency(), Currency::USD);
        assert_eq!(audit.era_count(), 3);
        assert_eq!(audit.total_years(), 30);
        assert!(audit.capital_productivity_eroded());
        assert!(!audit.reinvestment_earnings_destructive());
        assert!(audit.min_era_return_on_capital <= audit.earned_on_avg_capital);
        assert!(audit.earned_on_avg_capital <= audit.max_era_return_on_capital);
        assert!(audit.min_era_roe <= audit.earned_on_avg_common_equity);
        assert!(audit.earned_on_avg_common_equity <= audit.max_era_roe);
        assert!(
            audit
                .incremental_return_on_added_capital_ratio_string()
                .is_some()
        );

        let fallback = LongRangeCapitalProductivityAudit::evaluate_bigint_fallback(
            Currency::USD,
            input.initial_total_capital.amount(),
            input.initial_common_equity.amount(),
            0,
            &input.eras,
        )
        .expect("fallback matches");
        assert_eq!(audit, fallback);
    }

    #[test]
    fn json_rejects_oversized_era_sequence_and_lossy_decimal() {
        let mut eras = Vec::with_capacity(MAX_CAPITAL_ERAS + 1);
        for _ in 0..=MAX_CAPITAL_ERAS {
            eras.push(CapitalEraSpec {
                years: 5,
                ending_total_capital: nn_usd(100),
                ending_common_equity: nn_usd(60),
                net_earnings: usd(50),
                bond_interest: nn_usd(10),
                preferred_dividends: nn_usd(5),
                cash_common_dividends: nn_usd(15),
                stock_dividends_nominal: nn_usd(0),
            });
        }
        let payload = serde_json::json!({
            "initial_total_capital": { "amount": "100", "currency": "USD" },
            "initial_common_equity": { "amount": "60", "currency": "USD" },
            "eras": eras,
        });
        assert!(serde_json::from_value::<LongRangeCapitalProductivityInput>(payload).is_err());

        let lossy = r#"{"initial_total_capital":{"amount":"1.00000000000000000000000000001","currency":"USD"},"initial_common_equity":{"amount":"1","currency":"USD"},"eras":[]}"#;
        assert!(serde_json::from_str::<LongRangeCapitalProductivityInput>(lossy).is_err());
    }

    #[test]
    fn mixed_scale_overflow_triggers_bigint_fallback_automatically() {
        let huge = NonNegativeMoney::try_from(Money::new(
            Decimal::from_str_exact("9999999999999999999999999999").unwrap(),
            Currency::USD,
        ))
        .unwrap();
        let tiny = NonNegativeMoney::try_from(Money::new(
            Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
            Currency::USD,
        ))
        .unwrap();
        let input = LongRangeCapitalProductivityInput {
            initial_total_capital: huge,
            initial_common_equity: huge,
            eras: vec![CapitalEraSpec {
                years: 10,
                ending_total_capital: huge,
                ending_common_equity: huge,
                net_earnings: Money::new(Decimal::from(100), Currency::USD),
                bond_interest: tiny,
                preferred_dividends: nn_usd(0),
                cash_common_dividends: nn_usd(0),
                stock_dividends_nominal: nn_usd(0),
            }],
        };
        let audit = LongRangeCapitalProductivityAudit::try_new(&input).expect("BigInt fallback");
        assert_eq!(audit.era_count(), 1);
        assert_eq!(audit.total_years(), 10);
        assert!(!audit.capital_productivity_eroded());
    }

    #[test]
    fn independent_expected_values_with_fractional_scales_and_trailing_zeros() {
        let dec_nn = |s: &str| {
            NonNegativeMoney::try_from(Money::new(
                Decimal::from_str_exact(s).unwrap(),
                Currency::USD,
            ))
            .unwrap()
        };
        let dec = |s: &str| Money::new(Decimal::from_str_exact(s).unwrap(), Currency::USD);
        let input = LongRangeCapitalProductivityInput {
            initial_total_capital: dec_nn("100.00"),
            initial_common_equity: dec_nn("50.00"),
            eras: vec![
                CapitalEraSpec {
                    years: 2,
                    ending_total_capital: dec_nn("150.0"),
                    ending_common_equity: dec_nn("75.0"),
                    net_earnings: dec("50.00"),
                    bond_interest: dec_nn("10.00"),
                    preferred_dividends: dec_nn("5.00"),
                    cash_common_dividends: dec_nn("10.00"),
                    stock_dividends_nominal: dec_nn("25.00"),
                },
                CapitalEraSpec {
                    years: 2,
                    ending_total_capital: dec_nn("250.00"),
                    ending_common_equity: dec_nn("125.00"),
                    net_earnings: dec("40.00"),
                    bond_interest: dec_nn("10.00"),
                    preferred_dividends: dec_nn("5.00"),
                    cash_common_dividends: dec_nn("15.00"),
                    stock_dividends_nominal: dec_nn("0.00"),
                },
            ],
        };
        let audit = LongRangeCapitalProductivityAudit::try_new(&input).expect("valid fractional");
        // Era 0: avg_cap = 125, annual_earn = 25 => roc = 25/125 = 1/5.
        // Era 1: avg_cap = 200, annual_earn = 20 => roc = 20/200 = 1/10.
        // Incremental: (20 - 25) / (200 - 125) = -5/75 = -1/15.
        // Weighted avg cap: (2*125 + 2*200)/4 = 325/2.
        // Full-span earned_on_avg_capital: 90 / (4 * 325/2) = 9/65.
        assert_eq!(audit.first_era_return_on_capital_ratio_string(), "1/5");
        assert_eq!(audit.final_era_return_on_capital_ratio_string(), "1/10");
        assert_eq!(
            audit
                .incremental_return_on_added_capital_ratio_string()
                .as_deref(),
            Some("-1/15")
        );
        assert_eq!(audit.weighted_avg_total_capital_ratio_string(), "325/2");
        assert_eq!(audit.earned_on_avg_capital_ratio_string(), "9/65");
        assert!(audit.capital_productivity_eroded());
        assert!(audit.reinvestment_earnings_destructive());
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            init_cap in 1u64..100_000,
            init_eq_pct in 0u64..=100,
            e0_years in 1u64..=15,
            e0_cap in 1u64..100_000,
            e0_eq_pct in 1u64..=100,
            e0_earn in -50_000i64..50_000,
            e0_int in 0u64..10_000,
            e0_pfd in 0u64..10_000,
            e0_div in 0u64..10_000,
            e1_years in 1u64..=15,
            e1_cap in 1u64..100_000,
            e1_eq_pct in 1u64..=100,
            e1_earn in -50_000i64..50_000,
            e1_int in 0u64..10_000,
            e1_pfd in 0u64..10_000,
            e1_div in 0u64..10_000,
            e1_sdiv in 0u64..10_000,
        ) {
            let init_eq = (init_cap * init_eq_pct) / 100;
            let e0_eq = ((e0_cap * e0_eq_pct) / 100).max(1).min(e0_cap);
            let e1_eq = ((e1_cap * e1_eq_pct) / 100).max(1).min(e1_cap);
            let input = LongRangeCapitalProductivityInput {
                initial_total_capital: nn_usd(init_cap),
                initial_common_equity: nn_usd(init_eq),
                eras: vec![
                    CapitalEraSpec {
                        years: e0_years,
                        ending_total_capital: nn_usd(e0_cap),
                        ending_common_equity: nn_usd(e0_eq),
                        net_earnings: usd(e0_earn),
                        bond_interest: nn_usd(e0_int),
                        preferred_dividends: nn_usd(e0_pfd),
                        cash_common_dividends: nn_usd(e0_div),
                        stock_dividends_nominal: nn_usd(0),
                    },
                    CapitalEraSpec {
                        years: e1_years,
                        ending_total_capital: nn_usd(e1_cap),
                        ending_common_equity: nn_usd(e1_eq),
                        net_earnings: usd(e1_earn),
                        bond_interest: nn_usd(e1_int),
                        preferred_dividends: nn_usd(e1_pfd),
                        cash_common_dividends: nn_usd(e1_div),
                        stock_dividends_nominal: nn_usd(e1_sdiv),
                    },
                ],
            };
            let fast = LongRangeCapitalProductivityAudit::try_new(&input).unwrap();
            let slow = LongRangeCapitalProductivityAudit::evaluate_bigint_fallback(
                Currency::USD,
                input.initial_total_capital.amount(),
                input.initial_common_equity.amount(),
                0,
                &input.eras,
            ).unwrap();
            prop_assert_eq!(fast, slow);
        }
    }
}
