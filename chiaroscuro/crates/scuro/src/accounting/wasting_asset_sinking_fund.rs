//! Sinking-fund sufficiency for senior issues backed by wasting assets or
//! expiring leases (Graham and Dodd, *Security Analysis*, Ch. 19-20, pp.
//! 249-251: Iron Steamboat Co. General 4s due 1932, Federal Mining & Smelting
//! Co. Preferred, and Tobacco Products Corp. 6.5s due 2022).

use std::fmt;

use num_bigint::BigInt;
use num_traits::Zero as _;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::wasting_asset_sinking_fund::{
    KernelWastingSinkingFundAudit, KernelWastingSinkingFundInput, KernelWastingSinkingFundPeriod,
    MAX_WASTING_SF_PERIODS as KERNEL_MAX_WASTING_SF_PERIODS, WastingSinkingFundKernelError,
    evaluate_wasting_asset_sinking_fund,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::decimal_to_scaled_u128;
use crate::{Currency, Money, NonNegativeMoney};

/// Maximum number of reporting periods admitted in one wasting-asset
/// sinking-fund sufficiency audit.
pub const MAX_WASTING_SF_PERIODS: usize = KERNEL_MAX_WASTING_SF_PERIODS;

fn deserialize_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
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
    NonNegativeMoney::try_from(Money::new(raw.amount, raw.currency)).map_err(D::Error::custom)
}

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<WastingAssetSinkingFundPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedPeriodsVisitor;

    impl<'de> Visitor<'de> for BoundedPeriodsVisitor {
        type Value = Vec<WastingAssetSinkingFundPeriodSpec>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of at most {MAX_WASTING_SF_PERIODS} wasting-asset sinking-fund periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let cap = seq.size_hint().unwrap_or(0).min(MAX_WASTING_SF_PERIODS);
            let mut items = Vec::with_capacity(cap);
            while let Some(item) = seq.next_element::<WastingAssetSinkingFundPeriodSpec>()? {
                if items.len() == MAX_WASTING_SF_PERIODS {
                    return Err(A::Error::custom(format!(
                        "wasting-asset sinking-fund audit accepts at most {MAX_WASTING_SF_PERIODS} periods"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(BoundedPeriodsVisitor)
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

fn kernel_rat_u128_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn scaled_kernel_rat_u128_to_exact(value: RationalU128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

/// One period of wasting-asset decay, senior sinking-fund retirement, and
/// junior common dividend distribution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WastingAssetSinkingFundPeriodSpec {
    /// Physical depletion, vessel depreciation, or lease-value exhaustion.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub depletion_or_decay: NonNegativeMoney,
    /// Senior principal retired at par through the sinking fund.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub scheduled_sinking_fund_retirement: NonNegativeMoney,
    /// Cash dividends paid to junior common stockholders.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub common_dividends_paid: NonNegativeMoney,
    /// Operating cash earnings available after senior interest/preferred dividends.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub net_cash_available: NonNegativeMoney,
}

/// Input specification for a Ch. 19-20 wasting-asset sinking-fund audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WastingAssetSinkingFundInput {
    /// Opening principal (or liquidation par) of the senior issue (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_principal_opening: NonNegativeMoney,
    /// Opening value of the wasting asset or expiring lease.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub asset_opening_value: NonNegativeMoney,
    /// Expected terminal salvage value at asset expiration (`<= asset_opening_value`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub terminal_salvage_value: NonNegativeMoney,
    /// Total remaining useful life in periods (`>= periods.len()`).
    pub total_useful_life_periods: u64,
    /// Multi-period decay, retirement, and common-dividend schedule (`1..=MAX_WASTING_SF_PERIODS`).
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<WastingAssetSinkingFundPeriodSpec>,
}

/// Typed validation errors for [`WastingAssetSinkingFundAudit`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidWastingAssetSinkingFundAudit {
    /// Monetary amounts used inconsistent currencies.
    CurrencyMismatch {
        /// Currency established by `senior_principal_opening`.
        expected: Currency,
        /// Conflicting currency encountered on another field.
        actual: Currency,
    },
    /// Opening senior principal was zero.
    ZeroOpeningSeniorPrincipal,
    /// No periods were supplied.
    EmptyPeriods,
    /// More than [`MAX_WASTING_SF_PERIODS`] periods were supplied.
    TooManyPeriods {
        /// Maximum supported period count.
        max: usize,
        /// Supplied period count.
        actual: usize,
    },
    /// Terminal salvage value exceeded opening asset value.
    SalvageExceedsOpeningAsset,
    /// Evaluated period count exceeded total useful life.
    PeriodsExceedUsefulLife {
        /// Total useful life in periods.
        useful_life: u64,
        /// Supplied period count.
        actual: usize,
    },
    /// Cumulative decay exceeded `asset_opening_value - terminal_salvage_value`.
    AssetOverDepleted(usize),
    /// Cumulative sinking-fund retirement exceeded `senior_principal_opening`.
    PrincipalOverRetired(usize),
}

impl fmt::Display for InvalidWastingAssetSinkingFundAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroOpeningSeniorPrincipal => {
                write!(f, "opening senior principal must be strictly positive")
            }
            Self::EmptyPeriods => {
                write!(
                    f,
                    "wasting-asset sinking-fund audit requires at least one period"
                )
            }
            Self::TooManyPeriods { max, actual } => {
                write!(
                    f,
                    "wasting-asset sinking-fund audit accepts at most {max} periods, got {actual}"
                )
            }
            Self::SalvageExceedsOpeningAsset => {
                write!(
                    f,
                    "terminal salvage value cannot exceed opening asset value"
                )
            }
            Self::PeriodsExceedUsefulLife {
                useful_life,
                actual,
            } => {
                write!(
                    f,
                    "evaluated period count {actual} exceeds total useful life {useful_life}"
                )
            }
            Self::AssetOverDepleted(idx) => {
                write!(
                    f,
                    "period {idx} reduces the asset value below terminal salvage"
                )
            }
            Self::PrincipalOverRetired(idx) => {
                write!(
                    f,
                    "period {idx} retires more senior principal than opening principal"
                )
            }
        }
    }
}

impl std::error::Error for InvalidWastingAssetSinkingFundAudit {}

/// Verified Ch. 19-20 wasting-asset / expiring-lease sinking-fund audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WastingAssetSinkingFundAudit {
    currency: Currency,
    period_count: usize,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_wasting_decay: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_decay: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_asset_value: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_sinking_fund_retirement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_senior_principal: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_common_dividends: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_cash_available: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    unprotected_principal_at_salvage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_principal_deficiency_vs_salvage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_principal_deficiency_vs_asset: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    ending_asset_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    terminal_salvage_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    required_average_annual_sinking_fund: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_average_sinking_fund: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    sinking_fund_pace_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    divertible_common_dividends_for_retirement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    pro_forma_ending_principal_if_dividends_redirected: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_cash_shortfall: ExactRational,
    senior_undercollateralized_at_end: bool,
    sinking_fund_behind_expiration_pace: bool,
    iron_steamboat_full_retirement_forgone: bool,
    federal_mining_premature_common_dividend_detected: bool,
}

impl WastingAssetSinkingFundAudit {
    /// Evaluates a Ch. 19-20 wasting-asset / expiring-lease sinking-fund audit
    /// using the verified `scuro-kernel` fast path with an exact `BigInt` fallback.
    ///
    /// # Errors
    /// Returns [`InvalidWastingAssetSinkingFundAudit`] on currency mismatch,
    /// zero opening senior principal, empty or oversized period schedules,
    /// salvage exceeding opening asset value, period count exceeding useful
    /// life, asset over-depletion, or senior principal over-retirement.
    pub fn try_new(
        input: &WastingAssetSinkingFundInput,
    ) -> Result<Self, InvalidWastingAssetSinkingFundAudit> {
        let currency = input.senior_principal_opening.currency();
        for actual in [
            input.asset_opening_value.currency(),
            input.terminal_salvage_value.currency(),
        ] {
            if actual != currency {
                return Err(InvalidWastingAssetSinkingFundAudit::CurrencyMismatch {
                    expected: currency,
                    actual,
                });
            }
        }
        if input.senior_principal_opening.amount().is_zero() {
            return Err(InvalidWastingAssetSinkingFundAudit::ZeroOpeningSeniorPrincipal);
        }
        if input.periods.is_empty() {
            return Err(InvalidWastingAssetSinkingFundAudit::EmptyPeriods);
        }
        if input.periods.len() > MAX_WASTING_SF_PERIODS {
            return Err(InvalidWastingAssetSinkingFundAudit::TooManyPeriods {
                max: MAX_WASTING_SF_PERIODS,
                actual: input.periods.len(),
            });
        }
        for p in &input.periods {
            for actual in [
                p.depletion_or_decay.currency(),
                p.scheduled_sinking_fund_retirement.currency(),
                p.common_dividends_paid.currency(),
                p.net_cash_available.currency(),
            ] {
                if actual != currency {
                    return Err(InvalidWastingAssetSinkingFundAudit::CurrencyMismatch {
                        expected: currency,
                        actual,
                    });
                }
            }
        }

        let principal_dec = canonical_decimal(input.senior_principal_opening.amount());
        let asset_dec = canonical_decimal(input.asset_opening_value.amount());
        let salv_dec = canonical_decimal(input.terminal_salvage_value.amount());
        let mut m_scale = principal_dec
            .scale()
            .max(asset_dec.scale())
            .max(salv_dec.scale());
        for p in &input.periods {
            m_scale = m_scale
                .max(canonical_decimal(p.depletion_or_decay.amount()).scale())
                .max(canonical_decimal(p.scheduled_sinking_fund_retirement.amount()).scale())
                .max(canonical_decimal(p.common_dividends_paid.amount()).scale())
                .max(canonical_decimal(p.net_cash_available.amount()).scale());
        }

        if let Some(audit) = Self::try_kernel_fast_path(
            currency,
            principal_dec,
            asset_dec,
            salv_dec,
            input.total_useful_life_periods,
            m_scale,
            &input.periods,
        )? {
            return Ok(audit);
        }

        Self::evaluate_bigint_fallback(
            currency,
            principal_dec,
            asset_dec,
            salv_dec,
            input.total_useful_life_periods,
            m_scale,
            &input.periods,
        )
    }

    fn try_kernel_fast_path(
        currency: Currency,
        principal_dec: Decimal,
        asset_dec: Decimal,
        salv_dec: Decimal,
        total_useful_life_periods: u64,
        m_scale: u32,
        periods: &[WastingAssetSinkingFundPeriodSpec],
    ) -> Result<Option<Self>, InvalidWastingAssetSinkingFundAudit> {
        let Some(open_principal) = decimal_to_scaled_u128(principal_dec, m_scale) else {
            return Ok(None);
        };
        let Some(open_asset) = decimal_to_scaled_u128(asset_dec, m_scale) else {
            return Ok(None);
        };
        let Some(salv) = decimal_to_scaled_u128(salv_dec, m_scale) else {
            return Ok(None);
        };

        let mut kernel_periods = Vec::with_capacity(periods.len());
        for p in periods {
            let Some(decay) =
                decimal_to_scaled_u128(canonical_decimal(p.depletion_or_decay.amount()), m_scale)
            else {
                return Ok(None);
            };
            let Some(ret) = decimal_to_scaled_u128(
                canonical_decimal(p.scheduled_sinking_fund_retirement.amount()),
                m_scale,
            ) else {
                return Ok(None);
            };
            let Some(common) = decimal_to_scaled_u128(
                canonical_decimal(p.common_dividends_paid.amount()),
                m_scale,
            ) else {
                return Ok(None);
            };
            let Some(cash) =
                decimal_to_scaled_u128(canonical_decimal(p.net_cash_available.amount()), m_scale)
            else {
                return Ok(None);
            };
            kernel_periods.push(KernelWastingSinkingFundPeriod {
                depletion_or_decay: decay,
                scheduled_sinking_fund_retirement: ret,
                common_dividends_paid: common,
                net_cash_available: cash,
            });
        }

        let kernel_input = KernelWastingSinkingFundInput {
            senior_principal_opening: open_principal,
            asset_opening_value: open_asset,
            terminal_salvage_value: salv,
            total_useful_life_periods: u128::from(total_useful_life_periods),
        };

        match evaluate_wasting_asset_sinking_fund(kernel_input, &kernel_periods) {
            Ok(out) => Ok(Some(Self::from_kernel_output(currency, &out, m_scale))),
            Err(WastingSinkingFundKernelError::ZeroOpeningSeniorPrincipal) => {
                Err(InvalidWastingAssetSinkingFundAudit::ZeroOpeningSeniorPrincipal)
            }
            Err(WastingSinkingFundKernelError::EmptyPeriods) => {
                Err(InvalidWastingAssetSinkingFundAudit::EmptyPeriods)
            }
            Err(WastingSinkingFundKernelError::TooManyPeriods) => {
                Err(InvalidWastingAssetSinkingFundAudit::TooManyPeriods {
                    max: MAX_WASTING_SF_PERIODS,
                    actual: periods.len(),
                })
            }
            Err(WastingSinkingFundKernelError::SalvageExceedsOpeningAsset) => {
                Err(InvalidWastingAssetSinkingFundAudit::SalvageExceedsOpeningAsset)
            }
            Err(WastingSinkingFundKernelError::PeriodsExceedUsefulLife) => Err(
                InvalidWastingAssetSinkingFundAudit::PeriodsExceedUsefulLife {
                    useful_life: total_useful_life_periods,
                    actual: periods.len(),
                },
            ),
            Err(WastingSinkingFundKernelError::AssetOverDepleted(idx)) => {
                Err(InvalidWastingAssetSinkingFundAudit::AssetOverDepleted(idx))
            }
            Err(WastingSinkingFundKernelError::PrincipalOverRetired(idx)) => Err(
                InvalidWastingAssetSinkingFundAudit::PrincipalOverRetired(idx),
            ),
            Err(WastingSinkingFundKernelError::Overflow) => Ok(None),
        }
    }

    fn from_kernel_output(
        currency: Currency,
        out: &KernelWastingSinkingFundAudit,
        m_scale: u32,
    ) -> Self {
        Self {
            currency,
            period_count: out.period_count,
            total_wasting_decay: scaled_u128_to_exact(out.total_wasting_decay, m_scale),
            cumulative_decay: scaled_u128_to_exact(out.cumulative_decay, m_scale),
            ending_asset_value: scaled_u128_to_exact(out.ending_asset_value, m_scale),
            cumulative_sinking_fund_retirement: scaled_u128_to_exact(
                out.cumulative_sinking_fund_retirement,
                m_scale,
            ),
            ending_senior_principal: scaled_u128_to_exact(out.ending_senior_principal, m_scale),
            cumulative_common_dividends: scaled_u128_to_exact(
                out.cumulative_common_dividends,
                m_scale,
            ),
            cumulative_cash_available: scaled_u128_to_exact(out.cumulative_cash_available, m_scale),
            unprotected_principal_at_salvage: scaled_u128_to_exact(
                out.unprotected_principal_at_salvage,
                m_scale,
            ),
            ending_principal_deficiency_vs_salvage: scaled_u128_to_exact(
                out.ending_principal_deficiency_vs_salvage,
                m_scale,
            ),
            ending_principal_deficiency_vs_asset: scaled_u128_to_exact(
                out.ending_principal_deficiency_vs_asset,
                m_scale,
            ),
            ending_asset_coverage: out.ending_asset_coverage.map(kernel_rat_u128_to_exact),
            terminal_salvage_coverage: out.terminal_salvage_coverage.map(kernel_rat_u128_to_exact),
            required_average_annual_sinking_fund: scaled_kernel_rat_u128_to_exact(
                out.required_average_annual_sinking_fund,
                m_scale,
            ),
            actual_average_sinking_fund: scaled_kernel_rat_u128_to_exact(
                out.actual_average_sinking_fund,
                m_scale,
            ),
            sinking_fund_pace_ratio: out.sinking_fund_pace_ratio.map(kernel_rat_u128_to_exact),
            divertible_common_dividends_for_retirement: scaled_u128_to_exact(
                out.divertible_common_dividends_for_retirement,
                m_scale,
            ),
            pro_forma_ending_principal_if_dividends_redirected: scaled_u128_to_exact(
                out.pro_forma_ending_principal_if_dividends_redirected,
                m_scale,
            ),
            cumulative_cash_shortfall: scaled_u128_to_exact(out.cumulative_cash_shortfall, m_scale),
            senior_undercollateralized_at_end: out.senior_undercollateralized_at_end,
            sinking_fund_behind_expiration_pace: out.sinking_fund_behind_expiration_pace,
            iron_steamboat_full_retirement_forgone: out.iron_steamboat_full_retirement_forgone,
            federal_mining_premature_common_dividend_detected: out
                .federal_mining_premature_common_dividend_detected,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn evaluate_bigint_fallback(
        currency: Currency,
        principal_dec: Decimal,
        asset_dec: Decimal,
        salv_dec: Decimal,
        total_useful_life_periods: u64,
        m_scale: u32,
        periods: &[WastingAssetSinkingFundPeriodSpec],
    ) -> Result<Self, InvalidWastingAssetSinkingFundAudit> {
        let open_principal = decimal_to_bigint_scaled(principal_dec, m_scale);
        let open_asset = decimal_to_bigint_scaled(asset_dec, m_scale);
        let salv = decimal_to_bigint_scaled(salv_dec, m_scale);
        if salv > open_asset {
            return Err(InvalidWastingAssetSinkingFundAudit::SalvageExceedsOpeningAsset);
        }
        if u128::from(total_useful_life_periods) < periods.len() as u128 {
            return Err(
                InvalidWastingAssetSinkingFundAudit::PeriodsExceedUsefulLife {
                    useful_life: total_useful_life_periods,
                    actual: periods.len(),
                },
            );
        }

        let total_wasting_decay = &open_asset - &salv;
        let mut cum_decay = BigInt::zero();
        let mut cum_ret = BigInt::zero();
        let mut cum_common = BigInt::zero();
        let mut cum_cash = BigInt::zero();
        let mut premature_common_div = false;

        for (idx, p) in periods.iter().enumerate() {
            let decay = decimal_to_bigint_scaled(p.depletion_or_decay.amount(), m_scale);
            let ret =
                decimal_to_bigint_scaled(p.scheduled_sinking_fund_retirement.amount(), m_scale);
            let common = decimal_to_bigint_scaled(p.common_dividends_paid.amount(), m_scale);
            let cash = decimal_to_bigint_scaled(p.net_cash_available.amount(), m_scale);

            cum_decay += decay;
            if cum_decay > total_wasting_decay {
                return Err(InvalidWastingAssetSinkingFundAudit::AssetOverDepleted(idx));
            }
            cum_ret += ret;
            if cum_ret > open_principal {
                return Err(InvalidWastingAssetSinkingFundAudit::PrincipalOverRetired(
                    idx,
                ));
            }
            let remaining_after_period = &open_principal - &cum_ret;
            if remaining_after_period > salv && !common.is_zero() {
                premature_common_div = true;
            }
            cum_common += common;
            cum_cash += cash;
        }

        let m_den = pow10_bigint(m_scale);
        let ending_asset = &open_asset - &cum_decay;
        let ending_principal = &open_principal - &cum_ret;
        let unprotected = if open_principal > salv {
            &open_principal - &salv
        } else {
            BigInt::zero()
        };
        let def_salvage = if ending_principal > salv {
            &ending_principal - &salv
        } else {
            BigInt::zero()
        };
        let def_asset = if ending_principal > ending_asset {
            &ending_principal - &ending_asset
        } else {
            BigInt::zero()
        };

        let (ending_asset_coverage, terminal_salvage_coverage) = if ending_principal.is_zero() {
            (None, None)
        } else {
            (
                Some(ExactRational::new_reduced(
                    ending_asset.clone(),
                    ending_principal.clone(),
                )),
                Some(ExactRational::new_reduced(salv, ending_principal.clone())),
            )
        };

        let life_bi = BigInt::from(total_useful_life_periods);
        let count_bi = BigInt::from(periods.len());

        let (sinking_fund_pace_ratio, sinking_fund_behind_expiration_pace) =
            if unprotected.is_zero() {
                (None, false)
            } else {
                let pace_num = &cum_ret * &life_bi;
                let pace_den = &unprotected * &count_bi;
                let behind = pace_num < pace_den;
                (Some(ExactRational::new_reduced(pace_num, pace_den)), behind)
            };

        let divertible = if cum_common < def_salvage {
            cum_common.clone()
        } else {
            def_salvage.clone()
        };
        let pro_forma = if cum_common < ending_principal {
            &ending_principal - &cum_common
        } else {
            BigInt::zero()
        };
        let outflow = &cum_ret + &cum_common;
        let shortfall = if outflow > cum_cash {
            &outflow - &cum_cash
        } else {
            BigInt::zero()
        };

        let senior_undercollateralized_at_end = ending_asset < ending_principal;
        let iron_steamboat_full_retirement_forgone =
            !ending_principal.is_zero() && cum_common >= ending_principal;

        Ok(Self {
            currency,
            period_count: periods.len(),
            total_wasting_decay: ExactRational::new_reduced(total_wasting_decay, m_den.clone()),
            cumulative_decay: ExactRational::new_reduced(cum_decay, m_den.clone()),
            ending_asset_value: ExactRational::new_reduced(ending_asset, m_den.clone()),
            cumulative_sinking_fund_retirement: ExactRational::new_reduced(
                cum_ret.clone(),
                m_den.clone(),
            ),
            ending_senior_principal: ExactRational::new_reduced(ending_principal, m_den.clone()),
            cumulative_common_dividends: ExactRational::new_reduced(cum_common, m_den.clone()),
            cumulative_cash_available: ExactRational::new_reduced(cum_cash, m_den.clone()),
            unprotected_principal_at_salvage: ExactRational::new_reduced(
                unprotected.clone(),
                m_den.clone(),
            ),
            ending_principal_deficiency_vs_salvage: ExactRational::new_reduced(
                def_salvage,
                m_den.clone(),
            ),
            ending_principal_deficiency_vs_asset: ExactRational::new_reduced(
                def_asset,
                m_den.clone(),
            ),
            ending_asset_coverage,
            terminal_salvage_coverage,
            required_average_annual_sinking_fund: ExactRational::new_reduced(
                unprotected,
                &life_bi * &m_den,
            ),
            actual_average_sinking_fund: ExactRational::new_reduced(cum_ret, &count_bi * &m_den),
            sinking_fund_pace_ratio,
            divertible_common_dividends_for_retirement: ExactRational::new_reduced(
                divertible,
                m_den.clone(),
            ),
            pro_forma_ending_principal_if_dividends_redirected: ExactRational::new_reduced(
                pro_forma,
                m_den.clone(),
            ),
            cumulative_cash_shortfall: ExactRational::new_reduced(shortfall, m_den),
            senior_undercollateralized_at_end,
            sinking_fund_behind_expiration_pace,
            iron_steamboat_full_retirement_forgone,
            federal_mining_premature_common_dividend_detected: premature_common_div,
        })
    }

    /// Reporting currency shared by all monetary inputs and outputs.
    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    /// Number of periods evaluated.
    #[must_use]
    pub const fn period_count(&self) -> usize {
        self.period_count
    }

    /// Total wasting decay over the full useful life as a reduced ratio string.
    #[must_use]
    pub fn total_wasting_decay_ratio_string(&self) -> String {
        self.total_wasting_decay.to_ratio_string()
    }

    /// Cumulative asset decay incurred across evaluated periods as a reduced ratio string.
    #[must_use]
    pub fn cumulative_decay_ratio_string(&self) -> String {
        self.cumulative_decay.to_ratio_string()
    }

    /// Remaining asset value at the end of the evaluated periods as a reduced ratio string.
    #[must_use]
    pub fn ending_asset_value_ratio_string(&self) -> String {
        self.ending_asset_value.to_ratio_string()
    }

    /// Cumulative senior principal retired via sinking fund as a reduced ratio string.
    #[must_use]
    pub fn cumulative_sinking_fund_retirement_ratio_string(&self) -> String {
        self.cumulative_sinking_fund_retirement.to_ratio_string()
    }

    /// Remaining senior principal at the end of the evaluated periods.
    #[must_use]
    pub fn ending_senior_principal_ratio_string(&self) -> String {
        self.ending_senior_principal.to_ratio_string()
    }

    /// Cumulative junior common dividends paid as a reduced ratio string.
    #[must_use]
    pub fn cumulative_common_dividends_ratio_string(&self) -> String {
        self.cumulative_common_dividends.to_ratio_string()
    }

    /// Cumulative operating cash available as a reduced ratio string.
    #[must_use]
    pub fn cumulative_cash_available_ratio_string(&self) -> String {
        self.cumulative_cash_available.to_ratio_string()
    }

    /// Opening senior principal above terminal salvage value as a reduced ratio string.
    #[must_use]
    pub fn unprotected_principal_at_salvage_ratio_string(&self) -> String {
        self.unprotected_principal_at_salvage.to_ratio_string()
    }

    /// Ending senior principal still exposed above terminal salvage.
    #[must_use]
    pub fn ending_principal_deficiency_vs_salvage_ratio_string(&self) -> String {
        self.ending_principal_deficiency_vs_salvage
            .to_ratio_string()
    }

    /// Ending senior principal uncovered by remaining asset value.
    #[must_use]
    pub fn ending_principal_deficiency_vs_asset_ratio_string(&self) -> String {
        self.ending_principal_deficiency_vs_asset.to_ratio_string()
    }

    /// Ending asset coverage of remaining senior principal (`None` iff retired).
    #[must_use]
    pub fn ending_asset_coverage_ratio_string(&self) -> Option<String> {
        self.ending_asset_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Terminal salvage coverage of remaining senior principal (`None` iff retired).
    #[must_use]
    pub fn terminal_salvage_coverage_ratio_string(&self) -> Option<String> {
        self.terminal_salvage_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Required average per-period sinking-fund retirement over the full life.
    #[must_use]
    pub fn required_average_annual_sinking_fund_ratio_string(&self) -> String {
        self.required_average_annual_sinking_fund.to_ratio_string()
    }

    /// Actual average per-period sinking-fund retirement.
    #[must_use]
    pub fn actual_average_sinking_fund_ratio_string(&self) -> String {
        self.actual_average_sinking_fund.to_ratio_string()
    }

    /// Actual-to-required sinking-fund pace ratio (`None` iff salvage covers opening principal).
    #[must_use]
    pub fn sinking_fund_pace_ratio_string(&self) -> Option<String> {
        self.sinking_fund_pace_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Portion of remaining salvage deficiency eliminable by redirecting common dividends.
    #[must_use]
    pub fn divertible_common_dividends_for_retirement_ratio_string(&self) -> String {
        self.divertible_common_dividends_for_retirement
            .to_ratio_string()
    }

    /// Pro-forma ending principal if cumulative common dividends had retired senior debt.
    #[must_use]
    pub fn pro_forma_ending_principal_if_dividends_redirected_ratio_string(&self) -> String {
        self.pro_forma_ending_principal_if_dividends_redirected
            .to_ratio_string()
    }

    /// Cumulative cash shortfall where retirements plus common dividends exceeded cash available.
    #[must_use]
    pub fn cumulative_cash_shortfall_ratio_string(&self) -> String {
        self.cumulative_cash_shortfall.to_ratio_string()
    }

    /// True iff `ending_asset_value < ending_senior_principal`.
    #[must_use]
    pub const fn senior_undercollateralized_at_end(&self) -> bool {
        self.senior_undercollateralized_at_end
    }

    /// True iff sinking-fund pace trails full-life expiration pace.
    #[must_use]
    pub const fn sinking_fund_behind_expiration_pace(&self) -> bool {
        self.sinking_fund_behind_expiration_pace
    }

    /// True iff positive remaining senior principal could have been retired in
    /// full out of cumulative junior common dividends alone (Iron Steamboat verdict).
    #[must_use]
    pub const fn iron_steamboat_full_retirement_forgone(&self) -> bool {
        self.iron_steamboat_full_retirement_forgone
    }

    /// True iff any period paid junior common dividends while post-retirement
    /// senior principal in that period still exceeded terminal salvage
    /// (Federal Mining & Smelting criterion).
    #[must_use]
    pub const fn federal_mining_premature_common_dividend_detected(&self) -> bool {
        self.federal_mining_premature_common_dividend_detected
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn nn_usd(n: u64) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(Decimal::from(n), Currency::USD)).unwrap()
    }

    #[test]
    fn iron_steamboat_and_federal_mining_exhibits() {
        let input = WastingAssetSinkingFundInput {
            senior_principal_opening: nn_usd(500_000),
            asset_opening_value: nn_usd(600_000),
            terminal_salvage_value: nn_usd(15_050),
            total_useful_life_periods: 1,
            periods: vec![WastingAssetSinkingFundPeriodSpec {
                depletion_or_decay: nn_usd(584_950),
                scheduled_sinking_fund_retirement: nn_usd(0),
                common_dividends_paid: nn_usd(700_000),
                net_cash_available: nn_usd(700_000),
            }],
        };

        let audit = WastingAssetSinkingFundAudit::try_new(&input).expect("Iron Steamboat valid");
        assert_eq!(audit.currency(), Currency::USD);
        assert!(audit.senior_undercollateralized_at_end());
        assert!(audit.sinking_fund_behind_expiration_pace());
        assert!(audit.iron_steamboat_full_retirement_forgone());
        assert!(audit.federal_mining_premature_common_dividend_detected());
        assert_eq!(
            audit.pro_forma_ending_principal_if_dividends_redirected_ratio_string(),
            "0"
        );

        let fallback = WastingAssetSinkingFundAudit::evaluate_bigint_fallback(
            Currency::USD,
            input.senior_principal_opening.amount(),
            input.asset_opening_value.amount(),
            input.terminal_salvage_value.amount(),
            input.total_useful_life_periods,
            0,
            &input.periods,
        )
        .expect("fallback matches");
        assert_eq!(audit, fallback);
    }

    #[test]
    fn json_rejects_oversized_periods_and_lossy_decimal() {
        let mut periods = Vec::with_capacity(MAX_WASTING_SF_PERIODS + 1);
        for _ in 0..=MAX_WASTING_SF_PERIODS {
            periods.push(WastingAssetSinkingFundPeriodSpec {
                depletion_or_decay: nn_usd(1),
                scheduled_sinking_fund_retirement: nn_usd(1),
                common_dividends_paid: nn_usd(0),
                net_cash_available: nn_usd(1),
            });
        }
        let payload = serde_json::json!({
            "senior_principal_opening": { "amount": "100", "currency": "USD" },
            "asset_opening_value": { "amount": "100", "currency": "USD" },
            "terminal_salvage_value": { "amount": "0", "currency": "USD" },
            "total_useful_life_periods": 40,
            "periods": periods,
        });
        assert!(serde_json::from_value::<WastingAssetSinkingFundInput>(payload).is_err());

        let lossy = r#"{"senior_principal_opening":{"amount":"1.00000000000000000000000000001","currency":"USD"},"asset_opening_value":{"amount":"10","currency":"USD"},"terminal_salvage_value":{"amount":"0","currency":"USD"},"total_useful_life_periods":1,"periods":[]}"#;
        assert!(serde_json::from_str::<WastingAssetSinkingFundInput>(lossy).is_err());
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
        let input = WastingAssetSinkingFundInput {
            senior_principal_opening: huge,
            asset_opening_value: huge,
            terminal_salvage_value: nn_usd(0),
            total_useful_life_periods: 10,
            periods: vec![WastingAssetSinkingFundPeriodSpec {
                depletion_or_decay: tiny,
                scheduled_sinking_fund_retirement: tiny,
                common_dividends_paid: tiny,
                net_cash_available: huge,
            }],
        };
        let audit = WastingAssetSinkingFundAudit::try_new(&input).expect("BigInt fallback");
        assert_eq!(audit.period_count(), 1);
        assert!(audit.sinking_fund_behind_expiration_pace());
        assert!(audit.federal_mining_premature_common_dividend_detected());
    }

    #[test]
    fn positive_salvage_non_forgone_later_cure_and_fractional_scales() {
        // Positive salvage: ending principal 100.00, salvage 40.00, dividends 60.00.
        let dec = |s: &str| {
            NonNegativeMoney::try_from(Money::new(
                Decimal::from_str_exact(s).unwrap(),
                Currency::USD,
            ))
            .unwrap()
        };
        let partial = WastingAssetSinkingFundInput {
            senior_principal_opening: dec("100.00"),
            asset_opening_value: dec("100.00"),
            terminal_salvage_value: dec("40.0"),
            total_useful_life_periods: 4,
            periods: vec![WastingAssetSinkingFundPeriodSpec {
                depletion_or_decay: dec("30.00"),
                scheduled_sinking_fund_retirement: dec("0"),
                common_dividends_paid: dec("60.00"),
                net_cash_available: dec("60.0"),
            }],
        };
        let out = WastingAssetSinkingFundAudit::try_new(&partial).expect("valid partial");
        assert_eq!(
            out.ending_principal_deficiency_vs_salvage_ratio_string(),
            "60"
        );
        assert_eq!(
            out.pro_forma_ending_principal_if_dividends_redirected_ratio_string(),
            "40"
        );
        assert_eq!(
            out.required_average_annual_sinking_fund_ratio_string(),
            "15"
        );
        assert_eq!(
            out.ending_asset_coverage_ratio_string().as_deref(),
            Some("7/10")
        );
        assert!(!out.iron_steamboat_full_retirement_forgone());
        assert!(out.federal_mining_premature_common_dividend_detected());

        // Two-period later-cure: period 0 pays common dividend while exposed, period 1 retires 100%.
        let later_cure = WastingAssetSinkingFundInput {
            senior_principal_opening: dec("100.00"),
            asset_opening_value: dec("100.00"),
            terminal_salvage_value: dec("0"),
            total_useful_life_periods: 2,
            periods: vec![
                WastingAssetSinkingFundPeriodSpec {
                    depletion_or_decay: dec("50.0"),
                    scheduled_sinking_fund_retirement: dec("0"),
                    common_dividends_paid: dec("10.50"),
                    net_cash_available: dec("10.50"),
                },
                WastingAssetSinkingFundPeriodSpec {
                    depletion_or_decay: dec("50.0"),
                    scheduled_sinking_fund_retirement: dec("100.00"),
                    common_dividends_paid: dec("0"),
                    net_cash_available: dec("100.00"),
                },
            ],
        };
        let cured = WastingAssetSinkingFundAudit::try_new(&later_cure).expect("later cure");
        assert_eq!(cured.ending_senior_principal_ratio_string(), "0");
        assert!(!cured.iron_steamboat_full_retirement_forgone());
        assert!(cured.federal_mining_premature_common_dividend_detected());
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            open_p in 1u64..100_000,
            open_a in 0u64..100_000,
            salv_pct in 0u64..=100,
            life in 2u64..=20,
            d0_pct in 0u64..=50,
            d1_pct in 0u64..=50,
            r0_pct in 0u64..=50,
            r1_pct in 0u64..=50,
            c0 in 0u64..50_000,
            c1 in 0u64..50_000,
            cash0 in 0u64..100_000,
            cash1 in 0u64..100_000,
        ) {
            let salv = (open_a * salv_pct) / 100;
            let max_decay = open_a - salv;
            let d0 = (max_decay * d0_pct) / 100;
            let d1 = (max_decay * d1_pct) / 100;
            let r0 = (open_p * r0_pct) / 100;
            let r1 = (open_p * r1_pct) / 100;
            let input = WastingAssetSinkingFundInput {
                senior_principal_opening: nn_usd(open_p),
                asset_opening_value: nn_usd(open_a),
                terminal_salvage_value: nn_usd(salv),
                total_useful_life_periods: life,
                periods: vec![
                    WastingAssetSinkingFundPeriodSpec {
                        depletion_or_decay: nn_usd(d0),
                        scheduled_sinking_fund_retirement: nn_usd(r0),
                        common_dividends_paid: nn_usd(c0),
                        net_cash_available: nn_usd(cash0),
                    },
                    WastingAssetSinkingFundPeriodSpec {
                        depletion_or_decay: nn_usd(d1),
                        scheduled_sinking_fund_retirement: nn_usd(r1),
                        common_dividends_paid: nn_usd(c1),
                        net_cash_available: nn_usd(cash1),
                    },
                ],
            };
            let fast = WastingAssetSinkingFundAudit::try_new(&input).unwrap();
            let slow = WastingAssetSinkingFundAudit::evaluate_bigint_fallback(
                Currency::USD,
                input.senior_principal_opening.amount(),
                input.asset_opening_value.amount(),
                input.terminal_salvage_value.amount(),
                input.total_useful_life_periods,
                0,
                &input.periods,
            ).unwrap();
            prop_assert_eq!(fast, slow);
        }
    }
}
