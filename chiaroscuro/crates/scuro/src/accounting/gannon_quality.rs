use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use rust_decimal::Decimal;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{
    CorporateStructureLayer, LeaseAccountingRegime, OperatingCapitalEfficiency,
    OperatingCapitalRegime, RealizationFactor, TangibleAssetFloors, inclusive_period_days,
    is_annual_period_duration,
};
use crate::{Currency, EconomicPeriod, Money, MoneyError, NonNegativeMoney, ShareQuantity};

/// Maximum UTF-8 byte length admitted for exact decimal rate strings.
const MAX_EXACT_DECIMAL_TEXT_BYTES: usize = 64;

/// Deserialize a base-10 decimal string strictly via `Decimal::from_str_exact`
/// with a bounded byte check, rejecting scientific notation and over-precision
/// strings that would silently round.
pub(super) fn deserialize_exact_decimal<'de, D>(deserializer: D) -> Result<Decimal, D::Error>
where
    D: Deserializer<'de>,
{
    let text = Cow::<'de, str>::deserialize(deserializer)?;
    if text.len() > MAX_EXACT_DECIMAL_TEXT_BYTES {
        return Err(D::Error::custom(
            "decimal string exceeds maximum length of 64 bytes",
        ));
    }
    Decimal::from_str_exact(text.as_ref())
        .map_err(|_| D::Error::custom("expected an exact base-10 decimal string"))
}

/// Deserialize a [`RealizationFactor`] using the same 64-byte exact decimal
/// bound as rate fields.
pub(super) fn deserialize_bounded_realization_factor<'de, D>(
    deserializer: D,
) -> Result<RealizationFactor, D::Error>
where
    D: Deserializer<'de>,
{
    let value = deserialize_exact_decimal(deserializer)?;
    RealizationFactor::try_new(value).map_err(D::Error::custom)
}

/// Maximum annual observations admitted in one [`MultiYearCashConversionCycle`].
pub const MAX_CASH_CONVERSION_YEARS: usize = 64;

/// Exact reduced rational number backed by arbitrary-precision signed integers.
///
/// Used internally so medians, true median absolute deviations (MAD), relative
/// dispersion ratios, and weighted sums avoid intermediate `Decimal` rounding
/// or binary floating-point drift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ExactRational {
    num: BigInt,
    den: BigInt,
}

impl ExactRational {
    pub(super) fn from_decimal(value: Decimal) -> Self {
        let num = BigInt::from(value.mantissa());
        let den = pow10_bigint(value.scale());
        Self::new_reduced(num, den)
    }

    pub(super) fn from_decimal_ratio(numerator: Decimal, denominator: Decimal) -> Option<Self> {
        if denominator.is_zero() {
            return None;
        }
        let n_scale = numerator.scale();
        let d_scale = denominator.scale();
        let mut num = BigInt::from(numerator.mantissa());
        let mut den = BigInt::from(denominator.mantissa());
        if d_scale > n_scale {
            num *= pow10_bigint(d_scale - n_scale);
        } else if n_scale > d_scale {
            den *= pow10_bigint(n_scale - d_scale);
        }
        Some(Self::new_reduced(num, den))
    }

    pub(super) fn new_reduced(mut num: BigInt, mut den: BigInt) -> Self {
        debug_assert!(!den.is_zero());
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        if num.is_zero() {
            return Self {
                num,
                den: BigInt::from(1u8),
            };
        }
        let g = num.abs().gcd(&den);
        Self {
            num: num / &g,
            den: den / g,
        }
    }

    pub(super) fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::from(1u8),
        }
    }

    pub(super) fn one() -> Self {
        Self {
            num: BigInt::from(1u8),
            den: BigInt::from(1u8),
        }
    }

    pub(super) fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub(super) fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    pub(super) fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub(super) fn numerator(&self) -> &BigInt {
        &self.num
    }

    pub(super) fn denominator(&self) -> &BigInt {
        &self.den
    }

    pub(super) fn to_ratio_string(&self) -> String {
        if self.den == BigInt::from(1u8) {
            self.num.to_string()
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }

    pub(super) fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    pub(super) fn add(&self, rhs: &Self) -> Self {
        Self::new_reduced(
            &self.num * &rhs.den + &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    pub(super) fn sub(&self, rhs: &Self) -> Self {
        Self::new_reduced(
            &self.num * &rhs.den - &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    pub(super) fn mul(&self, rhs: &Self) -> Self {
        Self::new_reduced(&self.num * &rhs.num, &self.den * &rhs.den)
    }

    pub(super) fn div(&self, rhs: &Self) -> Option<Self> {
        if rhs.num.is_zero() {
            return None;
        }
        Some(Self::new_reduced(
            &self.num * &rhs.den,
            &self.den * &rhs.num,
        ))
    }

    pub(super) fn average(&self, rhs: &Self) -> Self {
        let sum = self.add(rhs);
        Self::new_reduced(sum.num, sum.den * BigInt::from(2u8))
    }

    /// Convert this exact rational to `Decimal` without rounding, returning
    /// `MoneyError::Overflow` if magnitude exceeds `Decimal::MAX` or
    /// `MoneyError::Inexact` if the exact base-10 representation requires
    /// rounding or more than 28 fractional digits.
    pub(super) fn to_exact_decimal(&self, currency: Currency) -> Result<Decimal, MoneyError> {
        if self.num.is_zero() {
            return Ok(Decimal::ZERO);
        }
        let negative = self.num.is_negative();
        let abs_num = self.num.abs();
        let u96_max = BigInt::from((1u128 << 96) - 1);
        let (int_part, int_rem) = abs_num.div_rem(&self.den);
        if int_part > u96_max || (int_part == u96_max && !int_rem.is_zero()) {
            return Err(MoneyError::Overflow { currency });
        }

        let two = BigInt::from(2u8);
        let five = BigInt::from(5u8);
        let one = BigInt::from(1u8);
        let mut rem = self.den.clone();
        let mut twos = 0u32;
        while (&rem % &two).is_zero() {
            rem /= &two;
            twos += 1;
        }
        let mut fives = 0u32;
        while (&rem % &five).is_zero() {
            rem /= &five;
            fives += 1;
        }
        if rem != one {
            return Err(MoneyError::Inexact { currency });
        }
        let scale = twos.max(fives);
        if scale > 28 {
            return Err(MoneyError::Inexact { currency });
        }
        let mut mantissa_big = abs_num;
        if scale > twos {
            mantissa_big *= two.pow(scale - twos);
        }
        if scale > fives {
            mantissa_big *= five.pow(scale - fives);
        }
        if mantissa_big > u96_max {
            return Err(MoneyError::Inexact { currency });
        }
        let mantissa_u128 = mantissa_big
            .to_u128()
            .ok_or(MoneyError::Inexact { currency })?;
        let mantissa =
            i128::try_from(mantissa_u128).map_err(|_| MoneyError::Inexact { currency })?;
        let signed = if negative { -mantissa } else { mantissa };
        Decimal::try_from_i128_with_scale(signed, scale)
            .map(|d| d.normalize())
            .map_err(|_| MoneyError::Inexact { currency })
    }

    /// Round this exact rational to `Decimal` with a single nearest-even
    /// rounding, comparing scale-boundary candidates by exact distance and
    /// returning `None` if true magnitude exceeds `Decimal::MAX`.
    pub(super) fn to_rounded_decimal(&self) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let negative = self.num.is_negative();
        let abs_num = self.num.abs();
        let u96_max = BigInt::from((1u128 << 96) - 1);
        let (int_part, int_rem) = abs_num.div_rem(&self.den);
        if int_part > u96_max || (int_part == u96_max && !int_rem.is_zero()) {
            return None;
        }
        let abs_rat = Self {
            num: abs_num.clone(),
            den: self.den.clone(),
        };
        for scale in (0..=28u32).rev() {
            let scaled = &abs_num * pow10_bigint(scale);
            let (q, r) = scaled.div_rem(&self.den);
            let twice_r = &r << 1usize;
            let round_up = match twice_r.cmp(&self.den) {
                Ordering::Greater => true,
                Ordering::Equal => q.is_odd(),
                Ordering::Less => false,
            };
            let rounded_q = if round_up { q + 1u8 } else { q };
            if rounded_q <= u96_max {
                if scale < 28 {
                    let finer_scale = scale + 1;
                    let c_low_rat = Self::new_reduced(u96_max.clone(), pow10_bigint(finer_scale));
                    let c_high_rat = Self::new_reduced(rounded_q.clone(), pow10_bigint(scale));
                    if abs_rat >= c_low_rat && abs_rat <= c_high_rat {
                        let dist_low = abs_rat.sub(&c_low_rat);
                        let dist_high = c_high_rat.sub(&abs_rat);
                        // Strict `<`: on an exact tie, u96_max is odd while
                        // c_high (7922...34) is even.
                        if dist_low < dist_high {
                            return bigint_to_signed_decimal(&u96_max, finer_scale, negative);
                        }
                    }
                }
                return bigint_to_signed_decimal(&rounded_q, scale, negative);
            }
        }
        None
    }
}

impl Ord for ExactRational {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn bigint_to_signed_decimal(magnitude: &BigInt, scale: u32, negative: bool) -> Option<Decimal> {
    let mantissa_u128 = magnitude.to_u128()?;
    let mantissa = i128::try_from(mantissa_u128).ok()?;
    let signed = if negative { -mantissa } else { mantissa };
    Decimal::try_from_i128_with_scale(signed, scale)
        .ok()
        .map(|d| d.normalize())
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

pub(super) fn exact_median_and_mad(
    values: &[ExactRational],
) -> Option<(ExactRational, ExactRational)> {
    if values.is_empty() {
        return None;
    }
    let mut sorted = values.to_vec();
    sorted.sort();
    let median = median_of_sorted(&sorted);
    let mut abs_devs: Vec<ExactRational> = sorted.iter().map(|v| v.sub(&median).abs()).collect();
    abs_devs.sort();
    let mad = median_of_sorted(&abs_devs);
    Some((median, mad))
}

fn median_of_sorted(sorted: &[ExactRational]) -> ExactRational {
    let mid = sorted.len() / 2;
    if sorted.len() % 2 == 1 {
        sorted[mid].clone()
    } else {
        sorted[mid - 1].average(&sorted[mid])
    }
}

fn non_negative_from_money(value: Money, currency: Currency) -> NonNegativeMoney {
    NonNegativeMoney::try_from(value).unwrap_or_else(|_| NonNegativeMoney::zero(currency))
}

/// Inputs for Geoff Gannon's mechanical Pre-Tax Return on Non-Cash Assets
/// (`PTRONCA = Pre-Tax Income / (Total Assets - Cash & Equivalents)`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PtroncaInput {
    pub total_assets: NonNegativeMoney,
    pub cash_and_equivalents: NonNegativeMoney,
    pub pre_tax_income: Money,
}

/// Validated mechanical `PTRONCA` snapshot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct PtroncaSnapshot {
    currency: Currency,
    total_assets: NonNegativeMoney,
    cash_and_equivalents: NonNegativeMoney,
    non_cash_assets: NonNegativeMoney,
    pre_tax_income: Money,
    ptronca: Option<Decimal>,
}

impl PtroncaSnapshot {
    /// Validate single-currency coherence and `cash_and_equivalents <= total_assets`.
    ///
    /// # Errors
    /// Returns [`InvalidPtronca`] if cash exceeds total assets, currencies
    /// mismatch, or arithmetic overflows.
    pub fn try_new(input: PtroncaInput) -> Result<Self, InvalidPtronca> {
        let currency = input.total_assets.currency();
        let _ = input
            .cash_and_equivalents
            .money()
            .checked_cmp(input.total_assets.money())
            .map_err(MoneyError::from)?;
        let _ = input
            .pre_tax_income
            .checked_cmp(input.total_assets.money())
            .map_err(MoneyError::from)?;
        if input.cash_and_equivalents.amount() > input.total_assets.amount() {
            return Err(InvalidPtronca::CashExceedsTotalAssets {
                cash: input.cash_and_equivalents,
                total_assets: input.total_assets,
            });
        }
        let non_cash_money = input
            .total_assets
            .money()
            .checked_sub(input.cash_and_equivalents.money())?;
        let non_cash_assets = non_negative_from_money(non_cash_money, currency);
        let ptronca = if non_cash_assets.amount().is_zero() {
            None
        } else {
            let ratio = ExactRational::from_decimal_ratio(
                input.pre_tax_income.amount(),
                non_cash_assets.amount(),
            )
            .and_then(|r| r.to_rounded_decimal())
            .ok_or(MoneyError::Overflow { currency })?;
            Some(ratio)
        };
        Ok(Self {
            currency,
            total_assets: input.total_assets,
            cash_and_equivalents: input.cash_and_equivalents,
            non_cash_assets,
            pre_tax_income: input.pre_tax_income,
            ptronca,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn non_cash_assets(&self) -> NonNegativeMoney {
        self.non_cash_assets
    }

    #[must_use]
    pub const fn pre_tax_income(&self) -> Money {
        self.pre_tax_income
    }

    /// Mechanical pre-tax return on non-cash assets (`None` when non-cash
    /// assets are zero).
    #[must_use]
    pub const fn ptronca(&self) -> Option<Decimal> {
        self.ptronca
    }
}

/// Why a [`PtroncaSnapshot`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidPtronca {
    #[error(
        "cash and equivalents ({}) cannot exceed total assets ({})",
        cash.amount(),
        total_assets.amount()
    )]
    CashExceedsTotalAssets {
        cash: NonNegativeMoney,
        total_assets: NonNegativeMoney,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

/// Typed outcome of Geoff Gannon's "Return on Capital Is the Cost of Growth"
/// analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum GrowthFundingOutcome {
    /// Positive recurring EBIT with non-positive net tangible operating assets
    /// (`CustomerFundedFloat`): organic growth requires no retained capital and
    /// leaves 100% of pre-tax operating earnings distributable.
    FreeGrowth {
        net_float_surplus: NonNegativeMoney,
        recurring_ebit: NonNegativeMoney,
    },
    /// Positive recurring EBIT on positive net tangible operating assets:
    /// supporting `target_annual_growth_rate` absorbs `growth / pre_tax_ronta`
    /// of pre-tax earnings.
    PositiveCapitalRequired {
        #[serde(with = "rust_decimal::serde::str")]
        pre_tax_ronta: Decimal,
        /// Units of net tangible operating capital that must be retained to
        /// generate one unit of incremental annual pre-tax EBIT (`NTA / EBIT`).
        #[serde(with = "rust_decimal::serde::str")]
        capital_retained_per_unit_ebit_growth: Decimal,
        /// Share of pre-tax operating earnings absorbed by reinvestment at the
        /// target annual growth rate (`target_growth * NTA / EBIT`).
        #[serde(with = "rust_decimal::serde::str")]
        required_reinvestment_rate: Decimal,
        /// Remaining share of pre-tax earnings available for distribution
        /// (`1 - required_reinvestment_rate`; negative when growth exceeds
        /// unleveraged return on net tangible assets and consumes external capital).
        #[serde(with = "rust_decimal::serde::str")]
        distributable_earnings_share: Decimal,
    },
    /// Non-positive recurring EBIT; reinvestment-rate ratios are undefined.
    UnprofitableOperations { recurring_ebit: Money },
}

/// Validated cost-of-growth profile derived from [`OperatingCapitalEfficiency`]
/// and an explicit caller-supplied non-negative `target_annual_growth_rate`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CostOfGrowthProfile {
    currency: Currency,
    #[serde(with = "rust_decimal::serde::str")]
    target_annual_growth_rate: Decimal,
    self_funded_at_target_growth: bool,
    outcome: GrowthFundingOutcome,
}

impl CostOfGrowthProfile {
    /// Derive the reinvestment burden for growing operating earnings at
    /// `target_annual_growth_rate` (`>= 0`) without assuming a default growth rate.
    ///
    /// # Errors
    /// Returns [`InvalidCostOfGrowth`] if `target_annual_growth_rate` is
    /// negative or exact rational arithmetic overflows `Decimal`.
    pub fn from_operating_capital(
        capital: &OperatingCapitalEfficiency,
        target_annual_growth_rate: Decimal,
    ) -> Result<Self, InvalidCostOfGrowth> {
        if target_annual_growth_rate < Decimal::ZERO {
            return Err(InvalidCostOfGrowth::NegativeGrowthRate);
        }
        let currency = capital.currency();
        let ebit = capital.recurring_ebit();
        let (self_funded_at_target_growth, outcome) = if ebit.amount() <= Decimal::ZERO {
            (
                false,
                GrowthFundingOutcome::UnprofitableOperations {
                    recurring_ebit: ebit,
                },
            )
        } else {
            match capital.regime() {
                OperatingCapitalRegime::CustomerFundedFloat {
                    net_float_surplus, ..
                } => (
                    true,
                    GrowthFundingOutcome::FreeGrowth {
                        net_float_surplus,
                        recurring_ebit: non_negative_from_money(ebit, currency),
                    },
                ),
                OperatingCapitalRegime::PositiveOperatingCapital {
                    net_tangible_operating_assets,
                    pre_tax_ronta,
                } => {
                    let cap_per_ebit_rat = ExactRational::from_decimal_ratio(
                        net_tangible_operating_assets.amount(),
                        ebit.amount(),
                    )
                    .ok_or(MoneyError::Overflow { currency })?;
                    let g_rat = ExactRational::from_decimal(target_annual_growth_rate);
                    let reinv_rat = cap_per_ebit_rat.mul(&g_rat);
                    let dist_rat = ExactRational::one().sub(&reinv_rat);
                    // Decide self-funding from the exact rational comparison
                    // before decimal rounding so sub-1e-28 deficits never
                    // round up to zero and misclassify as self-funded.
                    let is_self_funded = dist_rat >= ExactRational::zero();

                    let capital_retained_per_unit_ebit_growth = cap_per_ebit_rat
                        .to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?;
                    let required_reinvestment_rate = reinv_rat
                        .to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?;
                    let distributable_earnings_share = dist_rat
                        .to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?;
                    (
                        is_self_funded,
                        GrowthFundingOutcome::PositiveCapitalRequired {
                            pre_tax_ronta,
                            capital_retained_per_unit_ebit_growth,
                            required_reinvestment_rate,
                            distributable_earnings_share,
                        },
                    )
                }
            }
        };
        Ok(Self {
            currency,
            target_annual_growth_rate: target_annual_growth_rate.normalize(),
            self_funded_at_target_growth,
            outcome,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn target_annual_growth_rate(&self) -> Decimal {
        self.target_annual_growth_rate
    }

    #[must_use]
    pub const fn outcome(&self) -> GrowthFundingOutcome {
        self.outcome
    }

    /// Whether operating earnings can fund `target_annual_growth_rate` without
    /// external capital, evaluated from exact rational arithmetic prior to
    /// `Decimal` display rounding.
    #[must_use]
    pub const fn is_self_funded_at_target_growth(&self) -> bool {
        self.self_funded_at_target_growth
    }
}

/// Why a [`CostOfGrowthProfile`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCostOfGrowth {
    #[error("target annual growth rate cannot be negative")]
    NegativeGrowthRate,
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

/// Explicit acquisition activity within one annual observation of a
/// [`MultiYearCashConversionCycle`].
///
/// Encoding acquisition occurrence as a closed enum makes contradictory states
/// unrepresentable and ensures stock-funded or zero-tangible-asset acquisitions
/// still suppress organic `ROIIC` attribution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PeriodAcquisitionActivity {
    /// Strictly organic period with no acquisitions.
    None,
    /// One or more acquisitions closed during the period.
    Occurred {
        cash_acquisitions: NonNegativeMoney,
        /// Fair value of equity or other non-cash consideration issued for
        /// acquisitions (included in all-in `ROIIC` capital deployed, excluded
        /// from cash-flow-only all-in FCF).
        non_cash_acquisitions: NonNegativeMoney,
        /// Net tangible operating assets brought onto the balance sheet through
        /// acquisitions during the period (signed to support
        /// negative-working-capital float acquisitions).
        acquired_net_tangible_operating_assets: Money,
    },
}

// Use an empty struct variant `None {}` on the wire enum so serde's
// `deny_unknown_fields` rejects extra fields supplied alongside `kind: "none"`
// (serde's internally tagged unit-variant deserializer otherwise ignores them).
#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum WirePeriodAcquisitionActivity {
    None {},
    Occurred {
        cash_acquisitions: NonNegativeMoney,
        non_cash_acquisitions: NonNegativeMoney,
        acquired_net_tangible_operating_assets: Money,
    },
}

impl Serialize for PeriodAcquisitionActivity {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let wire = match *self {
            Self::None => WirePeriodAcquisitionActivity::None {},
            Self::Occurred {
                cash_acquisitions,
                non_cash_acquisitions,
                acquired_net_tangible_operating_assets,
            } => WirePeriodAcquisitionActivity::Occurred {
                cash_acquisitions,
                non_cash_acquisitions,
                acquired_net_tangible_operating_assets,
            },
        };
        wire.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for PeriodAcquisitionActivity {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        match WirePeriodAcquisitionActivity::deserialize(deserializer)? {
            WirePeriodAcquisitionActivity::None {} => Ok(Self::None),
            WirePeriodAcquisitionActivity::Occurred {
                cash_acquisitions,
                non_cash_acquisitions,
                acquired_net_tangible_operating_assets,
            } => Ok(Self::Occurred {
                cash_acquisitions,
                non_cash_acquisitions,
                acquired_net_tangible_operating_assets,
            }),
        }
    }
}

impl PeriodAcquisitionActivity {
    #[must_use]
    pub fn cash_acquisitions(self, currency: Currency) -> NonNegativeMoney {
        match self {
            Self::None => NonNegativeMoney::zero(currency),
            Self::Occurred {
                cash_acquisitions, ..
            } => cash_acquisitions,
        }
    }

    #[must_use]
    pub fn non_cash_acquisitions(self, currency: Currency) -> NonNegativeMoney {
        match self {
            Self::None => NonNegativeMoney::zero(currency),
            Self::Occurred {
                non_cash_acquisitions,
                ..
            } => non_cash_acquisitions,
        }
    }

    #[must_use]
    pub const fn occurred(self) -> bool {
        matches!(self, Self::Occurred { .. })
    }
}

/// One annual observation in a [`MultiYearCashConversionCycle`].
///
/// Captures Geoff Gannon's "railroad vs. advertising agency" cash conversion,
/// acquisitions-as-`CapEx` discipline, profit persistence, overearning, and
/// share-count cannibalism across multi-year records.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnnualCashConversionObservation {
    pub period: EconomicPeriod,
    pub revenue: NonNegativeMoney,
    pub gross_profit: Money,
    pub recurring_ebit: Money,
    pub net_income: Money,
    pub operating_cash_flow: Money,
    pub capital_expenditures: NonNegativeMoney,
    pub acquisition_activity: PeriodAcquisitionActivity,
    pub depreciation_and_amortization: NonNegativeMoney,
    pub net_tangible_operating_assets: Money,
    pub common_dividends_paid: NonNegativeMoney,
    /// Positive values represent net cash share repurchases; negative values
    /// represent net cash common equity issuance.
    pub net_share_repurchases: Money,
    pub split_adjusted_ending_shares: ShareQuantity,
}

/// Typed multi-year incremental return on capital (`ROIIC`) classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum IncrementalCapitalOutcome {
    /// Positive incremental capital was deployed across the window; `roiic` is
    /// `(ending_ebit - beginning_ebit) / incremental_capital`.
    PositiveCapitalDeployed {
        delta_ebit: Money,
        incremental_capital: NonNegativeMoney,
        #[serde(with = "rust_decimal::serde::str")]
        roiic: Decimal,
    },
    /// Net capital shrunk or remained unchanged over the window (float-funded
    /// growth or asset release), so dividing by incremental capital is invalid.
    CapitalReleasedOrUnchanged {
        delta_ebit: Money,
        incremental_capital: Money,
    },
}

/// Multi-year Geoff Gannon cash-conversion, acquisitions-as-`CapEx`,
/// profit-persistence, overearning, and share-count cannibalism audit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MultiYearCashConversionCycle {
    currency: Currency,
    observations: Vec<AnnualCashConversionObservation>,
    cumulative_revenue: NonNegativeMoney,
    cumulative_recurring_ebit: Money,
    cumulative_net_income: Money,
    cumulative_organic_fcf: Money,
    cumulative_all_in_fcf: Money,
    cumulative_capex: NonNegativeMoney,
    cumulative_cash_acquisitions: NonNegativeMoney,
    cumulative_depreciation: NonNegativeMoney,
    cumulative_capital_returned: Money,
    profitable_ebit_years: usize,
    positive_organic_fcf_years: usize,
    positive_all_in_fcf_years: usize,
    ebit_margin_median: Option<Decimal>,
    ebit_margin_mad: Option<Decimal>,
    ebit_margin_relative_dispersion: Option<Decimal>,
    gross_margin_median: Option<Decimal>,
    gross_margin_mad: Option<Decimal>,
    latest_to_median_ebit_margin: Option<Decimal>,
    organic_roiic: Option<IncrementalCapitalOutcome>,
    all_in_roiic: Option<IncrementalCapitalOutcome>,
    cumulative_share_count_change_ratio: Option<Decimal>,
    share_shrinking_transitions: usize,
    share_shrinking_consistency: Option<Decimal>,
}

impl MultiYearCashConversionCycle {
    /// Validate annual cadence, strict chronology, currency coherence, and
    /// bounded cardinality (`1..=MAX_CASH_CONVERSION_YEARS`), then derive exact
    /// cumulative cash-conversion, persistence, ROIIC, and cannibalism metrics.
    ///
    /// # Errors
    /// Returns [`InvalidCashConversionCycle`] on empty or oversized histories,
    /// non-annual or overlapping periods, currency mismatch, or arithmetic overflow.
    pub fn try_new(
        observations: Vec<AnnualCashConversionObservation>,
    ) -> Result<Self, InvalidCashConversionCycle> {
        if observations.is_empty() {
            return Err(InvalidCashConversionCycle::Empty);
        }
        if observations.len() > MAX_CASH_CONVERSION_YEARS {
            return Err(InvalidCashConversionCycle::TooManyYears {
                limit: MAX_CASH_CONVERSION_YEARS,
            });
        }
        let currency = observations[0].revenue.currency();
        validate_cash_conversion_observations(&observations, currency)?;

        let totals = accumulate_cash_conversion_totals(&observations, currency)?;
        let persistence = compute_margin_persistence(&observations, currency)?;
        let (organic_roiic, all_in_roiic) = compute_multi_year_roiic(&observations, currency)?;
        let (
            cumulative_share_count_change_ratio,
            share_shrinking_transitions,
            share_shrinking_consistency,
        ) = compute_share_cannibalism(&observations, currency)?;

        Ok(Self {
            currency,
            observations,
            cumulative_revenue: totals.revenue,
            cumulative_recurring_ebit: totals.recurring_ebit,
            cumulative_net_income: totals.net_income,
            cumulative_organic_fcf: totals.organic_fcf,
            cumulative_all_in_fcf: totals.all_in_fcf,
            cumulative_capex: totals.capex,
            cumulative_cash_acquisitions: totals.cash_acquisitions,
            cumulative_depreciation: totals.depreciation,
            cumulative_capital_returned: totals.capital_returned,
            profitable_ebit_years: totals.profitable_ebit_years,
            positive_organic_fcf_years: totals.positive_organic_fcf_years,
            positive_all_in_fcf_years: totals.positive_all_in_fcf_years,
            ebit_margin_median: persistence.ebit_margin_median,
            ebit_margin_mad: persistence.ebit_margin_mad,
            ebit_margin_relative_dispersion: persistence.ebit_margin_relative_dispersion,
            gross_margin_median: persistence.gross_margin_median,
            gross_margin_mad: persistence.gross_margin_mad,
            latest_to_median_ebit_margin: persistence.latest_to_median_ebit_margin,
            organic_roiic,
            all_in_roiic,
            cumulative_share_count_change_ratio,
            share_shrinking_transitions,
            share_shrinking_consistency,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn observations(&self) -> &[AnnualCashConversionObservation] {
        &self.observations
    }

    #[must_use]
    pub fn years(&self) -> usize {
        self.observations.len()
    }

    #[must_use]
    pub const fn cumulative_revenue(&self) -> NonNegativeMoney {
        self.cumulative_revenue
    }

    #[must_use]
    pub const fn cumulative_recurring_ebit(&self) -> Money {
        self.cumulative_recurring_ebit
    }

    #[must_use]
    pub const fn cumulative_net_income(&self) -> Money {
        self.cumulative_net_income
    }

    #[must_use]
    pub const fn cumulative_organic_fcf(&self) -> Money {
        self.cumulative_organic_fcf
    }

    #[must_use]
    pub const fn cumulative_all_in_fcf(&self) -> Money {
        self.cumulative_all_in_fcf
    }

    #[must_use]
    pub const fn cumulative_capex(&self) -> NonNegativeMoney {
        self.cumulative_capex
    }

    #[must_use]
    pub const fn cumulative_cash_acquisitions(&self) -> NonNegativeMoney {
        self.cumulative_cash_acquisitions
    }

    #[must_use]
    pub const fn cumulative_depreciation(&self) -> NonNegativeMoney {
        self.cumulative_depreciation
    }

    #[must_use]
    pub const fn cumulative_capital_returned(&self) -> Money {
        self.cumulative_capital_returned
    }

    #[must_use]
    pub const fn profitable_ebit_years(&self) -> usize {
        self.profitable_ebit_years
    }

    #[must_use]
    pub const fn positive_organic_fcf_years(&self) -> usize {
        self.positive_organic_fcf_years
    }

    #[must_use]
    pub const fn positive_all_in_fcf_years(&self) -> usize {
        self.positive_all_in_fcf_years
    }

    #[must_use]
    pub const fn ebit_margin_median(&self) -> Option<Decimal> {
        self.ebit_margin_median
    }

    #[must_use]
    pub const fn ebit_margin_mad(&self) -> Option<Decimal> {
        self.ebit_margin_mad
    }

    /// Relative EBIT-margin dispersion (`MAD / |median|`, exact rational ratio).
    /// Lower values identify persistently predictable operating franchises.
    #[must_use]
    pub const fn ebit_margin_relative_dispersion(&self) -> Option<Decimal> {
        self.ebit_margin_relative_dispersion
    }

    #[must_use]
    pub const fn gross_margin_median(&self) -> Option<Decimal> {
        self.gross_margin_median
    }

    #[must_use]
    pub const fn gross_margin_mad(&self) -> Option<Decimal> {
        self.gross_margin_mad
    }

    /// Ratio of latest-year EBIT margin to cycle-median EBIT margin (`None`
    /// when median EBIT margin is non-positive or latest revenue is zero).
    /// Values substantially above `1` flag potential cyclical overearning.
    #[must_use]
    pub const fn latest_to_median_ebit_margin(&self) -> Option<Decimal> {
        self.latest_to_median_ebit_margin
    }

    /// Organic incremental return on capital (`ΔEBIT / ΔNTA`) over the
    /// contiguous window. Returned as `None` when any observation in the window
    /// (including the base year, whose closing NTA may reflect a late-year
    /// acquisition whose earnings first materialize in year two) contains an
    /// acquisition, or for single-year histories.
    #[must_use]
    pub const fn organic_roiic(&self) -> Option<IncrementalCapitalOutcome> {
        self.organic_roiic
    }

    /// All-in incremental return on capital over the contiguous window:
    /// `ΔEBIT / (ΔNTA - sum(acquired_NTA) + sum(cash_acquisitions) + sum(non_cash_acquisitions))`
    /// summed over all post-base observations (`observations[1..]`), avoiding
    /// double-counting acquired tangible assets while counting both cash and
    /// non-cash acquisition consideration.
    #[must_use]
    pub const fn all_in_roiic(&self) -> Option<IncrementalCapitalOutcome> {
        self.all_in_roiic
    }

    /// Cumulative split-adjusted share-count change `(end - start) / start`
    /// across the observed window (`None` for single-year histories). Negative
    /// values indicate net share cannibalism.
    #[must_use]
    pub const fn cumulative_share_count_change_ratio(&self) -> Option<Decimal> {
        self.cumulative_share_count_change_ratio
    }

    #[must_use]
    pub const fn share_shrinking_transitions(&self) -> usize {
        self.share_shrinking_transitions
    }

    /// Fraction of consecutive annual transitions where split-adjusted share
    /// count strictly shrank (`None` for single-year histories).
    #[must_use]
    pub const fn share_shrinking_consistency(&self) -> Option<Decimal> {
        self.share_shrinking_consistency
    }

    /// Multi-year organic cash conversion (`cumulative_organic_fcf / cumulative_recurring_ebit`),
    /// distinguishing ad-agency cash converters from capital-hungry railroads.
    ///
    /// Returns `Ok(None)` when `cumulative_recurring_ebit <= 0`.
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn organic_fcf_to_ebit(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.cumulative_recurring_ebit.amount() <= Decimal::ZERO {
            return Ok(None);
        }
        ExactRational::from_decimal_ratio(
            self.cumulative_organic_fcf.amount(),
            self.cumulative_recurring_ebit.amount(),
        )
        .and_then(|r| r.to_rounded_decimal())
        .map(Some)
        .ok_or(MoneyError::Overflow {
            currency: self.currency,
        })
    }

    /// Multi-year all-in cash conversion treating cash acquisitions as `CapEx`
    /// (`cumulative_all_in_fcf / cumulative_recurring_ebit`).
    ///
    /// Returns `Ok(None)` when `cumulative_recurring_ebit <= 0`.
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn all_in_fcf_to_ebit(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.cumulative_recurring_ebit.amount() <= Decimal::ZERO {
            return Ok(None);
        }
        ExactRational::from_decimal_ratio(
            self.cumulative_all_in_fcf.amount(),
            self.cumulative_recurring_ebit.amount(),
        )
        .and_then(|r| r.to_rounded_decimal())
        .map(Some)
        .ok_or(MoneyError::Overflow {
            currency: self.currency,
        })
    }

    /// Multi-year earnings cash conversion (`cumulative_organic_fcf / cumulative_net_income`).
    ///
    /// Returns `Ok(None)` when `cumulative_net_income <= 0`.
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn organic_fcf_to_net_income(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.cumulative_net_income.amount() <= Decimal::ZERO {
            return Ok(None);
        }
        ExactRational::from_decimal_ratio(
            self.cumulative_organic_fcf.amount(),
            self.cumulative_net_income.amount(),
        )
        .and_then(|r| r.to_rounded_decimal())
        .map(Some)
        .ok_or(MoneyError::Overflow {
            currency: self.currency,
        })
    }

    /// Multi-year `CapEx`-to-depreciation ratio (`cumulative_capex / cumulative_depreciation`),
    /// surfacing inflation or maintenance-`CapEx` divergence from accounting D&A.
    ///
    /// Returns `Ok(None)` when `cumulative_depreciation == 0`.
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn capex_to_depreciation(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.cumulative_depreciation.amount().is_zero() {
            return Ok(None);
        }
        ExactRational::from_decimal_ratio(
            self.cumulative_capex.amount(),
            self.cumulative_depreciation.amount(),
        )
        .and_then(|r| r.to_rounded_decimal())
        .map(Some)
        .ok_or(MoneyError::Overflow {
            currency: self.currency,
        })
    }

    /// Share of total cash reinvestment (`CapEx + cash acquisitions`) spent on
    /// cash acquisitions (`Ok(None)` when both are zero).
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn acquisition_share_of_reinvestment(&self) -> Result<Option<Decimal>, MoneyError> {
        let capex = ExactRational::from_decimal(self.cumulative_capex.amount());
        let acq = ExactRational::from_decimal(self.cumulative_cash_acquisitions.amount());
        let total = capex.add(&acq);
        if total.is_zero() {
            return Ok(None);
        }
        acq.div(&total)
            .and_then(|r| r.to_rounded_decimal())
            .map(Some)
            .ok_or(MoneyError::Overflow {
                currency: self.currency,
            })
    }

    /// Share of cumulative all-in free cash flow returned to common owners via
    /// dividends and net buybacks (`Ok(None)` when `cumulative_all_in_fcf <= 0`).
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn capital_return_to_all_in_fcf(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.cumulative_all_in_fcf.amount() <= Decimal::ZERO {
            return Ok(None);
        }
        ExactRational::from_decimal_ratio(
            self.cumulative_capital_returned.amount(),
            self.cumulative_all_in_fcf.amount(),
        )
        .and_then(|r| r.to_rounded_decimal())
        .map(Some)
        .ok_or(MoneyError::Overflow {
            currency: self.currency,
        })
    }
}

impl Serialize for MultiYearCashConversionCycle {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        #[derive(Serialize)]
        struct Wire<'a> {
            observations: &'a [AnnualCashConversionObservation],
        }
        Wire {
            observations: &self.observations,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for MultiYearCashConversionCycle {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct BoundedObservations(Vec<AnnualCashConversionObservation>);

        impl<'de> Deserialize<'de> for BoundedObservations {
            fn deserialize<D2>(deserializer: D2) -> Result<Self, D2::Error>
            where
                D2: Deserializer<'de>,
            {
                struct SeqVisitor;
                impl<'de> Visitor<'de> for SeqVisitor {
                    type Value = BoundedObservations;

                    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                        formatter
                            .write_str("a bounded sequence of annual cash-conversion observations")
                    }

                    fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
                    where
                        A: SeqAccess<'de>,
                    {
                        let mut items = Vec::new();
                        while let Some(obs) =
                            seq.next_element::<AnnualCashConversionObservation>()?
                        {
                            if items.len() >= MAX_CASH_CONVERSION_YEARS {
                                return Err(A::Error::custom(
                                    InvalidCashConversionCycle::TooManyYears {
                                        limit: MAX_CASH_CONVERSION_YEARS,
                                    },
                                ));
                            }
                            items.push(obs);
                        }
                        Ok(BoundedObservations(items))
                    }
                }
                deserializer.deserialize_seq(SeqVisitor)
            }
        }

        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawCycle {
            observations: BoundedObservations,
        }
        let raw = RawCycle::deserialize(deserializer)?;
        Self::try_new(raw.observations.0).map_err(D::Error::custom)
    }
}

/// Why a [`MultiYearCashConversionCycle`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCashConversionCycle {
    #[error("cash-conversion cycle requires at least one annual observation")]
    Empty,
    #[error("cash-conversion cycle exceeds the maximum of {limit} annual observations")]
    TooManyYears { limit: usize },
    #[error("observation period must be an annual reporting interval (364..=371 days)")]
    NonAnnualPeriod,
    #[error("cash-conversion observations must be strictly ascending and non-overlapping")]
    NonChronologicalOrOverlapping,
    #[error(
        "cash-conversion observations must be contiguous annual periods without missing years ({previous:?} vs {next:?})"
    )]
    NonContiguousPeriods {
        previous: EconomicPeriod,
        next: EconomicPeriod,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

fn validate_cash_conversion_observations(
    observations: &[AnnualCashConversionObservation],
    currency: Currency,
) -> Result<(), InvalidCashConversionCycle> {
    let reference = Money::zero(currency);
    let mut previous: Option<EconomicPeriod> = None;
    for obs in observations {
        let days = inclusive_period_days(obs.period);
        if !is_annual_period_duration(days) {
            return Err(InvalidCashConversionCycle::NonAnnualPeriod);
        }
        if let Some(prev) = previous {
            if obs.period.start() <= prev.end() {
                return Err(InvalidCashConversionCycle::NonChronologicalOrOverlapping);
            }
            if prev.end().next_day() != Some(obs.period.start()) {
                return Err(InvalidCashConversionCycle::NonContiguousPeriods {
                    previous: prev,
                    next: obs.period,
                });
            }
        }
        previous = Some(obs.period);

        for m in [
            obs.revenue.money(),
            obs.gross_profit,
            obs.recurring_ebit,
            obs.net_income,
            obs.operating_cash_flow,
            obs.capital_expenditures.money(),
            obs.depreciation_and_amortization.money(),
            obs.net_tangible_operating_assets,
            obs.common_dividends_paid.money(),
            obs.net_share_repurchases,
        ] {
            let _ = m.checked_cmp(reference).map_err(MoneyError::from)?;
        }
        if let PeriodAcquisitionActivity::Occurred {
            cash_acquisitions,
            non_cash_acquisitions,
            acquired_net_tangible_operating_assets,
        } = obs.acquisition_activity
        {
            for m in [
                cash_acquisitions.money(),
                non_cash_acquisitions.money(),
                acquired_net_tangible_operating_assets,
            ] {
                let _ = m.checked_cmp(reference).map_err(MoneyError::from)?;
            }
        }
    }
    Ok(())
}

struct CashConversionTotals {
    revenue: NonNegativeMoney,
    recurring_ebit: Money,
    net_income: Money,
    organic_fcf: Money,
    all_in_fcf: Money,
    capex: NonNegativeMoney,
    cash_acquisitions: NonNegativeMoney,
    depreciation: NonNegativeMoney,
    capital_returned: Money,
    profitable_ebit_years: usize,
    positive_organic_fcf_years: usize,
    positive_all_in_fcf_years: usize,
}

fn accumulate_cash_conversion_totals(
    observations: &[AnnualCashConversionObservation],
    currency: Currency,
) -> Result<CashConversionTotals, MoneyError> {
    let zero = Money::zero(currency);
    let mut rev_terms = Vec::with_capacity(observations.len());
    let mut ebit_terms = Vec::with_capacity(observations.len());
    let mut ni_terms = Vec::with_capacity(observations.len());
    let mut organic_terms = Vec::with_capacity(observations.len() * 2);
    let mut all_in_terms = Vec::with_capacity(observations.len() * 3);
    let mut capex_terms = Vec::with_capacity(observations.len());
    let mut acq_terms = Vec::with_capacity(observations.len());
    let mut dep_terms = Vec::with_capacity(observations.len());
    let mut return_terms = Vec::with_capacity(observations.len() * 2);

    let mut profitable_ebit_years = 0_usize;
    let mut positive_organic_fcf_years = 0_usize;
    let mut positive_all_in_fcf_years = 0_usize;

    for obs in observations {
        let cash_acq = obs.acquisition_activity.cash_acquisitions(currency);
        let ocf_rat = ExactRational::from_decimal(obs.operating_cash_flow.amount());
        let capex_rat = ExactRational::from_decimal(obs.capital_expenditures.amount());
        let acq_rat = ExactRational::from_decimal(cash_acq.amount());
        let org_fcf_rat = ocf_rat.sub(&capex_rat);
        let all_in_fcf_rat = org_fcf_rat.sub(&acq_rat);

        if obs.recurring_ebit.amount() > Decimal::ZERO {
            profitable_ebit_years += 1;
        }
        if org_fcf_rat.is_positive() {
            positive_organic_fcf_years += 1;
        }
        if all_in_fcf_rat.is_positive() {
            positive_all_in_fcf_years += 1;
        }

        rev_terms.push(obs.revenue.money());
        ebit_terms.push(obs.recurring_ebit);
        ni_terms.push(obs.net_income);
        // Push raw terms so mixed-scale cancellations across years succeed in
        // one wide checked_sum without failing on intermediate per-year sums.
        organic_terms.push(obs.operating_cash_flow);
        organic_terms.push(-obs.capital_expenditures.money());
        all_in_terms.push(obs.operating_cash_flow);
        all_in_terms.push(-obs.capital_expenditures.money());
        all_in_terms.push(-cash_acq.money());
        capex_terms.push(obs.capital_expenditures.money());
        acq_terms.push(cash_acq.money());
        dep_terms.push(obs.depreciation_and_amortization.money());
        return_terms.push(obs.common_dividends_paid.money());
        return_terms.push(obs.net_share_repurchases);
    }

    Ok(CashConversionTotals {
        revenue: non_negative_from_money(Money::checked_sum(zero, rev_terms)?, currency),
        recurring_ebit: Money::checked_sum(zero, ebit_terms)?,
        net_income: Money::checked_sum(zero, ni_terms)?,
        organic_fcf: Money::checked_sum(zero, organic_terms)?,
        all_in_fcf: Money::checked_sum(zero, all_in_terms)?,
        capex: non_negative_from_money(Money::checked_sum(zero, capex_terms)?, currency),
        cash_acquisitions: non_negative_from_money(Money::checked_sum(zero, acq_terms)?, currency),
        depreciation: non_negative_from_money(Money::checked_sum(zero, dep_terms)?, currency),
        capital_returned: Money::checked_sum(zero, return_terms)?,
        profitable_ebit_years,
        positive_organic_fcf_years,
        positive_all_in_fcf_years,
    })
}

struct MarginPersistence {
    ebit_margin_median: Option<Decimal>,
    ebit_margin_mad: Option<Decimal>,
    ebit_margin_relative_dispersion: Option<Decimal>,
    gross_margin_median: Option<Decimal>,
    gross_margin_mad: Option<Decimal>,
    latest_to_median_ebit_margin: Option<Decimal>,
}

fn compute_margin_persistence(
    observations: &[AnnualCashConversionObservation],
    currency: Currency,
) -> Result<MarginPersistence, MoneyError> {
    let mut ebit_margins = Vec::with_capacity(observations.len());
    let mut gross_margins = Vec::with_capacity(observations.len());
    let mut latest_ebit_margin = None;

    for obs in observations {
        if obs.revenue.amount() > Decimal::ZERO {
            let em = ExactRational::from_decimal_ratio(
                obs.recurring_ebit.amount(),
                obs.revenue.amount(),
            )
            .ok_or(MoneyError::Overflow { currency })?;
            let gm =
                ExactRational::from_decimal_ratio(obs.gross_profit.amount(), obs.revenue.amount())
                    .ok_or(MoneyError::Overflow { currency })?;
            latest_ebit_margin = Some(em.clone());
            ebit_margins.push(em);
            gross_margins.push(gm);
        } else {
            latest_ebit_margin = None;
        }
    }

    let (
        ebit_margin_median,
        ebit_margin_mad,
        ebit_margin_relative_dispersion,
        latest_to_median_ebit_margin,
    ) = if let Some((med, mad)) = exact_median_and_mad(&ebit_margins) {
        let median_value = med
            .to_rounded_decimal()
            .ok_or(MoneyError::Overflow { currency })?;
        let deviation_value = mad
            .to_rounded_decimal()
            .ok_or(MoneyError::Overflow { currency })?;
        let rel_disp = if med.is_zero() {
            None
        } else {
            Some(
                mad.div(&med.abs())
                    .and_then(|r| r.to_rounded_decimal())
                    .ok_or(MoneyError::Overflow { currency })?,
            )
        };
        let latest_over_med = if med.is_positive() {
            match latest_ebit_margin {
                Some(latest) => Some(
                    latest
                        .div(&med)
                        .and_then(|r| r.to_rounded_decimal())
                        .ok_or(MoneyError::Overflow { currency })?,
                ),
                None => None,
            }
        } else {
            None
        };
        (
            Some(median_value),
            Some(deviation_value),
            rel_disp,
            latest_over_med,
        )
    } else {
        (None, None, None, None)
    };

    let (gross_margin_median, gross_margin_mad) =
        if let Some((med, mad)) = exact_median_and_mad(&gross_margins) {
            (
                Some(
                    med.to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?,
                ),
                Some(
                    mad.to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?,
                ),
            )
        } else {
            (None, None)
        };

    Ok(MarginPersistence {
        ebit_margin_median,
        ebit_margin_mad,
        ebit_margin_relative_dispersion,
        gross_margin_median,
        gross_margin_mad,
        latest_to_median_ebit_margin,
    })
}

fn compute_multi_year_roiic(
    observations: &[AnnualCashConversionObservation],
    currency: Currency,
) -> Result<
    (
        Option<IncrementalCapitalOutcome>,
        Option<IncrementalCapitalOutcome>,
    ),
    MoneyError,
> {
    if observations.len() < 2 {
        return Ok((None, None));
    }
    let first = &observations[0];
    let last = &observations[observations.len() - 1];
    let delta_ebit = last.recurring_ebit.checked_sub(first.recurring_ebit)?;

    let mut had_any_acquisition = first.acquisition_activity.occurred();
    let mut all_in_terms = Vec::with_capacity(1 + (observations.len() - 1) * 3);
    all_in_terms.push(-first.net_tangible_operating_assets);
    for obs in &observations[1..] {
        if let PeriodAcquisitionActivity::Occurred {
            cash_acquisitions,
            non_cash_acquisitions,
            acquired_net_tangible_operating_assets,
        } = obs.acquisition_activity
        {
            had_any_acquisition = true;
            // Subtract acquired NTA (already embedded in ending NTA) before adding
            // cash + non-cash consideration so acquired tangible assets are counted once.
            all_in_terms.push(cash_acquisitions.money());
            all_in_terms.push(non_cash_acquisitions.money());
            all_in_terms.push(-acquired_net_tangible_operating_assets);
        }
    }

    // Combine ending NTA, -beginning NTA, and all acquisition adjustments in one
    // wide checked_sum so cancelling mixed-scale terms never fail prematurely.
    let all_in_incremental_capital =
        Money::checked_sum(last.net_tangible_operating_assets, all_in_terms)?;
    let all_in = classify_roiic(delta_ebit, all_in_incremental_capital, currency)?;

    let organic = if had_any_acquisition {
        None
    } else {
        Some(all_in)
    };

    Ok((organic, Some(all_in)))
}

fn classify_roiic(
    delta_ebit: Money,
    incremental_capital: Money,
    currency: Currency,
) -> Result<IncrementalCapitalOutcome, MoneyError> {
    if incremental_capital.amount() > Decimal::ZERO {
        let roiic =
            ExactRational::from_decimal_ratio(delta_ebit.amount(), incremental_capital.amount())
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?;
        Ok(IncrementalCapitalOutcome::PositiveCapitalDeployed {
            delta_ebit,
            incremental_capital: non_negative_from_money(incremental_capital, currency),
            roiic,
        })
    } else {
        Ok(IncrementalCapitalOutcome::CapitalReleasedOrUnchanged {
            delta_ebit,
            incremental_capital,
        })
    }
}

fn compute_share_cannibalism(
    observations: &[AnnualCashConversionObservation],
    currency: Currency,
) -> Result<(Option<Decimal>, usize, Option<Decimal>), MoneyError> {
    if observations.len() < 2 {
        return Ok((None, 0, None));
    }
    let transitions = observations.len() - 1;
    let mut shrinking = 0_usize;
    for pair in observations.windows(2) {
        if pair[1].split_adjusted_ending_shares.amount()
            < pair[0].split_adjusted_ending_shares.amount()
        {
            shrinking += 1;
        }
    }
    let start_shares = observations[0].split_adjusted_ending_shares.amount();
    let end_shares = observations[observations.len() - 1]
        .split_adjusted_ending_shares
        .amount();
    let cumulative_change = if start_shares.is_zero() {
        None
    } else {
        let diff =
            ExactRational::from_decimal(end_shares).sub(&ExactRational::from_decimal(start_shares));
        let start_rat = ExactRational::from_decimal(start_shares);
        Some(
            diff.div(&start_rat)
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?,
        )
    };
    let consistency =
        ExactRational::new_reduced(BigInt::from(shrinking), BigInt::from(transitions))
            .to_rounded_decimal()
            .ok_or(MoneyError::Overflow { currency })?;
    Ok((cumulative_change, shrinking, Some(consistency)))
}

/// Whether `TangibleAssetFloors::cash_assets()` already excludes restricted
/// cash or combines restricted and unrestricted cash.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NetNetCashConvention {
    ExcludedFromCashAssets,
    IncludedInCashAssets,
}

/// Whether underfunded pension liabilities are already recorded inside
/// `TangibleAssetFloors::non_current_liabilities()` or sit off-balance-sheet.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PensionBalanceSheetRecognition {
    OffBalanceSheet,
    RecordedInNonCurrentLiabilities,
}

/// Whether cumulative preferred dividend arrears are already included inside
/// `TangibleAssetFloors::prior_equity_claims()` or sit outside it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PreferredArrearsRecognition {
    ExcludedFromPriorEquityClaims,
    IncludedInPriorEquityClaims,
}

/// Explicit off-balance-sheet, restricted-cash, and covered-claim assertions
/// applied when adjusting Graham and Dodd Net Current Asset Value (NCAV) for
/// Geoff Gannon's net-net survival check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NetNetClaimAdjustments {
    /// Expected `floors.cash_assets()` balance when derived from a
    /// [`CorporateStructureLayer`] (`unrestricted_cash` under
    /// `ExcludedFromCashAssets`, or `unrestricted_cash + restricted_cash` under
    /// `IncludedInCashAssets`), validated against `floors.cash_assets()` so
    /// contradictory cash layers fail closed.
    pub expected_cash_assets: Option<NonNegativeMoney>,
    /// Restricted cash already included inside `floors.cash_assets()` that
    /// must be excluded from spendable net-net liquidity (zero when
    /// `floors.cash_assets()` is already unrestricted).
    pub restricted_cash_encumbrance: NonNegativeMoney,
    /// Financial debt and capitalized leases asserted to be covered inside
    /// `floors.short_term_debt() + floors.non_current_liabilities()`.
    pub covered_debt_and_leases: NonNegativeMoney,
    /// On-balance-sheet underfunded pension liability asserted to be recorded
    /// specifically inside `floors.non_current_liabilities()`.
    pub covered_non_current_pension: NonNegativeMoney,
    /// Senior equity claims (NCI, preferred par, and any arrears already
    /// included) asserted to be covered inside `floors.prior_equity_claims()`.
    pub covered_prior_equity_claims: NonNegativeMoney,
    pub off_balance_sheet_lease_liabilities: NonNegativeMoney,
    pub off_balance_sheet_pension_liability: NonNegativeMoney,
    pub cumulative_preferred_arrears: NonNegativeMoney,
}

impl NetNetClaimAdjustments {
    /// Zero incremental and covered-claim adjustments in `currency`.
    #[must_use]
    pub const fn zero(currency: Currency) -> Self {
        let z = NonNegativeMoney::zero(currency);
        Self {
            expected_cash_assets: None,
            restricted_cash_encumbrance: z,
            covered_debt_and_leases: z,
            covered_non_current_pension: z,
            covered_prior_equity_claims: z,
            off_balance_sheet_lease_liabilities: z,
            off_balance_sheet_pension_liability: z,
            cumulative_preferred_arrears: z,
        }
    }

    /// Derive NCAV adjustments and covered-claim assertions from a
    /// [`CorporateStructureLayer`] using explicit cash-inclusion,
    /// pension-recognition, and preferred-arrears conventions so contradictory
    /// layers fail closed and arrears are never double-deducted.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact addition of covered claims overflows or
    /// exceeds `Decimal` precision.
    pub fn from_corporate_structure_layer(
        layer: &CorporateStructureLayer,
        cash_convention: NetNetCashConvention,
        pension_recognition: PensionBalanceSheetRecognition,
        arrears_recognition: PreferredArrearsRecognition,
    ) -> Result<Self, MoneyError> {
        let currency = layer.currency();
        let zero = NonNegativeMoney::zero(currency);
        let (on_sheet_leases, off_balance_sheet_lease_liabilities) = match layer.lease_regime() {
            LeaseAccountingRegime::PreCapitalizationOffBalanceSheet => {
                (zero, layer.lease_liabilities())
            }
            LeaseAccountingRegime::CapitalizedAsc842Ifrs16 => (layer.lease_liabilities(), zero),
        };
        let (covered_non_current_pension, off_balance_sheet_pension_liability) =
            match pension_recognition {
                PensionBalanceSheetRecognition::OffBalanceSheet => {
                    (zero, layer.underfunded_pension_liability())
                }
                PensionBalanceSheetRecognition::RecordedInNonCurrentLiabilities => {
                    (layer.underfunded_pension_liability(), zero)
                }
            };
        let covered_debt_and_leases = non_negative_from_money(
            layer
                .total_financial_debt()
                .money()
                .checked_add(on_sheet_leases.money())?,
            currency,
        );
        let (covered_prior_equity_claims, cumulative_preferred_arrears) = match arrears_recognition
        {
            PreferredArrearsRecognition::ExcludedFromPriorEquityClaims => (
                non_negative_from_money(
                    Money::checked_sum(
                        layer.non_controlling_interest().money(),
                        [layer.preferred_equity_effective_par().money()],
                    )?,
                    currency,
                ),
                layer.cumulative_preferred_arrears(),
            ),
            PreferredArrearsRecognition::IncludedInPriorEquityClaims => {
                (layer.total_prior_equity_claims(), zero)
            }
        };
        let (expected_cash_assets, restricted_cash_encumbrance) = match cash_convention {
            NetNetCashConvention::ExcludedFromCashAssets => (Some(layer.unrestricted_cash()), zero),
            NetNetCashConvention::IncludedInCashAssets => (
                Some(layer.total_cash_and_restricted()),
                layer.restricted_cash(),
            ),
        };
        Ok(Self {
            expected_cash_assets,
            restricted_cash_encumbrance,
            covered_debt_and_leases,
            covered_non_current_pension,
            covered_prior_equity_claims,
            off_balance_sheet_lease_liabilities,
            off_balance_sheet_pension_liability,
            cumulative_preferred_arrears,
        })
    }
}

/// Typed Geoff Gannon net-net burn-rate survival classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum NetNetBurnRunway {
    /// Adjusted NCAV is zero or negative: not a net-net balance sheet.
    NotNetNet { adjusted_ncav: Money },
    /// Positive adjusted NCAV with non-negative free cash flow: NCAV is not
    /// being eroded by operating losses.
    SelfFunding {
        adjusted_ncav: NonNegativeMoney,
        annual_free_cash_flow: NonNegativeMoney,
    },
    /// Positive adjusted NCAV being eroded by negative annual free cash flow;
    /// `runway_years = adjusted_ncav / annual_cash_burn`.
    Eroding {
        adjusted_ncav: NonNegativeMoney,
        annual_cash_burn: NonNegativeMoney,
        #[serde(with = "rust_decimal::serde::str")]
        runway_years: Decimal,
    },
}

/// Price-free Geoff Gannon net-net quality and burn-rate survival assessment.
///
/// Combines [`TangibleAssetFloors`], explicit off-balance-sheet / restricted-cash
/// claims, current-asset liquidity composition (cash vs. receivables vs.
/// inventory), operating burn runway, and optional year-over-year NCAV
/// preservation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct NetNetSurvivalAssessment {
    currency: Currency,
    adjusted_ncav: Money,
    unrestricted_current_assets: NonNegativeMoney,
    unrestricted_cash: NonNegativeMoney,
    unrestricted_cash_share_of_current_assets: Option<Decimal>,
    receivables_share_of_current_assets: Option<Decimal>,
    inventory_share_of_current_assets: Option<Decimal>,
    burn_runway: NetNetBurnRunway,
    yoy_ncav_change: Option<Money>,
    yoy_ncav_preservation_ratio: Option<Decimal>,
}

impl NetNetSurvivalAssessment {
    /// Assess net-net asset quality and burn runway from validated
    /// [`TangibleAssetFloors`], explicit [`NetNetClaimAdjustments`], annual free
    /// cash flow, and optional prior-year adjusted NCAV.
    ///
    /// # Errors
    /// Returns [`InvalidNetNetAssessment`] if `restricted_cash_encumbrance`
    /// exceeds `floors.cash_assets()`, declared covered liabilities or prior
    /// equity claims exceed balance-sheet stocks, currencies mismatch, or
    /// arithmetic overflows.
    pub fn try_new(
        floors: &TangibleAssetFloors,
        adjustments: NetNetClaimAdjustments,
        annual_free_cash_flow: Money,
        prior_adjusted_ncav: Option<Money>,
    ) -> Result<Self, InvalidNetNetAssessment> {
        let currency = floors.cash_assets().currency();
        validate_net_net_inputs(
            floors,
            adjustments,
            annual_free_cash_flow,
            prior_adjusted_ncav,
        )?;

        let unrestricted_cash = non_negative_from_money(
            floors
                .cash_assets()
                .money()
                .checked_sub(adjustments.restricted_cash_encumbrance.money())?,
            currency,
        );
        let unrestricted_current_assets = non_negative_from_money(
            floors
                .total_current_assets()
                .money()
                .checked_sub(adjustments.restricted_cash_encumbrance.money())?,
            currency,
        );
        let adjusted_ncav = Money::checked_sum(
            floors.net_current_asset_value(),
            [
                -adjustments.restricted_cash_encumbrance.money(),
                -adjustments.off_balance_sheet_lease_liabilities.money(),
                -adjustments.off_balance_sheet_pension_liability.money(),
                -adjustments.cumulative_preferred_arrears.money(),
            ],
        )?;

        let (cash_share, rec_share, inv_share) = compute_current_asset_shares(
            floors,
            unrestricted_cash,
            unrestricted_current_assets,
            currency,
        )?;
        let burn_runway = classify_burn_runway(adjusted_ncav, annual_free_cash_flow, currency)?;
        let (yoy_ncav_change, yoy_ncav_preservation_ratio) =
            compute_yoy_ncav_preservation(adjusted_ncav, prior_adjusted_ncav, currency)?;

        Ok(Self {
            currency,
            adjusted_ncav,
            unrestricted_current_assets,
            unrestricted_cash,
            unrestricted_cash_share_of_current_assets: cash_share,
            receivables_share_of_current_assets: rec_share,
            inventory_share_of_current_assets: inv_share,
            burn_runway,
            yoy_ncav_change,
            yoy_ncav_preservation_ratio,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn adjusted_ncav(&self) -> Money {
        self.adjusted_ncav
    }

    #[must_use]
    pub const fn unrestricted_current_assets(&self) -> NonNegativeMoney {
        self.unrestricted_current_assets
    }

    #[must_use]
    pub const fn unrestricted_cash(&self) -> NonNegativeMoney {
        self.unrestricted_cash
    }

    #[must_use]
    pub const fn unrestricted_cash_share_of_current_assets(&self) -> Option<Decimal> {
        self.unrestricted_cash_share_of_current_assets
    }

    #[must_use]
    pub const fn receivables_share_of_current_assets(&self) -> Option<Decimal> {
        self.receivables_share_of_current_assets
    }

    #[must_use]
    pub const fn inventory_share_of_current_assets(&self) -> Option<Decimal> {
        self.inventory_share_of_current_assets
    }

    #[must_use]
    pub const fn burn_runway(&self) -> NetNetBurnRunway {
        self.burn_runway
    }

    #[must_use]
    pub const fn yoy_ncav_change(&self) -> Option<Money> {
        self.yoy_ncav_change
    }

    #[must_use]
    pub const fn yoy_ncav_preservation_ratio(&self) -> Option<Decimal> {
        self.yoy_ncav_preservation_ratio
    }
}

fn validate_net_net_inputs(
    floors: &TangibleAssetFloors,
    adjustments: NetNetClaimAdjustments,
    annual_free_cash_flow: Money,
    prior_adjusted_ncav: Option<Money>,
) -> Result<(), InvalidNetNetAssessment> {
    let currency = floors.cash_assets().currency();
    let reference = Money::zero(currency);
    for m in [
        adjustments.restricted_cash_encumbrance.money(),
        adjustments.covered_debt_and_leases.money(),
        adjustments.covered_non_current_pension.money(),
        adjustments.covered_prior_equity_claims.money(),
        adjustments.off_balance_sheet_lease_liabilities.money(),
        adjustments.off_balance_sheet_pension_liability.money(),
        adjustments.cumulative_preferred_arrears.money(),
        annual_free_cash_flow,
    ] {
        let _ = m.checked_cmp(reference).map_err(MoneyError::from)?;
    }
    if let Some(prior) = prior_adjusted_ncav {
        let _ = prior.checked_cmp(reference).map_err(MoneyError::from)?;
    }
    if let Some(expected_cash) = adjustments.expected_cash_assets {
        let _ = expected_cash
            .money()
            .checked_cmp(reference)
            .map_err(MoneyError::from)?;
        if expected_cash != floors.cash_assets() {
            return Err(InvalidNetNetAssessment::CashBalanceMismatch {
                expected: expected_cash,
                actual: floors.cash_assets(),
            });
        }
    }
    if adjustments.restricted_cash_encumbrance.amount() > floors.cash_assets().amount() {
        return Err(InvalidNetNetAssessment::RestrictedCashExceedsTotalCash {
            restricted: adjustments.restricted_cash_encumbrance,
            total_cash: floors.cash_assets(),
        });
    }
    if adjustments.covered_non_current_pension.amount() > floors.non_current_liabilities().amount()
    {
        return Err(InvalidNetNetAssessment::NonCurrentPensionExceedsBalance {
            claimed: adjustments.covered_non_current_pension,
            non_current_liabilities: floors.non_current_liabilities(),
        });
    }
    // Compare aggregate non-trade claims against available balance-sheet debt
    // and non-current liabilities in exact rational arithmetic so mixed-scale
    // balances (e.g. short-term 0.5 + non-current 10^28) never fail with
    // Inexact when no coverage violation exists.
    let claimed_non_trade_rat =
        ExactRational::from_decimal(adjustments.covered_debt_and_leases.amount()).add(
            &ExactRational::from_decimal(adjustments.covered_non_current_pension.amount()),
        );
    let balance_non_trade_rat = ExactRational::from_decimal(floors.short_term_debt().amount()).add(
        &ExactRational::from_decimal(floors.non_current_liabilities().amount()),
    );
    if claimed_non_trade_rat > balance_non_trade_rat {
        return Err(InvalidNetNetAssessment::NonTradeLiabilitiesExceedBalance {
            covered_debt_and_leases: adjustments.covered_debt_and_leases,
            covered_non_current_pension: adjustments.covered_non_current_pension,
            short_term_debt: floors.short_term_debt(),
            non_current_liabilities: floors.non_current_liabilities(),
        });
    }
    if adjustments.covered_prior_equity_claims.amount() > floors.prior_equity_claims().amount() {
        return Err(InvalidNetNetAssessment::PriorEquityClaimsExceedBalance {
            claimed: adjustments.covered_prior_equity_claims,
            prior_equity_claims: floors.prior_equity_claims(),
        });
    }
    Ok(())
}

type CurrentAssetShares = (Option<Decimal>, Option<Decimal>, Option<Decimal>);

fn compute_current_asset_shares(
    floors: &TangibleAssetFloors,
    unrestricted_cash: NonNegativeMoney,
    unrestricted_current_assets: NonNegativeMoney,
    currency: Currency,
) -> Result<CurrentAssetShares, MoneyError> {
    if unrestricted_current_assets.amount().is_zero() {
        return Ok((None, None, None));
    }
    let denom = unrestricted_current_assets.amount();
    let c = ExactRational::from_decimal_ratio(unrestricted_cash.amount(), denom)
        .and_then(|r| r.to_rounded_decimal())
        .ok_or(MoneyError::Overflow { currency })?;
    let r = ExactRational::from_decimal_ratio(floors.receivables().amount(), denom)
        .and_then(|x| x.to_rounded_decimal())
        .ok_or(MoneyError::Overflow { currency })?;
    let i = ExactRational::from_decimal_ratio(floors.inventories().amount(), denom)
        .and_then(|x| x.to_rounded_decimal())
        .ok_or(MoneyError::Overflow { currency })?;
    Ok((Some(c), Some(r), Some(i)))
}

fn classify_burn_runway(
    adjusted_ncav: Money,
    annual_free_cash_flow: Money,
    currency: Currency,
) -> Result<NetNetBurnRunway, MoneyError> {
    if adjusted_ncav.amount() <= Decimal::ZERO {
        return Ok(NetNetBurnRunway::NotNetNet { adjusted_ncav });
    }
    if annual_free_cash_flow.amount() >= Decimal::ZERO {
        return Ok(NetNetBurnRunway::SelfFunding {
            adjusted_ncav: non_negative_from_money(adjusted_ncav, currency),
            annual_free_cash_flow: non_negative_from_money(annual_free_cash_flow, currency),
        });
    }
    let burn_money = Money::zero(currency).checked_sub(annual_free_cash_flow)?;
    let annual_cash_burn = non_negative_from_money(burn_money, currency);
    let runway_years =
        ExactRational::from_decimal_ratio(adjusted_ncav.amount(), annual_cash_burn.amount())
            .and_then(|x| x.to_rounded_decimal())
            .ok_or(MoneyError::Overflow { currency })?;
    Ok(NetNetBurnRunway::Eroding {
        adjusted_ncav: non_negative_from_money(adjusted_ncav, currency),
        annual_cash_burn,
        runway_years,
    })
}

fn compute_yoy_ncav_preservation(
    adjusted_ncav: Money,
    prior_adjusted_ncav: Option<Money>,
    currency: Currency,
) -> Result<(Option<Money>, Option<Decimal>), MoneyError> {
    let Some(prior) = prior_adjusted_ncav else {
        return Ok((None, None));
    };
    let diff = adjusted_ncav.checked_sub(prior)?;
    let ratio = if prior.amount() > Decimal::ZERO {
        Some(
            ExactRational::from_decimal_ratio(adjusted_ncav.amount(), prior.amount())
                .and_then(|x| x.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?,
        )
    } else {
        None
    };
    Ok((Some(diff), ratio))
}

/// Why a [`NetNetSurvivalAssessment`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidNetNetAssessment {
    #[error(
        "expected cash balance ({}) from corporate layer does not match balance-sheet cash assets ({})",
        expected.amount(),
        actual.amount()
    )]
    CashBalanceMismatch {
        expected: NonNegativeMoney,
        actual: NonNegativeMoney,
    },
    #[error(
        "restricted cash encumbrance ({}) exceeds total cash assets ({})",
        restricted.amount(),
        total_cash.amount()
    )]
    RestrictedCashExceedsTotalCash {
        restricted: NonNegativeMoney,
        total_cash: NonNegativeMoney,
    },
    #[error(
        "claimed on-balance-sheet pension liability ({}) exceeds balance-sheet non-current liabilities ({})",
        claimed.amount(),
        non_current_liabilities.amount()
    )]
    NonCurrentPensionExceedsBalance {
        claimed: NonNegativeMoney,
        non_current_liabilities: NonNegativeMoney,
    },
    #[error(
        "claimed on-balance-sheet non-trade liabilities ({} + {}) exceed short-term debt ({}) plus non-current liabilities ({})",
        covered_debt_and_leases.amount(),
        covered_non_current_pension.amount(),
        short_term_debt.amount(),
        non_current_liabilities.amount()
    )]
    NonTradeLiabilitiesExceedBalance {
        covered_debt_and_leases: NonNegativeMoney,
        covered_non_current_pension: NonNegativeMoney,
        short_term_debt: NonNegativeMoney,
        non_current_liabilities: NonNegativeMoney,
    },
    #[error(
        "claimed prior equity claims ({}) exceed balance-sheet prior equity claims ({})",
        claimed.amount(),
        prior_equity_claims.amount()
    )]
    PriorEquityClaimsExceedBalance {
        claimed: NonNegativeMoney,
        prior_equity_claims: NonNegativeMoney,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}
