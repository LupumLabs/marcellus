use std::cell::RefCell;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use rust_decimal::Decimal;
use scuro::{
    CivilDate, Currency, FiscalPeriod, KnowledgeTime, MAX_ANNUAL_PERIOD_DAYS,
    MIN_ANNUAL_PERIOD_DAYS, Money, NonNegativeMoney, RealizationFactor, StatutoryTaxRate,
};
use serde::de::{Error as _, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::debt_schedule::{ActiveDebtBook, DebtRolloverSchedule};
use crate::distribution::{
    EnsembleRolloutError, InvalidTrajectoryEnsemble, MAX_ENSEMBLE_TRAJECTORIES,
};
use crate::exact_decimal::{WideSumError, exact_sum_decimals, exact_sum_decimals_iter};
use crate::flow_builder::{
    ArithmeticOverflow, checked_add, checked_mul, checked_sub, nn_money, scale_non_negative_amount,
};
use crate::{
    AdmissiblePeriodTransition, DeterministicUnitSampler, EnterpriseIntrinsicValueDistribution,
    EnterpriseTrajectoryValuation, EnterpriseValuationError, EnterpriseValuationLens,
    FirmFundamentalState, FundamentalTrajectory, FundamentalTransitionModel, InvalidTrajectory,
    MAX_TRAJECTORY_PERIODS, PeriodFlowProposal, RolloutError, SplitMixUnitSampler,
    TerminalStructureAdjustments, TrajectoryEnsemble,
};

const MAX_DECIMAL_TEXT_BYTES: usize = 64;

fn deserialize_bounded_exact_decimal<'de, D>(deserializer: D) -> Result<Decimal, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedDecimalVisitor;
    impl Visitor<'_> for BoundedDecimalVisitor {
        type Value = Decimal;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                f,
                "an exact base-10 decimal string of at most {MAX_DECIMAL_TEXT_BYTES} bytes"
            )
        }

        fn visit_str<E: serde::de::Error>(self, text: &str) -> Result<Self::Value, E> {
            if text.len() > MAX_DECIMAL_TEXT_BYTES {
                return Err(E::custom(
                    "decimal string exceeds maximum length of 64 bytes",
                ));
            }
            Decimal::from_str_exact(text)
                .map_err(|_| E::custom("expected an exact base-10 decimal string"))
        }
    }
    deserializer.deserialize_str(BoundedDecimalVisitor)
}

fn deserialize_bounded_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
where
    D: Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawMoney {
        #[serde(deserialize_with = "deserialize_bounded_exact_decimal")]
        amount: Decimal,
        currency: Currency,
    }
    let raw = RawMoney::deserialize(deserializer)?;
    NonNegativeMoney::new(raw.amount, raw.currency).map_err(D::Error::custom)
}

fn deserialize_bounded_realization_factor<'de, D>(
    deserializer: D,
) -> Result<RealizationFactor, D::Error>
where
    D: Deserializer<'de>,
{
    let val = deserialize_bounded_exact_decimal(deserializer)?;
    RealizationFactor::try_new(val).map_err(D::Error::custom)
}

fn deserialize_bounded_tax_rate<'de, D>(deserializer: D) -> Result<StatutoryTaxRate, D::Error>
where
    D: Deserializer<'de>,
{
    let val = deserialize_bounded_exact_decimal(deserializer)?;
    StatutoryTaxRate::try_new(val).map_err(D::Error::custom)
}

/// Exact reduced rational helper for unrounded coverage and ratio checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ExactRat {
    num: BigInt,
    den: BigInt,
}

impl ExactRat {
    pub(crate) fn from_decimal(value: Decimal) -> Self {
        let num = BigInt::from(value.mantissa());
        let den = BigInt::from(10u8).pow(value.scale());
        Self::reduce(num, den)
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn reduce(mut num: BigInt, mut den: BigInt) -> Self {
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

    pub(crate) fn add(&self, rhs: &Self) -> Self {
        Self::reduce(
            &self.num * &rhs.den + &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    pub(crate) fn sub(&self, rhs: &Self) -> Self {
        Self::reduce(
            &self.num * &rhs.den - &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        Self::reduce(&self.num * &rhs.num, &self.den * &rhs.den)
    }

    pub(crate) fn lt(&self, rhs: &Self) -> bool {
        (&self.num * &rhs.den) < (&rhs.num * &self.den)
    }

    /// Convert a non-negative rational to an exact `Decimal` with zero rounding,
    /// returning `None` if it is not a terminating base-10 decimal within
    /// `Decimal`'s 96-bit mantissa and `0..=28` scale bounds.
    pub(crate) fn to_exact_non_negative_decimal(&self) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        if self.num.is_negative() {
            return None;
        }
        let mut d = self.den.clone();
        let two = BigInt::from(2_u8);
        let five = BigInt::from(5_u8);
        let mut twos: u32 = 0;
        let mut fives: u32 = 0;
        while (&d % &two).is_zero() {
            d /= &two;
            twos += 1;
        }
        while (&d % &five).is_zero() {
            d /= &five;
            fives += 1;
        }
        if d != BigInt::from(1_u8) {
            return None;
        }
        let scale = twos.max(fives);
        if scale > 28 {
            return None;
        }
        let mut mantissa = self.num.clone();
        if twos < scale {
            mantissa *= two.pow(scale - twos);
        }
        if fives < scale {
            mantissa *= five.pow(scale - fives);
        }
        let u96_max = BigInt::from((1_u128 << 96) - 1);
        if mantissa > u96_max {
            return None;
        }
        let raw_mantissa = mantissa.to_u128()?;
        let signed_mantissa = i128::try_from(raw_mantissa).ok()?;
        Decimal::try_from_i128_with_scale(signed_mantissa, scale)
            .ok()
            .map(|val| val.normalize())
    }

    /// Floor a non-negative rational toward zero at the finest representable
    /// `Decimal` scale (`<= 28`), returning `None` if true magnitude exceeds
    /// `Decimal::MAX`. Exact when the base-10 representation fits in `Decimal`.
    fn floor_non_negative_decimal(&self) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let u96_max = BigInt::from((1_u128 << 96) - 1);
        let (int_part, _) = self.num.div_rem(&self.den);
        if int_part > u96_max {
            return None;
        }
        for scale in (0..=28_u32).rev() {
            let scaled = &self.num * BigInt::from(10_u8).pow(scale);
            let q = scaled / &self.den;
            if q <= u96_max {
                let mantissa_u128 = q.to_u128()?;
                let mantissa = i128::try_from(mantissa_u128).ok()?;
                return Decimal::try_from_i128_with_scale(mantissa, scale)
                    .ok()
                    .map(|d| d.normalize());
            }
        }
        None
    }

    /// Floor a non-negative rational toward zero at `max_scale` decimal places,
    /// reducing trailing zeros before checking the 96-bit mantissa bound.
    fn floor_non_negative_dp(&self, max_scale: u32) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let scaled = &self.num * BigInt::from(10_u8).pow(max_scale);
        let mut q = scaled / &self.den;
        if q.is_zero() {
            return Some(Decimal::ZERO);
        }
        let mut scale = max_scale;
        let ten = BigInt::from(10_u8);
        while scale > 0 && (&q % &ten).is_zero() {
            q /= &ten;
            scale -= 1;
        }
        let u96_max = BigInt::from((1_u128 << 96) - 1);
        if q > u96_max {
            return None;
        }
        let mantissa_u128 = q.to_u128()?;
        let mantissa = i128::try_from(mantissa_u128).ok()?;
        Decimal::try_from_i128_with_scale(mantissa, scale).ok()
    }

    /// Ceiling a non-negative rational away from zero at `max_scale` decimal
    /// places, reducing trailing zeros before checking the 96-bit mantissa bound.
    fn ceil_non_negative_dp(&self, max_scale: u32) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let scaled = &self.num * BigInt::from(10_u8).pow(max_scale);
        let (q, r) = scaled.div_rem(&self.den);
        let mut ceil_q = if r.is_zero() { q } else { q + 1_u8 };
        let mut scale = max_scale;
        let ten = BigInt::from(10_u8);
        while scale > 0 && (&ceil_q % &ten).is_zero() {
            ceil_q /= &ten;
            scale -= 1;
        }
        let u96_max = BigInt::from((1_u128 << 96) - 1);
        if ceil_q > u96_max {
            return None;
        }
        let mantissa_u128 = ceil_q.to_u128()?;
        let mantissa = i128::try_from(mantissa_u128).ok()?;
        Decimal::try_from_i128_with_scale(mantissa, scale).ok()
    }

    pub(crate) fn div(&self, rhs: &Self) -> Option<Self> {
        if rhs.num.is_zero() {
            return None;
        }
        Some(Self::reduce(&self.num * &rhs.den, &self.den * &rhs.num))
    }

    /// Round a non-negative rational nearest-even to two decimal places (cents),
    /// reducing trailing decimal zeros before checking the 96-bit mantissa bound
    /// so large representable whole-unit amounts (such as `1e27`) succeed.
    pub(crate) fn round_non_negative_dp2(&self) -> Option<Decimal> {
        self.round_non_negative_dp(2)
    }

    /// Round a signed rational nearest-even to the finest representable
    /// `Decimal` precision (up to 28 decimal places), returning `None` if true
    /// magnitude exceeds `Decimal::MAX`.
    pub(crate) fn to_rounded_decimal(&self) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let negative = self.num.is_negative();
        let abs_num = self.num.abs();
        let u96_max = BigInt::from((1_u128 << 96) - 1);
        let (int_part, int_rem) = abs_num.div_rem(&self.den);
        if int_part > u96_max || (int_part == u96_max && !int_rem.is_zero()) {
            return None;
        }
        let ten = BigInt::from(10_u8);
        for scale in (0..=28_u32).rev() {
            let scaled = &abs_num * ten.pow(scale);
            let (q, r) = scaled.div_rem(&self.den);
            let twice_r = &r << 1_usize;
            let round_up = match twice_r.cmp(&self.den) {
                std::cmp::Ordering::Greater => true,
                std::cmp::Ordering::Equal => q.is_odd(),
                std::cmp::Ordering::Less => false,
            };
            let rounded_q = if round_up { q + 1_u8 } else { q };
            if rounded_q <= u96_max {
                if rounded_q.is_zero() {
                    return Some(Decimal::ZERO);
                }
                let mut q_norm = rounded_q;
                let mut s_norm = scale;
                while s_norm > 0 && (&q_norm % &ten).is_zero() {
                    q_norm /= &ten;
                    s_norm -= 1;
                }
                let mantissa_u128 = q_norm.to_u128()?;
                let mantissa = i128::try_from(mantissa_u128).ok()?;
                let signed = if negative { -mantissa } else { mantissa };
                return Decimal::try_from_i128_with_scale(signed, s_norm).ok();
            }
        }
        None
    }

    /// Round a non-negative rational nearest-even to `max_scale` decimal places,
    /// stripping trailing zeros before checking the 96-bit mantissa bound.
    pub(crate) fn round_non_negative_dp(&self, max_scale: u32) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let scaled = &self.num * BigInt::from(10_u8).pow(max_scale);
        let (q, r) = scaled.div_rem(&self.den);
        let twice_r = &r << 1_usize;
        let round_up = match twice_r.cmp(&self.den) {
            std::cmp::Ordering::Greater => true,
            std::cmp::Ordering::Equal => q.is_odd(),
            std::cmp::Ordering::Less => false,
        };
        let mut rounded_q = if round_up { q + 1_u8 } else { q };
        if rounded_q.is_zero() {
            return Some(Decimal::ZERO);
        }
        let mut scale = max_scale;
        let ten = BigInt::from(10_u8);
        while scale > 0 && (&rounded_q % &ten).is_zero() {
            rounded_q /= &ten;
            scale -= 1;
        }
        let u96_max = BigInt::from((1_u128 << 96) - 1);
        if rounded_q > u96_max {
            return None;
        }
        let mantissa_u128 = rounded_q.to_u128()?;
        let mantissa = i128::try_from(mantissa_u128).ok()?;
        Decimal::try_from_i128_with_scale(mantissa, scale).ok()
    }
}

/// Two-state macroeconomic and credit-market regime for [`CorporateDynamicsModel`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MacroCreditRegime {
    Expansion,
    Recession,
}

/// Raw constructor input for [`MacroRegimeSpec`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MacroRegimeSpecInput {
    pub initial_regime: MacroCreditRegime,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub p_stay_expansion: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub p_stay_recession: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub recession_revenue_growth_shift: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub recession_variable_cost_ratio_shift: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub recession_credit_spread_addon: Decimal,
    pub allow_debt_refinancing_in_recession: bool,
}

/// Validated two-state Markov macro and credit-regime specification.
///
/// Captures cyclical demand contractions, cost pressure, credit-spread
/// widening, and optional credit-market refinancing freezes during recessions.
/// All transition probabilities and shocks are caller-supplied with zero
/// ambient defaults.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct MacroRegimeSpec {
    initial_regime: MacroCreditRegime,
    #[serde(with = "crate::exact_decimal")]
    p_stay_expansion: Decimal,
    #[serde(with = "crate::exact_decimal")]
    p_stay_recession: Decimal,
    #[serde(with = "crate::exact_decimal")]
    recession_revenue_growth_shift: Decimal,
    #[serde(with = "crate::exact_decimal")]
    recession_variable_cost_ratio_shift: Decimal,
    #[serde(with = "crate::exact_decimal")]
    recession_credit_spread_addon: Decimal,
    allow_debt_refinancing_in_recession: bool,
}

impl MacroRegimeSpec {
    /// Validate transition probabilities and recession shock bounds.
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters`] when any probability or
    /// shock falls outside its economic domain.
    pub fn try_new(
        input: MacroRegimeSpecInput,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        let in_unit = |v: Decimal| v >= Decimal::ZERO && v <= Decimal::ONE;
        if !in_unit(input.p_stay_expansion) {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "p_stay_expansion",
            ));
        }
        if !in_unit(input.p_stay_recession) {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "p_stay_recession",
            ));
        }
        if input.recession_revenue_growth_shift < Decimal::new(-8, 1)
            || input.recession_revenue_growth_shift > Decimal::ZERO
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "recession_revenue_growth_shift",
            ));
        }
        if input.recession_variable_cost_ratio_shift < Decimal::ZERO
            || input.recession_variable_cost_ratio_shift > Decimal::new(5, 1)
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "recession_variable_cost_ratio_shift",
            ));
        }
        if input.recession_credit_spread_addon < Decimal::ZERO
            || input.recession_credit_spread_addon > Decimal::new(5, 1)
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "recession_credit_spread_addon",
            ));
        }
        Ok(Self {
            initial_regime: input.initial_regime,
            p_stay_expansion: input.p_stay_expansion.normalize(),
            p_stay_recession: input.p_stay_recession.normalize(),
            recession_revenue_growth_shift: input.recession_revenue_growth_shift.normalize(),
            recession_variable_cost_ratio_shift: input
                .recession_variable_cost_ratio_shift
                .normalize(),
            recession_credit_spread_addon: input.recession_credit_spread_addon.normalize(),
            allow_debt_refinancing_in_recession: input.allow_debt_refinancing_in_recession,
        })
    }

    #[must_use]
    pub const fn initial_regime(self) -> MacroCreditRegime {
        self.initial_regime
    }

    #[must_use]
    pub const fn p_stay_expansion(self) -> Decimal {
        self.p_stay_expansion
    }

    #[must_use]
    pub const fn p_stay_recession(self) -> Decimal {
        self.p_stay_recession
    }

    #[must_use]
    pub const fn recession_revenue_growth_shift(self) -> Decimal {
        self.recession_revenue_growth_shift
    }

    #[must_use]
    pub const fn recession_variable_cost_ratio_shift(self) -> Decimal {
        self.recession_variable_cost_ratio_shift
    }

    #[must_use]
    pub const fn recession_credit_spread_addon(self) -> Decimal {
        self.recession_credit_spread_addon
    }

    #[must_use]
    pub const fn allow_debt_refinancing_in_recession(self) -> bool {
        self.allow_debt_refinancing_in_recession
    }
}

impl<'de> Deserialize<'de> for MacroRegimeSpec {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = MacroRegimeSpecInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Raw constructor input for [`BookMultipleBuybackPolicy`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BookMultipleBuybackPolicyInput {
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub excess_cash_buyback_fraction: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub buyback_book_multiple: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub max_annual_share_retirement_fraction: Decimal,
    pub require_zero_debt_before_buybacks: bool,
}

/// Price-free surplus-cash share repurchase policy for [`CorporateDynamicsModel`].
///
/// Repurchases execute only after preferred dividends (zero unpaid arrears),
/// debt sweep (optionally requiring zero ending financial debt), and common
/// dividends, and only out of cash strictly above `target_operating_cash` when
/// pre-buyback common book equity is positive. Execution cost per retired share
/// is expressed strictly as `buyback_book_multiple * common_book_equity_per_share`
/// so the simulator remains completely price-free. Retired share counts are
/// floored to 4 decimal places against the floored whole-cent budget and annual
/// retirement cap, and settled cash is ceiled to cents
/// (`exact_cost <= buyback_cash <= budget`) so repurchases never undercharge
/// retired equity or breach the cash reserve.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BookMultipleBuybackPolicy {
    #[serde(with = "crate::exact_decimal")]
    excess_cash_buyback_fraction: Decimal,
    #[serde(with = "crate::exact_decimal")]
    buyback_book_multiple: Decimal,
    #[serde(with = "crate::exact_decimal")]
    max_annual_share_retirement_fraction: Decimal,
    require_zero_debt_before_buybacks: bool,
}

impl BookMultipleBuybackPolicy {
    /// Validate bounds for a price-free book-multiple share repurchase policy.
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters`] if any fraction or
    /// multiple lies outside its admissible domain.
    pub fn try_new(
        input: BookMultipleBuybackPolicyInput,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        if input.excess_cash_buyback_fraction < Decimal::ZERO
            || input.excess_cash_buyback_fraction > Decimal::ONE
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "excess_cash_buyback_fraction",
            ));
        }
        if input.buyback_book_multiple <= Decimal::ZERO
            || input.buyback_book_multiple > Decimal::from(20)
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "buyback_book_multiple",
            ));
        }
        if input.max_annual_share_retirement_fraction <= Decimal::ZERO
            || input.max_annual_share_retirement_fraction > Decimal::new(5, 1)
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "max_annual_share_retirement_fraction",
            ));
        }
        Ok(Self {
            excess_cash_buyback_fraction: input.excess_cash_buyback_fraction.normalize(),
            buyback_book_multiple: input.buyback_book_multiple.normalize(),
            max_annual_share_retirement_fraction: input
                .max_annual_share_retirement_fraction
                .normalize(),
            require_zero_debt_before_buybacks: input.require_zero_debt_before_buybacks,
        })
    }

    #[must_use]
    pub const fn excess_cash_buyback_fraction(self) -> Decimal {
        self.excess_cash_buyback_fraction
    }

    #[must_use]
    pub const fn buyback_book_multiple(self) -> Decimal {
        self.buyback_book_multiple
    }

    #[must_use]
    pub const fn max_annual_share_retirement_fraction(self) -> Decimal {
        self.max_annual_share_retirement_fraction
    }

    #[must_use]
    pub const fn require_zero_debt_before_buybacks(self) -> bool {
        self.require_zero_debt_before_buybacks
    }
}

impl<'de> Deserialize<'de> for BookMultipleBuybackPolicy {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = BookMultipleBuybackPolicyInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Where `initial_deferred_revenue` is carried on the opening
/// [`FirmFundamentalState`] balance sheet when attaching a
/// [`DeferredRevenueFloatPolicy`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DeferredRevenueBalanceSheetPlacement {
    /// Deferred revenue is already included inside
    /// `trade_and_accrued_current_liabilities` (so supplier payables equal
    /// `trade_and_accrued_current_liabilities - deferred_revenue` and
    /// `initial_deferred_revenue <= trade_and_accrued_current_liabilities` is
    /// enforced at rollout).
    IncludedInTradeAndAccruedCurrentLiabilities,
    /// Deferred revenue is carried inside `other_non_current_liabilities`,
    /// separately from `trade_and_accrued_current_liabilities` (so
    /// `initial_deferred_revenue <= other_non_current_liabilities` is enforced,
    /// supplier payables stay on `trade_and_accrued_current_liabilities` even
    /// when `deferred_revenue > trade_payables`, and lease-equivalent charges
    /// apply only to `other_non_current_liabilities - deferred_revenue`).
    IncludedInOtherNonCurrentLiabilities,
}

/// Raw constructor input for [`DeferredRevenueFloatPolicy`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeferredRevenueFloatPolicyInput {
    #[serde(
        serialize_with = "crate::exact_decimal::non_negative_money::serialize",
        deserialize_with = "deserialize_bounded_non_negative_money"
    )]
    pub initial_deferred_revenue: NonNegativeMoney,
    pub placement: DeferredRevenueBalanceSheetPlacement,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub target_deferred_revenue_to_revenue: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub expansion_adjustment_speed: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub contraction_unwind_speed: Decimal,
}

/// Customer-prepayment (deferred-revenue) operating float separation policy
/// for [`CorporateDynamicsModel`].
///
/// Tracks customer-funded deferred revenue independently from supplier trade
/// payables with asymmetric `expansion_adjustment_speed` on growth and
/// `contraction_unwind_speed` on contraction. The explicit [`Self::placement`]
/// declares whether opening `initial_deferred_revenue` sits inside
/// `trade_and_accrued_current_liabilities` or inside
/// `other_non_current_liabilities`, avoiding ambiguous subtraction across
/// balance sheets where `TradeAndAccruedCurrentLiabilities` and
/// `DeferredRevenue` are reported separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct DeferredRevenueFloatPolicy {
    initial_deferred_revenue: NonNegativeMoney,
    placement: DeferredRevenueBalanceSheetPlacement,
    #[serde(with = "crate::exact_decimal")]
    target_deferred_revenue_to_revenue: Decimal,
    #[serde(with = "crate::exact_decimal")]
    expansion_adjustment_speed: Decimal,
    #[serde(with = "crate::exact_decimal")]
    contraction_unwind_speed: Decimal,
}

impl DeferredRevenueFloatPolicy {
    /// Validate bounds for a deferred-revenue customer float separation policy.
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters`] when
    /// `target_deferred_revenue_to_revenue` lies outside `[0, 5]` or either
    /// adjustment speed lies outside `[0, 1]`.
    pub fn try_new(
        input: DeferredRevenueFloatPolicyInput,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        if input.target_deferred_revenue_to_revenue < Decimal::ZERO
            || input.target_deferred_revenue_to_revenue > Decimal::from(5)
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "target_deferred_revenue_to_revenue",
            ));
        }
        if input.expansion_adjustment_speed < Decimal::ZERO
            || input.expansion_adjustment_speed > Decimal::ONE
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "expansion_adjustment_speed",
            ));
        }
        if input.contraction_unwind_speed < Decimal::ZERO
            || input.contraction_unwind_speed > Decimal::ONE
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "contraction_unwind_speed",
            ));
        }
        Ok(Self {
            initial_deferred_revenue: input.initial_deferred_revenue,
            placement: input.placement,
            target_deferred_revenue_to_revenue: input
                .target_deferred_revenue_to_revenue
                .normalize(),
            expansion_adjustment_speed: input.expansion_adjustment_speed.normalize(),
            contraction_unwind_speed: input.contraction_unwind_speed.normalize(),
        })
    }

    #[must_use]
    pub const fn initial_deferred_revenue(self) -> NonNegativeMoney {
        self.initial_deferred_revenue
    }

    #[must_use]
    pub const fn placement(self) -> DeferredRevenueBalanceSheetPlacement {
        self.placement
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.initial_deferred_revenue.currency()
    }

    #[must_use]
    pub const fn target_deferred_revenue_to_revenue(self) -> Decimal {
        self.target_deferred_revenue_to_revenue
    }

    #[must_use]
    pub const fn expansion_adjustment_speed(self) -> Decimal {
        self.expansion_adjustment_speed
    }

    #[must_use]
    pub const fn contraction_unwind_speed(self) -> Decimal {
        self.contraction_unwind_speed
    }
}

impl<'de> Deserialize<'de> for DeferredRevenueFloatPolicy {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = DeferredRevenueFloatPolicyInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Raw constructor input for [`MarketSaturationPolicy`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MarketSaturationPolicyInput {
    #[serde(
        serialize_with = "crate::exact_decimal::non_negative_money::serialize",
        deserialize_with = "deserialize_bounded_non_negative_money"
    )]
    pub saturation_revenue_ceiling: NonNegativeMoney,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub mature_revenue_growth_drift: Decimal,
}

/// Explicit addressable-market saturation and reinvestment-runway fade policy
/// for [`CorporateDynamicsModel`].
///
/// Models Geoff Gannon's reinvestment-runway constraint: as revenue approaches
/// `saturation_revenue_ceiling`, structural organic revenue growth drift fades
/// linearly in exact rational arithmetic from
/// `parameters.revenue_growth_drift` toward `mature_revenue_growth_drift`:
///
/// `effective_drift = mature_drift + (base_drift - mature_drift) * max(0, 1 - prev_revenue / ceiling)`
///
/// When revenue reaches or exceeds `saturation_revenue_ceiling`, structural
/// drift locks at `mature_revenue_growth_drift`, slowing growth `CapEx` and
/// exposing how capital allocation handles maturing free cash flow.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct MarketSaturationPolicy {
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    saturation_revenue_ceiling: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal")]
    mature_revenue_growth_drift: Decimal,
}

impl MarketSaturationPolicy {
    /// Validate addressable-market saturation parameters (`ceiling > 0` and
    /// `mature_revenue_growth_drift in [-0.5, 0.5]`).
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters::OutOfRange`] when the
    /// ceiling is non-positive or mature drift falls outside `[-0.5, 0.5]`.
    pub fn try_new(
        input: MarketSaturationPolicyInput,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        if input.saturation_revenue_ceiling.amount() <= Decimal::ZERO {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "saturation_revenue_ceiling",
            ));
        }
        let drift_bound = Decimal::new(5, 1);
        if input.mature_revenue_growth_drift < -drift_bound
            || input.mature_revenue_growth_drift > drift_bound
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "mature_revenue_growth_drift",
            ));
        }
        Ok(Self {
            saturation_revenue_ceiling: input.saturation_revenue_ceiling,
            mature_revenue_growth_drift: input.mature_revenue_growth_drift.normalize(),
        })
    }

    #[must_use]
    pub const fn saturation_revenue_ceiling(self) -> NonNegativeMoney {
        self.saturation_revenue_ceiling
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.saturation_revenue_ceiling.currency()
    }

    #[must_use]
    pub const fn mature_revenue_growth_drift(self) -> Decimal {
        self.mature_revenue_growth_drift
    }
}

impl<'de> Deserialize<'de> for MarketSaturationPolicy {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = MarketSaturationPolicyInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Raw constructor input for [`CustomerAcquisitionOpexPolicy`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CustomerAcquisitionOpexPolicyInput {
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub growth_acquisition_opex_to_revenue_increment: Decimal,
}

/// Expensed growth customer-acquisition policy for [`CorporateDynamicsModel`].
///
/// Models Geoff Gannon's "hidden growth `CapEx` inside SG&A": when period
/// revenue grows above prior revenue (`delta_rev > 0`), the firm incurs
/// `growth_acquisition_opex_to_revenue_increment * delta_rev` directly inside
/// `cash_operating_expenses`, depressing reported GAAP EBIT and taxable income
/// (capturing the immediate tax shield) during rapid expansion and releasing
/// higher reported margins and cash flow once organic growth slows.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CustomerAcquisitionOpexPolicy {
    #[serde(with = "crate::exact_decimal")]
    growth_acquisition_opex_to_revenue_increment: Decimal,
}

impl CustomerAcquisitionOpexPolicy {
    /// Validate `growth_acquisition_opex_to_revenue_increment` in `[0, 5]`.
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters::OutOfRange`] when the
    /// ratio falls outside `[0, 5]`.
    pub fn try_new(
        input: CustomerAcquisitionOpexPolicyInput,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        if input.growth_acquisition_opex_to_revenue_increment < Decimal::ZERO
            || input.growth_acquisition_opex_to_revenue_increment > Decimal::from(5)
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "growth_acquisition_opex_to_revenue_increment",
            ));
        }
        Ok(Self {
            growth_acquisition_opex_to_revenue_increment: input
                .growth_acquisition_opex_to_revenue_increment
                .normalize(),
        })
    }

    #[must_use]
    pub const fn growth_acquisition_opex_to_revenue_increment(self) -> Decimal {
        self.growth_acquisition_opex_to_revenue_increment
    }
}

impl<'de> Deserialize<'de> for CustomerAcquisitionOpexPolicy {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = CustomerAcquisitionOpexPolicyInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Raw constructor input for [`CorporateDynamicsExtensions`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorporateDynamicsExtensionsInput {
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub intangible_amortization_rate: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub lease_charge_rate_on_other_non_current_liabilities: Decimal,
    pub buyback_policy: Option<BookMultipleBuybackPolicy>,
}

/// Optional statement-articulation extensions for [`CorporateDynamicsModel`]
/// activating recurring intangible amortization, lease-equivalent fixed
/// charges, and price-free surplus-cash share repurchases.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CorporateDynamicsExtensions {
    #[serde(with = "crate::exact_decimal")]
    intangible_amortization_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    lease_charge_rate_on_other_non_current_liabilities: Decimal,
    buyback_policy: Option<BookMultipleBuybackPolicy>,
}

impl CorporateDynamicsExtensions {
    /// Disabled extensions (zero intangible amortization, zero lease charges,
    /// no share repurchases), matching [`CorporateDynamicsModel::new`].
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            intangible_amortization_rate: Decimal::ZERO,
            lease_charge_rate_on_other_non_current_liabilities: Decimal::ZERO,
            buyback_policy: None,
        }
    }

    /// Validate extension rates and optional buyback policy.
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters`] when any rate lies
    /// outside `[0, 1]`.
    pub fn try_new(
        input: CorporateDynamicsExtensionsInput,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        if input.intangible_amortization_rate < Decimal::ZERO
            || input.intangible_amortization_rate > Decimal::ONE
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "intangible_amortization_rate",
            ));
        }
        if input.lease_charge_rate_on_other_non_current_liabilities < Decimal::ZERO
            || input.lease_charge_rate_on_other_non_current_liabilities > Decimal::ONE
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "lease_charge_rate_on_other_non_current_liabilities",
            ));
        }
        Ok(Self {
            intangible_amortization_rate: input.intangible_amortization_rate.normalize(),
            lease_charge_rate_on_other_non_current_liabilities: input
                .lease_charge_rate_on_other_non_current_liabilities
                .normalize(),
            buyback_policy: input.buyback_policy,
        })
    }

    #[must_use]
    pub const fn intangible_amortization_rate(self) -> Decimal {
        self.intangible_amortization_rate
    }

    #[must_use]
    pub const fn lease_charge_rate_on_other_non_current_liabilities(self) -> Decimal {
        self.lease_charge_rate_on_other_non_current_liabilities
    }

    #[must_use]
    pub const fn buyback_policy(self) -> Option<BookMultipleBuybackPolicy> {
        self.buyback_policy
    }
}

impl<'de> Deserialize<'de> for CorporateDynamicsExtensions {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = CorporateDynamicsExtensionsInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Raw constructor input for [`CorporateDynamicsParameters`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorporateDynamicsParametersInput {
    #[serde(
        serialize_with = "crate::exact_decimal::non_negative_money::serialize",
        deserialize_with = "deserialize_bounded_non_negative_money"
    )]
    pub initial_revenue: NonNegativeMoney,
    #[serde(
        serialize_with = "crate::exact_decimal::non_negative_money::serialize",
        deserialize_with = "deserialize_bounded_non_negative_money"
    )]
    pub initial_fixed_operating_costs: NonNegativeMoney,
    #[serde(
        serialize_with = "crate::exact_decimal::non_negative_money::serialize",
        deserialize_with = "deserialize_bounded_non_negative_money"
    )]
    pub initial_nol_carryforward: NonNegativeMoney,
    #[serde(
        serialize_with = "crate::exact_decimal::non_negative_money::serialize",
        deserialize_with = "deserialize_bounded_non_negative_money"
    )]
    pub initial_preferred_arrears: NonNegativeMoney,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub revenue_growth_drift: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub revenue_growth_volatility: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub initial_variable_cost_ratio: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub equilibrium_variable_cost_ratio: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub variable_cost_reversion_speed: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub variable_cost_volatility: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub fixed_cost_upward_scaling: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub fixed_cost_downward_stickiness: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub target_receivables_to_revenue: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub target_inventories_to_revenue: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub target_payables_to_revenue: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub working_capital_adjustment_speed: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub depreciation_rate_on_ppe: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub maintenance_capex_to_depreciation: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub growth_capex_to_revenue_increment: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub base_debt_interest_rate: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub distress_interest_coverage_threshold: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub distress_credit_spread_addon: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub annual_lt_debt_maturity_fraction: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub short_term_debt_paydown_fraction: Decimal,
    pub allow_debt_refinancing_when_distressed: bool,
    #[serde(deserialize_with = "deserialize_bounded_tax_rate")]
    pub statutory_tax_rate: StatutoryTaxRate,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub nol_utilization_cap: RealizationFactor,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub target_operating_cash_to_revenue: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub excess_cash_debt_sweep_fraction: Decimal,
    /// Effective periodic dividend rate applied to aggregate
    /// `prior_equity_claims` (which may combine preferred stock and
    /// non-controlling interests). Calibrate accordingly when non-controlling
    /// interests are present.
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub preferred_dividend_rate: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub common_dividend_payout_ratio: Decimal,
    pub macro_regime: MacroRegimeSpec,
}

/// Validated structural parameters for [`CorporateDynamicsModel`].
///
/// Models sticky fixed-vs-variable operating leverage, dynamic working-capital
/// absorption and negative-working-capital float unwinds, maintenance vs.
/// growth `CapEx`, NOL carryforward tax shields, endogenous coverage-tiered
/// credit spreads, debt maturity rollover freezes, excess-cash debt sweeps,
/// cumulative preferred dividend stoppers, and two-state Markov macro regimes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CorporateDynamicsParameters {
    initial_revenue: NonNegativeMoney,
    initial_fixed_operating_costs: NonNegativeMoney,
    initial_nol_carryforward: NonNegativeMoney,
    initial_preferred_arrears: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal")]
    revenue_growth_drift: Decimal,
    #[serde(with = "crate::exact_decimal")]
    revenue_growth_volatility: Decimal,
    #[serde(with = "crate::exact_decimal")]
    initial_variable_cost_ratio: Decimal,
    #[serde(with = "crate::exact_decimal")]
    equilibrium_variable_cost_ratio: Decimal,
    #[serde(with = "crate::exact_decimal")]
    variable_cost_reversion_speed: Decimal,
    #[serde(with = "crate::exact_decimal")]
    variable_cost_volatility: Decimal,
    #[serde(with = "crate::exact_decimal")]
    fixed_cost_upward_scaling: Decimal,
    #[serde(with = "crate::exact_decimal")]
    fixed_cost_downward_stickiness: Decimal,
    #[serde(with = "crate::exact_decimal")]
    target_receivables_to_revenue: Decimal,
    #[serde(with = "crate::exact_decimal")]
    target_inventories_to_revenue: Decimal,
    #[serde(with = "crate::exact_decimal")]
    target_payables_to_revenue: Decimal,
    #[serde(with = "crate::exact_decimal")]
    working_capital_adjustment_speed: Decimal,
    #[serde(with = "crate::exact_decimal")]
    depreciation_rate_on_ppe: Decimal,
    #[serde(with = "crate::exact_decimal")]
    maintenance_capex_to_depreciation: Decimal,
    #[serde(with = "crate::exact_decimal")]
    growth_capex_to_revenue_increment: Decimal,
    #[serde(with = "crate::exact_decimal")]
    base_debt_interest_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    distress_interest_coverage_threshold: Decimal,
    #[serde(with = "crate::exact_decimal")]
    distress_credit_spread_addon: Decimal,
    #[serde(with = "crate::exact_decimal")]
    annual_lt_debt_maturity_fraction: Decimal,
    #[serde(with = "crate::exact_decimal")]
    short_term_debt_paydown_fraction: Decimal,
    allow_debt_refinancing_when_distressed: bool,
    statutory_tax_rate: StatutoryTaxRate,
    nol_utilization_cap: RealizationFactor,
    #[serde(with = "crate::exact_decimal")]
    target_operating_cash_to_revenue: Decimal,
    #[serde(with = "crate::exact_decimal")]
    excess_cash_debt_sweep_fraction: Decimal,
    #[serde(with = "crate::exact_decimal")]
    preferred_dividend_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    common_dividend_payout_ratio: Decimal,
    macro_regime: MacroRegimeSpec,
}

impl CorporateDynamicsParameters {
    /// Validate single-currency anchor coherence and economic bounds on all
    /// structural corporate dynamics parameters.
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters`] when initial monetary
    /// anchors mix currencies or any rate, stickiness, target ratio, or spread
    /// lies outside its admissible domain.
    pub fn try_new(
        input: CorporateDynamicsParametersInput,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        let currency = input.initial_revenue.currency();
        for other in [
            input.initial_fixed_operating_costs.currency(),
            input.initial_nol_carryforward.currency(),
            input.initial_preferred_arrears.currency(),
        ] {
            if other != currency {
                return Err(InvalidCorporateDynamicsParameters::CurrencyMismatch {
                    expected: currency,
                    actual: other,
                });
            }
        }

        validate_unit_interval_params(&input)?;
        validate_bounded_range_params(&input)?;

        Ok(Self {
            initial_revenue: input.initial_revenue,
            initial_fixed_operating_costs: input.initial_fixed_operating_costs,
            initial_nol_carryforward: input.initial_nol_carryforward,
            initial_preferred_arrears: input.initial_preferred_arrears,
            revenue_growth_drift: input.revenue_growth_drift.normalize(),
            revenue_growth_volatility: input.revenue_growth_volatility.normalize(),
            initial_variable_cost_ratio: input.initial_variable_cost_ratio.normalize(),
            equilibrium_variable_cost_ratio: input.equilibrium_variable_cost_ratio.normalize(),
            variable_cost_reversion_speed: input.variable_cost_reversion_speed.normalize(),
            variable_cost_volatility: input.variable_cost_volatility.normalize(),
            fixed_cost_upward_scaling: input.fixed_cost_upward_scaling.normalize(),
            fixed_cost_downward_stickiness: input.fixed_cost_downward_stickiness.normalize(),
            target_receivables_to_revenue: input.target_receivables_to_revenue.normalize(),
            target_inventories_to_revenue: input.target_inventories_to_revenue.normalize(),
            target_payables_to_revenue: input.target_payables_to_revenue.normalize(),
            working_capital_adjustment_speed: input.working_capital_adjustment_speed.normalize(),
            depreciation_rate_on_ppe: input.depreciation_rate_on_ppe.normalize(),
            maintenance_capex_to_depreciation: input.maintenance_capex_to_depreciation.normalize(),
            growth_capex_to_revenue_increment: input.growth_capex_to_revenue_increment.normalize(),
            base_debt_interest_rate: input.base_debt_interest_rate.normalize(),
            distress_interest_coverage_threshold: input
                .distress_interest_coverage_threshold
                .normalize(),
            distress_credit_spread_addon: input.distress_credit_spread_addon.normalize(),
            annual_lt_debt_maturity_fraction: input.annual_lt_debt_maturity_fraction.normalize(),
            short_term_debt_paydown_fraction: input.short_term_debt_paydown_fraction.normalize(),
            allow_debt_refinancing_when_distressed: input.allow_debt_refinancing_when_distressed,
            statutory_tax_rate: input.statutory_tax_rate,
            nol_utilization_cap: input.nol_utilization_cap,
            target_operating_cash_to_revenue: input.target_operating_cash_to_revenue.normalize(),
            excess_cash_debt_sweep_fraction: input.excess_cash_debt_sweep_fraction.normalize(),
            preferred_dividend_rate: input.preferred_dividend_rate.normalize(),
            common_dividend_payout_ratio: input.common_dividend_payout_ratio.normalize(),
            macro_regime: input.macro_regime,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.initial_revenue.currency()
    }

    #[must_use]
    pub const fn initial_revenue(&self) -> NonNegativeMoney {
        self.initial_revenue
    }

    #[must_use]
    pub const fn initial_fixed_operating_costs(&self) -> NonNegativeMoney {
        self.initial_fixed_operating_costs
    }

    #[must_use]
    pub const fn initial_nol_carryforward(&self) -> NonNegativeMoney {
        self.initial_nol_carryforward
    }

    #[must_use]
    pub const fn initial_preferred_arrears(&self) -> NonNegativeMoney {
        self.initial_preferred_arrears
    }

    #[must_use]
    pub const fn macro_regime(&self) -> MacroRegimeSpec {
        self.macro_regime
    }

    /// Convert validated parameters back into their raw input struct so callers
    /// can build counterfactual stress overrides cleanly.
    #[must_use]
    pub const fn to_input(&self) -> CorporateDynamicsParametersInput {
        CorporateDynamicsParametersInput {
            initial_revenue: self.initial_revenue,
            initial_fixed_operating_costs: self.initial_fixed_operating_costs,
            initial_nol_carryforward: self.initial_nol_carryforward,
            initial_preferred_arrears: self.initial_preferred_arrears,
            revenue_growth_drift: self.revenue_growth_drift,
            revenue_growth_volatility: self.revenue_growth_volatility,
            initial_variable_cost_ratio: self.initial_variable_cost_ratio,
            equilibrium_variable_cost_ratio: self.equilibrium_variable_cost_ratio,
            variable_cost_reversion_speed: self.variable_cost_reversion_speed,
            variable_cost_volatility: self.variable_cost_volatility,
            fixed_cost_upward_scaling: self.fixed_cost_upward_scaling,
            fixed_cost_downward_stickiness: self.fixed_cost_downward_stickiness,
            target_receivables_to_revenue: self.target_receivables_to_revenue,
            target_inventories_to_revenue: self.target_inventories_to_revenue,
            target_payables_to_revenue: self.target_payables_to_revenue,
            working_capital_adjustment_speed: self.working_capital_adjustment_speed,
            depreciation_rate_on_ppe: self.depreciation_rate_on_ppe,
            maintenance_capex_to_depreciation: self.maintenance_capex_to_depreciation,
            growth_capex_to_revenue_increment: self.growth_capex_to_revenue_increment,
            base_debt_interest_rate: self.base_debt_interest_rate,
            distress_interest_coverage_threshold: self.distress_interest_coverage_threshold,
            distress_credit_spread_addon: self.distress_credit_spread_addon,
            annual_lt_debt_maturity_fraction: self.annual_lt_debt_maturity_fraction,
            short_term_debt_paydown_fraction: self.short_term_debt_paydown_fraction,
            allow_debt_refinancing_when_distressed: self.allow_debt_refinancing_when_distressed,
            statutory_tax_rate: self.statutory_tax_rate,
            nol_utilization_cap: self.nol_utilization_cap,
            target_operating_cash_to_revenue: self.target_operating_cash_to_revenue,
            excess_cash_debt_sweep_fraction: self.excess_cash_debt_sweep_fraction,
            preferred_dividend_rate: self.preferred_dividend_rate,
            common_dividend_payout_ratio: self.common_dividend_payout_ratio,
            macro_regime: self.macro_regime,
        }
    }
}

fn validate_unit_interval_params(
    input: &CorporateDynamicsParametersInput,
) -> Result<(), InvalidCorporateDynamicsParameters> {
    let checks: [(&'static str, Decimal); 13] = [
        ("revenue_growth_volatility", input.revenue_growth_volatility),
        (
            "variable_cost_reversion_speed",
            input.variable_cost_reversion_speed,
        ),
        ("variable_cost_volatility", input.variable_cost_volatility),
        ("fixed_cost_upward_scaling", input.fixed_cost_upward_scaling),
        (
            "fixed_cost_downward_stickiness",
            input.fixed_cost_downward_stickiness,
        ),
        (
            "working_capital_adjustment_speed",
            input.working_capital_adjustment_speed,
        ),
        ("depreciation_rate_on_ppe", input.depreciation_rate_on_ppe),
        ("base_debt_interest_rate", input.base_debt_interest_rate),
        (
            "distress_credit_spread_addon",
            input.distress_credit_spread_addon,
        ),
        (
            "annual_lt_debt_maturity_fraction",
            input.annual_lt_debt_maturity_fraction,
        ),
        (
            "short_term_debt_paydown_fraction",
            input.short_term_debt_paydown_fraction,
        ),
        (
            "excess_cash_debt_sweep_fraction",
            input.excess_cash_debt_sweep_fraction,
        ),
        (
            "common_dividend_payout_ratio",
            input.common_dividend_payout_ratio,
        ),
    ];
    for (name, val) in checks {
        if val < Decimal::ZERO || val > Decimal::ONE {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(name));
        }
    }
    if input.preferred_dividend_rate < Decimal::ZERO || input.preferred_dividend_rate > Decimal::ONE
    {
        return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
            "preferred_dividend_rate",
        ));
    }
    Ok(())
}

fn validate_bounded_range_params(
    input: &CorporateDynamicsParametersInput,
) -> Result<(), InvalidCorporateDynamicsParameters> {
    let range_checks: [(&'static str, Decimal, Decimal, Decimal); 10] = [
        (
            "revenue_growth_drift",
            input.revenue_growth_drift,
            Decimal::new(-5, 1),
            Decimal::ONE,
        ),
        (
            "initial_variable_cost_ratio",
            input.initial_variable_cost_ratio,
            Decimal::ZERO,
            Decimal::new(15, 1),
        ),
        (
            "equilibrium_variable_cost_ratio",
            input.equilibrium_variable_cost_ratio,
            Decimal::ZERO,
            Decimal::new(12, 1),
        ),
        (
            "target_receivables_to_revenue",
            input.target_receivables_to_revenue,
            Decimal::ZERO,
            Decimal::from(2),
        ),
        (
            "target_inventories_to_revenue",
            input.target_inventories_to_revenue,
            Decimal::ZERO,
            Decimal::from(2),
        ),
        (
            "target_payables_to_revenue",
            input.target_payables_to_revenue,
            Decimal::ZERO,
            Decimal::from(2),
        ),
        (
            "maintenance_capex_to_depreciation",
            input.maintenance_capex_to_depreciation,
            Decimal::ZERO,
            Decimal::from(5),
        ),
        (
            "growth_capex_to_revenue_increment",
            input.growth_capex_to_revenue_increment,
            Decimal::ZERO,
            Decimal::from(5),
        ),
        (
            "distress_interest_coverage_threshold",
            input.distress_interest_coverage_threshold,
            Decimal::ZERO,
            Decimal::from(20),
        ),
        (
            "target_operating_cash_to_revenue",
            input.target_operating_cash_to_revenue,
            Decimal::ZERO,
            Decimal::from(2),
        ),
    ];
    for (name, val, min, max) in range_checks {
        if val < min || val > max {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(name));
        }
    }
    Ok(())
}

impl<'de> Deserialize<'de> for CorporateDynamicsParameters {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = CorporateDynamicsParametersInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Why a [`CorporateDynamicsParameters`] or [`MacroRegimeSpec`] configuration
/// was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCorporateDynamicsParameters {
    #[error("initial anchor currency mismatch: expected {expected}, found {actual}")]
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    #[error("parameter `{0}` must lie in [0, 1]")]
    OutOfUnitInterval(&'static str),
    #[error("parameter `{0}` falls outside its admissible economic range")]
    OutOfRange(&'static str),
    #[error("debt rollover schedule contains a tranche maturing on or before its anchor date")]
    PastDueDebtTranche,
}

/// Why [`CorporateDynamicsModel`] failed to propose a reporting period.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CorporateDynamicsError {
    #[error("parameter currency {expected} does not match firm state currency {actual}")]
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    #[error(
        "period {period:?} has duration {days} days, outside the annual bounds {MIN_ANNUAL_PERIOD_DAYS}..={MAX_ANNUAL_PERIOD_DAYS}"
    )]
    NonAnnualPeriod { period: FiscalPeriod, days: i64 },
    #[error(
        "period starting {next_start} is not contiguous with previous boundary date {previous_end}"
    )]
    NonContiguousPeriod {
        previous_end: CivilDate,
        next_start: CivilDate,
    },
    #[error("deterministic unit sampler returned a draw outside [0.0, 1.0)")]
    InvalidSamplerDraw,
    #[error("corporate dynamics arithmetic overflowed representable decimal bounds")]
    ArithmeticOverflow,
    #[error(
        "exact balance, reserve, or stock-gap calculation requires more precision than Decimal can represent"
    )]
    InexactBalance,
    #[error(
        "debt schedule anchor date {schedule_as_of} does not match firm opening state date {state_as_of}"
    )]
    DebtScheduleDateMismatch {
        schedule_as_of: CivilDate,
        state_as_of: CivilDate,
    },
    #[error(
        "debt schedule current and non-current principals do not match opening short-term and long-term debt"
    )]
    DebtSchedulePrincipalMismatch,
    #[error("initial deferred revenue exceeds its declared opening balance-sheet host liability")]
    DeferredRevenueExceedsHostLiability,
}

impl From<ArithmeticOverflow> for CorporateDynamicsError {
    fn from(_: ArithmeticOverflow) -> Self {
        Self::ArithmeticOverflow
    }
}

/// Per-period economic and capital-structure diagnostics recorded by
/// [`CorporateDynamicsModel`] for every proposed period (including the failed
/// period of an insolvent path).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CorporateDynamicsStepDiagnostics {
    period: FiscalPeriod,
    regime: MacroCreditRegime,
    #[serde(with = "crate::exact_decimal")]
    realized_revenue_growth: Decimal,
    #[serde(with = "crate::exact_decimal")]
    realized_variable_cost_ratio: Decimal,
    fixed_operating_costs: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal")]
    effective_interest_rate: Decimal,
    is_credit_distressed: bool,
    refinancing_blocked: bool,
    nol_used: NonNegativeMoney,
    ending_nol_carryforward: NonNegativeMoney,
    working_capital_cash_absorption: Money,
    maintenance_capex: NonNegativeMoney,
    growth_capex: NonNegativeMoney,
    mandatory_debt_paydown: NonNegativeMoney,
    excess_cash_debt_sweep: NonNegativeMoney,
    preferred_dividends_paid: NonNegativeMoney,
    ending_preferred_arrears: NonNegativeMoney,
    common_dividend_gated: bool,
    intangible_amortization: NonNegativeMoney,
    lease_equivalent_charges: NonNegativeMoney,
    share_buyback_cash: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal")]
    shares_retired: Decimal,
    maturing_debt_principal: NonNegativeMoney,
    refinanced_debt_principal: NonNegativeMoney,
    delta_deferred_revenue: Money,
    ending_deferred_revenue: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal")]
    effective_revenue_growth_drift: Decimal,
    growth_customer_acquisition_opex: NonNegativeMoney,
}

impl CorporateDynamicsStepDiagnostics {
    #[must_use]
    pub const fn period(&self) -> FiscalPeriod {
        self.period
    }

    #[must_use]
    pub const fn regime(&self) -> MacroCreditRegime {
        self.regime
    }

    #[must_use]
    pub const fn realized_revenue_growth(&self) -> Decimal {
        self.realized_revenue_growth
    }

    #[must_use]
    pub const fn realized_variable_cost_ratio(&self) -> Decimal {
        self.realized_variable_cost_ratio
    }

    #[must_use]
    pub const fn fixed_operating_costs(&self) -> NonNegativeMoney {
        self.fixed_operating_costs
    }

    #[must_use]
    pub const fn effective_interest_rate(&self) -> Decimal {
        self.effective_interest_rate
    }

    #[must_use]
    pub const fn is_credit_distressed(&self) -> bool {
        self.is_credit_distressed
    }

    /// True when a strictly positive maturing debt obligation (long-term debt
    /// in aggregate mode, or any maturing tranche including current portion
    /// under a [`DebtRolloverSchedule`]) could not be refinanced because credit
    /// markets were frozen in recession or because distress barred rollover.
    #[must_use]
    pub const fn refinancing_blocked(&self) -> bool {
        self.refinancing_blocked
    }

    #[must_use]
    pub const fn nol_used(&self) -> NonNegativeMoney {
        self.nol_used
    }

    #[must_use]
    pub const fn ending_nol_carryforward(&self) -> NonNegativeMoney {
        self.ending_nol_carryforward
    }

    /// Net cash absorbed by operating working capital
    /// (`delta_receivables + delta_inventories - delta_payables - delta_other_non_current_liabilities`).
    /// Negative values indicate customer/supplier-funded working-capital float
    /// inflows, including customer prepayments under either
    /// [`DeferredRevenueBalanceSheetPlacement`].
    #[must_use]
    pub const fn working_capital_cash_absorption(&self) -> Money {
        self.working_capital_cash_absorption
    }

    #[must_use]
    pub const fn maintenance_capex(&self) -> NonNegativeMoney {
        self.maintenance_capex
    }

    #[must_use]
    pub const fn growth_capex(&self) -> NonNegativeMoney {
        self.growth_capex
    }

    #[must_use]
    pub const fn mandatory_debt_paydown(&self) -> NonNegativeMoney {
        self.mandatory_debt_paydown
    }

    #[must_use]
    pub const fn excess_cash_debt_sweep(&self) -> NonNegativeMoney {
        self.excess_cash_debt_sweep
    }

    #[must_use]
    pub const fn preferred_dividends_paid(&self) -> NonNegativeMoney {
        self.preferred_dividends_paid
    }

    #[must_use]
    pub const fn ending_preferred_arrears(&self) -> NonNegativeMoney {
        self.ending_preferred_arrears
    }

    /// True when common dividends were reduced or suspended by unpaid preferred
    /// arrears or the operating-cash liquidity buffer.
    #[must_use]
    pub const fn common_dividend_gated(&self) -> bool {
        self.common_dividend_gated
    }

    #[must_use]
    pub const fn intangible_amortization(&self) -> NonNegativeMoney {
        self.intangible_amortization
    }

    #[must_use]
    pub const fn lease_equivalent_charges(&self) -> NonNegativeMoney {
        self.lease_equivalent_charges
    }

    #[must_use]
    pub const fn share_buyback_cash(&self) -> NonNegativeMoney {
        self.share_buyback_cash
    }

    #[must_use]
    pub const fn shares_retired(&self) -> Decimal {
        self.shares_retired
    }

    /// Maturing debt principal wall scheduled in this period (aggregate
    /// maturing long-term debt in aggregate mode, or exact sum of tranches with
    /// `maturity_date <= period.end()` under a [`DebtRolloverSchedule`]).
    #[must_use]
    pub const fn maturing_debt_principal(&self) -> NonNegativeMoney {
        self.maturing_debt_principal
    }

    /// Maturing debt principal rolled forward into replacement debt this period
    /// (after mandatory paydowns or excess-cash sweeps under a
    /// [`DebtRolloverSchedule`]).
    #[must_use]
    pub const fn refinanced_debt_principal(&self) -> NonNegativeMoney {
        self.refinanced_debt_principal
    }

    /// Net period change in customer deferred-revenue float (positive indicates
    /// cash-generating customer prepayments; negative indicates float unwind).
    /// Zero when [`DeferredRevenueFloatPolicy`] is not attached.
    #[must_use]
    pub const fn delta_deferred_revenue(&self) -> Money {
        self.delta_deferred_revenue
    }

    /// Ending deferred-revenue customer float balance tracked inside its
    /// declared host liability (`trade_and_accrued_current_liabilities` or
    /// `other_non_current_liabilities` per [`DeferredRevenueFloatPolicy::placement`]).
    /// Zero when [`DeferredRevenueFloatPolicy`] is not attached.
    #[must_use]
    pub const fn ending_deferred_revenue(&self) -> NonNegativeMoney {
        self.ending_deferred_revenue
    }

    /// Structural organic revenue growth drift applied this period after any
    /// [`MarketSaturationPolicy`] headroom fade (equals
    /// `parameters.revenue_growth_drift` when saturation is not attached).
    #[must_use]
    pub const fn effective_revenue_growth_drift(&self) -> Decimal {
        self.effective_revenue_growth_drift
    }

    /// Growth customer-acquisition spend expensed inside
    /// `cash_operating_expenses` this period under a
    /// [`CustomerAcquisitionOpexPolicy`]. Zero when not attached or when
    /// revenue did not grow above prior period revenue.
    #[must_use]
    pub const fn growth_customer_acquisition_opex(&self) -> NonNegativeMoney {
        self.growth_customer_acquisition_opex
    }
}

/// One projected [`FundamentalTrajectory`] paired with its per-period
/// [`CorporateDynamicsStepDiagnostics`].
///
/// For going-concern paths, `step_diagnostics.len() == trajectory.transitions().len()`.
/// For insolvent paths, `step_diagnostics.len() == trajectory.transitions().len() + 1`,
/// with the final diagnostic entry recording the failed period's macro regime,
/// refinancing freeze, and credit-distress drivers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CorporateDynamicsTrajectory {
    trajectory: FundamentalTrajectory,
    initial_preferred_arrears: NonNegativeMoney,
    step_diagnostics: Box<[CorporateDynamicsStepDiagnostics]>,
}

impl CorporateDynamicsTrajectory {
    #[must_use]
    pub const fn trajectory(&self) -> &FundamentalTrajectory {
        &self.trajectory
    }

    #[must_use]
    pub fn into_trajectory(self) -> FundamentalTrajectory {
        self.trajectory
    }

    #[must_use]
    pub fn step_diagnostics(&self) -> &[CorporateDynamicsStepDiagnostics] {
        &self.step_diagnostics
    }

    /// Ending unpaid cumulative preferred dividend arrears for this path
    /// (falling back to `initial_preferred_arrears` for zero-period paths).
    #[must_use]
    pub fn terminal_preferred_arrears(&self) -> NonNegativeMoney {
        self.step_diagnostics.last().map_or(
            self.initial_preferred_arrears,
            CorporateDynamicsStepDiagnostics::ending_preferred_arrears,
        )
    }

    /// Evaluate enterprise intrinsic equity value for this trajectory, applying
    /// this path's exact simulated [`Self::terminal_preferred_arrears`] as the
    /// terminal `cumulative_preferred_arrears` adjustment so unpaid arrears are
    /// deducted exactly once.
    ///
    /// # Errors
    /// Returns [`EnterpriseValuationError`] if currency validation or valuation
    /// arithmetic fails.
    pub fn enterprise_valuation(
        &self,
        lens: EnterpriseValuationLens,
        base_adjustments: Option<TerminalStructureAdjustments>,
    ) -> Result<EnterpriseTrajectoryValuation, EnterpriseValuationError> {
        let adjusted = TerminalStructureAdjustments::with_simulated_preferred_arrears(
            base_adjustments,
            self.terminal_preferred_arrears(),
        )?;
        EnterpriseTrajectoryValuation::evaluate(&self.trajectory, lens, adjusted)
    }
}

/// Bounded ensemble produced by [`CorporateDynamicsModel::rollout_ensemble`],
/// pairing a standard [`TrajectoryEnsemble`] with per-path step diagnostics
/// and path-specific terminal preferred-arrears valuation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CorporateDynamicsEnsemble {
    ensemble: TrajectoryEnsemble,
    initial_preferred_arrears: NonNegativeMoney,
    path_diagnostics: Box<[Box<[CorporateDynamicsStepDiagnostics]>]>,
}

impl CorporateDynamicsEnsemble {
    /// Return the underlying [`TrajectoryEnsemble`].
    ///
    /// Note that unpaid cumulative preferred dividend arrears are tracked per
    /// path in [`Self::path_diagnostics`] rather than inside the balance sheet
    /// (`net_prior_equity_change` stays zero). Callers valuing firms with
    /// cumulative preferred equity should use
    /// [`Self::enterprise_value_distribution`] so each path's own terminal
    /// preferred arrears are deducted exactly once.
    #[must_use]
    pub const fn trajectory_ensemble(&self) -> &TrajectoryEnsemble {
        &self.ensemble
    }

    #[must_use]
    pub fn path_diagnostics(&self) -> &[Box<[CorporateDynamicsStepDiagnostics]>] {
        &self.path_diagnostics
    }

    /// Evaluate enterprise intrinsic equity value across every path in this
    /// ensemble, applying each path's own simulated ending preferred dividend
    /// arrears exactly once as its terminal `cumulative_preferred_arrears`
    /// adjustment.
    ///
    /// # Errors
    /// Returns [`EnterpriseValuationError`] if currency validation or valuation
    /// arithmetic fails on any path.
    pub fn enterprise_value_distribution(
        &self,
        lens: EnterpriseValuationLens,
        base_adjustments: Option<TerminalStructureAdjustments>,
    ) -> Result<EnterpriseIntrinsicValueDistribution, EnterpriseValuationError> {
        let mut valuations = Vec::with_capacity(self.ensemble.trajectories().len());
        for (trajectory, steps) in self
            .ensemble
            .trajectories()
            .iter()
            .zip(self.path_diagnostics.iter())
        {
            let terminal_arrears = steps.last().map_or(
                self.initial_preferred_arrears,
                CorporateDynamicsStepDiagnostics::ending_preferred_arrears,
            );
            let adjusted = TerminalStructureAdjustments::with_simulated_preferred_arrears(
                base_adjustments,
                terminal_arrears,
            )?;
            valuations.push(EnterpriseTrajectoryValuation::evaluate(
                trajectory, lens, adjusted,
            )?);
        }
        EnterpriseIntrinsicValueDistribution::from_valuations(&self.ensemble, &valuations)
    }

    /// Fraction of executed paths that experienced at least one period where a
    /// strictly positive maturing debt obligation (long-term in aggregate mode,
    /// or any maturing tranche under a [`DebtRolloverSchedule`]) could not be
    /// refinanced.
    #[must_use]
    pub fn refinancing_blocked_path_fraction(&self) -> Decimal {
        let total = self.path_diagnostics.len();
        if total == 0 {
            return Decimal::ZERO;
        }
        let blocked = self
            .path_diagnostics
            .iter()
            .filter(|steps| {
                steps
                    .iter()
                    .any(CorporateDynamicsStepDiagnostics::refinancing_blocked)
            })
            .count();
        (Decimal::from(blocked) / Decimal::from(total)).normalize()
    }

    /// Fraction of executed paths that experienced at least one period with
    /// unpaid cumulative preferred dividend arrears.
    #[must_use]
    pub fn preferred_arrears_path_fraction(&self) -> Decimal {
        let total = self.path_diagnostics.len();
        if total == 0 {
            return Decimal::ZERO;
        }
        let arrears = self
            .path_diagnostics
            .iter()
            .filter(|steps| {
                steps
                    .iter()
                    .any(|s| !s.ending_preferred_arrears.amount().is_zero())
            })
            .count();
        (Decimal::from(arrears) / Decimal::from(total)).normalize()
    }

    /// Fraction of all simulated periods spent in [`MacroCreditRegime::Recession`].
    #[must_use]
    pub fn recession_period_fraction(&self) -> Decimal {
        let total_steps: usize = self.path_diagnostics.iter().map(|s| s.len()).sum();
        if total_steps == 0 {
            return Decimal::ZERO;
        }
        let recession_steps: usize = self
            .path_diagnostics
            .iter()
            .flat_map(|s| s.iter())
            .filter(|step| step.regime == MacroCreditRegime::Recession)
            .count();
        (Decimal::from(recession_steps) / Decimal::from(total_steps)).normalize()
    }
}

/// High-verisimilitude structural corporate dynamics simulator.
///
/// Immutable and thread-safe (`Clone + Send + Sync`): each call to
/// [`Self::rollout`] or [`Self::rollout_ensemble`] runs a path-local Markov
/// macro-credit state, sticky fixed-cost operating leverage, dynamic working
/// capital, maintenance/growth `CapEx` split, NOL tax carryforwards, endogenous
/// distress spreads, refinancing freezes, excess-cash debt sweeps, and
/// cumulative preferred dividend stoppers while delegating every accounting
/// transition to [`FundamentalTrajectory::rollout`].
///
/// Each simulated period consumes exactly 7 draws from the caller-supplied
/// [`DeterministicUnitSampler`] regardless of parameter values, enabling
/// synchronized common-random-numbers (CRN) counterfactual stress testing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CorporateDynamicsModel {
    params: CorporateDynamicsParameters,
    extensions: CorporateDynamicsExtensions,
    debt_schedule: Option<DebtRolloverSchedule>,
    deferred_revenue_float: Option<DeferredRevenueFloatPolicy>,
    market_saturation: Option<MarketSaturationPolicy>,
    customer_acquisition_opex: Option<CustomerAcquisitionOpexPolicy>,
}

impl CorporateDynamicsModel {
    #[must_use]
    pub const fn new(params: CorporateDynamicsParameters) -> Self {
        Self {
            params,
            extensions: CorporateDynamicsExtensions::disabled(),
            debt_schedule: None,
            deferred_revenue_float: None,
            market_saturation: None,
            customer_acquisition_opex: None,
        }
    }

    /// Construct a [`CorporateDynamicsModel`] with explicit intangible
    /// amortization, lease-charge, and price-free share-repurchase extensions.
    #[must_use]
    pub const fn with_extensions(
        params: CorporateDynamicsParameters,
        extensions: CorporateDynamicsExtensions,
    ) -> Self {
        Self {
            params,
            extensions,
            debt_schedule: None,
            deferred_revenue_float: None,
            market_saturation: None,
            customer_acquisition_opex: None,
        }
    }

    /// Attach a multi-tranche [`DebtRolloverSchedule`] whose currency matches
    /// [`Self::parameters`].
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters::CurrencyMismatch`] when
    /// `schedule.currency()` differs from `self.parameters().currency()`.
    pub fn try_with_debt_schedule(
        mut self,
        schedule: DebtRolloverSchedule,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        let expected = self.params.currency();
        let actual = schedule.currency();
        if expected != actual {
            return Err(InvalidCorporateDynamicsParameters::CurrencyMismatch { expected, actual });
        }
        self.debt_schedule = Some(schedule);
        Ok(self)
    }

    /// Attach a [`DeferredRevenueFloatPolicy`] tracking customer prepayments
    /// inside their declared balance-sheet host liability
    /// (`trade_and_accrued_current_liabilities` or
    /// `other_non_current_liabilities`).
    ///
    /// When calibrating from a [`scuro::NormalizedPanel`] with
    /// [`DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities`],
    /// prefer [`crate::HydratedCorporateDynamicsBaseline::build_model_with_deferred_revenue_float`]
    /// so `lease_charge_rate_on_other_non_current_liabilities` is calibrated on
    /// the matching non-deferred lease liability base.
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters::CurrencyMismatch`] when
    /// `policy.currency()` differs from `self.parameters().currency()`.
    pub fn try_with_deferred_revenue_float(
        mut self,
        policy: DeferredRevenueFloatPolicy,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        let expected = self.params.currency();
        let actual = policy.currency();
        if expected != actual {
            return Err(InvalidCorporateDynamicsParameters::CurrencyMismatch { expected, actual });
        }
        self.deferred_revenue_float = Some(policy);
        Ok(self)
    }

    /// Attach a [`MarketSaturationPolicy`] whose ceiling currency matches
    /// [`Self::parameters`].
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters::CurrencyMismatch`] when
    /// `policy.currency()` differs from `self.parameters().currency()`.
    pub fn try_with_market_saturation(
        mut self,
        policy: MarketSaturationPolicy,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        let expected = self.params.currency();
        let actual = policy.currency();
        if expected != actual {
            return Err(InvalidCorporateDynamicsParameters::CurrencyMismatch { expected, actual });
        }
        self.market_saturation = Some(policy);
        Ok(self)
    }

    /// Attach a [`CustomerAcquisitionOpexPolicy`] expensing incremental
    /// growth customer-acquisition outlays directly through
    /// `cash_operating_expenses`.
    #[must_use]
    pub const fn with_customer_acquisition_opex(
        mut self,
        policy: CustomerAcquisitionOpexPolicy,
    ) -> Self {
        self.customer_acquisition_opex = Some(policy);
        self
    }

    #[must_use]
    pub const fn parameters(&self) -> &CorporateDynamicsParameters {
        &self.params
    }

    #[must_use]
    pub const fn extensions(&self) -> CorporateDynamicsExtensions {
        self.extensions
    }

    #[must_use]
    pub const fn debt_schedule(&self) -> Option<&DebtRolloverSchedule> {
        self.debt_schedule.as_ref()
    }

    #[must_use]
    pub const fn deferred_revenue_float(&self) -> Option<DeferredRevenueFloatPolicy> {
        self.deferred_revenue_float
    }

    #[must_use]
    pub const fn market_saturation(&self) -> Option<MarketSaturationPolicy> {
        self.market_saturation
    }

    #[must_use]
    pub const fn customer_acquisition_opex(&self) -> Option<CustomerAcquisitionOpexPolicy> {
        self.customer_acquisition_opex
    }

    /// Roll out one accounting-admissible annual trajectory and its per-period
    /// structural diagnostics using the caller-supplied deterministic sampler.
    ///
    /// Validates upfront (before consuming any sampler draws) that `periods`
    /// contains at most [`MAX_TRAJECTORY_PERIODS`] entries and forms a
    /// contiguous sequence of annual periods (`364..=371` inclusive days)
    /// beginning immediately after `initial_state.as_of()`.
    ///
    /// # Errors
    /// Returns [`RolloutError::Model`] on currency mismatch, non-annual or
    /// non-contiguous periods, invalid sampler draws, or arithmetic errors, or
    /// [`RolloutError::Trajectory`] on causality or period-count violations.
    pub fn rollout<S: DeterministicUnitSampler>(
        &self,
        cutoff: KnowledgeTime,
        initial_state: FirmFundamentalState,
        periods: impl IntoIterator<Item = FiscalPeriod>,
        sampler: &mut S,
    ) -> Result<CorporateDynamicsTrajectory, RolloutError<CorporateDynamicsError>> {
        let validated_periods = collect_and_validate_schedule(initial_state.as_of(), periods)?;
        let initial_debt_book = self
            .debt_schedule
            .as_ref()
            .map(DebtRolloverSchedule::initial_active_tranches);
        let initial_deferred_revenue = self
            .deferred_revenue_float
            .map_or(Decimal::ZERO, |pol| pol.initial_deferred_revenue.amount());
        let runner = PathRunner {
            params: self.params,
            extensions: self.extensions,
            debt_schedule: self.debt_schedule.as_ref(),
            deferred_revenue_float: self.deferred_revenue_float,
            market_saturation: self.market_saturation,
            customer_acquisition_opex: self.customer_acquisition_opex,
            state: RefCell::new(PathState {
                regime: self.params.macro_regime.initial_regime,
                prev_revenue: self.params.initial_revenue.amount(),
                fixed_operating_costs: self.params.initial_fixed_operating_costs.amount(),
                variable_cost_ratio: self.params.initial_variable_cost_ratio,
                nol_carryforward: self.params.initial_nol_carryforward.amount(),
                preferred_arrears: self.params.initial_preferred_arrears.amount(),
                deferred_revenue: initial_deferred_revenue,
                debt_book: initial_debt_book,
            }),
            diagnostics: RefCell::new(Vec::new()),
        };

        let trajectory = FundamentalTrajectory::rollout(
            cutoff,
            initial_state,
            validated_periods,
            &runner,
            sampler,
        )?;
        let step_diagnostics = runner.diagnostics.into_inner().into_boxed_slice();
        Ok(CorporateDynamicsTrajectory {
            trajectory,
            initial_preferred_arrears: self.params.initial_preferred_arrears,
            step_diagnostics,
        })
    }

    /// Roll out `num_paths` independent deterministic trajectories using
    /// [`SplitMixUnitSampler::for_path`], returning a coherent
    /// [`CorporateDynamicsEnsemble`].
    ///
    /// Validates `num_paths`, [`MAX_TRAJECTORY_PERIODS`], and annual period
    /// contiguity upfront before allocating or executing any path.
    ///
    /// # Errors
    /// Returns [`EnsembleRolloutError`] if `num_paths` is zero or exceeds
    /// [`MAX_ENSEMBLE_TRAJECTORIES`], the period schedule violates bounds or
    /// annual contiguity, or any trajectory rollout fails.
    pub fn rollout_ensemble(
        &self,
        cutoff: KnowledgeTime,
        initial_state: &FirmFundamentalState,
        periods: &[FiscalPeriod],
        base_seed: u64,
        num_paths: usize,
    ) -> Result<CorporateDynamicsEnsemble, EnsembleRolloutError<CorporateDynamicsError>> {
        if num_paths == 0 {
            return Err(EnsembleRolloutError::Ensemble(
                InvalidTrajectoryEnsemble::Empty,
            ));
        }
        if num_paths > MAX_ENSEMBLE_TRAJECTORIES {
            return Err(EnsembleRolloutError::Ensemble(
                InvalidTrajectoryEnsemble::TooManyTrajectories {
                    limit: MAX_ENSEMBLE_TRAJECTORIES,
                },
            ));
        }
        let validated_periods =
            collect_and_validate_schedule(initial_state.as_of(), periods.iter().copied())
                .map_err(EnsembleRolloutError::Rollout)?;

        let mut trajectories = Vec::with_capacity(num_paths);
        let mut path_diagnostics = Vec::with_capacity(num_paths);
        for path_index in 0..num_paths {
            let mut sampler = SplitMixUnitSampler::for_path(base_seed, path_index);
            let outcome = self
                .rollout(
                    cutoff,
                    initial_state.clone(),
                    validated_periods.iter().copied(),
                    &mut sampler,
                )
                .map_err(EnsembleRolloutError::Rollout)?;
            trajectories.push(outcome.trajectory);
            path_diagnostics.push(outcome.step_diagnostics);
        }

        let ensemble =
            TrajectoryEnsemble::try_new(trajectories).map_err(EnsembleRolloutError::Ensemble)?;
        Ok(CorporateDynamicsEnsemble {
            ensemble,
            initial_preferred_arrears: self.params.initial_preferred_arrears,
            path_diagnostics: path_diagnostics.into_boxed_slice(),
        })
    }
}

#[derive(Debug, Clone)]
struct PathState {
    regime: MacroCreditRegime,
    prev_revenue: Decimal,
    fixed_operating_costs: Decimal,
    variable_cost_ratio: Decimal,
    nol_carryforward: Decimal,
    preferred_arrears: Decimal,
    deferred_revenue: Decimal,
    debt_book: Option<ActiveDebtBook>,
}

struct PathRunner<'a> {
    params: CorporateDynamicsParameters,
    extensions: CorporateDynamicsExtensions,
    debt_schedule: Option<&'a DebtRolloverSchedule>,
    deferred_revenue_float: Option<DeferredRevenueFloatPolicy>,
    market_saturation: Option<MarketSaturationPolicy>,
    customer_acquisition_opex: Option<CustomerAcquisitionOpexPolicy>,
    state: RefCell<PathState>,
    diagnostics: RefCell<Vec<CorporateDynamicsStepDiagnostics>>,
}

impl FundamentalTransitionModel for PathRunner<'_> {
    type Error = CorporateDynamicsError;

    fn validate_rollout(
        &self,
        _cutoff: KnowledgeTime,
        initial_state: &FirmFundamentalState,
    ) -> Result<(), Self::Error> {
        let expected = self.params.currency();
        let actual = initial_state.currency();
        if expected != actual {
            return Err(CorporateDynamicsError::CurrencyMismatch { expected, actual });
        }
        if let Some(schedule) = self.debt_schedule {
            schedule.validate_against_opening_state(
                initial_state.as_of(),
                actual,
                initial_state.short_term_debt().amount(),
                initial_state.long_term_debt().amount(),
            )?;
        }
        if let Some(policy) = self.deferred_revenue_float {
            if policy.currency() != actual {
                return Err(CorporateDynamicsError::CurrencyMismatch {
                    expected: policy.currency(),
                    actual,
                });
            }
            let host_liability = match policy.placement {
                DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities => {
                    initial_state
                        .trade_and_accrued_current_liabilities()
                        .amount()
                }
                DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities => {
                    initial_state.other_non_current_liabilities().amount()
                }
            };
            if policy.initial_deferred_revenue.amount() > host_liability {
                return Err(CorporateDynamicsError::DeferredRevenueExceedsHostLiability);
            }
        }
        if let Some(sat) = self.market_saturation
            && sat.currency() != actual
        {
            return Err(CorporateDynamicsError::CurrencyMismatch {
                expected: sat.currency(),
                actual,
            });
        }
        Ok(())
    }

    fn propose_period<S: DeterministicUnitSampler>(
        &self,
        current_state: &FirmFundamentalState,
        _history: &[AdmissiblePeriodTransition],
        period: FiscalPeriod,
        sampler: &mut S,
    ) -> Result<PeriodFlowProposal, Self::Error> {
        let expected = self.params.currency();
        let actual = current_state.currency();
        if expected != actual {
            return Err(CorporateDynamicsError::CurrencyMismatch { expected, actual });
        }

        let prev = self.state.borrow().clone();
        let (proposal, next_state, diag) = step_corporate_dynamics(
            &self.params,
            self.extensions,
            self.debt_schedule,
            self.deferred_revenue_float,
            self.market_saturation,
            self.customer_acquisition_opex,
            current_state,
            &prev,
            period,
            sampler,
        )?;
        *self.state.borrow_mut() = next_state;
        self.diagnostics.borrow_mut().push(diag);
        Ok(proposal)
    }
}

struct OperatingStep {
    revenue: Decimal,
    effective_drift: Decimal,
    realized_growth: Decimal,
    realized_var_cost_ratio: Decimal,
    next_var_cost_ratio: Decimal,
    fixed_operating_costs: Decimal,
    growth_acquisition_opex: Decimal,
    cash_opex: Decimal,
    depreciation: Decimal,
    intangible_amortization: Decimal,
    maint_capex: Decimal,
    growth_capex: Decimal,
    capex: Decimal,
    delta_receivables: Decimal,
    delta_inventories: Decimal,
    delta_payables: Decimal,
    delta_other_ncl: Decimal,
    delta_deferred_revenue: Decimal,
    next_deferred_revenue: Decimal,
    wc_cash_absorption: Decimal,
    ebit: Decimal,
}

#[allow(clippy::too_many_arguments)]
fn step_corporate_dynamics<S: DeterministicUnitSampler>(
    p: &CorporateDynamicsParameters,
    ext: CorporateDynamicsExtensions,
    debt_schedule: Option<&DebtRolloverSchedule>,
    deferred_revenue_float: Option<DeferredRevenueFloatPolicy>,
    market_saturation: Option<MarketSaturationPolicy>,
    customer_acquisition_opex: Option<CustomerAcquisitionOpexPolicy>,
    current_state: &FirmFundamentalState,
    prev: &PathState,
    period: FiscalPeriod,
    sampler: &mut S,
) -> Result<
    (
        PeriodFlowProposal,
        PathState,
        CorporateDynamicsStepDiagnostics,
    ),
    CorporateDynamicsError,
> {
    let currency = current_state.currency();

    // Always consume exactly 7 draws per period (1 regime + 3 revenue + 3 variable cost)
    // to preserve Common Random Numbers synchronization across counterfactual stress scenarios.
    let regime_draw = next_valid_unit(sampler)?;
    let rev_shock = symmetric_innovation(sampler)?;
    let var_cost_shock = symmetric_innovation(sampler)?;

    let regime = next_macro_regime(prev.regime, p.macro_regime, regime_draw);
    let op = compute_operating_step(
        p,
        ext,
        deferred_revenue_float,
        market_saturation,
        customer_acquisition_opex,
        current_state,
        prev,
        regime,
        rev_shock,
        var_cost_shock,
    )?;

    let fin = compute_financing_and_tax_step(
        p,
        ext,
        debt_schedule,
        deferred_revenue_float,
        current_state,
        prev,
        regime,
        period,
        &op,
    )?;

    let zero = Money::zero(currency);
    let zero_nn = NonNegativeMoney::zero(currency);
    let proposal = PeriodFlowProposal {
        revenue: nn_money(op.revenue, currency),
        cash_operating_expenses: nn_money(op.cash_opex, currency),
        depreciation_and_amortization_ppe: nn_money(op.depreciation, currency),
        intangible_amortization: nn_money(op.intangible_amortization, currency),
        fixed_interest_expense: nn_money(fin.interest_amt, currency),
        lease_equivalent_charges: nn_money(fin.lease_charges, currency),
        income_tax_expense: Money::new(fin.tax_amt, currency),
        non_operating_cash_items: zero,
        delta_receivables: Money::new(op.delta_receivables, currency),
        delta_inventories: Money::new(op.delta_inventories, currency),
        delta_other_current_assets: zero,
        delta_trade_and_accrued_current_liabilities: Money::new(op.delta_payables, currency),
        delta_other_non_current_liabilities: Money::new(op.delta_other_ncl, currency),
        capital_expenditures: nn_money(op.capex, currency),
        ppe_disposals_book_value: zero_nn,
        intangible_additions: zero_nn,
        ppe_revaluations_and_impairments: zero,
        intangible_impairments: zero_nn,
        net_short_term_debt_change: Money::new(fin.net_st_debt_change, currency),
        net_long_term_debt_change: Money::new(fin.net_lt_debt_change, currency),
        net_prior_equity_change: zero,
        preferred_dividends_paid: nn_money(fin.pref_paid, currency),
        common_dividends_paid: nn_money(fin.common_div_paid, currency),
        net_common_equity_issuance: Money::new(-fin.buyback_cash, currency),
        fx_cash_translation: zero,
        net_share_count_change: -fin.shares_retired,
    };

    let next_state = PathState {
        regime,
        prev_revenue: op.revenue,
        fixed_operating_costs: op.fixed_operating_costs,
        variable_cost_ratio: op.next_var_cost_ratio,
        nol_carryforward: fin.next_nol,
        preferred_arrears: fin.next_pref_arrears,
        deferred_revenue: op.next_deferred_revenue,
        debt_book: fin.next_debt_book,
    };

    let diag = CorporateDynamicsStepDiagnostics {
        period,
        regime,
        realized_revenue_growth: op.realized_growth.normalize(),
        realized_variable_cost_ratio: op.realized_var_cost_ratio.normalize(),
        fixed_operating_costs: nn_money(op.fixed_operating_costs, currency),
        effective_interest_rate: fin.eff_interest_rate.normalize(),
        is_credit_distressed: fin.is_distressed,
        refinancing_blocked: fin.refinancing_blocked,
        nol_used: nn_money(fin.nol_used, currency),
        ending_nol_carryforward: nn_money(fin.next_nol, currency),
        working_capital_cash_absorption: Money::new(op.wc_cash_absorption, currency),
        maintenance_capex: nn_money(op.maint_capex, currency),
        growth_capex: nn_money(op.growth_capex, currency),
        mandatory_debt_paydown: nn_money(fin.mandatory_debt_paydown, currency),
        excess_cash_debt_sweep: nn_money(fin.total_sweep, currency),
        preferred_dividends_paid: nn_money(fin.pref_paid, currency),
        ending_preferred_arrears: nn_money(fin.next_pref_arrears, currency),
        common_dividend_gated: fin.common_dividend_gated,
        intangible_amortization: nn_money(op.intangible_amortization, currency),
        lease_equivalent_charges: nn_money(fin.lease_charges, currency),
        share_buyback_cash: nn_money(fin.buyback_cash, currency),
        shares_retired: fin.shares_retired.normalize(),
        maturing_debt_principal: nn_money(fin.maturing_debt_principal, currency),
        refinanced_debt_principal: nn_money(fin.refinanced_debt_principal, currency),
        delta_deferred_revenue: Money::new(op.delta_deferred_revenue, currency),
        ending_deferred_revenue: nn_money(op.next_deferred_revenue, currency),
        effective_revenue_growth_drift: op.effective_drift.normalize(),
        growth_customer_acquisition_opex: nn_money(op.growth_acquisition_opex, currency),
    };

    Ok((proposal, next_state, diag))
}

struct FinancingStep {
    eff_interest_rate: Decimal,
    interest_amt: Decimal,
    lease_charges: Decimal,
    is_distressed: bool,
    refinancing_blocked: bool,
    mandatory_debt_paydown: Decimal,
    maturing_debt_principal: Decimal,
    refinanced_debt_principal: Decimal,
    total_sweep: Decimal,
    net_st_debt_change: Decimal,
    net_lt_debt_change: Decimal,
    tax_amt: Decimal,
    nol_used: Decimal,
    next_nol: Decimal,
    pref_paid: Decimal,
    next_pref_arrears: Decimal,
    common_div_paid: Decimal,
    common_dividend_gated: bool,
    buyback_cash: Decimal,
    shares_retired: Decimal,
    next_debt_book: Option<ActiveDebtBook>,
}

#[allow(clippy::too_many_arguments)]
fn compute_financing_and_tax_step(
    p: &CorporateDynamicsParameters,
    ext: CorporateDynamicsExtensions,
    debt_schedule: Option<&DebtRolloverSchedule>,
    deferred_revenue_float: Option<DeferredRevenueFloatPolicy>,
    current_state: &FirmFundamentalState,
    prev: &PathState,
    regime: MacroCreditRegime,
    period: FiscalPeriod,
    op: &OperatingStep,
) -> Result<FinancingStep, CorporateDynamicsError> {
    let (lease_charges_rat, lease_charges) = compute_lease_charges(
        ext,
        current_state,
        deferred_revenue_float,
        prev.deferred_revenue,
    )?;
    if let (Some(schedule), Some(book)) = (debt_schedule, prev.debt_book.as_ref()) {
        compute_scheduled_financing_step(
            p,
            ext,
            schedule,
            book,
            current_state,
            prev,
            regime,
            period,
            &lease_charges_rat,
            lease_charges,
            op,
        )
    } else {
        compute_aggregate_financing_step(
            p,
            ext,
            current_state,
            prev,
            regime,
            &lease_charges_rat,
            lease_charges,
            op,
        )
    }
}

fn compute_lease_charges(
    ext: CorporateDynamicsExtensions,
    current_state: &FirmFundamentalState,
    deferred_revenue_float: Option<DeferredRevenueFloatPolicy>,
    prev_deferred_revenue: Decimal,
) -> Result<(ExactRat, Decimal), CorporateDynamicsError> {
    let rate = ext.lease_charge_rate_on_other_non_current_liabilities;
    if rate.is_zero() {
        return Ok((ExactRat::from_decimal(Decimal::ZERO), Decimal::ZERO));
    }
    let other_ncl = current_state.other_non_current_liabilities().amount();
    let base_rat = match deferred_revenue_float {
        Some(policy)
            if matches!(
                policy.placement,
                DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities
            ) =>
        {
            if prev_deferred_revenue > other_ncl {
                return Err(CorporateDynamicsError::DeferredRevenueExceedsHostLiability);
            }
            ExactRat::from_decimal(other_ncl).sub(&ExactRat::from_decimal(prev_deferred_revenue))
        }
        _ => ExactRat::from_decimal(other_ncl),
    };
    let lease_charges_rat = base_rat.mul(&ExactRat::from_decimal(rate));
    let lease_charges = lease_charges_rat
        .round_non_negative_dp2()
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
    Ok((lease_charges_rat, lease_charges))
}

fn compute_tax_and_cash_before_dist(
    p: &CorporateDynamicsParameters,
    current_state: &FirmFundamentalState,
    prev_nol: Decimal,
    op: &OperatingStep,
    interest_amt: Decimal,
    lease_charges: Decimal,
    mandatory_debt_paydown: Decimal,
) -> Result<(Decimal, Decimal, Decimal, Decimal, Decimal), CorporateDynamicsError> {
    let total_fixed_charges = exact_add_balance(interest_amt, lease_charges)?;
    let pre_tax = exact_sub_balance(op.ebit, total_fixed_charges)?;
    let (tax_amt, nol_used, next_nol) = compute_nol_tax(
        pre_tax,
        prev_nol,
        p.nol_utilization_cap,
        p.statutory_tax_rate,
    )?;
    let net_income = exact_sub_balance(pre_tax, tax_amt)?;
    let cash_before_distributions = exact_sum_decimals(&[
        current_state.cash_assets().amount(),
        op.revenue,
        -op.cash_opex,
        -interest_amt,
        -lease_charges,
        -tax_amt,
        -op.capex,
        -op.delta_receivables,
        -op.delta_inventories,
        op.delta_payables,
        op.delta_other_ncl,
        -mandatory_debt_paydown,
    ])
    .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
    Ok((
        tax_amt,
        nol_used,
        next_nol,
        net_income,
        cash_before_distributions,
    ))
}

#[allow(clippy::too_many_arguments)]
fn compute_scheduled_financing_step(
    p: &CorporateDynamicsParameters,
    ext: CorporateDynamicsExtensions,
    schedule: &DebtRolloverSchedule,
    book: &ActiveDebtBook,
    current_state: &FirmFundamentalState,
    prev: &PathState,
    regime: MacroCreditRegime,
    period: FiscalPeriod,
    lease_charges_rat: &ExactRat,
    lease_charges: Decimal,
    op: &OperatingStep,
) -> Result<FinancingStep, CorporateDynamicsError> {
    let short_debt = current_state.short_term_debt().amount();
    let long_debt = current_state.long_term_debt().amount();
    let accrual = book.accrue_period(schedule, regime, period.end())?;

    let is_distressed = is_credit_distressed(
        op.ebit,
        &accrual.total_debt_rat,
        &accrual.total_interest_rat,
        lease_charges_rat,
        p.distress_interest_coverage_threshold,
    );
    let refinancing_gate_closed = (regime == MacroCreditRegime::Recession
        && !p.macro_regime.allow_debt_refinancing_in_recession)
        || (is_distressed && !p.allow_debt_refinancing_when_distressed);
    let refinancing_blocked = refinancing_gate_closed && !accrual.maturing_principal.is_zero();
    let mandatory_debt_paydown = if refinancing_blocked {
        accrual.maturing_principal
    } else {
        Decimal::ZERO
    };

    let (tax_amt, nol_used, next_nol, net_income, cash_before_distributions) =
        compute_tax_and_cash_before_dist(
            p,
            current_state,
            prev.nol_carryforward,
            op,
            accrual.interest_amt,
            lease_charges,
            mandatory_debt_paydown,
        )?;
    let (pref_paid, next_pref_arrears, cash_after_pref, target_cash, sweep_budget) =
        compute_pref_and_sweep_budget(
            p,
            current_state,
            prev.preferred_arrears,
            op.revenue,
            cash_before_distributions,
        )?;
    let settlement = book.settle_period(
        schedule,
        regime,
        period.end(),
        refinancing_blocked,
        sweep_budget,
        p.macro_regime.recession_credit_spread_addon,
        p.distress_credit_spread_addon,
        is_distressed,
    )?;
    let cash_after_sweep = exact_sub_balance(cash_after_pref, settlement.total_sweep)?;
    let (common_div_paid, common_dividend_gated, buyback_cash, shares_retired) =
        compute_common_distributions(
            p,
            ext,
            current_state,
            net_income,
            pref_paid,
            next_pref_arrears,
            cash_after_sweep,
            target_cash,
            settlement.ending_short_debt,
            settlement.ending_long_debt,
        )?;

    Ok(FinancingStep {
        eff_interest_rate: accrual.weighted_avg_rate,
        interest_amt: accrual.interest_amt,
        lease_charges,
        is_distressed,
        refinancing_blocked,
        mandatory_debt_paydown,
        maturing_debt_principal: accrual.maturing_principal,
        refinanced_debt_principal: settlement.refinanced_principal,
        total_sweep: settlement.total_sweep,
        net_st_debt_change: exact_sub_balance(settlement.ending_short_debt, short_debt)?,
        net_lt_debt_change: exact_sub_balance(settlement.ending_long_debt, long_debt)?,
        tax_amt,
        nol_used,
        next_nol,
        pref_paid,
        next_pref_arrears,
        common_div_paid,
        common_dividend_gated,
        buyback_cash,
        shares_retired,
        next_debt_book: Some(settlement.next_book),
    })
}

#[allow(clippy::too_many_arguments)]
fn compute_aggregate_financing_step(
    p: &CorporateDynamicsParameters,
    ext: CorporateDynamicsExtensions,
    current_state: &FirmFundamentalState,
    prev: &PathState,
    regime: MacroCreditRegime,
    lease_charges_rat: &ExactRat,
    lease_charges: Decimal,
    op: &OperatingStep,
) -> Result<FinancingStep, CorporateDynamicsError> {
    let short_debt = current_state.short_term_debt().amount();
    let long_debt = current_state.long_term_debt().amount();
    let total_debt_rat = ExactRat::from_decimal(short_debt).add(&ExactRat::from_decimal(long_debt));
    let base_interest_rat = total_debt_rat.mul(&ExactRat::from_decimal(p.base_debt_interest_rate));

    let is_distressed = is_credit_distressed(
        op.ebit,
        &total_debt_rat,
        &base_interest_rat,
        lease_charges_rat,
        p.distress_interest_coverage_threshold,
    );
    let mut eff_interest_rate = p.base_debt_interest_rate;
    if regime == MacroCreditRegime::Recession {
        eff_interest_rate = checked_add(
            eff_interest_rate,
            p.macro_regime.recession_credit_spread_addon,
        )?;
    }
    if is_distressed {
        eff_interest_rate = checked_add(eff_interest_rate, p.distress_credit_spread_addon)?;
    }
    let interest_amt = total_debt_rat
        .mul(&ExactRat::from_decimal(eff_interest_rate))
        .round_non_negative_dp2()
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;

    let maturing_long = scale_non_negative_amount(long_debt, p.annual_lt_debt_maturity_fraction)?;
    let refinancing_gate_closed = (regime == MacroCreditRegime::Recession
        && !p.macro_regime.allow_debt_refinancing_in_recession)
        || (is_distressed && !p.allow_debt_refinancing_when_distressed);
    let refinancing_blocked = refinancing_gate_closed && !maturing_long.is_zero();
    let mandatory_long = if refinancing_blocked {
        maturing_long
    } else {
        Decimal::ZERO
    };
    let refinanced_long = if refinancing_blocked {
        Decimal::ZERO
    } else {
        maturing_long
    };
    let mandatory_short =
        scale_non_negative_amount(short_debt, p.short_term_debt_paydown_fraction)?;
    let mandatory_debt_paydown = exact_add_balance(mandatory_short, mandatory_long)?;

    let (tax_amt, nol_used, next_nol, net_income, cash_before_distributions) =
        compute_tax_and_cash_before_dist(
            p,
            current_state,
            prev.nol_carryforward,
            op,
            interest_amt,
            lease_charges,
            mandatory_debt_paydown,
        )?;

    let waterfall = compute_cash_waterfall(
        p,
        ext,
        current_state,
        prev.preferred_arrears,
        op.revenue,
        net_income,
        cash_before_distributions,
        (short_debt, mandatory_short),
        (long_debt, mandatory_long),
    )?;

    Ok(FinancingStep {
        eff_interest_rate,
        interest_amt,
        lease_charges,
        is_distressed,
        refinancing_blocked,
        mandatory_debt_paydown,
        maturing_debt_principal: maturing_long,
        refinanced_debt_principal: refinanced_long,
        total_sweep: waterfall.total_sweep,
        net_st_debt_change: -waterfall.total_short_paydown,
        net_lt_debt_change: -waterfall.total_long_paydown,
        tax_amt,
        nol_used,
        next_nol,
        pref_paid: waterfall.pref_paid,
        next_pref_arrears: waterfall.next_pref_arrears,
        common_div_paid: waterfall.common_div_paid,
        common_dividend_gated: waterfall.common_dividend_gated,
        buyback_cash: waterfall.buyback_cash,
        shares_retired: waterfall.shares_retired,
        next_debt_book: None,
    })
}

fn compute_pref_and_sweep_budget(
    p: &CorporateDynamicsParameters,
    current_state: &FirmFundamentalState,
    prev_preferred_arrears: Decimal,
    revenue: Decimal,
    cash_before_distributions: Decimal,
) -> Result<(Decimal, Decimal, Decimal, Decimal, Decimal), CorporateDynamicsError> {
    let pref_accrual = checked_mul(
        current_state.prior_equity_claims().amount(),
        p.preferred_dividend_rate,
    )?
    .round_dp(2);
    let total_pref_due = exact_add_balance(prev_preferred_arrears, pref_accrual)?;
    let pref_paid = if cash_before_distributions > Decimal::ZERO {
        total_pref_due.min(cash_before_distributions)
    } else {
        Decimal::ZERO
    };
    let next_pref_arrears = exact_sub_balance(total_pref_due, pref_paid)?;
    let cash_after_pref = exact_sub_balance(cash_before_distributions, pref_paid)?;
    let target_cash = checked_mul(revenue, p.target_operating_cash_to_revenue)?.round_dp(2);
    let excess_cash = if cash_after_pref > target_cash {
        exact_sub_balance(cash_after_pref, target_cash)?
    } else {
        Decimal::ZERO
    };
    let sweep_budget =
        scale_non_negative_amount(excess_cash, p.excess_cash_debt_sweep_fraction)?.min(excess_cash);
    Ok((
        pref_paid,
        next_pref_arrears,
        cash_after_pref,
        target_cash,
        sweep_budget,
    ))
}

#[allow(clippy::too_many_arguments)]
fn compute_common_distributions(
    p: &CorporateDynamicsParameters,
    ext: CorporateDynamicsExtensions,
    current_state: &FirmFundamentalState,
    net_income: Decimal,
    pref_paid: Decimal,
    next_pref_arrears: Decimal,
    cash_after_sweep: Decimal,
    target_cash: Decimal,
    ending_short_debt: Decimal,
    ending_long_debt: Decimal,
) -> Result<(Decimal, bool, Decimal, Decimal), CorporateDynamicsError> {
    let balance_for_common = exact_sub_balance(net_income, pref_paid)?;
    let desired_common_div = if balance_for_common > Decimal::ZERO {
        scale_non_negative_amount(balance_for_common, p.common_dividend_payout_ratio)?
    } else {
        Decimal::ZERO
    };
    let (common_div_paid, common_dividend_gated) = if next_pref_arrears.is_zero() {
        let available_for_common = if cash_after_sweep > target_cash {
            exact_sub_balance(cash_after_sweep, target_cash)?
        } else {
            Decimal::ZERO
        };
        let paid = desired_common_div.min(available_for_common);
        (paid, paid < desired_common_div)
    } else {
        (Decimal::ZERO, desired_common_div > Decimal::ZERO)
    };
    let cash_after_common_div = exact_sub_balance(cash_after_sweep, common_div_paid)?;
    let (buyback_cash, shares_retired) = compute_price_free_buyback(
        ext.buyback_policy,
        current_state,
        next_pref_arrears,
        ending_short_debt,
        ending_long_debt,
        cash_after_common_div,
        target_cash,
        balance_for_common,
        common_div_paid,
    )?;
    Ok((
        common_div_paid,
        common_dividend_gated,
        buyback_cash,
        shares_retired,
    ))
}

struct CashWaterfallStep {
    total_sweep: Decimal,
    total_short_paydown: Decimal,
    total_long_paydown: Decimal,
    pref_paid: Decimal,
    next_pref_arrears: Decimal,
    common_div_paid: Decimal,
    common_dividend_gated: bool,
    buyback_cash: Decimal,
    shares_retired: Decimal,
}

#[allow(clippy::too_many_arguments)]
fn compute_cash_waterfall(
    p: &CorporateDynamicsParameters,
    ext: CorporateDynamicsExtensions,
    current_state: &FirmFundamentalState,
    prev_preferred_arrears: Decimal,
    revenue: Decimal,
    net_income: Decimal,
    cash_before_distributions: Decimal,
    short_debt_pair: (Decimal, Decimal),
    long_debt_pair: (Decimal, Decimal),
) -> Result<CashWaterfallStep, CorporateDynamicsError> {
    let (short_debt, mandatory_short) = short_debt_pair;
    let (long_debt, mandatory_long) = long_debt_pair;

    let pref_accrual = checked_mul(
        current_state.prior_equity_claims().amount(),
        p.preferred_dividend_rate,
    )?
    .round_dp(2);
    let total_pref_due = exact_add_balance(prev_preferred_arrears, pref_accrual)?;
    let pref_paid = if cash_before_distributions > Decimal::ZERO {
        total_pref_due.min(cash_before_distributions)
    } else {
        Decimal::ZERO
    };
    let next_pref_arrears = exact_sub_balance(total_pref_due, pref_paid)?;
    let cash_after_pref = exact_sub_balance(cash_before_distributions, pref_paid)?;

    let target_cash = checked_mul(revenue, p.target_operating_cash_to_revenue)?.round_dp(2);
    let excess_cash = if cash_after_pref > target_cash {
        exact_sub_balance(cash_after_pref, target_cash)?
    } else {
        Decimal::ZERO
    };
    let rem_short = exact_sub_balance(short_debt, mandatory_short)?;
    let rem_long = exact_sub_balance(long_debt, mandatory_long)?;
    let sweep_budget =
        scale_non_negative_amount(excess_cash, p.excess_cash_debt_sweep_fraction)?.min(excess_cash);
    let rem_debt_rat = ExactRat::from_decimal(rem_short).add(&ExactRat::from_decimal(rem_long));
    let budget_rat = ExactRat::from_decimal(sweep_budget);
    let (sweep_short, sweep_long) = if budget_rat.lt(&rem_debt_rat) {
        let short_part = sweep_budget.min(rem_short);
        let after_short = exact_sub_balance(sweep_budget, short_part)?;
        (short_part, after_short.min(rem_long))
    } else {
        (rem_short, rem_long)
    };
    let total_sweep = exact_add_balance(sweep_short, sweep_long)?;
    let total_short_paydown = exact_add_balance(mandatory_short, sweep_short)?;
    let total_long_paydown = exact_add_balance(mandatory_long, sweep_long)?;
    let cash_after_sweep = exact_sub_balance(cash_after_pref, total_sweep)?;

    let balance_for_common = exact_sub_balance(net_income, pref_paid)?;
    let desired_common_div = if balance_for_common > Decimal::ZERO {
        scale_non_negative_amount(balance_for_common, p.common_dividend_payout_ratio)?
    } else {
        Decimal::ZERO
    };
    let (common_div_paid, common_dividend_gated) = if next_pref_arrears.is_zero() {
        let available_for_common = if cash_after_sweep > target_cash {
            exact_sub_balance(cash_after_sweep, target_cash)?
        } else {
            Decimal::ZERO
        };
        let paid = desired_common_div.min(available_for_common);
        (paid, paid < desired_common_div)
    } else {
        (Decimal::ZERO, desired_common_div > Decimal::ZERO)
    };

    let cash_after_common_div = exact_sub_balance(cash_after_sweep, common_div_paid)?;
    let ending_short_debt = exact_sub_balance(short_debt, total_short_paydown)?;
    let ending_long_debt = exact_sub_balance(long_debt, total_long_paydown)?;
    let (buyback_cash, shares_retired) = compute_price_free_buyback(
        ext.buyback_policy,
        current_state,
        next_pref_arrears,
        ending_short_debt,
        ending_long_debt,
        cash_after_common_div,
        target_cash,
        balance_for_common,
        common_div_paid,
    )?;

    Ok(CashWaterfallStep {
        total_sweep,
        total_short_paydown,
        total_long_paydown,
        pref_paid,
        next_pref_arrears,
        common_div_paid,
        common_dividend_gated,
        buyback_cash,
        shares_retired,
    })
}

#[allow(clippy::too_many_arguments)]
fn compute_price_free_buyback(
    policy: Option<BookMultipleBuybackPolicy>,
    current_state: &FirmFundamentalState,
    next_pref_arrears: Decimal,
    ending_short_debt: Decimal,
    ending_long_debt: Decimal,
    cash_after_common_div: Decimal,
    target_cash: Decimal,
    balance_for_common: Decimal,
    common_div_paid: Decimal,
) -> Result<(Decimal, Decimal), CorporateDynamicsError> {
    let Some(policy) = policy else {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    };
    if policy.excess_cash_buyback_fraction.is_zero() || !next_pref_arrears.is_zero() {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    }
    if policy.require_zero_debt_before_buybacks
        && (!ending_short_debt.is_zero() || !ending_long_debt.is_zero())
    {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    }
    if cash_after_common_div <= target_cash {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    }

    let pre_buyback_common_equity = exact_sum_decimals_iter([
        current_state.common_book_equity().amount(),
        balance_for_common,
        -common_div_paid,
    ])
    .map_err(|err| match err {
        WideSumError::Overflow => CorporateDynamicsError::ArithmeticOverflow,
        WideSumError::Inexact => CorporateDynamicsError::InexactBalance,
    })?;
    if pre_buyback_common_equity <= Decimal::ZERO {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    }

    let beginning_shares = current_state.outstanding_shares().quantity().amount();
    if beginning_shares <= Decimal::ZERO {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    }

    let available_cash = exact_sub_balance(cash_after_common_div, target_cash)?;
    let budget_cents = ExactRat::from_decimal(available_cash)
        .mul(&ExactRat::from_decimal(policy.excess_cash_buyback_fraction))
        .floor_non_negative_dp(2)
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
    if budget_cents.is_zero() {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    }

    let eq_rat = ExactRat::from_decimal(pre_buyback_common_equity);
    let shares_rat = ExactRat::from_decimal(beginning_shares);
    let mult_rat = ExactRat::from_decimal(policy.buyback_book_multiple);
    let implied_price_rat = mult_rat
        .mul(&eq_rat)
        .div(&shares_rat)
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;

    let affordable_shares_rat = ExactRat::from_decimal(budget_cents)
        .div(&implied_price_rat)
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
    let max_shares_rat = shares_rat.mul(&ExactRat::from_decimal(
        policy.max_annual_share_retirement_fraction,
    ));
    let target_shares_rat = if affordable_shares_rat.lt(&max_shares_rat) {
        affordable_shares_rat
    } else {
        max_shares_rat
    };

    let shares_retired = target_shares_rat
        .floor_non_negative_dp(4)
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
    if shares_retired.is_zero() || shares_retired >= beginning_shares {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    }
    let _ = exact_sub_balance(beginning_shares, shares_retired)?;

    let exact_cost_rat = ExactRat::from_decimal(shares_retired).mul(&implied_price_rat);
    let buyback_cash = exact_cost_rat
        .ceil_non_negative_dp(2)
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
    if buyback_cash.is_zero() {
        return Ok((Decimal::ZERO, Decimal::ZERO));
    }
    let _ = exact_sub_balance(cash_after_common_div, buyback_cash)?;

    Ok((buyback_cash, shares_retired))
}

fn compute_nol_tax(
    pre_tax: Decimal,
    prev_nol: Decimal,
    nol_cap: RealizationFactor,
    tax_rate: StatutoryTaxRate,
) -> Result<(Decimal, Decimal, Decimal), CorporateDynamicsError> {
    if pre_tax <= Decimal::ZERO {
        let loss = checked_sub(Decimal::ZERO, pre_tax)?;
        Ok((
            Decimal::ZERO,
            Decimal::ZERO,
            exact_add_balance(prev_nol, loss)?,
        ))
    } else {
        // Never round the NOL utilization cap upward; exact fractional shield
        // (or floored toward zero at 28-digit scale) ensures usage never
        // exceeds `nol_cap * pre_tax`.
        let max_shield = ExactRat::from_decimal(pre_tax)
            .mul(&ExactRat::from_decimal(nol_cap.get()))
            .floor_non_negative_decimal()
            .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
        let used = prev_nol.min(max_shield);
        let taxable = exact_sub_balance(pre_tax, used)?;
        let tax = scale_non_negative_amount(taxable, tax_rate.get())?;
        Ok((tax, used, exact_sub_balance(prev_nol, used)?))
    }
}

pub(crate) fn exact_add_balance(
    lhs: Decimal,
    rhs: Decimal,
) -> Result<Decimal, CorporateDynamicsError> {
    exact_sum_decimals_iter([lhs, rhs]).map_err(|err| match err {
        WideSumError::Overflow => CorporateDynamicsError::ArithmeticOverflow,
        WideSumError::Inexact => CorporateDynamicsError::InexactBalance,
    })
}

pub(crate) fn exact_sub_balance(
    lhs: Decimal,
    rhs: Decimal,
) -> Result<Decimal, CorporateDynamicsError> {
    exact_sum_decimals_iter([lhs, -rhs]).map_err(|err| match err {
        WideSumError::Overflow => CorporateDynamicsError::ArithmeticOverflow,
        WideSumError::Inexact => CorporateDynamicsError::InexactBalance,
    })
}

fn collect_and_validate_schedule(
    initial_as_of: CivilDate,
    periods: impl IntoIterator<Item = FiscalPeriod>,
) -> Result<Vec<FiscalPeriod>, RolloutError<CorporateDynamicsError>> {
    let mut validated = Vec::new();
    let mut expected_prev_end = initial_as_of;
    for period in periods {
        if validated.len() >= MAX_TRAJECTORY_PERIODS {
            return Err(RolloutError::Trajectory(
                InvalidTrajectory::TooManyPeriods {
                    limit: MAX_TRAJECTORY_PERIODS,
                },
            ));
        }
        let days = period.end().days_since(period.start()) + 1;
        if !(MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS).contains(&days) {
            return Err(RolloutError::Model(
                CorporateDynamicsError::NonAnnualPeriod { period, days },
            ));
        }
        if expected_prev_end.next_day() != Some(period.start()) {
            return Err(RolloutError::Model(
                CorporateDynamicsError::NonContiguousPeriod {
                    previous_end: expected_prev_end,
                    next_start: period.start(),
                },
            ));
        }
        expected_prev_end = period.end();
        validated.push(period);
    }
    Ok(validated)
}

fn compute_saturated_revenue_step(
    base_drift: Decimal,
    regime_growth_shift: Decimal,
    rev_noise: Decimal,
    prev_revenue: Decimal,
    market_saturation: Option<MarketSaturationPolicy>,
) -> Result<(Decimal, Decimal, Decimal), CorporateDynamicsError> {
    let min_growth = Decimal::new(-9, 1);
    let Some(sat) = market_saturation else {
        let growth =
            checked_add(checked_add(base_drift, regime_growth_shift)?, rev_noise)?.max(min_growth);
        let rev_factor = checked_add(Decimal::ONE, growth)?;
        let revenue = checked_mul(prev_revenue, rev_factor)?
            .max(Decimal::ZERO)
            .round_dp(2);
        return Ok((base_drift, growth, revenue));
    };

    let ceiling = sat.saturation_revenue_ceiling.amount();
    let effective_drift_rat = if prev_revenue >= ceiling {
        ExactRat::from_decimal(sat.mature_revenue_growth_drift)
    } else if prev_revenue.is_zero() || base_drift == sat.mature_revenue_growth_drift {
        ExactRat::from_decimal(base_drift)
    } else {
        let ratio = ExactRat::from_decimal(prev_revenue)
            .div(&ExactRat::from_decimal(ceiling))
            .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
        let headroom = ExactRat::from_decimal(Decimal::ONE).sub(&ratio);
        let delta = ExactRat::from_decimal(base_drift)
            .sub(&ExactRat::from_decimal(sat.mature_revenue_growth_drift));
        ExactRat::from_decimal(sat.mature_revenue_growth_drift).add(&delta.mul(&headroom))
    };

    let min_growth_rat = ExactRat::from_decimal(min_growth);
    let raw_growth_rat = effective_drift_rat
        .add(&ExactRat::from_decimal(regime_growth_shift))
        .add(&ExactRat::from_decimal(rev_noise));
    let growth_rat = if raw_growth_rat.lt(&min_growth_rat) {
        min_growth_rat
    } else {
        raw_growth_rat
    };

    // Preserve exact rational drift through revenue multiplication before rounding to cents.
    let rev_factor_rat = ExactRat::from_decimal(Decimal::ONE).add(&growth_rat);
    let revenue = if prev_revenue.is_zero() || rev_factor_rat.num.is_negative() {
        Decimal::ZERO
    } else {
        ExactRat::from_decimal(prev_revenue)
            .mul(&rev_factor_rat)
            .round_non_negative_dp2()
            .ok_or(CorporateDynamicsError::ArithmeticOverflow)?
    };
    let effective_drift = effective_drift_rat
        .to_rounded_decimal()
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
    let growth = growth_rat
        .to_rounded_decimal()
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
    Ok((effective_drift, growth, revenue))
}

fn compute_growth_acquisition_opex(
    prev_revenue: Decimal,
    revenue: Decimal,
    policy: Option<CustomerAcquisitionOpexPolicy>,
) -> Result<Decimal, CorporateDynamicsError> {
    let Some(policy) = policy else {
        return Ok(Decimal::ZERO);
    };
    if policy
        .growth_acquisition_opex_to_revenue_increment
        .is_zero()
        || revenue <= prev_revenue
    {
        return Ok(Decimal::ZERO);
    }
    ExactRat::from_decimal(revenue)
        .sub(&ExactRat::from_decimal(prev_revenue))
        .mul(&ExactRat::from_decimal(
            policy.growth_acquisition_opex_to_revenue_increment,
        ))
        .round_non_negative_dp2()
        .ok_or(CorporateDynamicsError::ArithmeticOverflow)
}

#[allow(clippy::too_many_arguments)]
fn compute_operating_step(
    p: &CorporateDynamicsParameters,
    ext: CorporateDynamicsExtensions,
    deferred_revenue_float: Option<DeferredRevenueFloatPolicy>,
    market_saturation: Option<MarketSaturationPolicy>,
    customer_acquisition_opex: Option<CustomerAcquisitionOpexPolicy>,
    current_state: &FirmFundamentalState,
    prev: &PathState,
    regime: MacroCreditRegime,
    rev_shock: Decimal,
    var_cost_shock: Decimal,
) -> Result<OperatingStep, CorporateDynamicsError> {
    let regime_growth_shift = match regime {
        MacroCreditRegime::Expansion => Decimal::ZERO,
        MacroCreditRegime::Recession => p.macro_regime.recession_revenue_growth_shift,
    };
    let rev_noise = checked_mul(p.revenue_growth_volatility, rev_shock)?;
    let (effective_drift, growth, revenue) = compute_saturated_revenue_step(
        p.revenue_growth_drift,
        regime_growth_shift,
        rev_noise,
        prev.prev_revenue,
        market_saturation,
    )?;

    // Ornstein-Uhlenbeck reversion for base variable cost ratio, plus cyclical recession shift.
    let vc_gap = checked_sub(p.equilibrium_variable_cost_ratio, prev.variable_cost_ratio)?;
    let vc_reversion = checked_mul(p.variable_cost_reversion_speed, vc_gap)?;
    let vc_noise = checked_mul(p.variable_cost_volatility, var_cost_shock)?;
    let next_var_cost_ratio = checked_add(
        checked_add(prev.variable_cost_ratio, vc_reversion)?,
        vc_noise,
    )?
    .clamp(Decimal::ZERO, Decimal::new(15, 1));
    let regime_vc_shift = match regime {
        MacroCreditRegime::Expansion => Decimal::ZERO,
        MacroCreditRegime::Recession => p.macro_regime.recession_variable_cost_ratio_shift,
    };
    let realized_var_cost_ratio = checked_add(next_var_cost_ratio, regime_vc_shift)?
        .clamp(Decimal::ZERO, Decimal::new(15, 1));

    // Asymmetric sticky fixed operating costs (Anderson-Banker-Janakiraman).
    let fixed_operating_costs = compute_sticky_fixed_costs(
        prev.fixed_operating_costs,
        prev.prev_revenue,
        revenue,
        p.fixed_cost_upward_scaling,
        p.fixed_cost_downward_stickiness,
    )?;

    let variable_opex = checked_mul(revenue, realized_var_cost_ratio)?.round_dp(2);
    let growth_acquisition_opex =
        compute_growth_acquisition_opex(prev.prev_revenue, revenue, customer_acquisition_opex)?;
    let cash_opex = if growth_acquisition_opex.is_zero() {
        checked_add(variable_opex, fixed_operating_costs)?
    } else {
        exact_sum_decimals_iter([
            variable_opex,
            fixed_operating_costs,
            growth_acquisition_opex,
        ])
        .map_err(|err| match err {
            WideSumError::Overflow => CorporateDynamicsError::ArithmeticOverflow,
            WideSumError::Inexact => CorporateDynamicsError::InexactBalance,
        })?
    };

    // Depreciation, intangible amortization, and split maintenance vs. growth CapEx.
    let depreciation = scale_non_negative_amount(
        current_state.net_fixed_assets().amount(),
        p.depreciation_rate_on_ppe,
    )?;
    let intangible_amortization = scale_non_negative_amount(
        current_state.intangible_assets().amount(),
        ext.intangible_amortization_rate,
    )?;
    let maint_capex = checked_mul(depreciation, p.maintenance_capex_to_depreciation)?.round_dp(2);
    let rev_increment = checked_sub(revenue, prev.prev_revenue)?.max(Decimal::ZERO);
    let growth_capex = checked_mul(rev_increment, p.growth_capex_to_revenue_increment)?.round_dp(2);
    let capex = checked_add(maint_capex, growth_capex)?;

    let wc = compute_working_capital_step(
        p,
        deferred_revenue_float,
        current_state,
        prev.deferred_revenue,
        revenue,
    )?;
    let ebit =
        exact_sum_decimals_iter([revenue, -cash_opex, -depreciation, -intangible_amortization])
            .map_err(|err| match err {
                WideSumError::Overflow => CorporateDynamicsError::ArithmeticOverflow,
                WideSumError::Inexact => CorporateDynamicsError::InexactBalance,
            })?;

    Ok(OperatingStep {
        revenue,
        effective_drift,
        realized_growth: growth,
        realized_var_cost_ratio,
        next_var_cost_ratio,
        fixed_operating_costs,
        growth_acquisition_opex,
        cash_opex,
        depreciation,
        intangible_amortization,
        maint_capex,
        growth_capex,
        capex,
        delta_receivables: wc.delta_receivables,
        delta_inventories: wc.delta_inventories,
        delta_payables: wc.delta_payables,
        delta_other_ncl: wc.delta_other_ncl,
        delta_deferred_revenue: wc.delta_deferred_revenue,
        next_deferred_revenue: wc.next_deferred_revenue,
        wc_cash_absorption: wc.wc_cash_absorption,
        ebit,
    })
}

struct WorkingCapitalStep {
    delta_receivables: Decimal,
    delta_inventories: Decimal,
    delta_payables: Decimal,
    delta_other_ncl: Decimal,
    delta_deferred_revenue: Decimal,
    next_deferred_revenue: Decimal,
    wc_cash_absorption: Decimal,
}

fn compute_working_capital_step(
    p: &CorporateDynamicsParameters,
    deferred_revenue_float: Option<DeferredRevenueFloatPolicy>,
    current_state: &FirmFundamentalState,
    prev_deferred_revenue: Decimal,
    revenue: Decimal,
) -> Result<WorkingCapitalStep, CorporateDynamicsError> {
    let delta_receivables = working_capital_delta(
        current_state.receivables().amount(),
        revenue,
        p.target_receivables_to_revenue,
        p.working_capital_adjustment_speed,
    )?;
    let delta_inventories = working_capital_delta(
        current_state.inventories().amount(),
        revenue,
        p.target_inventories_to_revenue,
        p.working_capital_adjustment_speed,
    )?;
    let (delta_payables, delta_other_ncl, delta_deferred_revenue, next_deferred_revenue) =
        compute_operating_liability_deltas(
            p,
            deferred_revenue_float,
            current_state
                .trade_and_accrued_current_liabilities()
                .amount(),
            prev_deferred_revenue,
            revenue,
        )?;
    let wc_cash_absorption = exact_sum_decimals_iter([
        delta_receivables,
        delta_inventories,
        -delta_payables,
        -delta_other_ncl,
    ])
    .map_err(|err| match err {
        WideSumError::Overflow => CorporateDynamicsError::ArithmeticOverflow,
        WideSumError::Inexact => CorporateDynamicsError::InexactBalance,
    })?;
    Ok(WorkingCapitalStep {
        delta_receivables,
        delta_inventories,
        delta_payables,
        delta_other_ncl,
        delta_deferred_revenue,
        next_deferred_revenue,
        wc_cash_absorption,
    })
}

fn compute_operating_liability_deltas(
    p: &CorporateDynamicsParameters,
    deferred_revenue_float: Option<DeferredRevenueFloatPolicy>,
    current_trade_liabilities: Decimal,
    prev_deferred_revenue: Decimal,
    revenue: Decimal,
) -> Result<(Decimal, Decimal, Decimal, Decimal), CorporateDynamicsError> {
    if let Some(policy) = deferred_revenue_float {
        let delta_def = asymmetric_working_capital_delta(
            prev_deferred_revenue,
            revenue,
            policy.target_deferred_revenue_to_revenue,
            policy.expansion_adjustment_speed,
            policy.contraction_unwind_speed,
        )?;
        let next_def = exact_add_balance(prev_deferred_revenue, delta_def)?;
        match policy.placement {
            DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities => {
                let prev_trade =
                    exact_sub_balance(current_trade_liabilities, prev_deferred_revenue)?;
                let delta_trade = working_capital_delta(
                    prev_trade,
                    revenue,
                    p.target_payables_to_revenue,
                    p.working_capital_adjustment_speed,
                )?;
                let delta_total = exact_add_balance(delta_trade, delta_def)?;
                Ok((delta_total, Decimal::ZERO, delta_def, next_def))
            }
            DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities => {
                let delta_trade = working_capital_delta(
                    current_trade_liabilities,
                    revenue,
                    p.target_payables_to_revenue,
                    p.working_capital_adjustment_speed,
                )?;
                Ok((delta_trade, delta_def, delta_def, next_def))
            }
        }
    } else {
        let delta_total = working_capital_delta(
            current_trade_liabilities,
            revenue,
            p.target_payables_to_revenue,
            p.working_capital_adjustment_speed,
        )?;
        Ok((delta_total, Decimal::ZERO, Decimal::ZERO, Decimal::ZERO))
    }
}

fn asymmetric_working_capital_delta(
    current_stock: Decimal,
    revenue: Decimal,
    target_ratio: Decimal,
    expansion_speed: Decimal,
    contraction_speed: Decimal,
) -> Result<Decimal, CorporateDynamicsError> {
    if expansion_speed.is_zero() && contraction_speed.is_zero() {
        return Ok(Decimal::ZERO);
    }
    let target = checked_mul(revenue, target_ratio)?.round_dp(2);
    let speed = match target.cmp(&current_stock) {
        std::cmp::Ordering::Greater => expansion_speed,
        std::cmp::Ordering::Less => contraction_speed,
        std::cmp::Ordering::Equal => return Ok(Decimal::ZERO),
    };
    if speed.is_zero() {
        return Ok(Decimal::ZERO);
    }
    let gap = exact_sub_balance(target, current_stock)?;
    let abs_gap = gap.abs();
    let step_mag = scale_non_negative_amount(abs_gap, speed)?.min(abs_gap);
    let delta = if gap.is_sign_negative() {
        -step_mag
    } else {
        step_mag
    };
    Ok(delta.max(-current_stock))
}

fn compute_sticky_fixed_costs(
    prev_fixed: Decimal,
    prev_revenue: Decimal,
    revenue: Decimal,
    upward_scaling: Decimal,
    downward_stickiness: Decimal,
) -> Result<Decimal, CorporateDynamicsError> {
    if prev_fixed.is_zero() || prev_revenue.is_zero() {
        return Ok(prev_fixed);
    }
    if revenue >= prev_revenue {
        let delta = checked_sub(revenue, prev_revenue)?;
        let growth_rate = delta
            .checked_div(prev_revenue)
            .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
        let scale = checked_add(Decimal::ONE, checked_mul(upward_scaling, growth_rate)?)?;
        Ok(checked_mul(prev_fixed, scale)?.round_dp(2))
    } else {
        let drop = checked_sub(prev_revenue, revenue)?;
        let drop_rate = drop
            .checked_div(prev_revenue)
            .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
        let flexibility = checked_sub(Decimal::ONE, downward_stickiness)?;
        let shrink = checked_mul(flexibility, drop_rate)?.min(Decimal::ONE);
        let scale = checked_sub(Decimal::ONE, shrink)?;
        Ok(checked_mul(prev_fixed, scale)?
            .max(Decimal::ZERO)
            .round_dp(2))
    }
}

fn working_capital_delta(
    current_stock: Decimal,
    revenue: Decimal,
    target_ratio: Decimal,
    adjustment_speed: Decimal,
) -> Result<Decimal, CorporateDynamicsError> {
    if adjustment_speed.is_zero() {
        return Ok(Decimal::ZERO);
    }
    let target = checked_mul(revenue, target_ratio)?.round_dp(2);
    let gap = exact_sub_balance(target, current_stock)?;
    let step_mag = scale_non_negative_amount(gap.abs(), adjustment_speed)?;
    let delta = if gap.is_sign_negative() {
        -step_mag
    } else {
        step_mag
    };
    Ok(delta.max(-current_stock))
}

fn is_credit_distressed(
    ebit: Decimal,
    total_debt_rat: &ExactRat,
    base_interest_rat: &ExactRat,
    lease_charges_rat: &ExactRat,
    coverage_threshold: Decimal,
) -> bool {
    if (total_debt_rat.num.is_zero() && lease_charges_rat.num.is_zero())
        || coverage_threshold.is_zero()
    {
        return false;
    }
    if ebit < Decimal::ZERO {
        return true;
    }
    let ebit_rat = ExactRat::from_decimal(ebit);
    let fixed_charges_rat = base_interest_rat.add(lease_charges_rat);
    let required_ebit_rat = ExactRat::from_decimal(coverage_threshold).mul(&fixed_charges_rat);
    ebit_rat.lt(&required_ebit_rat)
}

fn next_macro_regime(
    prev: MacroCreditRegime,
    spec: MacroRegimeSpec,
    draw: f64,
) -> MacroCreditRegime {
    let p_stay = match prev {
        MacroCreditRegime::Expansion => spec.p_stay_expansion,
        MacroCreditRegime::Recession => spec.p_stay_recession,
    };
    let stay = if p_stay.is_zero() {
        false
    } else if p_stay == Decimal::ONE {
        true
    } else {
        f64_unit_lt_decimal(draw, p_stay)
    };
    if stay {
        prev
    } else {
        match prev {
            MacroCreditRegime::Expansion => MacroCreditRegime::Recession,
            MacroCreditRegime::Recession => MacroCreditRegime::Expansion,
        }
    }
}

/// Exact comparison of a validated IEEE-754 `f64` draw in `[0.0, 1.0)` against
/// a strictly interior `Decimal` probability in `(0, 1)`, without float
/// underflow or decimal conversion rounding.
fn f64_unit_lt_decimal(draw: f64, prob: Decimal) -> bool {
    if draw == 0.0 {
        return prob > Decimal::ZERO;
    }
    let bits = draw.to_bits();
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac_bits = bits & ((1_u64 << 52) - 1);
    let (draw_num, bin_shift): (BigInt, u32) = if exp_bits == 0 {
        (BigInt::from(frac_bits), 1074)
    } else {
        let mantissa = (1_u64 << 52) | frac_bits;
        let shift = u32::try_from(1023 + 52 - exp_bits).unwrap_or(0);
        (BigInt::from(mantissa), shift)
    };
    let lhs = draw_num * BigInt::from(10u8).pow(prob.scale());
    let rhs = BigInt::from(prob.mantissa()) << (bin_shift as usize);
    lhs < rhs
}

fn next_valid_unit<S: DeterministicUnitSampler>(
    sampler: &mut S,
) -> Result<f64, CorporateDynamicsError> {
    let draw = sampler.next_unit();
    if !(0.0..1.0).contains(&draw) {
        return Err(CorporateDynamicsError::InvalidSamplerDraw);
    }
    Ok(draw)
}

/// Zero-mean bell-shaped innovation in `[-1, 1]` from three uniform draws in
/// `[0.0, 1.0)`.
fn symmetric_innovation<S: DeterministicUnitSampler>(
    sampler: &mut S,
) -> Result<Decimal, CorporateDynamicsError> {
    let mut sum = 0.0_f64;
    for _ in 0..3 {
        sum += next_valid_unit(sampler)?;
    }
    let scaled = ((sum - 1.5) / 1.5).clamp(-1.0, 1.0);
    #[allow(clippy::cast_possible_truncation)]
    let basis_points = (scaled * 10_000.0) as i64;
    Ok(Decimal::new(basis_points, 4))
}
