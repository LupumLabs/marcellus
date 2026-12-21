use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use scuro::{
    Basis, CanonicalFundamentalMetric, CivilDate, Currency, Decimal, EconomicPeriod, EconomicTime,
    FirmAccountingArchetype, FirmArchetypeRegistry, FirmId, KnowledgeTime, NonNegativeMoney,
    NormalizationProfileId, NormalizedPanel, OutstandingShares, RealizationFactor,
    StatutoryTaxRate, UnknownArchetypePolicy, VendorPeriodicity,
};
use serde::de::{Error as _, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::exact_decimal::exact_sum_decimals_iter;
use crate::panel_extract::{
    EndOrderedPeriod, MetricMap, all_provenance_at_or_after, is_annual_duration,
    matches_canonical_schema, resolve_period_cadence,
};
use crate::{
    BookMultipleBuybackPolicy, CorporateDynamicsExtensions, CorporateDynamicsExtensionsInput,
    CorporateDynamicsModel, CorporateDynamicsParameters, CorporateDynamicsParametersInput,
    DeferredRevenueBalanceSheetPlacement, DeferredRevenueFloatPolicy, FirmFundamentalState,
    FirmFundamentalStateInput, InvalidCorporateDynamicsParameters, InvalidFirmFundamentalState,
    MacroRegimeSpec,
};

const MAX_DECIMAL_TEXT_BYTES: usize = 64;
const RATIO_ROUND_SCALE: u32 = 6;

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

fn deserialize_explicit_buyback_policy<'de, D>(
    deserializer: D,
) -> Result<Option<BookMultipleBuybackPolicy>, D::Error>
where
    D: Deserializer<'de>,
{
    Option::<BookMultipleBuybackPolicy>::deserialize(deserializer)
}

mod decimal_source_serde {
    use super::{
        Decimal, Deserialize, Deserializer, PanelParameterSource, Serialize, Serializer,
        deserialize_bounded_exact_decimal,
    };

    #[derive(Serialize)]
    #[serde(rename_all = "snake_case", tag = "mode", content = "value")]
    enum Ser<'a> {
        ObservedOnly,
        ObservedOrFallback(
            #[serde(serialize_with = "crate::exact_decimal::serialize")] &'a Decimal,
        ),
        ExplicitOverride(#[serde(serialize_with = "crate::exact_decimal::serialize")] &'a Decimal),
    }

    #[derive(Deserialize)]
    #[serde(
        deny_unknown_fields,
        rename_all = "snake_case",
        tag = "mode",
        content = "value"
    )]
    enum De {
        ObservedOnly,
        ObservedOrFallback(
            #[serde(deserialize_with = "deserialize_bounded_exact_decimal")] Decimal,
        ),
        ExplicitOverride(#[serde(deserialize_with = "deserialize_bounded_exact_decimal")] Decimal),
    }

    pub(super) fn serialize<S>(
        value: &PanelParameterSource<Decimal>,
        serializer: S,
    ) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let repr = match value {
            PanelParameterSource::ObservedOnly => Ser::ObservedOnly,
            PanelParameterSource::ObservedOrFallback(v) => Ser::ObservedOrFallback(v),
            PanelParameterSource::ExplicitOverride(v) => Ser::ExplicitOverride(v),
        };
        repr.serialize(serializer)
    }

    pub(super) fn deserialize<'de, D>(
        deserializer: D,
    ) -> Result<PanelParameterSource<Decimal>, D::Error>
    where
        D: Deserializer<'de>,
    {
        match De::deserialize(deserializer)? {
            De::ObservedOnly => Ok(PanelParameterSource::ObservedOnly),
            De::ObservedOrFallback(v) => Ok(PanelParameterSource::ObservedOrFallback(v)),
            De::ExplicitOverride(v) => Ok(PanelParameterSource::ExplicitOverride(v)),
        }
    }
}

mod money_source_serde {
    use super::{
        Deserialize, Deserializer, NonNegativeMoney, PanelParameterSource, Serialize, Serializer,
        deserialize_bounded_non_negative_money,
    };

    #[derive(Serialize)]
    #[serde(rename_all = "snake_case", tag = "mode", content = "value")]
    enum Ser<'a> {
        ObservedOnly,
        ObservedOrFallback(
            #[serde(serialize_with = "crate::exact_decimal::non_negative_money::serialize")]
            &'a NonNegativeMoney,
        ),
        ExplicitOverride(
            #[serde(serialize_with = "crate::exact_decimal::non_negative_money::serialize")]
            &'a NonNegativeMoney,
        ),
    }

    #[derive(Deserialize)]
    #[serde(
        deny_unknown_fields,
        rename_all = "snake_case",
        tag = "mode",
        content = "value"
    )]
    enum De {
        ObservedOnly,
        ObservedOrFallback(
            #[serde(deserialize_with = "deserialize_bounded_non_negative_money")] NonNegativeMoney,
        ),
        ExplicitOverride(
            #[serde(deserialize_with = "deserialize_bounded_non_negative_money")] NonNegativeMoney,
        ),
    }

    pub(super) fn serialize<S>(
        value: &PanelParameterSource<NonNegativeMoney>,
        serializer: S,
    ) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let repr = match value {
            PanelParameterSource::ObservedOnly => Ser::ObservedOnly,
            PanelParameterSource::ObservedOrFallback(v) => Ser::ObservedOrFallback(v),
            PanelParameterSource::ExplicitOverride(v) => Ser::ExplicitOverride(v),
        };
        repr.serialize(serializer)
    }

    pub(super) fn deserialize<'de, D>(
        deserializer: D,
    ) -> Result<PanelParameterSource<NonNegativeMoney>, D::Error>
    where
        D: Deserializer<'de>,
    {
        match De::deserialize(deserializer)? {
            De::ObservedOnly => Ok(PanelParameterSource::ObservedOnly),
            De::ObservedOrFallback(v) => Ok(PanelParameterSource::ObservedOrFallback(v)),
            De::ExplicitOverride(v) => Ok(PanelParameterSource::ExplicitOverride(v)),
        }
    }
}

/// Exact reduced rational helper for overflow-free ratio and mean calculations.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ExactRat {
    num: BigInt,
    den: BigInt,
}

impl ExactRat {
    fn from_decimal(value: Decimal) -> Self {
        let num = BigInt::from(value.mantissa());
        let den = BigInt::from(10_u8).pow(value.scale());
        Self::reduce(num, den)
    }

    fn reduce(mut num: BigInt, mut den: BigInt) -> Self {
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        if num.is_zero() {
            return Self {
                num,
                den: BigInt::from(1_u8),
            };
        }
        let g = num.abs().gcd(&den);
        Self {
            num: num / &g,
            den: den / g,
        }
    }

    fn add(&self, rhs: &Self) -> Self {
        Self::reduce(
            &self.num * &rhs.den + &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    fn sub(&self, rhs: &Self) -> Self {
        Self::reduce(
            &self.num * &rhs.den - &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    fn div(&self, rhs: &Self) -> Option<Self> {
        if rhs.num.is_zero() {
            return None;
        }
        Some(Self::reduce(&self.num * &rhs.den, &self.den * &rhs.num))
    }

    fn round_signed_dp(&self, max_scale: u32) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let negative = self.num.is_negative();
        let abs_num = self.num.abs();
        let scaled = abs_num * BigInt::from(10_u8).pow(max_scale);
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
        let mut mantissa = i128::try_from(mantissa_u128).ok()?;
        if negative {
            mantissa = -mantissa;
        }
        Decimal::try_from_i128_with_scale(mantissa, scale).ok()
    }
}

fn ratio_dp6(num: Decimal, den: Decimal) -> Option<Decimal> {
    if den <= Decimal::ZERO {
        return None;
    }
    ExactRat::from_decimal(num)
        .div(&ExactRat::from_decimal(den))?
        .round_signed_dp(RATIO_ROUND_SCALE)
}

/// One realized contiguous annual revenue growth observation extracted from a
/// cutoff-selected [`scuro::NormalizedPanel`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct AnnualRevenueGrowthObservation {
    period: EconomicPeriod,
    #[serde(with = "crate::exact_decimal")]
    growth_rate: Decimal,
}

impl AnnualRevenueGrowthObservation {
    #[must_use]
    pub const fn period(self) -> EconomicPeriod {
        self.period
    }

    #[must_use]
    pub const fn growth_rate(self) -> Decimal {
        self.growth_rate
    }
}

/// Controls how a panel-hydratable parameter is resolved when calibrating
/// [`CorporateDynamicsParameters`] or [`CorporateDynamicsExtensions`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PanelParameterSource<T> {
    /// Require the parameter to be observed in the panel; fail closed if absent.
    ObservedOnly,
    /// Use the observed panel value when present, otherwise use this explicit
    /// caller-supplied fallback.
    ObservedOrFallback(T),
    /// Ignore any panel observation and force this explicit caller-supplied value.
    ExplicitOverride(T),
}

impl<T: Copy> PanelParameterSource<T> {
    fn resolve(
        self,
        observed: Option<T>,
        field: &'static str,
    ) -> Result<T, DynamicsHydrationError> {
        match self {
            Self::ObservedOnly => {
                observed.ok_or(DynamicsHydrationError::MissingObservedParameter { field })
            }
            Self::ObservedOrFallback(fallback) => Ok(observed.unwrap_or(fallback)),
            Self::ExplicitOverride(value) => Ok(value),
        }
    }
}

/// Explicit forward-looking calibration policy and parameter resolution rules
/// for building a [`CorporateDynamicsModel`] from a
/// [`HydratedCorporateDynamicsBaseline`].
///
/// Carries zero ambient defaults: every forward-looking behavioral, credit,
/// macro, and capital-allocation parameter is supplied explicitly, and every
/// panel-hydratable anchor declares whether it requires a panel observation,
/// accepts an explicit fallback, or uses an explicit override.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorporateDynamicsCalibrationOverlay {
    #[serde(with = "money_source_serde")]
    pub initial_revenue: PanelParameterSource<NonNegativeMoney>,
    #[serde(with = "money_source_serde")]
    pub initial_fixed_operating_costs: PanelParameterSource<NonNegativeMoney>,
    #[serde(with = "money_source_serde")]
    pub initial_nol_carryforward: PanelParameterSource<NonNegativeMoney>,
    #[serde(with = "money_source_serde")]
    pub initial_preferred_arrears: PanelParameterSource<NonNegativeMoney>,
    #[serde(with = "decimal_source_serde")]
    pub revenue_growth_drift: PanelParameterSource<Decimal>,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub revenue_growth_volatility: Decimal,
    #[serde(with = "decimal_source_serde")]
    pub initial_variable_cost_ratio: PanelParameterSource<Decimal>,
    #[serde(with = "decimal_source_serde")]
    pub equilibrium_variable_cost_ratio: PanelParameterSource<Decimal>,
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
    #[serde(with = "decimal_source_serde")]
    pub target_receivables_to_revenue: PanelParameterSource<Decimal>,
    #[serde(with = "decimal_source_serde")]
    pub target_inventories_to_revenue: PanelParameterSource<Decimal>,
    #[serde(with = "decimal_source_serde")]
    pub target_payables_to_revenue: PanelParameterSource<Decimal>,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub working_capital_adjustment_speed: Decimal,
    #[serde(with = "decimal_source_serde")]
    pub depreciation_rate_on_ppe: PanelParameterSource<Decimal>,
    #[serde(with = "decimal_source_serde")]
    pub maintenance_capex_to_depreciation: PanelParameterSource<Decimal>,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub growth_capex_to_revenue_increment: Decimal,
    #[serde(with = "decimal_source_serde")]
    pub base_debt_interest_rate: PanelParameterSource<Decimal>,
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
    #[serde(with = "decimal_source_serde")]
    pub target_operating_cash_to_revenue: PanelParameterSource<Decimal>,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub excess_cash_debt_sweep_fraction: Decimal,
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
    #[serde(with = "decimal_source_serde")]
    pub intangible_amortization_rate: PanelParameterSource<Decimal>,
    #[serde(with = "decimal_source_serde")]
    pub lease_charge_rate_on_other_non_current_liabilities: PanelParameterSource<Decimal>,
    #[serde(deserialize_with = "deserialize_explicit_buyback_policy")]
    pub buyback_policy: Option<BookMultipleBuybackPolicy>,
}

/// Cutoff-pure fundamental state, optional realized v2 stocks, and observed
/// operating/credit ratios hydrated directly from a [`scuro::NormalizedPanel`].
///
/// Every included balance-sheet instant and annual duration satisfies strict
/// realized-history provenance (`observed_at.utc_date() >= date` for instants
/// and `observed_at.utc_date() >= period.end()` for annual durations), and
/// annual operating ratios and growth history are strictly bounded to annual
/// periods ending on or before `state.as_of()` so post-balance-sheet income
/// statements never leak into a rollout starting at `state.as_of()`. Missing
/// optional metrics remain `None` and never fabricate zero.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HydratedCorporateDynamicsBaseline {
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    state: FirmFundamentalState,
    observed_nol_carryforward: Option<NonNegativeMoney>,
    observed_preferred_arrears: Option<NonNegativeMoney>,
    observed_deferred_revenue: Option<NonNegativeMoney>,
    observed_lease_liabilities: Option<NonNegativeMoney>,
    latest_annual_period: Option<EconomicPeriod>,
    latest_revenue: Option<NonNegativeMoney>,
    latest_operating_margin: Option<Decimal>,
    observed_variable_cost_ratio: Option<Decimal>,
    observed_fixed_operating_costs: Option<NonNegativeMoney>,
    observed_receivables_to_revenue: Option<Decimal>,
    observed_inventories_to_revenue: Option<Decimal>,
    observed_payables_to_revenue: Option<Decimal>,
    observed_deferred_revenue_to_revenue: Option<Decimal>,
    observed_cash_to_revenue: Option<Decimal>,
    observed_depreciation_rate_on_ppe: Option<Decimal>,
    observed_capex_to_depreciation: Option<Decimal>,
    observed_effective_interest_rate: Option<Decimal>,
    observed_intangible_amortization_rate: Option<Decimal>,
    observed_lease_charge_rate: Option<Decimal>,
    observed_lease_charge_rate_ex_deferred_revenue: Option<Decimal>,
    observed_effective_tax_rate: Option<Decimal>,
    observed_annual_revenue_growths: Vec<AnnualRevenueGrowthObservation>,
}

impl HydratedCorporateDynamicsBaseline {
    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn profile_id(&self) -> NormalizationProfileId {
        self.profile_id
    }

    #[must_use]
    pub const fn state(&self) -> &FirmFundamentalState {
        &self.state
    }

    #[must_use]
    pub const fn observed_nol_carryforward(&self) -> Option<NonNegativeMoney> {
        self.observed_nol_carryforward
    }

    #[must_use]
    pub const fn observed_preferred_arrears(&self) -> Option<NonNegativeMoney> {
        self.observed_preferred_arrears
    }

    #[must_use]
    pub const fn observed_deferred_revenue(&self) -> Option<NonNegativeMoney> {
        self.observed_deferred_revenue
    }

    #[must_use]
    pub const fn observed_lease_liabilities(&self) -> Option<NonNegativeMoney> {
        self.observed_lease_liabilities
    }

    #[must_use]
    pub const fn latest_annual_period(&self) -> Option<EconomicPeriod> {
        self.latest_annual_period
    }

    #[must_use]
    pub const fn latest_revenue(&self) -> Option<NonNegativeMoney> {
        self.latest_revenue
    }

    #[must_use]
    pub const fn latest_operating_margin(&self) -> Option<Decimal> {
        self.latest_operating_margin
    }

    #[must_use]
    pub const fn observed_variable_cost_ratio(&self) -> Option<Decimal> {
        self.observed_variable_cost_ratio
    }

    #[must_use]
    pub const fn observed_fixed_operating_costs(&self) -> Option<NonNegativeMoney> {
        self.observed_fixed_operating_costs
    }

    #[must_use]
    pub const fn observed_receivables_to_revenue(&self) -> Option<Decimal> {
        self.observed_receivables_to_revenue
    }

    #[must_use]
    pub const fn observed_inventories_to_revenue(&self) -> Option<Decimal> {
        self.observed_inventories_to_revenue
    }

    /// Observed `trade_and_accrued_current_liabilities / revenue` at the latest
    /// annual balance sheet. Canonical [`scuro::NormalizedPanel`] disclosures
    /// treat `TradeAndAccruedCurrentLiabilities` and `DeferredRevenue` as
    /// separate operating liabilities (matching `clero` encoders), so this ratio
    /// is never reduced by [`Self::observed_deferred_revenue_to_revenue`]. When
    /// attaching a [`crate::DeferredRevenueFloatPolicy`], declare
    /// [`crate::DeferredRevenueBalanceSheetPlacement`] explicitly to match the
    /// opening balance sheet's host liability.
    #[must_use]
    pub const fn observed_payables_to_revenue(&self) -> Option<Decimal> {
        self.observed_payables_to_revenue
    }

    /// Observed `deferred_revenue / revenue` at the latest annual balance sheet
    /// when `DeferredRevenue` is disclosed at `latest_annual_period.end()` and
    /// `Revenue > 0`.
    #[must_use]
    pub const fn observed_deferred_revenue_to_revenue(&self) -> Option<Decimal> {
        self.observed_deferred_revenue_to_revenue
    }

    #[must_use]
    pub const fn observed_cash_to_revenue(&self) -> Option<Decimal> {
        self.observed_cash_to_revenue
    }

    #[must_use]
    pub const fn observed_depreciation_rate_on_ppe(&self) -> Option<Decimal> {
        self.observed_depreciation_rate_on_ppe
    }

    #[must_use]
    pub const fn observed_capex_to_depreciation(&self) -> Option<Decimal> {
        self.observed_capex_to_depreciation
    }

    #[must_use]
    pub const fn observed_effective_interest_rate(&self) -> Option<Decimal> {
        self.observed_effective_interest_rate
    }

    #[must_use]
    pub const fn observed_intangible_amortization_rate(&self) -> Option<Decimal> {
        self.observed_intangible_amortization_rate
    }

    /// Observed `lease_equivalent_charges / other_non_current_liabilities`
    /// using gross `OtherNonCurrentLiabilities` (opening when positive, else
    /// ending). Matches default [`CorporateDynamicsModel`] rollout and
    /// [`DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities`].
    #[must_use]
    pub const fn observed_lease_charge_rate(&self) -> Option<Decimal> {
        self.observed_lease_charge_rate
    }

    /// Observed `lease_equivalent_charges / (other_non_current_liabilities - deferred_revenue)`
    /// using the non-deferred lease liability base (opening when both are
    /// disclosed with `other_non_current_liabilities > deferred_revenue`, else
    /// ending). Matches
    /// [`DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities`].
    #[must_use]
    pub const fn observed_lease_charge_rate_ex_deferred_revenue(&self) -> Option<Decimal> {
        self.observed_lease_charge_rate_ex_deferred_revenue
    }

    #[must_use]
    pub const fn observed_effective_tax_rate(&self) -> Option<Decimal> {
        self.observed_effective_tax_rate
    }

    #[must_use]
    pub fn observed_annual_revenue_growths(&self) -> &[AnnualRevenueGrowthObservation] {
        &self.observed_annual_revenue_growths
    }

    /// Exact-rational arithmetic mean of [`Self::observed_annual_revenue_growths`],
    /// rounded nearest-even to 6 decimal places, or `None` when no contiguous
    /// positive-revenue annual growth pair was observed.
    #[must_use]
    pub fn mean_observed_revenue_growth(&self) -> Option<Decimal> {
        if self.observed_annual_revenue_growths.is_empty() {
            return None;
        }
        let mut sum = ExactRat::from_decimal(Decimal::ZERO);
        for obs in &self.observed_annual_revenue_growths {
            sum = sum.add(&ExactRat::from_decimal(obs.growth_rate));
        }
        let count = ExactRat {
            num: BigInt::from(self.observed_annual_revenue_growths.len()),
            den: BigInt::from(1_u8),
        };
        sum.div(&count)?.round_signed_dp(RATIO_ROUND_SCALE)
    }

    /// Resolve and validate [`CorporateDynamicsParameters`] from this hydrated
    /// baseline and an explicit [`CorporateDynamicsCalibrationOverlay`].
    ///
    /// # Errors
    /// Returns [`DynamicsHydrationError`] if any `ObservedOnly` anchor is
    /// missing, any monetary overlay currency mismatches `self.state.currency()`,
    /// or the resulting parameters violate [`CorporateDynamicsParameters::try_new`].
    pub fn build_parameters(
        &self,
        overlay: &CorporateDynamicsCalibrationOverlay,
    ) -> Result<CorporateDynamicsParameters, DynamicsHydrationError> {
        let ccy = self.state.currency();
        let input = CorporateDynamicsParametersInput {
            initial_revenue: resolve_money(
                overlay.initial_revenue,
                self.latest_revenue,
                ccy,
                "initial_revenue",
            )?,
            initial_fixed_operating_costs: resolve_money(
                overlay.initial_fixed_operating_costs,
                self.observed_fixed_operating_costs,
                ccy,
                "initial_fixed_operating_costs",
            )?,
            initial_nol_carryforward: resolve_money(
                overlay.initial_nol_carryforward,
                self.observed_nol_carryforward,
                ccy,
                "initial_nol_carryforward",
            )?,
            initial_preferred_arrears: resolve_money(
                overlay.initial_preferred_arrears,
                self.observed_preferred_arrears,
                ccy,
                "initial_preferred_arrears",
            )?,
            revenue_growth_drift: overlay
                .revenue_growth_drift
                .resolve(self.mean_observed_revenue_growth(), "revenue_growth_drift")?,
            revenue_growth_volatility: overlay.revenue_growth_volatility,
            initial_variable_cost_ratio: overlay.initial_variable_cost_ratio.resolve(
                self.observed_variable_cost_ratio,
                "initial_variable_cost_ratio",
            )?,
            equilibrium_variable_cost_ratio: overlay.equilibrium_variable_cost_ratio.resolve(
                self.observed_variable_cost_ratio,
                "equilibrium_variable_cost_ratio",
            )?,
            variable_cost_reversion_speed: overlay.variable_cost_reversion_speed,
            variable_cost_volatility: overlay.variable_cost_volatility,
            fixed_cost_upward_scaling: overlay.fixed_cost_upward_scaling,
            fixed_cost_downward_stickiness: overlay.fixed_cost_downward_stickiness,
            target_receivables_to_revenue: overlay.target_receivables_to_revenue.resolve(
                self.observed_receivables_to_revenue,
                "target_receivables_to_revenue",
            )?,
            target_inventories_to_revenue: overlay.target_inventories_to_revenue.resolve(
                self.observed_inventories_to_revenue,
                "target_inventories_to_revenue",
            )?,
            target_payables_to_revenue: overlay.target_payables_to_revenue.resolve(
                self.observed_payables_to_revenue,
                "target_payables_to_revenue",
            )?,
            working_capital_adjustment_speed: overlay.working_capital_adjustment_speed,
            depreciation_rate_on_ppe: overlay.depreciation_rate_on_ppe.resolve(
                self.observed_depreciation_rate_on_ppe,
                "depreciation_rate_on_ppe",
            )?,
            maintenance_capex_to_depreciation: overlay.maintenance_capex_to_depreciation.resolve(
                self.observed_capex_to_depreciation,
                "maintenance_capex_to_depreciation",
            )?,
            growth_capex_to_revenue_increment: overlay.growth_capex_to_revenue_increment,
            base_debt_interest_rate: overlay.base_debt_interest_rate.resolve(
                self.observed_effective_interest_rate,
                "base_debt_interest_rate",
            )?,
            distress_interest_coverage_threshold: overlay.distress_interest_coverage_threshold,
            distress_credit_spread_addon: overlay.distress_credit_spread_addon,
            annual_lt_debt_maturity_fraction: overlay.annual_lt_debt_maturity_fraction,
            short_term_debt_paydown_fraction: overlay.short_term_debt_paydown_fraction,
            allow_debt_refinancing_when_distressed: overlay.allow_debt_refinancing_when_distressed,
            statutory_tax_rate: overlay.statutory_tax_rate,
            nol_utilization_cap: overlay.nol_utilization_cap,
            target_operating_cash_to_revenue: overlay.target_operating_cash_to_revenue.resolve(
                self.observed_cash_to_revenue,
                "target_operating_cash_to_revenue",
            )?,
            excess_cash_debt_sweep_fraction: overlay.excess_cash_debt_sweep_fraction,
            preferred_dividend_rate: overlay.preferred_dividend_rate,
            common_dividend_payout_ratio: overlay.common_dividend_payout_ratio,
            macro_regime: overlay.macro_regime,
        };
        Ok(CorporateDynamicsParameters::try_new(input)?)
    }

    /// Resolve and validate [`CorporateDynamicsExtensions`] from this hydrated
    /// baseline and an explicit [`CorporateDynamicsCalibrationOverlay`],
    /// calibrating `lease_charge_rate_on_other_non_current_liabilities` on
    /// gross `OtherNonCurrentLiabilities`.
    ///
    /// # Errors
    /// Returns [`DynamicsHydrationError`] if any `ObservedOnly` extension rate
    /// is missing or violates [`CorporateDynamicsExtensions::try_new`].
    pub fn build_extensions(
        &self,
        overlay: &CorporateDynamicsCalibrationOverlay,
    ) -> Result<CorporateDynamicsExtensions, DynamicsHydrationError> {
        self.build_extensions_with_placement(overlay, None)
    }

    /// Resolve and validate [`CorporateDynamicsExtensions`] using the
    /// lease-charge denominator matching an optional
    /// [`DeferredRevenueBalanceSheetPlacement`].
    ///
    /// When `deferred_revenue_placement` is
    /// `Some(DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities)`,
    /// `overlay.lease_charge_rate_on_other_non_current_liabilities` resolves
    /// against [`Self::observed_lease_charge_rate_ex_deferred_revenue`] so the
    /// historical calibration denominator matches the non-deferred lease base
    /// projected during rollout.
    ///
    /// # Errors
    /// Returns [`DynamicsHydrationError`] if any `ObservedOnly` extension rate
    /// is missing or violates [`CorporateDynamicsExtensions::try_new`].
    pub fn build_extensions_with_placement(
        &self,
        overlay: &CorporateDynamicsCalibrationOverlay,
        deferred_revenue_placement: Option<DeferredRevenueBalanceSheetPlacement>,
    ) -> Result<CorporateDynamicsExtensions, DynamicsHydrationError> {
        let intangible_amortization_rate = overlay.intangible_amortization_rate.resolve(
            self.observed_intangible_amortization_rate,
            "intangible_amortization_rate",
        )?;
        let observed_lease_rate = match deferred_revenue_placement {
            Some(DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities) => {
                self.observed_lease_charge_rate_ex_deferred_revenue
            }
            Some(
                DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities,
            )
            | None => self.observed_lease_charge_rate,
        };
        let lease_charge_rate_on_other_non_current_liabilities = overlay
            .lease_charge_rate_on_other_non_current_liabilities
            .resolve(
                observed_lease_rate,
                "lease_charge_rate_on_other_non_current_liabilities",
            )?;

        Ok(CorporateDynamicsExtensions::try_new(
            CorporateDynamicsExtensionsInput {
                intangible_amortization_rate,
                lease_charge_rate_on_other_non_current_liabilities,
                buyback_policy: overlay.buyback_policy,
            },
        )?)
    }

    /// Resolve and validate a complete [`CorporateDynamicsModel`] (parameters
    /// plus statement-articulation extensions) from this hydrated baseline.
    ///
    /// Callers attaching a [`DeferredRevenueFloatPolicy`] should prefer
    /// [`Self::build_model_with_deferred_revenue_float`] so lease-charge rate
    /// calibration matches the policy's declared balance-sheet placement.
    ///
    /// # Errors
    /// Returns [`DynamicsHydrationError`] when parameter or extension
    /// resolution or validation fails.
    pub fn build_model(
        &self,
        overlay: &CorporateDynamicsCalibrationOverlay,
    ) -> Result<CorporateDynamicsModel, DynamicsHydrationError> {
        let params = self.build_parameters(overlay)?;
        let extensions = self.build_extensions(overlay)?;
        Ok(CorporateDynamicsModel::with_extensions(params, extensions))
    }

    /// Resolve and validate a complete [`CorporateDynamicsModel`] with an
    /// attached [`DeferredRevenueFloatPolicy`], calibrating
    /// `lease_charge_rate_on_other_non_current_liabilities` against the
    /// historical liability base matching `float_policy.placement()`.
    ///
    /// # Errors
    /// Returns [`DynamicsHydrationError`] when parameter, extension, or
    /// float-policy validation fails.
    pub fn build_model_with_deferred_revenue_float(
        &self,
        overlay: &CorporateDynamicsCalibrationOverlay,
        float_policy: DeferredRevenueFloatPolicy,
    ) -> Result<CorporateDynamicsModel, DynamicsHydrationError> {
        let params = self.build_parameters(overlay)?;
        let extensions =
            self.build_extensions_with_placement(overlay, Some(float_policy.placement()))?;
        Ok(CorporateDynamicsModel::with_extensions(params, extensions)
            .try_with_deferred_revenue_float(float_policy)?)
    }
}

fn resolve_money(
    source: PanelParameterSource<NonNegativeMoney>,
    observed: Option<NonNegativeMoney>,
    expected_currency: Currency,
    field: &'static str,
) -> Result<NonNegativeMoney, DynamicsHydrationError> {
    match source {
        PanelParameterSource::ObservedOrFallback(m) | PanelParameterSource::ExplicitOverride(m)
            if m.currency() != expected_currency =>
        {
            return Err(DynamicsHydrationError::CurrencyMismatch);
        }
        _ => {}
    }
    let value = source.resolve(observed, field)?;
    if value.currency() != expected_currency {
        return Err(DynamicsHydrationError::CurrencyMismatch);
    }
    Ok(value)
}

/// Hydrate a cutoff-pure [`HydratedCorporateDynamicsBaseline`] for one firm
/// from a [`scuro::NormalizedPanel`], enforcing the bitemporal
/// [`FirmArchetypeRegistry`] guard.
///
/// Rejects registered [`FirmAccountingArchetype::Bank`] and
/// [`FirmAccountingArchetype::Insurer`] firms before any industrial asset floor
/// is constructed, and applies `unknown_policy` when no archetype revision is
/// knowable by `panel.as_of()` and effective at the selected balance-sheet date.
///
/// # Errors
/// Returns [`DynamicsHydrationError`] when the firm's archetype forbids
/// industrial hydration, required balance-sheet stocks are missing or negative,
/// or observation currencies conflict.
pub fn hydrate_corporate_dynamics_from_panel_guarded(
    panel: &NormalizedPanel,
    firm: &FirmId,
    basis: Basis,
    outstanding_shares: OutstandingShares,
    archetypes: &FirmArchetypeRegistry,
    unknown_policy: UnknownArchetypePolicy,
) -> Result<HydratedCorporateDynamicsBaseline, DynamicsHydrationError> {
    hydrate_corporate_dynamics_inner(
        panel,
        firm,
        basis,
        outstanding_shares,
        Some((archetypes, unknown_policy)),
    )
}

/// Hydrate a cutoff-pure [`HydratedCorporateDynamicsBaseline`] for one firm
/// from a [`scuro::NormalizedPanel`].
///
/// Assumes the caller has already verified the firm follows an industrial or
/// commercial accounting archetype; multi-sector callers should use
/// [`hydrate_corporate_dynamics_from_panel_guarded`].
///
/// # Errors
/// Returns [`DynamicsHydrationError`] when required balance-sheet stocks are
/// missing or negative, or observation currencies conflict.
pub fn hydrate_corporate_dynamics_from_panel(
    panel: &NormalizedPanel,
    firm: &FirmId,
    basis: Basis,
    outstanding_shares: OutstandingShares,
) -> Result<HydratedCorporateDynamicsBaseline, DynamicsHydrationError> {
    hydrate_corporate_dynamics_inner(panel, firm, basis, outstanding_shares, None)
}

struct CollectedPanelSeries {
    annual_v1_instants: BTreeMap<CivilDate, MetricMap>,
    quarterly_v1_instants: BTreeMap<CivilDate, MetricMap>,
    annual_v2_instants: BTreeMap<CivilDate, MetricMap>,
    quarterly_v2_instants: BTreeMap<CivilDate, MetricMap>,
    annual_v1_periods: BTreeSet<EndOrderedPeriod>,
    annual_durations: BTreeMap<EndOrderedPeriod, MetricMap>,
}

fn collect_firm_series(panel: &NormalizedPanel, firm: &FirmId) -> CollectedPanelSeries {
    let cutoff_date = panel.as_of().utc_date();
    let mut series = CollectedPanelSeries {
        annual_v1_instants: BTreeMap::new(),
        quarterly_v1_instants: BTreeMap::new(),
        annual_v2_instants: BTreeMap::new(),
        quarterly_v2_instants: BTreeMap::new(),
        annual_v1_periods: BTreeSet::new(),
        annual_durations: BTreeMap::new(),
    };

    let observations = panel.observations().as_slice();
    let start = observations.partition_point(|obs| obs.coordinate().firm() < firm);
    for obs in &observations[start..] {
        let coord = obs.coordinate();
        if coord.firm() != firm {
            break;
        }
        let Some(metric) = CanonicalFundamentalMetric::from_analytical_metric_id(coord.metric())
        else {
            continue;
        };
        if !matches_canonical_schema(obs, metric) {
            continue;
        }
        let Some(cadence) = resolve_period_cadence(obs) else {
            continue;
        };
        match (coord.economic_time(), cadence) {
            (EconomicTime::Instant { date }, VendorPeriodicity::Annual)
                if date <= cutoff_date && all_provenance_at_or_after(obs, date) =>
            {
                let target = if metric.is_v1() {
                    &mut series.annual_v1_instants
                } else {
                    &mut series.annual_v2_instants
                };
                target.entry(date).or_default().insert(metric, obs.value());
            }
            (EconomicTime::Instant { date }, VendorPeriodicity::Quarterly)
                if date <= cutoff_date && all_provenance_at_or_after(obs, date) =>
            {
                let target = if metric.is_v1() {
                    &mut series.quarterly_v1_instants
                } else {
                    &mut series.quarterly_v2_instants
                };
                target.entry(date).or_default().insert(metric, obs.value());
            }
            (EconomicTime::Duration { period }, VendorPeriodicity::Annual)
                if is_annual_duration(period)
                    && period.end() <= cutoff_date
                    && all_provenance_at_or_after(obs, period.end()) =>
            {
                if metric.requires_non_negative() && obs.value().amount() < Decimal::ZERO {
                    continue;
                }
                let key = EndOrderedPeriod::from_period(period);
                if metric.is_v1() {
                    series.annual_v1_periods.insert(key);
                }
                series
                    .annual_durations
                    .entry(key)
                    .or_default()
                    .insert(metric, obs.value());
            }
            (EconomicTime::Instant { .. } | EconomicTime::Duration { .. }, _) => {}
        }
    }

    series
}

fn hydrate_corporate_dynamics_inner(
    panel: &NormalizedPanel,
    firm: &FirmId,
    basis: Basis,
    outstanding_shares: OutstandingShares,
    archetype_guard: Option<(&FirmArchetypeRegistry, UnknownArchetypePolicy)>,
) -> Result<HydratedCorporateDynamicsBaseline, DynamicsHydrationError> {
    let series = collect_firm_series(panel, firm);
    let Some((as_of, cadence, stocks)) =
        select_latest_instant(&series.annual_v1_instants, &series.quarterly_v1_instants)
    else {
        return Err(DynamicsHydrationError::FirmNotFoundInPanel);
    };

    if let Some((registry, unknown_policy)) = archetype_guard {
        enforce_industrial_archetype(registry, firm, as_of, panel.as_of(), unknown_policy)?;
    }

    let state = build_balance_sheet_state(
        firm,
        as_of,
        panel.as_of(),
        basis,
        stocks,
        outstanding_shares,
    )?;
    let currency = state.currency();

    let v2_stocks = match cadence {
        VendorPeriodicity::Annual => series.annual_v2_instants.get(&as_of),
        VendorPeriodicity::Quarterly => series.quarterly_v2_instants.get(&as_of),
    };
    let observed_nol_carryforward = extract_optional_nn_stock(
        v2_stocks,
        CanonicalFundamentalMetric::NolCarryforward,
        currency,
    )?;
    let observed_preferred_arrears = extract_optional_nn_stock(
        v2_stocks,
        CanonicalFundamentalMetric::CumulativePreferredArrears,
        currency,
    )?;
    let observed_deferred_revenue = extract_optional_nn_stock(
        v2_stocks,
        CanonicalFundamentalMetric::DeferredRevenue,
        currency,
    )?;
    let observed_lease_liabilities = extract_optional_nn_stock(
        v2_stocks,
        CanonicalFundamentalMetric::LeaseLiabilities,
        currency,
    )?;

    let ratios = extract_annual_dynamics_ratios(
        as_of,
        &series.annual_v1_periods,
        &series.annual_durations,
        &series.annual_v1_instants,
        &series.annual_v2_instants,
        currency,
    )?;
    let observed_annual_revenue_growths = extract_annual_revenue_growths(
        as_of,
        &series.annual_v1_periods,
        &series.annual_durations,
        currency,
    )?;

    Ok(HydratedCorporateDynamicsBaseline {
        cutoff: panel.as_of(),
        profile_id: panel.profile_id(),
        state,
        observed_nol_carryforward,
        observed_preferred_arrears,
        observed_deferred_revenue,
        observed_lease_liabilities,
        latest_annual_period: ratios.latest_annual_period,
        latest_revenue: ratios.latest_revenue,
        latest_operating_margin: ratios.latest_operating_margin,
        observed_variable_cost_ratio: ratios.observed_variable_cost_ratio,
        observed_fixed_operating_costs: ratios.observed_fixed_operating_costs,
        observed_receivables_to_revenue: ratios.observed_receivables_to_revenue,
        observed_inventories_to_revenue: ratios.observed_inventories_to_revenue,
        observed_payables_to_revenue: ratios.observed_payables_to_revenue,
        observed_deferred_revenue_to_revenue: ratios.observed_deferred_revenue_to_revenue,
        observed_cash_to_revenue: ratios.observed_cash_to_revenue,
        observed_depreciation_rate_on_ppe: ratios.observed_depreciation_rate_on_ppe,
        observed_capex_to_depreciation: ratios.observed_capex_to_depreciation,
        observed_effective_interest_rate: ratios.observed_effective_interest_rate,
        observed_intangible_amortization_rate: ratios.observed_intangible_amortization_rate,
        observed_lease_charge_rate: ratios.observed_lease_charge_rate,
        observed_lease_charge_rate_ex_deferred_revenue: ratios
            .observed_lease_charge_rate_ex_deferred_revenue,
        observed_effective_tax_rate: ratios.observed_effective_tax_rate,
        observed_annual_revenue_growths,
    })
}

fn build_balance_sheet_state(
    firm: &FirmId,
    as_of: CivilDate,
    known_at: KnowledgeTime,
    basis: Basis,
    stocks: &MetricMap,
    outstanding_shares: OutstandingShares,
) -> Result<FirmFundamentalState, DynamicsHydrationError> {
    let require_nn =
        |metric: CanonicalFundamentalMetric| -> Result<NonNegativeMoney, DynamicsHydrationError> {
            let value = stocks
                .get(&metric)
                .copied()
                .ok_or(DynamicsHydrationError::MissingRequiredMetric { metric })?;
            NonNegativeMoney::try_from(value)
                .map_err(|_| DynamicsHydrationError::NegativeStock { metric })
        };

    Ok(FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: firm.clone(),
        as_of,
        known_at,
        basis,
        cash_assets: require_nn(CanonicalFundamentalMetric::CashAssets)?,
        receivables: require_nn(CanonicalFundamentalMetric::Receivables)?,
        inventories: require_nn(CanonicalFundamentalMetric::Inventories)?,
        other_current_assets: require_nn(CanonicalFundamentalMetric::OtherCurrentAssets)?,
        net_fixed_assets: require_nn(CanonicalFundamentalMetric::NetFixedAssets)?,
        intangible_assets: require_nn(CanonicalFundamentalMetric::IntangibleAssets)?,
        trade_and_accrued_current_liabilities: require_nn(
            CanonicalFundamentalMetric::TradeAndAccruedCurrentLiabilities,
        )?,
        short_term_debt: require_nn(CanonicalFundamentalMetric::ShortTermDebt)?,
        long_term_debt: require_nn(CanonicalFundamentalMetric::LongTermDebt)?,
        other_non_current_liabilities: require_nn(
            CanonicalFundamentalMetric::OtherNonCurrentLiabilities,
        )?,
        prior_equity_claims: require_nn(CanonicalFundamentalMetric::PriorEquityClaims)?,
        outstanding_shares,
    })?)
}

fn extract_optional_nn_stock(
    stocks: Option<&MetricMap>,
    metric: CanonicalFundamentalMetric,
    expected_currency: Currency,
) -> Result<Option<NonNegativeMoney>, DynamicsHydrationError> {
    let Some(value) = stocks.and_then(|map| map.get(&metric).copied()) else {
        return Ok(None);
    };
    if value.currency() != expected_currency {
        return Err(DynamicsHydrationError::CurrencyMismatch);
    }
    NonNegativeMoney::try_from(value)
        .map(Some)
        .map_err(|_| DynamicsHydrationError::NegativeStock { metric })
}

fn enforce_industrial_archetype(
    registry: &FirmArchetypeRegistry,
    firm: &FirmId,
    as_of: CivilDate,
    cutoff: KnowledgeTime,
    unknown_policy: UnknownArchetypePolicy,
) -> Result<(), DynamicsHydrationError> {
    match registry.archetype_at(firm, as_of, cutoff) {
        Some(archetype) if !archetype.supports_industrial_asset_floors() => {
            Err(DynamicsHydrationError::NonIndustrialArchetype { archetype })
        }
        None if matches!(unknown_policy, UnknownArchetypePolicy::Reject) => {
            Err(DynamicsHydrationError::UnknownArchetype)
        }
        Some(_) | None => Ok(()),
    }
}

fn select_latest_instant<'a>(
    annual_instants: &'a BTreeMap<CivilDate, MetricMap>,
    quarterly_instants: &'a BTreeMap<CivilDate, MetricMap>,
) -> Option<(CivilDate, VendorPeriodicity, &'a MetricMap)> {
    match (
        annual_instants.iter().next_back(),
        quarterly_instants.iter().next_back(),
    ) {
        (Some((&a_date, a_map)), Some((&q_date, q_map))) => {
            if q_date > a_date {
                Some((q_date, VendorPeriodicity::Quarterly, q_map))
            } else {
                Some((a_date, VendorPeriodicity::Annual, a_map))
            }
        }
        (Some((&a_date, a_map)), None) => Some((a_date, VendorPeriodicity::Annual, a_map)),
        (None, Some((&q_date, q_map))) => Some((q_date, VendorPeriodicity::Quarterly, q_map)),
        (None, None) => None,
    }
}

#[derive(Default)]
struct ExtractedAnnualRatios {
    latest_annual_period: Option<EconomicPeriod>,
    latest_revenue: Option<NonNegativeMoney>,
    latest_operating_margin: Option<Decimal>,
    observed_variable_cost_ratio: Option<Decimal>,
    observed_fixed_operating_costs: Option<NonNegativeMoney>,
    observed_receivables_to_revenue: Option<Decimal>,
    observed_inventories_to_revenue: Option<Decimal>,
    observed_payables_to_revenue: Option<Decimal>,
    observed_deferred_revenue_to_revenue: Option<Decimal>,
    observed_cash_to_revenue: Option<Decimal>,
    observed_depreciation_rate_on_ppe: Option<Decimal>,
    observed_capex_to_depreciation: Option<Decimal>,
    observed_effective_interest_rate: Option<Decimal>,
    observed_intangible_amortization_rate: Option<Decimal>,
    observed_lease_charge_rate: Option<Decimal>,
    observed_lease_charge_rate_ex_deferred_revenue: Option<Decimal>,
    observed_effective_tax_rate: Option<Decimal>,
}

fn flow_amount(
    flows: &MetricMap,
    metric: CanonicalFundamentalMetric,
    expected_currency: Currency,
) -> Result<Option<Decimal>, DynamicsHydrationError> {
    let Some(money) = flows.get(&metric).copied() else {
        return Ok(None);
    };
    if money.currency() != expected_currency {
        return Err(DynamicsHydrationError::CurrencyMismatch);
    }
    Ok(Some(money.amount()))
}

fn non_negative_stock_amount(
    instant: Option<&MetricMap>,
    metric: CanonicalFundamentalMetric,
    expected_currency: Currency,
) -> Result<Option<Decimal>, DynamicsHydrationError> {
    let Some(money) = instant.and_then(|map| map.get(&metric).copied()) else {
        return Ok(None);
    };
    if money.currency() != expected_currency {
        return Err(DynamicsHydrationError::CurrencyMismatch);
    }
    if money.amount() < Decimal::ZERO {
        return Ok(None);
    }
    Ok(Some(money.amount()))
}

fn find_opening_annual_instant(
    annual_instants: &BTreeMap<CivilDate, MetricMap>,
    period_start: CivilDate,
) -> Option<&MetricMap> {
    annual_instants
        .range(..period_start)
        .next_back()
        .and_then(|(&d, map)| (d.next_day() == Some(period_start)).then_some(map))
}

fn resolve_base_stock_amount(
    opening: Option<&MetricMap>,
    ending: Option<&MetricMap>,
    metric: CanonicalFundamentalMetric,
    currency: Currency,
) -> Result<Option<Decimal>, DynamicsHydrationError> {
    if let Some(open_amt) = non_negative_stock_amount(opening, metric, currency)?
        && open_amt > Decimal::ZERO
    {
        return Ok(Some(open_amt));
    }
    if let Some(end_amt) = non_negative_stock_amount(ending, metric, currency)?
        && end_amt > Decimal::ZERO
    {
        return Ok(Some(end_amt));
    }
    Ok(None)
}

fn resolve_total_debt_rat(
    instant: Option<&MetricMap>,
    currency: Currency,
) -> Result<Option<ExactRat>, DynamicsHydrationError> {
    let st =
        non_negative_stock_amount(instant, CanonicalFundamentalMetric::ShortTermDebt, currency)?;
    let lt =
        non_negative_stock_amount(instant, CanonicalFundamentalMetric::LongTermDebt, currency)?;
    let (Some(st), Some(lt)) = (st, lt) else {
        return Ok(None);
    };
    let total = ExactRat::from_decimal(st).add(&ExactRat::from_decimal(lt));
    if total.num.is_positive() {
        Ok(Some(total))
    } else {
        Ok(None)
    }
}

/// Reconstruct operating income in exact rational arithmetic:
/// 1. Direct `OperatingIncome` when reported.
/// 2. Version-one identity `Revenue - CashOperatingExpenses - DepreciationPpe - IntangibleAmortization`.
/// 3. Version-two `GrossProfitDecomposition` identity
///    `Revenue - CostOfGoodsSold - OperatingOverheadExpenses - DepreciationPpe - IntangibleAmortization - StockBasedCompensation`,
///    requiring explicit `StockBasedCompensation` (never fabricating zero when absent).
fn resolve_operating_income_rat(
    flows: &MetricMap,
    currency: Currency,
) -> Result<Option<ExactRat>, DynamicsHydrationError> {
    if let Some(ebit) = flow_amount(flows, CanonicalFundamentalMetric::OperatingIncome, currency)? {
        return Ok(Some(ExactRat::from_decimal(ebit)));
    }
    let Some(rev) = flow_amount(flows, CanonicalFundamentalMetric::Revenue, currency)? else {
        return Ok(None);
    };
    let Some(dep) = flow_amount(
        flows,
        CanonicalFundamentalMetric::DepreciationAndAmortizationPpe,
        currency,
    )?
    else {
        return Ok(None);
    };
    let Some(amort) = flow_amount(
        flows,
        CanonicalFundamentalMetric::IntangibleAmortization,
        currency,
    )?
    else {
        return Ok(None);
    };

    if let Some(opex) = flow_amount(
        flows,
        CanonicalFundamentalMetric::CashOperatingExpenses,
        currency,
    )? {
        return Ok(Some(
            ExactRat::from_decimal(rev)
                .sub(&ExactRat::from_decimal(opex))
                .sub(&ExactRat::from_decimal(dep))
                .sub(&ExactRat::from_decimal(amort)),
        ));
    }

    if let (Some(cogs), Some(ov), Some(sbc)) = (
        flow_amount(flows, CanonicalFundamentalMetric::CostOfGoodsSold, currency)?,
        flow_amount(
            flows,
            CanonicalFundamentalMetric::OperatingOverheadExpenses,
            currency,
        )?,
        flow_amount(
            flows,
            CanonicalFundamentalMetric::StockBasedCompensation,
            currency,
        )?,
    ) {
        return Ok(Some(
            ExactRat::from_decimal(rev)
                .sub(&ExactRat::from_decimal(cogs))
                .sub(&ExactRat::from_decimal(ov))
                .sub(&ExactRat::from_decimal(dep))
                .sub(&ExactRat::from_decimal(amort))
                .sub(&ExactRat::from_decimal(sbc)),
        ));
    }

    Ok(None)
}

fn extract_cost_structure(
    flows: &MetricMap,
    revenue: Option<Decimal>,
    currency: Currency,
) -> Result<(Option<Decimal>, Option<NonNegativeMoney>), DynamicsHydrationError> {
    let cogs = flow_amount(flows, CanonicalFundamentalMetric::CostOfGoodsSold, currency)?;
    let overhead = flow_amount(
        flows,
        CanonicalFundamentalMetric::OperatingOverheadExpenses,
        currency,
    )?;
    let cash_opex = flow_amount(
        flows,
        CanonicalFundamentalMetric::CashOperatingExpenses,
        currency,
    )?;

    let fixed_costs = if let Some(ov) = overhead {
        NonNegativeMoney::new(ov, currency).ok()
    } else if let (Some(opex), Some(c)) = (cash_opex, cogs) {
        exact_sum_decimals_iter([opex, -c])
            .ok()
            .and_then(|diff| NonNegativeMoney::new(diff, currency).ok())
    } else {
        None
    };

    let variable_cost_ratio = match revenue {
        Some(rev) if rev > Decimal::ZERO => {
            if let Some(c) = cogs {
                ratio_dp6(c, rev)
            } else if let (Some(opex), Some(ov)) = (cash_opex, overhead) {
                let implied_var = ExactRat::from_decimal(opex).sub(&ExactRat::from_decimal(ov));
                if implied_var.num.is_negative() {
                    None
                } else {
                    implied_var
                        .div(&ExactRat::from_decimal(rev))
                        .and_then(|r| r.round_signed_dp(RATIO_ROUND_SCALE))
                }
            } else {
                None
            }
        }
        _ => None,
    };

    Ok((variable_cost_ratio, fixed_costs))
}

fn extract_annual_dynamics_ratios(
    as_of: CivilDate,
    annual_v1_periods: &BTreeSet<EndOrderedPeriod>,
    annual_durations: &BTreeMap<EndOrderedPeriod, MetricMap>,
    annual_instants: &BTreeMap<CivilDate, MetricMap>,
    annual_v2_instants: &BTreeMap<CivilDate, MetricMap>,
    currency: Currency,
) -> Result<ExtractedAnnualRatios, DynamicsHydrationError> {
    let Some(&latest_key) = annual_v1_periods.iter().rev().find(|key| key.end <= as_of) else {
        return Ok(ExtractedAnnualRatios::default());
    };
    if annual_durations
        .keys()
        .any(|&cand| cand != latest_key && cand.end == latest_key.end)
    {
        return Ok(ExtractedAnnualRatios::default());
    }
    let Some(flows) = annual_durations.get(&latest_key) else {
        return Ok(ExtractedAnnualRatios::default());
    };

    let period = latest_key.period();
    let revenue_amt = flow_amount(flows, CanonicalFundamentalMetric::Revenue, currency)?;
    let latest_revenue = revenue_amt.and_then(|amt| NonNegativeMoney::new(amt, currency).ok());

    let latest_operating_margin =
        match (resolve_operating_income_rat(flows, currency)?, revenue_amt) {
            (Some(ebit_rat), Some(rev)) if rev > Decimal::ZERO => ebit_rat
                .div(&ExactRat::from_decimal(rev))
                .and_then(|r| r.round_signed_dp(RATIO_ROUND_SCALE)),
            _ => None,
        };

    let (observed_variable_cost_ratio, observed_fixed_operating_costs) =
        extract_cost_structure(flows, revenue_amt, currency)?;

    let ending_instant = annual_instants.get(&period.end());
    let ending_v2_instant = annual_v2_instants.get(&period.end());
    let opening_instant = find_opening_annual_instant(annual_instants, period.start());
    let opening_v2_instant = find_opening_annual_instant(annual_v2_instants, period.start());

    let stock_to_rev =
        |metric: CanonicalFundamentalMetric| -> Result<Option<Decimal>, DynamicsHydrationError> {
            let Some(rev) = revenue_amt.filter(|&r| r > Decimal::ZERO) else {
                return Ok(None);
            };
            let Some(stock) = non_negative_stock_amount(ending_instant, metric, currency)? else {
                return Ok(None);
            };
            Ok(ratio_dp6(stock, rev))
        };

    let observed_deferred_revenue_to_revenue =
        extract_deferred_revenue_ratio(ending_v2_instant, revenue_amt, currency)?;

    let cap_fin = extract_capital_and_financing_rates(
        flows,
        opening_instant,
        ending_instant,
        opening_v2_instant,
        ending_v2_instant,
        currency,
    )?;

    Ok(ExtractedAnnualRatios {
        latest_annual_period: Some(period),
        latest_revenue,
        latest_operating_margin,
        observed_variable_cost_ratio,
        observed_fixed_operating_costs,
        observed_receivables_to_revenue: stock_to_rev(CanonicalFundamentalMetric::Receivables)?,
        observed_inventories_to_revenue: stock_to_rev(CanonicalFundamentalMetric::Inventories)?,
        observed_payables_to_revenue: stock_to_rev(
            CanonicalFundamentalMetric::TradeAndAccruedCurrentLiabilities,
        )?,
        observed_deferred_revenue_to_revenue,
        observed_cash_to_revenue: stock_to_rev(CanonicalFundamentalMetric::CashAssets)?,
        observed_depreciation_rate_on_ppe: cap_fin.dep_rate,
        observed_capex_to_depreciation: cap_fin.capex_to_dep,
        observed_effective_interest_rate: cap_fin.eff_interest,
        observed_intangible_amortization_rate: cap_fin.amort_rate,
        observed_lease_charge_rate: cap_fin.lease_rate,
        observed_lease_charge_rate_ex_deferred_revenue: cap_fin.lease_rate_ex_deferred,
        observed_effective_tax_rate: extract_effective_tax_rate(flows, currency)?,
    })
}

fn extract_deferred_revenue_ratio(
    ending_v2: Option<&MetricMap>,
    revenue_amt: Option<Decimal>,
    currency: Currency,
) -> Result<Option<Decimal>, DynamicsHydrationError> {
    let Some(rev) = revenue_amt.filter(|&r| r > Decimal::ZERO) else {
        return Ok(None);
    };
    let Some(def_rev) = non_negative_stock_amount(
        ending_v2,
        CanonicalFundamentalMetric::DeferredRevenue,
        currency,
    )?
    else {
        return Ok(None);
    };
    Ok(ratio_dp6(def_rev, rev))
}

struct CapitalAndFinancingRates {
    dep_rate: Option<Decimal>,
    capex_to_dep: Option<Decimal>,
    eff_interest: Option<Decimal>,
    amort_rate: Option<Decimal>,
    lease_rate: Option<Decimal>,
    lease_rate_ex_deferred: Option<Decimal>,
}

fn resolve_other_ncl_ex_deferred_revenue_rat(
    v1_instant: Option<&MetricMap>,
    v2_instant: Option<&MetricMap>,
    currency: Currency,
) -> Result<Option<ExactRat>, DynamicsHydrationError> {
    let Some(other_ncl) = non_negative_stock_amount(
        v1_instant,
        CanonicalFundamentalMetric::OtherNonCurrentLiabilities,
        currency,
    )?
    else {
        return Ok(None);
    };
    let Some(def_rev) = non_negative_stock_amount(
        v2_instant,
        CanonicalFundamentalMetric::DeferredRevenue,
        currency,
    )?
    else {
        return Ok(None);
    };
    let net_base = ExactRat::from_decimal(other_ncl).sub(&ExactRat::from_decimal(def_rev));
    if net_base.num.is_positive() {
        Ok(Some(net_base))
    } else {
        Ok(None)
    }
}

fn extract_capital_and_financing_rates(
    flows: &MetricMap,
    opening_instant: Option<&MetricMap>,
    ending_instant: Option<&MetricMap>,
    opening_v2_instant: Option<&MetricMap>,
    ending_v2_instant: Option<&MetricMap>,
    currency: Currency,
) -> Result<CapitalAndFinancingRates, DynamicsHydrationError> {
    let dep_amt = flow_amount(
        flows,
        CanonicalFundamentalMetric::DepreciationAndAmortizationPpe,
        currency,
    )?;
    let ppe_base = resolve_base_stock_amount(
        opening_instant,
        ending_instant,
        CanonicalFundamentalMetric::NetFixedAssets,
        currency,
    )?;
    let dep_rate = match (dep_amt, ppe_base) {
        (Some(dep), Some(ppe)) => ratio_dp6(dep, ppe),
        _ => None,
    };

    let capex_amt = flow_amount(
        flows,
        CanonicalFundamentalMetric::CapitalExpenditures,
        currency,
    )?;
    let capex_to_dep = match (capex_amt, dep_amt) {
        (Some(capex), Some(dep)) => ratio_dp6(capex, dep),
        _ => None,
    };

    let interest_amt = flow_amount(
        flows,
        CanonicalFundamentalMetric::FixedInterestExpense,
        currency,
    )?;
    let debt_base = match resolve_total_debt_rat(opening_instant, currency)? {
        Some(open_debt) => Some(open_debt),
        None => resolve_total_debt_rat(ending_instant, currency)?,
    };
    let eff_interest = match (interest_amt, debt_base) {
        (Some(int), Some(debt_rat)) => ExactRat::from_decimal(int)
            .div(&debt_rat)
            .and_then(|r| r.round_signed_dp(RATIO_ROUND_SCALE)),
        _ => None,
    };

    let amort_amt = flow_amount(
        flows,
        CanonicalFundamentalMetric::IntangibleAmortization,
        currency,
    )?;
    let intang_base = resolve_base_stock_amount(
        opening_instant,
        ending_instant,
        CanonicalFundamentalMetric::IntangibleAssets,
        currency,
    )?;
    let amort_rate = match (amort_amt, intang_base) {
        (Some(amort), Some(intang)) => ratio_dp6(amort, intang),
        _ => None,
    };

    let lease_amt = flow_amount(
        flows,
        CanonicalFundamentalMetric::LeaseEquivalentCharges,
        currency,
    )?;
    let other_ncl_base = resolve_base_stock_amount(
        opening_instant,
        ending_instant,
        CanonicalFundamentalMetric::OtherNonCurrentLiabilities,
        currency,
    )?;
    let lease_rate = match (lease_amt, other_ncl_base) {
        (Some(lease), Some(ncl)) => ratio_dp6(lease, ncl),
        _ => None,
    };

    let other_ncl_ex_def_base = match resolve_other_ncl_ex_deferred_revenue_rat(
        opening_instant,
        opening_v2_instant,
        currency,
    )? {
        Some(open_net) => Some(open_net),
        None => {
            resolve_other_ncl_ex_deferred_revenue_rat(ending_instant, ending_v2_instant, currency)?
        }
    };
    let lease_rate_ex_deferred = match (lease_amt, other_ncl_ex_def_base) {
        (Some(lease), Some(net_ncl)) => ExactRat::from_decimal(lease)
            .div(&net_ncl)
            .and_then(|r| r.round_signed_dp(RATIO_ROUND_SCALE)),
        _ => None,
    };

    Ok(CapitalAndFinancingRates {
        dep_rate,
        capex_to_dep,
        eff_interest,
        amort_rate,
        lease_rate,
        lease_rate_ex_deferred,
    })
}

fn extract_effective_tax_rate(
    flows: &MetricMap,
    currency: Currency,
) -> Result<Option<Decimal>, DynamicsHydrationError> {
    let tax = flow_amount(
        flows,
        CanonicalFundamentalMetric::IncomeTaxExpense,
        currency,
    )?;
    let net_income = flow_amount(flows, CanonicalFundamentalMetric::NetIncome, currency)?;
    let (Some(tax), Some(ni)) = (tax, net_income) else {
        return Ok(None);
    };
    if tax < Decimal::ZERO {
        return Ok(None);
    }
    let pre_tax_rat = ExactRat::from_decimal(ni).add(&ExactRat::from_decimal(tax));
    if !pre_tax_rat.num.is_positive() {
        return Ok(None);
    }
    Ok(ExactRat::from_decimal(tax)
        .div(&pre_tax_rat)
        .and_then(|r| r.round_signed_dp(RATIO_ROUND_SCALE)))
}

fn extract_annual_revenue_growths(
    as_of: CivilDate,
    annual_v1_periods: &BTreeSet<EndOrderedPeriod>,
    annual_durations: &BTreeMap<EndOrderedPeriod, MetricMap>,
    currency: Currency,
) -> Result<Vec<AnnualRevenueGrowthObservation>, DynamicsHydrationError> {
    let mut end_counts: BTreeMap<CivilDate, usize> = BTreeMap::new();
    for key in annual_durations.keys().filter(|k| k.end <= as_of) {
        *end_counts.entry(key.end).or_default() += 1;
    }

    let mut growths = Vec::new();
    let mut prev: Option<(EconomicPeriod, Decimal)> = None;
    for &key in annual_v1_periods.iter().filter(|k| k.end <= as_of) {
        if end_counts.get(&key.end).copied().unwrap_or(0) > 1 {
            prev = None;
            continue;
        }
        let period = key.period();
        let rev = annual_durations
            .get(&key)
            .map(|flows| flow_amount(flows, CanonicalFundamentalMetric::Revenue, currency))
            .transpose()?
            .flatten();

        if let (Some((prev_period, prev_rev)), Some(curr_rev)) = (prev, rev)
            && prev_period.end().next_day() == Some(period.start())
            && prev_rev > Decimal::ZERO
            && curr_rev > Decimal::ZERO
        {
            let growth_rate = ExactRat::from_decimal(curr_rev)
                .sub(&ExactRat::from_decimal(prev_rev))
                .div(&ExactRat::from_decimal(prev_rev))
                .and_then(|r| r.round_signed_dp(RATIO_ROUND_SCALE))
                .ok_or(DynamicsHydrationError::ArithmeticOverflow)?;
            growths.push(AnnualRevenueGrowthObservation {
                period,
                growth_rate,
            });
        }
        prev = rev.map(|r| (period, r));
    }

    Ok(growths)
}

/// Why a firm's [`HydratedCorporateDynamicsBaseline`] or calibrated
/// [`CorporateDynamicsModel`] could not be constructed from a normalized panel.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum DynamicsHydrationError {
    #[error("firm has no realized balance-sheet instant observations in the normalized panel")]
    FirmNotFoundInPanel,
    #[error("firm archetype {archetype:?} does not admit industrial corporate-dynamics hydration")]
    NonIndustrialArchetype { archetype: FirmAccountingArchetype },
    #[error(
        "firm has no cutoff-knowable accounting archetype under strict unknown-archetype policy"
    )]
    UnknownArchetype,
    #[error("required balance-sheet metric {metric:?} is missing at the latest instant")]
    MissingRequiredMetric { metric: CanonicalFundamentalMetric },
    #[error("non-negative balance-sheet metric {metric:?} was reported negative")]
    NegativeStock { metric: CanonicalFundamentalMetric },
    #[error("currency mismatch across hydrated observations or calibration overlay")]
    CurrencyMismatch,
    #[error("required observed parameter `{field}` is absent from the hydrated panel baseline")]
    MissingObservedParameter { field: &'static str },
    #[error("hydrated ratio or growth rate exceeds exact Decimal representation bounds")]
    ArithmeticOverflow,
    #[error(transparent)]
    State(#[from] InvalidFirmFundamentalState),
    #[error(transparent)]
    Parameters(#[from] InvalidCorporateDynamicsParameters),
}

#[cfg(test)]
#[path = "hydrate_dynamics_tests.rs"]
mod tests;
