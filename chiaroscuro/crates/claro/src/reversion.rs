use scuro::{Currency, Decimal, FiscalPeriod, NonNegativeMoney};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::flow_builder::{
    ArithmeticOverflow, checked_add, checked_mul, checked_sub, drivers_to_flow_proposal,
};
use crate::{
    AdmissiblePeriodTransition, DeterministicUnitSampler, FirmFundamentalState,
    FundamentalTransitionModel, PeriodFlowProposal,
};

/// Explicit caller-supplied structural parameters for a Graham and Dodd
/// mean-reverting fundamental decoder.
///
/// Captures Horace's epigraph ("many shall be restored that now are fallen,
/// and many shall fall that are now in honour"): abnormal operating margins
/// revert at speed `margin_reversion_speed` toward `equilibrium_operating_margin`
/// while balance-sheet liquidity, fixed-asset depreciation, and short-term debt
/// amortization enforce realistic solvency boundaries. No defaults are embedded.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct StructuralReversionParameters {
    initial_revenue: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal")]
    initial_operating_margin: Decimal,
    #[serde(with = "crate::exact_decimal")]
    equilibrium_operating_margin: Decimal,
    #[serde(with = "crate::exact_decimal")]
    margin_reversion_speed: Decimal,
    #[serde(with = "crate::exact_decimal")]
    revenue_growth_drift: Decimal,
    #[serde(with = "crate::exact_decimal")]
    revenue_growth_volatility: Decimal,
    #[serde(with = "crate::exact_decimal")]
    margin_volatility: Decimal,
    #[serde(with = "crate::exact_decimal")]
    depreciation_rate_on_ppe: Decimal,
    #[serde(with = "crate::exact_decimal")]
    capex_to_depreciation_ratio: Decimal,
    #[serde(with = "crate::exact_decimal")]
    effective_debt_interest_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    preferred_dividend_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    effective_tax_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    common_dividend_payout_ratio: Decimal,
    #[serde(with = "crate::exact_decimal")]
    short_term_debt_paydown_fraction: Decimal,
}

/// Raw constructor input for [`StructuralReversionParameters`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StructuralReversionParametersInput {
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub initial_revenue: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal")]
    pub initial_operating_margin: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub equilibrium_operating_margin: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub margin_reversion_speed: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub revenue_growth_drift: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub revenue_growth_volatility: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub margin_volatility: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub depreciation_rate_on_ppe: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub capex_to_depreciation_ratio: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub effective_debt_interest_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub preferred_dividend_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub effective_tax_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub common_dividend_payout_ratio: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub short_term_debt_paydown_fraction: Decimal,
}

impl StructuralReversionParameters {
    /// Validate economic bounds for all structural reversion parameters.
    ///
    /// # Errors
    /// Returns [`InvalidReversionParameters`] if any rate, margin, speed, or
    /// volatility falls outside its admissible economic domain.
    pub fn try_new(
        input: StructuralReversionParametersInput,
    ) -> Result<Self, InvalidReversionParameters> {
        let in_unit = |v: Decimal| v >= Decimal::ZERO && v <= Decimal::ONE;
        if input.initial_operating_margin < Decimal::from(-5)
            || input.initial_operating_margin > Decimal::ONE
        {
            return Err(InvalidReversionParameters::OutOfMarginRange(
                "initial_operating_margin",
            ));
        }
        if input.equilibrium_operating_margin < Decimal::new(-5, 1)
            || input.equilibrium_operating_margin > Decimal::new(8, 1)
        {
            return Err(InvalidReversionParameters::OutOfMarginRange(
                "equilibrium_operating_margin",
            ));
        }
        if !in_unit(input.margin_reversion_speed) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "margin_reversion_speed",
            ));
        }
        if !in_unit(input.revenue_growth_volatility) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "revenue_growth_volatility",
            ));
        }
        if !in_unit(input.margin_volatility) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "margin_volatility",
            ));
        }
        if !in_unit(input.depreciation_rate_on_ppe) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "depreciation_rate_on_ppe",
            ));
        }
        if input.capex_to_depreciation_ratio < Decimal::ZERO {
            return Err(InvalidReversionParameters::NegativeParameter(
                "capex_to_depreciation_ratio",
            ));
        }
        if !in_unit(input.effective_debt_interest_rate) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "effective_debt_interest_rate",
            ));
        }
        if !in_unit(input.preferred_dividend_rate) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "preferred_dividend_rate",
            ));
        }
        if !in_unit(input.effective_tax_rate) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "effective_tax_rate",
            ));
        }
        if !in_unit(input.common_dividend_payout_ratio) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "common_dividend_payout_ratio",
            ));
        }
        if !in_unit(input.short_term_debt_paydown_fraction) {
            return Err(InvalidReversionParameters::OutOfUnitInterval(
                "short_term_debt_paydown_fraction",
            ));
        }
        if input.revenue_growth_drift < Decimal::new(-5, 1)
            || input.revenue_growth_drift > Decimal::ONE
        {
            return Err(InvalidReversionParameters::InvalidGrowthDrift);
        }

        Ok(Self {
            initial_revenue: input.initial_revenue,
            initial_operating_margin: input.initial_operating_margin,
            equilibrium_operating_margin: input.equilibrium_operating_margin,
            margin_reversion_speed: input.margin_reversion_speed,
            revenue_growth_drift: input.revenue_growth_drift,
            revenue_growth_volatility: input.revenue_growth_volatility,
            margin_volatility: input.margin_volatility,
            depreciation_rate_on_ppe: input.depreciation_rate_on_ppe,
            capex_to_depreciation_ratio: input.capex_to_depreciation_ratio,
            effective_debt_interest_rate: input.effective_debt_interest_rate,
            preferred_dividend_rate: input.preferred_dividend_rate,
            effective_tax_rate: input.effective_tax_rate,
            common_dividend_payout_ratio: input.common_dividend_payout_ratio,
            short_term_debt_paydown_fraction: input.short_term_debt_paydown_fraction,
        })
    }
}

impl<'de> Deserialize<'de> for StructuralReversionParameters {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = StructuralReversionParametersInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Why a [`StructuralReversionParameters`] configuration was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReversionParameters {
    #[error("parameter `{0}` must lie in [0, 1]")]
    OutOfUnitInterval(&'static str),
    #[error("parameter `{0}` falls outside its admissible operating-margin range")]
    OutOfMarginRange(&'static str),
    #[error("parameter `{0}` cannot be negative")]
    NegativeParameter(&'static str),
    #[error("revenue_growth_drift must lie in [-0.5, 1.0]")]
    InvalidGrowthDrift,
}

/// Why [`StructuralReversionModel`] failed to generate a period proposal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum StructuralReversionError {
    #[error("parameter currency {expected} does not match firm state currency {actual}")]
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    #[error("deterministic unit sampler returned a draw outside [0.0, 1.0)")]
    InvalidSamplerDraw,
    #[error("structural reversion arithmetic overflowed representable decimal bounds")]
    ArithmeticOverflow,
}

impl From<ArithmeticOverflow> for StructuralReversionError {
    fn from(_: ArithmeticOverflow) -> Self {
        Self::ArithmeticOverflow
    }
}

/// Structural Graham and Dodd mean-reverting autoregressive transition model.
///
/// Consumes only caller-supplied parameters and the injected
/// [`DeterministicUnitSampler`]; identical seeds yield bit-identical paths.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StructuralReversionModel {
    params: StructuralReversionParameters,
}

impl StructuralReversionModel {
    #[must_use]
    pub const fn new(params: StructuralReversionParameters) -> Self {
        Self { params }
    }

    #[must_use]
    pub const fn parameters(&self) -> &StructuralReversionParameters {
        &self.params
    }
}

impl FundamentalTransitionModel for StructuralReversionModel {
    type Error = StructuralReversionError;

    fn propose_period<S: DeterministicUnitSampler>(
        &self,
        current_state: &FirmFundamentalState,
        history: &[AdmissiblePeriodTransition],
        _period: FiscalPeriod,
        sampler: &mut S,
    ) -> Result<PeriodFlowProposal, Self::Error> {
        let p = self.params;
        let currency = current_state.currency();
        if p.initial_revenue.currency() != currency {
            return Err(StructuralReversionError::CurrencyMismatch {
                expected: p.initial_revenue.currency(),
                actual: currency,
            });
        }

        let (prev_rev, prev_margin) = history.last().map_or(
            (p.initial_revenue.amount(), p.initial_operating_margin),
            |last| {
                let rev = last.proposal().revenue.amount();
                let margin = if rev > Decimal::ZERO {
                    last.recurring_ebit()
                        .amount()
                        .checked_div(rev)
                        .unwrap_or(p.equilibrium_operating_margin)
                } else {
                    p.equilibrium_operating_margin
                };
                (rev, margin)
            },
        );

        let rev_shock = symmetric_innovation(sampler)?;
        let margin_shock = symmetric_innovation(sampler)?;

        let rev_term = checked_mul(p.revenue_growth_volatility, rev_shock)?;
        let growth = checked_add(p.revenue_growth_drift, rev_term)?.max(Decimal::new(-9, 1));

        // Ornstein-Uhlenbeck discrete mean reversion of operating margin.
        let margin_gap = checked_sub(p.equilibrium_operating_margin, prev_margin)?;
        let reversion_step = checked_mul(p.margin_reversion_speed, margin_gap)?;
        let expected_margin = checked_add(prev_margin, reversion_step)?;
        let margin_noise = checked_mul(p.margin_volatility, margin_shock)?;
        let realized_margin = checked_add(expected_margin, margin_noise)?
            .clamp(Decimal::new(-5, 1), Decimal::new(8, 1));

        let drivers = [
            growth,
            realized_margin,
            p.depreciation_rate_on_ppe,
            p.capex_to_depreciation_ratio,
            p.effective_debt_interest_rate,
            p.preferred_dividend_rate,
            p.effective_tax_rate,
            p.common_dividend_payout_ratio,
            p.short_term_debt_paydown_fraction,
        ];
        Ok(drivers_to_flow_proposal(current_state, prev_rev, &drivers)?)
    }
}

/// Zero-mean bell-shaped innovation in `[-1, 1]` from three uniform draws in
/// `[0.0, 1.0)`.
fn symmetric_innovation<S: DeterministicUnitSampler>(
    sampler: &mut S,
) -> Result<Decimal, StructuralReversionError> {
    let mut sum = 0.0_f64;
    for _ in 0..3 {
        let draw = sampler.next_unit();
        if !(0.0..1.0).contains(&draw) {
            return Err(StructuralReversionError::InvalidSamplerDraw);
        }
        sum += draw;
    }
    // sum in [0, 3), centered at 1.5, scaled into [-1, 1].
    let scaled = ((sum - 1.5) / 1.5).clamp(-1.0, 1.0);
    #[allow(clippy::cast_possible_truncation)]
    let basis_points = (scaled * 10_000.0) as i64;
    Ok(Decimal::new(basis_points, 4))
}
