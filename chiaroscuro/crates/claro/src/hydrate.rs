use std::collections::BTreeMap;

use scuro::{
    Basis, CanonicalFundamentalMetric, CivilDate, Decimal, EconomicPeriod, EconomicTime,
    FirmAccountingArchetype, FirmArchetypeRegistry, FirmId, KnowledgeTime, NonNegativeMoney,
    NormalizationProfileId, NormalizedPanel, OutstandingShares, UnknownArchetypePolicy,
    VendorPeriodicity,
};
use serde::Serialize;

use crate::panel_extract::{
    EndOrderedPeriod, MetricMap, is_annual_duration, matches_canonical_schema,
    resolve_operating_income, resolve_period_cadence,
};
use crate::{FirmFundamentalState, FirmFundamentalStateInput, InvalidFirmFundamentalState};

/// Cutoff-anchored fundamental state and observed operating baseline hydrated
/// directly from a [`scuro::NormalizedPanel`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HydratedFirmAnchor {
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    state: FirmFundamentalState,
    latest_annual_period: Option<EconomicPeriod>,
    latest_revenue: Option<NonNegativeMoney>,
    latest_operating_margin: Option<Decimal>,
}

impl HydratedFirmAnchor {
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
}

/// Hydrate one firm's latest accounting-admissible [`FirmFundamentalState`]
/// and operating baseline from a cutoff-selected [`scuro::NormalizedPanel`],
/// enforcing the bitemporal [`FirmArchetypeRegistry`] boundary.
///
/// Rejects registered [`FirmAccountingArchetype::Bank`] and
/// [`FirmAccountingArchetype::Insurer`] firms before any industrial asset floor
/// is constructed, and applies `unknown_policy` explicitly when the firm has
/// no archetype revision effective by the balance-sheet date and knowable by
/// `panel.as_of()`.
///
/// # Errors
/// Returns [`HydrationError`] when the firm's archetype forbids industrial
/// hydration, required observations are absent, or stock floors are violated.
pub fn hydrate_firm_from_panel_guarded(
    panel: &NormalizedPanel,
    firm: &FirmId,
    basis: Basis,
    outstanding_shares: OutstandingShares,
    archetypes: &FirmArchetypeRegistry,
    unknown_policy: UnknownArchetypePolicy,
) -> Result<HydratedFirmAnchor, HydrationError> {
    hydrate_firm_from_panel_inner(
        panel,
        firm,
        basis,
        outstanding_shares,
        Some((archetypes, unknown_policy)),
    )
}

/// Hydrate one firm's latest accounting-admissible [`FirmFundamentalState`]
/// and operating baseline from a cutoff-selected [`scuro::NormalizedPanel`].
///
/// Assumes the caller has already verified the firm follows an industrial or
/// commercial accounting archetype; multi-sector callers should use
/// [`hydrate_firm_from_panel_guarded`]. Fails closed if the firm has no
/// balance-sheet instant, lacks any required balance-sheet stock (missing
/// observations never fabricate zero), or reports a negative stock where the
/// balance-sheet floor requires non-negativity.
///
/// # Errors
/// Returns [`HydrationError`] when required observations are absent or
/// violate fundamental stock floors.
pub fn hydrate_firm_from_panel(
    panel: &NormalizedPanel,
    firm: &FirmId,
    basis: Basis,
    outstanding_shares: OutstandingShares,
) -> Result<HydratedFirmAnchor, HydrationError> {
    hydrate_firm_from_panel_inner(panel, firm, basis, outstanding_shares, None)
}

fn hydrate_firm_from_panel_inner(
    panel: &NormalizedPanel,
    firm: &FirmId,
    basis: Basis,
    outstanding_shares: OutstandingShares,
    archetype_guard: Option<(&FirmArchetypeRegistry, UnknownArchetypePolicy)>,
) -> Result<HydratedFirmAnchor, HydrationError> {
    let cutoff_date = panel.as_of().utc_date();
    let mut annual_instants: BTreeMap<CivilDate, MetricMap> = BTreeMap::new();
    let mut quarterly_instants: BTreeMap<CivilDate, MetricMap> = BTreeMap::new();
    let mut annual_durations: BTreeMap<EndOrderedPeriod, MetricMap> = BTreeMap::new();

    // NormalizedPanel observations are sorted by coordinate (firm first), so
    // binary search directly to `firm`'s contiguous slice.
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
        if !metric.is_v1() {
            continue;
        }
        if !matches_canonical_schema(obs, metric) {
            continue;
        }
        let Some(cadence) = resolve_period_cadence(obs) else {
            continue;
        };
        match (coord.economic_time(), cadence) {
            (EconomicTime::Instant { date }, VendorPeriodicity::Annual) if date <= cutoff_date => {
                annual_instants
                    .entry(date)
                    .or_default()
                    .insert(metric, obs.value());
            }
            (EconomicTime::Instant { date }, VendorPeriodicity::Quarterly)
                if date <= cutoff_date =>
            {
                quarterly_instants
                    .entry(date)
                    .or_default()
                    .insert(metric, obs.value());
            }
            (EconomicTime::Duration { period }, VendorPeriodicity::Annual)
                if is_annual_duration(period) && period.end() <= cutoff_date =>
            {
                if metric.requires_non_negative() && obs.value().amount() < Decimal::ZERO {
                    continue;
                }
                annual_durations
                    .entry(EndOrderedPeriod::from_period(period))
                    .or_default()
                    .insert(metric, obs.value());
            }
            (EconomicTime::Instant { .. } | EconomicTime::Duration { .. }, _) => {}
        }
    }

    let Some((as_of, stocks)) = select_latest_instant(&annual_instants, &quarterly_instants) else {
        return Err(HydrationError::FirmNotFoundInPanel);
    };
    if let Some((registry, unknown_policy)) = archetype_guard {
        enforce_industrial_archetype(registry, firm, as_of, panel.as_of(), unknown_policy)?;
    }

    let require_nn =
        |metric: CanonicalFundamentalMetric| -> Result<NonNegativeMoney, HydrationError> {
            let value = stocks
                .get(&metric)
                .copied()
                .ok_or(HydrationError::MissingRequiredMetric { metric })?;
            NonNegativeMoney::try_from(value).map_err(|_| HydrationError::NegativeStock { metric })
        };

    let state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: firm.clone(),
        as_of,
        known_at: panel.as_of(),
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
    })?;

    let (latest_annual_period, latest_revenue, latest_operating_margin) =
        extract_latest_annual_baseline(&annual_durations);

    Ok(HydratedFirmAnchor {
        cutoff: panel.as_of(),
        profile_id: panel.profile_id(),
        state,
        latest_annual_period,
        latest_revenue,
        latest_operating_margin,
    })
}

fn enforce_industrial_archetype(
    registry: &FirmArchetypeRegistry,
    firm: &FirmId,
    as_of: CivilDate,
    cutoff: KnowledgeTime,
    unknown_policy: UnknownArchetypePolicy,
) -> Result<(), HydrationError> {
    match registry.archetype_at(firm, as_of, cutoff) {
        Some(archetype) if !archetype.supports_industrial_asset_floors() => {
            Err(HydrationError::NonIndustrialArchetype { archetype })
        }
        None if matches!(unknown_policy, UnknownArchetypePolicy::Reject) => {
            Err(HydrationError::UnknownArchetype)
        }
        Some(_) | None => Ok(()),
    }
}

fn select_latest_instant<'a>(
    annual_instants: &'a BTreeMap<CivilDate, MetricMap>,
    quarterly_instants: &'a BTreeMap<CivilDate, MetricMap>,
) -> Option<(CivilDate, &'a MetricMap)> {
    match (
        annual_instants.iter().next_back(),
        quarterly_instants.iter().next_back(),
    ) {
        (Some((&a_date, a_map)), Some((&q_date, q_map))) => {
            if q_date > a_date {
                Some((q_date, q_map))
            } else {
                Some((a_date, a_map))
            }
        }
        (Some((&a_date, a_map)), None) => Some((a_date, a_map)),
        (None, Some((&q_date, q_map))) => Some((q_date, q_map)),
        (None, None) => None,
    }
}

fn extract_latest_annual_baseline(
    annual_durations: &BTreeMap<EndOrderedPeriod, MetricMap>,
) -> (
    Option<EconomicPeriod>,
    Option<NonNegativeMoney>,
    Option<Decimal>,
) {
    let mut rev = annual_durations.iter().rev();
    let Some((&latest_key, flows)) = rev.next() else {
        return (None, None, None);
    };
    if rev.any(|(cand_key, _)| cand_key.end == latest_key.end) {
        return (None, None, None);
    }

    let period = latest_key.period();
    let revenue = flows
        .get(&CanonicalFundamentalMetric::Revenue)
        .copied()
        .and_then(|money| NonNegativeMoney::try_from(money).ok());
    let ebit = resolve_operating_income(flows);
    let margin = match (ebit, revenue) {
        (Some(e), Some(r)) if r.amount() > Decimal::ZERO => {
            e.amount().checked_div(r.amount()).map(|d| d.normalize())
        }
        _ => None,
    };
    (Some(period), revenue, margin)
}

/// Why a firm's fundamental state could not be hydrated from a normalized panel.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum HydrationError {
    #[error("firm has no balance-sheet instant observations in the normalized panel")]
    FirmNotFoundInPanel,
    #[error("firm archetype {archetype:?} does not admit industrial balance-sheet hydration")]
    NonIndustrialArchetype { archetype: FirmAccountingArchetype },
    #[error(
        "firm has no cutoff-knowable accounting archetype under strict unknown-archetype policy"
    )]
    UnknownArchetype,
    #[error("required balance-sheet metric {metric:?} is missing at the latest instant")]
    MissingRequiredMetric { metric: CanonicalFundamentalMetric },
    #[error("non-negative balance-sheet metric {metric:?} was reported negative")]
    NegativeStock { metric: CanonicalFundamentalMetric },
    #[error(transparent)]
    State(#[from] InvalidFirmFundamentalState),
}
