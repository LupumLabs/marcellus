use std::collections::{BTreeMap, BTreeSet};

use scuro::{
    AnnualCapitalReturnObservation, AppliedPanelCollision, CanonicalFundamentalMetric, CivilDate,
    Decimal, EarningPowerCycle, EconomicPeriod, EconomicTime, FirmAccountingArchetype, FirmId,
    KnowledgeTime, MAX_ANNUAL_PERIOD_DAYS, MAX_CYCLE_YEARS, MIN_ANNUAL_PERIOD_DAYS,
    MetricTemporalShape, Money, NonNegativeMoney, NormalizedObservation, TangibleAssetFloors,
    TangibleAssetFloorsInput, VendorPeriodKind, VendorPeriodicity,
};

use super::{
    CrossSectionHeadFeatures, CrossSectionMetadata, CycleHeadFeatures, FlowHeadFeatures,
    NearHorizonHeadFeatures, RegimeHeadFeatures, SixHeadFirmSnapshot, SixHeadPanelEncoding,
    StructureHeadFeatures,
};
use crate::numeric_kernel::{
    SignedWide, decimal_ratio_diff_to_binary64, decimal_ratio_to_binary64,
    signed_wide_ratio_diff_to_binary64, signed_wide_ratio_to_binary64,
};
use crate::{Binary64Scalar, FeaturePanel, LatentIntrinsicState};

/// Minimum inclusive calendar days for a single quarterly reporting duration
/// (12-week retail quarter). Excludes stub and single-month intervals.
const MIN_QUARTERLY_PERIOD_DAYS: i64 = 84;
/// Maximum inclusive calendar days for a single quarterly reporting duration
/// (14-week 53rd-week quarter). Excludes semi-annual/YTD and LTM intervals.
const MAX_QUARTERLY_PERIOD_DAYS: i64 = 98;

fn inclusive_duration_days(period: EconomicPeriod) -> i64 {
    period.end().days_since(period.start()) + 1
}

fn is_annual_duration(period: EconomicPeriod) -> bool {
    let days = inclusive_duration_days(period);
    (MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS).contains(&days)
}

fn is_quarterly_duration(period: EconomicPeriod) -> bool {
    let days = inclusive_duration_days(period);
    (MIN_QUARTERLY_PERIOD_DAYS..=MAX_QUARTERLY_PERIOD_DAYS).contains(&days)
}

/// Ordering key sorting economic periods by end date first, then start date.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct EndOrderedPeriod {
    end: CivilDate,
    start: CivilDate,
}

impl EndOrderedPeriod {
    const fn from_period(period: EconomicPeriod) -> Self {
        Self {
            end: period.end(),
            start: period.start(),
        }
    }

    fn period(self) -> EconomicPeriod {
        EconomicPeriod::new(self.start, self.end).expect("originated from a validated period")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CanonicalValue {
    Valid(Money),
    Invalid,
}

type MetricMap = BTreeMap<CanonicalFundamentalMetric, CanonicalValue>;

fn valid_money(map: &MetricMap, metric: CanonicalFundamentalMetric) -> Option<Money> {
    match map.get(&metric).copied() {
        Some(CanonicalValue::Valid(money)) => Some(money),
        _ => None,
    }
}

fn has_invalid_metric(map: &MetricMap, metric: CanonicalFundamentalMetric) -> bool {
    matches!(map.get(&metric), Some(CanonicalValue::Invalid))
}

fn has_valid_metric(map: &MetricMap) -> bool {
    map.values()
        .any(|value| matches!(value, CanonicalValue::Valid(_)))
}

struct FirmSeries<'panel> {
    annual_instants: BTreeMap<CivilDate, MetricMap>,
    quarterly_instants: BTreeMap<CivilDate, MetricMap>,
    annual_durations: BTreeMap<EndOrderedPeriod, MetricMap>,
    quarterly_durations: BTreeMap<EndOrderedPeriod, MetricMap>,
    observations: Vec<&'panel NormalizedObservation>,
    valid_canonical_seen: BTreeSet<CanonicalFundamentalMetric>,
}

impl FirmSeries<'_> {
    fn new() -> Self {
        Self {
            annual_instants: BTreeMap::new(),
            quarterly_instants: BTreeMap::new(),
            annual_durations: BTreeMap::new(),
            quarterly_durations: BTreeMap::new(),
            observations: Vec::new(),
            valid_canonical_seen: BTreeSet::new(),
        }
    }

    /// Latest balance-sheet instant across cadences with at least one valid
    /// canonical observation, preferring `Annual` over `Quarterly` when both
    /// cadences report at the exact same latest date.
    fn latest_balance_sheet(&self) -> Option<(CivilDate, &MetricMap)> {
        let latest_annual = self
            .annual_instants
            .iter()
            .rev()
            .find(|(_, map)| has_valid_metric(map));
        let latest_quarterly = self
            .quarterly_instants
            .iter()
            .rev()
            .find(|(_, map)| has_valid_metric(map));
        match (latest_annual, latest_quarterly) {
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

    /// Matching instant for near-horizon working-capital ratios at `date` under
    /// the selected duration cadence. For quarterly cadence, prefers the
    /// quarterly balance sheet at `date` and falls back to an annual balance
    /// sheet at the exact same date when Q4 is reported only on annual cadence.
    fn instant_for_cadence(
        &self,
        date: CivilDate,
        cadence: VendorPeriodicity,
    ) -> Option<&MetricMap> {
        match cadence {
            VendorPeriodicity::Annual => self
                .annual_instants
                .get(&date)
                .filter(|map| has_valid_metric(map)),
            VendorPeriodicity::Quarterly => self
                .quarterly_instants
                .get(&date)
                .filter(|map| has_valid_metric(map))
                .or_else(|| {
                    self.annual_instants
                        .get(&date)
                        .filter(|map| has_valid_metric(map))
                }),
        }
    }
}

fn collect_firm_series<'panel>(
    panel: &FeaturePanel<'panel>,
) -> BTreeMap<FirmId, FirmSeries<'panel>> {
    let mut by_firm: BTreeMap<FirmId, FirmSeries<'panel>> = BTreeMap::new();
    for (_, firm) in panel.firms() {
        by_firm.insert(firm.clone(), FirmSeries::new());
    }

    for cell in panel.cells() {
        let obs = cell.observation();
        let coord = obs.coordinate();
        if let Some(series) = by_firm.get_mut(coord.firm()) {
            if let Some(canonical) =
                CanonicalFundamentalMetric::from_analytical_metric_id(coord.metric())
            {
                if !canonical.is_v1() {
                    continue;
                }
                series.observations.push(obs);
                let value = if is_valid_canonical_observation(obs, canonical) {
                    series.valid_canonical_seen.insert(canonical);
                    CanonicalValue::Valid(obs.value())
                } else {
                    CanonicalValue::Invalid
                };
                let Some(period_cadence) = resolve_period_cadence(obs) else {
                    continue;
                };
                match (coord.economic_time(), period_cadence) {
                    (EconomicTime::Instant { date }, VendorPeriodicity::Annual) => {
                        series
                            .annual_instants
                            .entry(date)
                            .or_default()
                            .insert(canonical, value);
                    }
                    (EconomicTime::Instant { date }, VendorPeriodicity::Quarterly) => {
                        series
                            .quarterly_instants
                            .entry(date)
                            .or_default()
                            .insert(canonical, value);
                    }
                    (EconomicTime::Duration { period }, VendorPeriodicity::Annual)
                        if is_annual_duration(period) =>
                    {
                        series
                            .annual_durations
                            .entry(EndOrderedPeriod::from_period(period))
                            .or_default()
                            .insert(canonical, value);
                    }
                    (EconomicTime::Duration { period }, VendorPeriodicity::Quarterly)
                        if is_quarterly_duration(period) =>
                    {
                        series
                            .quarterly_durations
                            .entry(EndOrderedPeriod::from_period(period))
                            .or_default()
                            .insert(canonical, value);
                    }
                    (EconomicTime::Duration { .. }, _) => {}
                }
            } else {
                series.observations.push(obs);
            }
        }
    }
    by_firm
}

pub(super) fn encode_panel(
    panel: &FeaturePanel<'_>,
    metadata: &CrossSectionMetadata,
) -> SixHeadPanelEncoding {
    let source = panel.source();
    let cutoff = source.as_of();
    let profile_id = source.profile_id();
    let currency = source.canonical_currency();
    let by_firm = collect_firm_series(panel);

    let mut per_firm_base = Vec::with_capacity(by_firm.len());
    for (firm, series) in &by_firm {
        let bs_as_of = series
            .latest_balance_sheet()
            .map_or_else(|| cutoff.utc_date(), |(date, _)| date);
        let firm_archetype = metadata.archetype_at(firm, bs_as_of, cutoff);
        let structure = if metadata.permits_industrial_floors(firm, bs_as_of, cutoff) {
            extract_structure_head(series)
        } else {
            empty_structure_head()
        };
        let flow = extract_flow_head(series);
        let near_horizon = extract_near_horizon_head(series, firm, metadata, cutoff);
        let cycle = extract_cycle_head(series);
        let regime = extract_regime_head(series, firm_archetype);
        per_firm_base.push((firm.clone(), structure, flow, near_horizon, cycle, regime));
    }

    let cross_sections = compute_cross_section_heads(&per_firm_base, metadata, cutoff);
    let mut snapshots = Vec::with_capacity(per_firm_base.len());
    let mut latent_states = Vec::with_capacity(per_firm_base.len());

    for ((firm, structure, flow, near_horizon, cycle, regime), cross_section) in
        per_firm_base.into_iter().zip(cross_sections)
    {
        let snapshot = SixHeadFirmSnapshot {
            firm,
            cutoff,
            profile_id,
            currency,
            structure,
            flow,
            near_horizon,
            cycle,
            cross_section,
            regime,
        };
        let latent = LatentIntrinsicState::from_snapshot(&snapshot);
        snapshots.push(snapshot);
        latent_states.push(latent);
    }

    SixHeadPanelEncoding {
        cutoff,
        profile_id,
        currency,
        snapshots: snapshots.into_boxed_slice(),
        latent_states: latent_states.into_boxed_slice(),
    }
}

/// Resolves the explicit fiscal-period cadence (`Annual` vs `Quarterly`) from
/// active provenance, excluding `VendorPeriodKind::Ltm` and mixed sums so LTM
/// columns on annual or quarterly statements never alias fiscal periods.
pub(crate) fn resolve_period_cadence(obs: &NormalizedObservation) -> Option<VendorPeriodicity> {
    let kind_to_cadence = |kind: VendorPeriodKind| match kind {
        VendorPeriodKind::Annual { .. } => Some(VendorPeriodicity::Annual),
        VendorPeriodKind::Quarterly { .. } => Some(VendorPeriodicity::Quarterly),
        VendorPeriodKind::Ltm => None,
    };
    match obs.resolution() {
        AppliedPanelCollision::Unique | AppliedPanelCollision::Precedence => obs
            .selected_provenance()
            .and_then(|prov| kind_to_cadence(prov.period_kind())),
        AppliedPanelCollision::Sum => {
            let mut resolved: Option<VendorPeriodicity> = None;
            for prov in obs.provenance() {
                let cadence = kind_to_cadence(prov.period_kind())?;
                if let Some(prev) = resolved {
                    if prev != cadence {
                        return None;
                    }
                } else {
                    resolved = Some(cadence);
                }
            }
            resolved
        }
    }
}

/// Validates that a normalized observation matches the canonical metric's
/// temporal shape, unit family across active contributing mappings, and
/// non-negativity contract.
pub(crate) fn is_valid_canonical_observation(
    obs: &NormalizedObservation,
    canonical: CanonicalFundamentalMetric,
) -> bool {
    let shape_matches = match canonical.temporal_shape() {
        MetricTemporalShape::Instant => {
            matches!(
                obs.coordinate().economic_time(),
                EconomicTime::Instant { .. }
            )
        }
        MetricTemporalShape::Duration => {
            matches!(
                obs.coordinate().economic_time(),
                EconomicTime::Duration { .. }
            )
        }
    };
    if !shape_matches {
        return false;
    }

    if canonical.requires_non_negative() && obs.value().amount() < Decimal::ZERO {
        return false;
    }

    let mapping_matches = |mapping: &scuro::MetricMapping| {
        let measurement = mapping.measurement();
        measurement.unit_family() == canonical.unit_family()
            && measurement.temporal_shape() == canonical.temporal_shape()
    };

    match obs.resolution() {
        AppliedPanelCollision::Unique | AppliedPanelCollision::Precedence => obs
            .selected_provenance()
            .is_some_and(|prov| mapping_matches(prov.mapping())),
        AppliedPanelCollision::Sum => {
            let mut saw_any = false;
            for prov in obs.provenance() {
                saw_any = true;
                if !mapping_matches(prov.mapping()) {
                    return false;
                }
            }
            saw_any
        }
    }
}

fn non_negative_stock(
    stocks: &MetricMap,
    metric: CanonicalFundamentalMetric,
) -> Option<NonNegativeMoney> {
    valid_money(stocks, metric).and_then(|money| NonNegativeMoney::try_from(money).ok())
}

fn build_asset_floors(stocks: &MetricMap) -> Option<TangibleAssetFloors> {
    let cash_assets = non_negative_stock(stocks, CanonicalFundamentalMetric::CashAssets)?;
    let receivables = non_negative_stock(stocks, CanonicalFundamentalMetric::Receivables)?;
    let inventories = non_negative_stock(stocks, CanonicalFundamentalMetric::Inventories)?;
    let other_current_assets =
        non_negative_stock(stocks, CanonicalFundamentalMetric::OtherCurrentAssets)?;
    let net_fixed_and_misc_tangible_assets =
        non_negative_stock(stocks, CanonicalFundamentalMetric::NetFixedAssets)?;
    let intangible_assets =
        non_negative_stock(stocks, CanonicalFundamentalMetric::IntangibleAssets)?;
    let trade_and_accrued_current_liabilities = non_negative_stock(
        stocks,
        CanonicalFundamentalMetric::TradeAndAccruedCurrentLiabilities,
    )?;
    let short_term_debt = non_negative_stock(stocks, CanonicalFundamentalMetric::ShortTermDebt)?;
    let long_term_debt = non_negative_stock(stocks, CanonicalFundamentalMetric::LongTermDebt)?;
    let other_non_current_liabilities = non_negative_stock(
        stocks,
        CanonicalFundamentalMetric::OtherNonCurrentLiabilities,
    )?;
    let prior_equity_claims =
        non_negative_stock(stocks, CanonicalFundamentalMetric::PriorEquityClaims)?;

    let non_current_liabilities = long_term_debt
        .money()
        .checked_add(other_non_current_liabilities.money())
        .ok()
        .and_then(|sum| NonNegativeMoney::try_from(sum).ok())?;

    TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets,
        receivables,
        inventories,
        other_current_assets,
        net_fixed_and_misc_tangible_assets,
        intangible_assets,
        trade_and_accrued_current_liabilities,
        short_term_debt,
        non_current_liabilities,
        prior_equity_claims,
    })
    .ok()
}

/// Exact wide total invested capital (`ST debt + LT debt + prior equity +
/// common equity`) when all four components are explicitly observed and sum to
/// a non-negative amount, avoiding intermediate `Decimal` overflow on canceling
/// signed terms.
fn total_capital_wide(stocks: &MetricMap) -> Option<(SignedWide, Money)> {
    let st_debt = non_negative_stock(stocks, CanonicalFundamentalMetric::ShortTermDebt)?;
    let lt_debt = non_negative_stock(stocks, CanonicalFundamentalMetric::LongTermDebt)?;
    let prior_equity = non_negative_stock(stocks, CanonicalFundamentalMetric::PriorEquityClaims)?;
    let common_equity = valid_money(stocks, CanonicalFundamentalMetric::CommonBookEquity)?;

    let total = sum_wide(
        [
            st_debt.amount(),
            lt_debt.amount(),
            prior_equity.amount(),
            common_equity.amount(),
        ]
        .into_iter(),
    );
    if total.is_negative() {
        return None;
    }
    Some((total, common_equity))
}

fn extract_structure_head(series: &FirmSeries<'_>) -> StructureHeadFeatures {
    let Some((as_of, stocks)) = series.latest_balance_sheet() else {
        return empty_structure_head();
    };

    let cash = non_negative_stock(stocks, CanonicalFundamentalMetric::CashAssets);
    let receivables = non_negative_stock(stocks, CanonicalFundamentalMetric::Receivables);
    let inventories = non_negative_stock(stocks, CanonicalFundamentalMetric::Inventories);
    let other_ca = non_negative_stock(stocks, CanonicalFundamentalMetric::OtherCurrentAssets);
    let trade_cl = non_negative_stock(
        stocks,
        CanonicalFundamentalMetric::TradeAndAccruedCurrentLiabilities,
    );
    let st_debt = non_negative_stock(stocks, CanonicalFundamentalMetric::ShortTermDebt);
    let lt_debt = non_negative_stock(stocks, CanonicalFundamentalMetric::LongTermDebt);
    let prior_eq = non_negative_stock(stocks, CanonicalFundamentalMetric::PriorEquityClaims);

    let asset_floors = build_asset_floors(stocks);

    let current_assets_wide = match (cash, receivables, inventories, other_ca) {
        (Some(c), Some(r), Some(i), Some(o)) => Some(sum_wide(
            [c.amount(), r.amount(), i.amount(), o.amount()].into_iter(),
        )),
        _ => None,
    };
    let current_liabilities_wide = match (trade_cl, st_debt) {
        (Some(t), Some(s)) => Some(sum_wide([t.amount(), s.amount()].into_iter())),
        _ => None,
    };

    let current_ratio = match (current_assets_wide, current_liabilities_wide) {
        (Some(ca), Some(cl)) => signed_wide_ratio_to_binary64(ca, cl),
        _ => None,
    };
    let quick_ratio = match (cash, receivables, current_liabilities_wide) {
        (Some(c), Some(r), Some(cl)) => {
            signed_wide_ratio_to_binary64(sum_wide([c.amount(), r.amount()].into_iter()), cl)
        }
        _ => None,
    };
    let short_term_debt_to_current_liabilities = match (st_debt, current_liabilities_wide) {
        (Some(s), Some(cl)) => {
            signed_wide_ratio_to_binary64(SignedWide::from_scaled_decimal(s.amount()), cl)
        }
        _ => None,
    };

    let total_debt_wide = match (st_debt, lt_debt) {
        (Some(s), Some(l)) => Some(sum_wide([s.amount(), l.amount()].into_iter())),
        _ => None,
    };
    let common_equity =
        valid_money(stocks, CanonicalFundamentalMetric::CommonBookEquity).or_else(|| {
            asset_floors
                .as_ref()
                .map(TangibleAssetFloors::common_book_equity)
        });
    let total_capital_wide = match (total_debt_wide, prior_eq, common_equity) {
        (Some(d), Some(p), Some(ce)) => Some(
            d.add(&SignedWide::from_scaled_decimal(p.amount()))
                .add(&SignedWide::from_scaled_decimal(ce.amount())),
        ),
        _ => None,
    };
    let total_debt_to_total_capital = match (total_debt_wide, total_capital_wide) {
        (Some(d), Some(cap)) => signed_wide_ratio_to_binary64(d, cap),
        _ => None,
    };

    let (ncav_to_total_assets, cash_asset_value_to_total_assets) = match &asset_floors {
        Some(floors) => {
            let total_assets = floors.total_assets().amount();
            (
                ratio_if_positive_denom(floors.net_current_asset_value().amount(), total_assets),
                ratio_if_positive_denom(floors.cash_asset_value().amount(), total_assets),
            )
        }
        None => (None, None),
    };

    StructureHeadFeatures {
        as_of: Some(as_of),
        asset_floors,
        current_ratio,
        quick_ratio,
        short_term_debt_to_current_liabilities,
        total_debt_to_total_capital,
        ncav_to_total_assets,
        cash_asset_value_to_total_assets,
    }
}

struct SelectedDurations<'a> {
    latest: (EconomicPeriod, &'a MetricMap),
    prior: Option<(EconomicPeriod, &'a MetricMap)>,
}

/// Selects the unambiguous latest valid period ordered by end date, and
/// optionally the latest strictly non-overlapping valid predecessor
/// (`prior.end < latest.start`). Returns `None` if two distinct valid durations
/// share the maximum end date.
fn select_latest_and_prior(
    durations: &BTreeMap<EndOrderedPeriod, MetricMap>,
) -> Option<SelectedDurations<'_>> {
    let mut rev = durations
        .iter()
        .rev()
        .filter(|(_, map)| has_valid_metric(map));
    let (&latest_key, latest_map) = rev.next()?;
    let mut prior: Option<(EconomicPeriod, &MetricMap)> = None;
    for (&cand_key, cand_map) in rev {
        if cand_key.end == latest_key.end {
            return None;
        }
        if cand_key.end < latest_key.start {
            // Ensure no second distinct valid duration shares the selected prior's end date.
            let ambiguous_prior = durations
                .iter()
                .filter(|(k, map)| k.end == cand_key.end && has_valid_metric(map))
                .count()
                > 1;
            if !ambiguous_prior {
                prior = Some((cand_key.period(), cand_map));
            }
            break;
        }
    }
    Some(SelectedDurations {
        latest: (latest_key.period(), latest_map),
        prior,
    })
}

fn extract_flow_head(series: &FirmSeries<'_>) -> FlowHeadFeatures {
    let Some(SelectedDurations {
        latest: (period, flows),
        ..
    }) = select_latest_and_prior(&series.annual_durations)
    else {
        return empty_flow_head();
    };
    let matching_stocks = series.annual_instants.get(&period.end());

    let revenue = valid_money(flows, CanonicalFundamentalMetric::Revenue);
    let ebit = resolve_operating_income_wide(flows);
    let dep = valid_money(
        flows,
        CanonicalFundamentalMetric::DepreciationAndAmortizationPpe,
    );
    let capex = valid_money(flows, CanonicalFundamentalMetric::CapitalExpenditures);
    let net_income = valid_money(flows, CanonicalFundamentalMetric::NetIncome);
    let ocf = valid_money(flows, CanonicalFundamentalMetric::OperatingCashFlow);

    let operating_margin = match (ebit, revenue) {
        (Some(e), Some(r)) => {
            signed_wide_ratio_to_binary64(e, SignedWide::from_scaled_decimal(r.amount()))
        }
        _ => None,
    };
    let depreciation_to_net_ppe = match (
        dep,
        matching_stocks
            .and_then(|s| non_negative_stock(s, CanonicalFundamentalMetric::NetFixedAssets)),
    ) {
        (Some(d), Some(net_ppe)) => ratio_if_positive_denom(d.amount(), net_ppe.amount()),
        _ => None,
    };
    let depreciation_to_revenue = match (dep, revenue) {
        (Some(d), Some(r)) => ratio_if_positive_denom(d.amount(), r.amount()),
        _ => None,
    };
    let capex_to_depreciation = match (capex, dep) {
        (Some(c), Some(d)) => ratio_if_positive_denom(c.amount(), d.amount()),
        _ => None,
    };
    let cash_conversion = match (ocf, net_income) {
        (Some(c), Some(ni)) if ni.amount() > Decimal::ZERO => {
            ratio_if_positive_denom(c.amount(), ni.amount())
        }
        _ => None,
    };

    let is_operating_deficit = ebit.map(|e| e.is_negative());
    let (senior_coverage_multiple, senior_shortfall_to_capital) =
        extract_senior_coverage(flows, ebit, matching_stocks);

    FlowHeadFeatures {
        period: Some(period),
        operating_margin,
        depreciation_to_net_ppe,
        depreciation_to_revenue,
        capex_to_depreciation,
        cash_conversion,
        is_operating_deficit,
        senior_coverage_multiple,
        senior_shortfall_to_capital,
    }
}

fn extract_senior_coverage(
    flows: &MetricMap,
    ebit: Option<SignedWide>,
    matching_stocks: Option<&MetricMap>,
) -> (Option<Binary64Scalar>, Option<Binary64Scalar>) {
    let Some(earnings) = ebit else {
        return (None, None);
    };
    let claim_metrics = [
        CanonicalFundamentalMetric::FixedInterestExpense,
        CanonicalFundamentalMetric::LeaseEquivalentCharges,
        CanonicalFundamentalMetric::PreferredDividendsPaid,
    ];
    // Require explicit valid non-negative values (including evidenced zeros) for
    // every applicable senior-claim component so unknown obligations never
    // silently masquerade as zero. Accumulate total charges in exact wide
    // arithmetic so coverage does not fail on unconsumed Decimal residuals.
    let mut total_charges = SignedWide::ZERO;
    for metric in claim_metrics {
        if has_invalid_metric(flows, metric) {
            return (None, None);
        }
        let Some(charge) =
            valid_money(flows, metric).and_then(|m| NonNegativeMoney::try_from(m).ok())
        else {
            return (None, None);
        };
        total_charges = total_charges.add(&SignedWide::from_scaled_decimal(charge.amount()));
    }

    if total_charges.is_zero() {
        return (None, None);
    }
    if earnings.is_negative() {
        let shortfall = total_charges.sub(&earnings);
        let scaled = matching_stocks
            .and_then(total_capital_wide)
            .and_then(|(capital, _)| signed_wide_ratio_to_binary64(shortfall, capital));
        (None, scaled)
    } else {
        let mult = signed_wide_ratio_to_binary64(earnings, total_charges);
        (mult, None)
    }
}

fn extract_near_horizon_head(
    series: &FirmSeries<'_>,
    firm: &FirmId,
    metadata: &CrossSectionMetadata,
    cutoff: KnowledgeTime,
) -> NearHorizonHeadFeatures {
    let (cadence, durations) = if series.quarterly_durations.values().any(has_valid_metric) {
        (VendorPeriodicity::Quarterly, &series.quarterly_durations)
    } else if series.annual_durations.values().any(has_valid_metric) {
        (VendorPeriodicity::Annual, &series.annual_durations)
    } else {
        return empty_near_horizon_head();
    };

    let Some(SelectedDurations {
        latest: (latest_period, latest),
        prior,
    }) = select_latest_and_prior(durations)
    else {
        return empty_near_horizon_head();
    };

    // Require an immediately contiguous prior period so missing quarters or
    // skipped fiscal years never masquerade as consecutive single-step deltas.
    let contiguous_prior = prior
        .filter(|(prior_period, _)| prior_period.end().next_day() == Some(latest_period.start()));

    let latest_rev = valid_money(latest, CanonicalFundamentalMetric::Revenue);
    let latest_ebit = resolve_operating_income_wide(latest);

    let (
        revenue_growth,
        operating_margin_change,
        inventory_to_revenue_change,
        receivables_to_revenue_change,
    ) = if let Some((prior_period, prior_flows)) = contiguous_prior {
        let prior_rev = valid_money(prior_flows, CanonicalFundamentalMetric::Revenue);
        let prior_ebit = resolve_operating_income_wide(prior_flows);
        let rev_g = match (latest_rev, prior_rev) {
            (Some(curr), Some(prev)) => {
                let curr_w = SignedWide::from_scaled_decimal(curr.amount());
                let prev_w = SignedWide::from_scaled_decimal(prev.amount());
                signed_wide_ratio_to_binary64(curr_w.sub(&prev_w), prev_w)
            }
            _ => None,
        };
        let margin_chg = match (latest_ebit, latest_rev, prior_ebit, prior_rev) {
            (Some(le), Some(lr), Some(pe), Some(pr)) => signed_wide_ratio_diff_to_binary64(
                le,
                SignedWide::from_scaled_decimal(lr.amount()),
                pe,
                SignedWide::from_scaled_decimal(pr.amount()),
            ),
            _ => None,
        };
        let industrial_wc_allowed =
            metadata.permits_industrial_floors(firm, latest_period.end(), cutoff)
                && metadata.permits_industrial_floors(firm, prior_period.end(), cutoff);
        let inv_chg = if industrial_wc_allowed {
            working_capital_ratio_delta(
                series,
                cadence,
                latest_period.end(),
                prior_period.end(),
                latest_rev,
                prior_rev,
                CanonicalFundamentalMetric::Inventories,
            )
        } else {
            None
        };
        let rec_chg = if industrial_wc_allowed {
            working_capital_ratio_delta(
                series,
                cadence,
                latest_period.end(),
                prior_period.end(),
                latest_rev,
                prior_rev,
                CanonicalFundamentalMetric::Receivables,
            )
        } else {
            None
        };
        (rev_g, margin_chg, inv_chg, rec_chg)
    } else {
        (None, None, None, None)
    };

    let non_operating_share_of_net_income = match (
        valid_money(latest, CanonicalFundamentalMetric::NonOperatingCashItems),
        valid_money(latest, CanonicalFundamentalMetric::NetIncome),
    ) {
        (Some(non_op), Some(ni)) if !ni.amount().is_zero() => {
            ratio_if_positive_denom(non_op.amount().abs(), ni.amount().abs())
        }
        _ => None,
    };

    NearHorizonHeadFeatures {
        cadence: Some(cadence),
        latest_period: Some(latest_period),
        prior_period: contiguous_prior.map(|(period, _)| period),
        revenue_growth,
        operating_margin_change,
        inventory_to_revenue_change,
        receivables_to_revenue_change,
        non_operating_share_of_net_income,
    }
}

fn working_capital_ratio_delta(
    series: &FirmSeries<'_>,
    cadence: VendorPeriodicity,
    latest_date: CivilDate,
    prior_date: CivilDate,
    latest_rev: Option<Money>,
    prior_rev: Option<Money>,
    metric: CanonicalFundamentalMetric,
) -> Option<Binary64Scalar> {
    let curr_stock = valid_money(series.instant_for_cadence(latest_date, cadence)?, metric)?;
    let prev_stock = valid_money(series.instant_for_cadence(prior_date, cadence)?, metric)?;
    decimal_ratio_diff_to_binary64(
        curr_stock.amount(),
        latest_rev?.amount(),
        prev_stock.amount(),
        prior_rev?.amount(),
    )
}

struct CycleAnnualCandidate {
    period: EconomicPeriod,
    operating_earnings: SignedWide,
    common_earnings: SignedWide,
    total_invested_capital: SignedWide,
    scuro_observation: Option<AnnualCapitalReturnObservation>,
}

fn collect_unambiguous_annual_observations(series: &FirmSeries<'_>) -> Vec<CycleAnnualCandidate> {
    // Detect ambiguous annual end dates consistently with flow and near-horizon
    // selectors so conflicting valid durations sharing an end date never win by key order.
    let mut end_counts: BTreeMap<CivilDate, usize> = BTreeMap::new();
    for (key, flows) in &series.annual_durations {
        if has_valid_metric(flows) {
            *end_counts.entry(key.end).or_insert(0) += 1;
        }
    }

    let mut candidates: Vec<CycleAnnualCandidate> = Vec::new();
    for (&period_key, flows) in &series.annual_durations {
        if !has_valid_metric(flows) || end_counts.get(&period_key.end).copied().unwrap_or(0) > 1 {
            continue;
        }
        let period = period_key.period();
        let Some(op_earnings_wide) = resolve_operating_income_wide(flows) else {
            continue;
        };
        let Some(net_income) = valid_money(flows, CanonicalFundamentalMetric::NetIncome) else {
            continue;
        };
        let Some(preferred_dividends) =
            valid_money(flows, CanonicalFundamentalMetric::PreferredDividendsPaid)
                .and_then(|m| NonNegativeMoney::try_from(m).ok())
        else {
            continue;
        };
        let common_earnings_wide = SignedWide::from_scaled_decimal(net_income.amount()).sub(
            &SignedWide::from_scaled_decimal(preferred_dividends.amount()),
        );
        let Some(stocks) = series.annual_instants.get(&period.end()) else {
            continue;
        };
        let Some((invested_capital_wide, common_equity)) = total_capital_wide(stocks) else {
            continue;
        };
        let currency = common_equity.currency();
        let scuro_observation = match (
            op_earnings_wide.to_exact_decimal(),
            common_earnings_wide.to_exact_decimal(),
            invested_capital_wide
                .to_exact_decimal()
                .and_then(|cap| NonNegativeMoney::try_from(Money::new(cap, currency)).ok()),
        ) {
            (Some(op_dec), Some(com_dec), Some(invested_capital)) => {
                Some(AnnualCapitalReturnObservation {
                    period,
                    operating_earnings: Money::new(op_dec, currency),
                    common_earnings: Money::new(com_dec, currency),
                    total_invested_capital: invested_capital,
                    common_equity,
                })
            }
            _ => None,
        };
        candidates.push(CycleAnnualCandidate {
            period,
            operating_earnings: op_earnings_wide,
            common_earnings: common_earnings_wide,
            total_invested_capital: invested_capital_wide,
            scuro_observation,
        });
    }

    // Candidates are sorted by non-decreasing end date. Two intervals i < j
    // (with e_i <= e_j) overlap iff s_j <= e_i, so one forward pass and one
    // backward pass exclude all overlapping candidates in O(n) time.
    let len = candidates.len();
    let mut overlaps = vec![false; len];
    for idx in 1..len {
        if candidates[idx].period.start() <= candidates[idx - 1].period.end() {
            overlaps[idx] = true;
        }
    }
    let mut min_next_start: Option<CivilDate> = None;
    for idx in (0..len).rev() {
        if min_next_start.is_some_and(|next_start| next_start <= candidates[idx].period.end()) {
            overlaps[idx] = true;
        }
        let start = candidates[idx].period.start();
        min_next_start = Some(min_next_start.map_or(start, |prev_min| prev_min.min(start)));
    }

    let mut annual_obs: Vec<CycleAnnualCandidate> = candidates
        .into_iter()
        .zip(overlaps)
        .filter_map(|(candidate, is_overlapping)| (!is_overlapping).then_some(candidate))
        .collect();

    if annual_obs.len() > MAX_CYCLE_YEARS {
        let drop_prefix = annual_obs.len() - MAX_CYCLE_YEARS;
        annual_obs.drain(..drop_prefix);
    }
    annual_obs
}

fn extract_cycle_head(series: &FirmSeries<'_>) -> CycleHeadFeatures {
    let observed_annual_periods = series
        .annual_durations
        .values()
        .filter(|map| has_valid_metric(map))
        .count();
    let annual_obs = collect_unambiguous_annual_observations(series);

    if annual_obs.len() < 2 {
        return CycleHeadFeatures {
            observed_annual_periods,
            cycle: None,
            deficit_year_fraction: None,
            modal_stability_ratio: None,
            average_return_on_total_capital: None,
            incremental_return_on_reinvested_capital: None,
        };
    }

    // Compute exact binary64 cycle ratios directly from wide aggregate sums so
    // extreme ratios (e.g. 1e-30 or 1e38) do not underflow/overflow through
    // intermediate Decimal quotients, and independent features survive even if
    // scuro's Decimal EarningPowerCycle rejects one overflowing quotient.
    let n = annual_obs.len();
    let deficit_years = annual_obs
        .iter()
        .filter(|o| o.common_earnings.is_negative())
        .count();
    let deficit_year_fraction = signed_wide_ratio_to_binary64(
        SignedWide::from_usize(deficit_years),
        SignedWide::from_usize(n),
    );

    let sum_op = sum_signed_wide(annual_obs.iter().map(|o| o.operating_earnings));
    let sum_com = sum_signed_wide(annual_obs.iter().map(|o| o.common_earnings));
    let sum_cap = sum_signed_wide(annual_obs.iter().map(|o| o.total_invested_capital));

    let n_wide = SignedWide::from_usize(n);
    let mut abs_dev_sum = SignedWide::ZERO;
    for obs in &annual_obs {
        let dev = n_wide.mul(&obs.common_earnings).sub(&sum_com).abs();
        abs_dev_sum = abs_dev_sum.add(&dev);
    }
    let modal_stability_ratio =
        signed_wide_ratio_to_binary64(abs_dev_sum, n_wide.mul(&sum_com.abs()));
    let average_return_on_total_capital = signed_wide_ratio_to_binary64(sum_op, sum_cap);

    let split = n / 2;
    let first_half = &annual_obs[..split];
    let second_half = &annual_obs[split..];
    let n1 = SignedWide::from_usize(first_half.len());
    let n2 = SignedWide::from_usize(second_half.len());
    let first_cap = sum_signed_wide(first_half.iter().map(|o| o.total_invested_capital));
    let second_cap = sum_signed_wide(second_half.iter().map(|o| o.total_invested_capital));
    let delta_cap = n1.mul(&second_cap).sub(&n2.mul(&first_cap));
    let incremental_return_on_reinvested_capital = if delta_cap.is_positive() {
        let first_op = sum_signed_wide(first_half.iter().map(|o| o.operating_earnings));
        let second_op = sum_signed_wide(second_half.iter().map(|o| o.operating_earnings));
        let delta_op = n1.mul(&second_op).sub(&n2.mul(&first_op));
        signed_wide_ratio_to_binary64(delta_op, delta_cap)
    } else {
        None
    };

    let scuro_obs: Option<Vec<AnnualCapitalReturnObservation>> =
        annual_obs.iter().map(|o| o.scuro_observation).collect();
    let cycle = scuro_obs.and_then(|obs| EarningPowerCycle::try_new(obs).ok());

    CycleHeadFeatures {
        observed_annual_periods,
        cycle,
        deficit_year_fraction,
        modal_stability_ratio,
        average_return_on_total_capital,
        incremental_return_on_reinvested_capital,
    }
}

fn sum_wide(values: impl Iterator<Item = Decimal>) -> SignedWide {
    let mut total = SignedWide::ZERO;
    for value in values {
        total = total.add(&SignedWide::from_scaled_decimal(value));
    }
    total
}

fn sum_signed_wide(values: impl Iterator<Item = SignedWide>) -> SignedWide {
    let mut total = SignedWide::ZERO;
    for value in values {
        total = total.add(&value);
    }
    total
}

fn extract_regime_head(
    series: &FirmSeries<'_>,
    firm_archetype: Option<FirmAccountingArchetype>,
) -> RegimeHeadFeatures {
    let total_observations = series.observations.len();
    let mut annual_observations = 0usize;
    let mut quarterly_observations = 0usize;
    let mut collision_resolved_observations = 0usize;
    let mut capture_age_sum: i128 = 0;
    let mut capture_age_count: usize = 0;

    for obs in &series.observations {
        match resolve_period_cadence(obs) {
            Some(VendorPeriodicity::Annual) => annual_observations += 1,
            Some(VendorPeriodicity::Quarterly) => quarterly_observations += 1,
            None => {}
        }
        if !matches!(obs.resolution(), AppliedPanelCollision::Unique) {
            collision_resolved_observations += 1;
        }
        let availability_time = match obs.resolution() {
            AppliedPanelCollision::Unique | AppliedPanelCollision::Precedence => obs
                .selected_provenance()
                .map(scuro::NormalizedObservationProvenance::observed_at),
            AppliedPanelCollision::Sum => obs
                .provenance()
                .map(scuro::NormalizedObservationProvenance::observed_at)
                .max(),
        };
        if let Some(observed_at) = availability_time {
            let capture_age_days = observed_at
                .utc_date()
                .days_since(obs.coordinate().economic_time().end());
            capture_age_sum += i128::from(capture_age_days);
            capture_age_count += 1;
        }
    }

    let v1_canonical_seen = series
        .valid_canonical_seen
        .iter()
        .filter(|metric| metric.is_v1())
        .count();
    let canonical_metric_coverage = signed_wide_ratio_to_binary64(
        SignedWide::from_usize(v1_canonical_seen),
        SignedWide::from_usize(CanonicalFundamentalMetric::V1_ALL.len()),
    )
    .unwrap_or(Binary64Scalar::ZERO);
    #[allow(clippy::cast_precision_loss)]
    let mean_vendor_capture_age_days = (capture_age_count > 0)
        .then(|| Binary64Scalar::try_new(capture_age_sum as f64 / capture_age_count as f64))
        .flatten();

    RegimeHeadFeatures {
        total_observations,
        annual_observations,
        quarterly_observations,
        collision_resolved_observations,
        canonical_metric_coverage,
        mean_vendor_capture_age_days,
        firm_archetype,
    }
}

type FirmBaseTuple = (
    FirmId,
    StructureHeadFeatures,
    FlowHeadFeatures,
    NearHorizonHeadFeatures,
    CycleHeadFeatures,
    RegimeHeadFeatures,
);

fn compute_cross_section_heads(
    firms: &[FirmBaseTuple],
    metadata: &CrossSectionMetadata,
    cutoff: KnowledgeTime,
) -> Vec<CrossSectionHeadFeatures> {
    let peer_count = firms.len();
    let margin_vals: Vec<Option<Binary64Scalar>> = firms
        .iter()
        .map(|(_, _, f, _, _, _)| f.operating_margin())
        .collect();
    let rotc_vals: Vec<Option<Binary64Scalar>> = firms
        .iter()
        .map(|(_, _, _, _, c, _)| c.average_return_on_total_capital())
        .collect();
    let current_vals: Vec<Option<Binary64Scalar>> = firms
        .iter()
        .map(|(_, s, _, _, _, _)| s.current_ratio())
        .collect();
    let debt_vals: Vec<Option<Binary64Scalar>> = firms
        .iter()
        .map(|(_, s, _, _, _, _)| s.total_debt_to_total_capital())
        .collect();

    let margin_ranks = compute_percentile_ranks(&margin_vals);
    let rotc_ranks = compute_percentile_ranks(&rotc_vals);
    let current_ranks = compute_percentile_ranks(&current_vals);
    let debt_ranks = compute_percentile_ranks(&debt_vals);

    firms
        .iter()
        .enumerate()
        .map(|(idx, (firm, _, _, _, _, _))| CrossSectionHeadFeatures {
            peer_count,
            peer_homogeneity: metadata.homogeneity_at(firm, cutoff),
            operating_margin_rank: margin_ranks[idx],
            return_on_total_capital_rank: rotc_ranks[idx],
            current_ratio_rank: current_ranks[idx],
            debt_to_capital_rank: debt_ranks[idx],
        })
        .collect()
}

pub(crate) fn compute_partitioned_percentile_ranks<K: Ord + Copy>(
    values: &[Option<Binary64Scalar>],
    partitions: &[Option<K>],
) -> Vec<Option<Binary64Scalar>> {
    let mut ranked = vec![None; values.len()];
    let mut grouped: BTreeMap<K, Vec<usize>> = BTreeMap::new();
    for (idx, part) in partitions.iter().enumerate() {
        if let Some(key) = part {
            grouped.entry(*key).or_default().push(idx);
        }
    }
    for indices in grouped.values() {
        let slice_vals: Vec<Option<Binary64Scalar>> =
            indices.iter().map(|&idx| values[idx]).collect();
        let slice_ranks = compute_percentile_ranks(&slice_vals);
        for (&global_idx, rank) in indices.iter().zip(slice_ranks) {
            ranked[global_idx] = rank;
        }
    }
    ranked
}

/// Assigns tied-midrank percentiles in `0.0..=1.0` in `O(n log n)` time.
fn compute_percentile_ranks(values: &[Option<Binary64Scalar>]) -> Vec<Option<Binary64Scalar>> {
    let mut ranked = vec![None; values.len()];
    let mut present: Vec<(usize, Binary64Scalar)> = values
        .iter()
        .enumerate()
        .filter_map(|(idx, val)| val.map(|v| (idx, v)))
        .collect();
    let n = present.len();
    if n == 0 {
        return ranked;
    }
    if n == 1 {
        ranked[present[0].0] = Binary64Scalar::try_new(0.5);
        return ranked;
    }

    present.sort_by(|a, b| a.1.get().total_cmp(&b.1.get()));

    let mut i = 0;
    while i < n {
        let mut j = i + 1;
        while j < n && present[j].1 == present[i].1 {
            j += 1;
        }
        let equal_count = j - i;
        #[allow(clippy::cast_precision_loss)]
        let midrank =
            Binary64Scalar::try_new((i as f64 + 0.5 * (equal_count - 1) as f64) / (n - 1) as f64);
        for &(firm_idx, _) in &present[i..j] {
            ranked[firm_idx] = midrank;
        }
        i = j;
    }

    ranked
}

fn resolve_operating_income_wide(flows: &MetricMap) -> Option<SignedWide> {
    if let Some(ebit) = valid_money(flows, CanonicalFundamentalMetric::OperatingIncome) {
        return Some(SignedWide::from_scaled_decimal(ebit.amount()));
    }
    let rev = valid_money(flows, CanonicalFundamentalMetric::Revenue)?;
    let opex = valid_money(flows, CanonicalFundamentalMetric::CashOperatingExpenses)?;
    let dep = valid_money(
        flows,
        CanonicalFundamentalMetric::DepreciationAndAmortizationPpe,
    )?;
    let amort = valid_money(flows, CanonicalFundamentalMetric::IntangibleAmortization)?;
    Some(
        SignedWide::from_scaled_decimal(rev.amount())
            .sub(&SignedWide::from_scaled_decimal(opex.amount()))
            .sub(&SignedWide::from_scaled_decimal(dep.amount()))
            .sub(&SignedWide::from_scaled_decimal(amort.amount())),
    )
}

fn ratio_if_positive_denom(numerator: Decimal, denominator: Decimal) -> Option<Binary64Scalar> {
    decimal_ratio_to_binary64(numerator, denominator)
}

const fn empty_structure_head() -> StructureHeadFeatures {
    StructureHeadFeatures {
        as_of: None,
        asset_floors: None,
        current_ratio: None,
        quick_ratio: None,
        short_term_debt_to_current_liabilities: None,
        total_debt_to_total_capital: None,
        ncav_to_total_assets: None,
        cash_asset_value_to_total_assets: None,
    }
}

const fn empty_flow_head() -> FlowHeadFeatures {
    FlowHeadFeatures {
        period: None,
        operating_margin: None,
        depreciation_to_net_ppe: None,
        depreciation_to_revenue: None,
        capex_to_depreciation: None,
        cash_conversion: None,
        is_operating_deficit: None,
        senior_coverage_multiple: None,
        senior_shortfall_to_capital: None,
    }
}

const fn empty_near_horizon_head() -> NearHorizonHeadFeatures {
    NearHorizonHeadFeatures {
        cadence: None,
        latest_period: None,
        prior_period: None,
        revenue_growth: None,
        operating_margin_change: None,
        inventory_to_revenue_change: None,
        receivables_to_revenue_change: None,
        non_operating_share_of_net_income: None,
    }
}
