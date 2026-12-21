use std::collections::BTreeMap;

use scuro::{
    AppliedPanelCollision, CanonicalFundamentalMetric, CivilDate, EconomicPeriod, EconomicTime,
    KnowledgeTime, MAX_ANNUAL_PERIOD_DAYS, MIN_ANNUAL_PERIOD_DAYS, MetricTemporalShape, Money,
    NormalizedObservation, VendorPeriodKind, VendorPeriodicity,
};

pub(crate) type MetricMap = BTreeMap<CanonicalFundamentalMetric, Money>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct EndOrderedPeriod {
    pub(crate) end: CivilDate,
    pub(crate) start: CivilDate,
}

impl EndOrderedPeriod {
    pub(crate) const fn from_period(period: EconomicPeriod) -> Self {
        Self {
            end: period.end(),
            start: period.start(),
        }
    }

    pub(crate) fn period(self) -> EconomicPeriod {
        EconomicPeriod::new(self.start, self.end).expect("originated from a validated period")
    }
}

pub(crate) fn resolve_operating_income(flows: &MetricMap) -> Option<Money> {
    if let Some(ebit) = flows
        .get(&CanonicalFundamentalMetric::OperatingIncome)
        .copied()
    {
        return Some(ebit);
    }
    let rev = flows.get(&CanonicalFundamentalMetric::Revenue).copied()?;
    let opex = flows
        .get(&CanonicalFundamentalMetric::CashOperatingExpenses)
        .copied()?;
    let dep = flows
        .get(&CanonicalFundamentalMetric::DepreciationAndAmortizationPpe)
        .copied()?;
    let amort = flows
        .get(&CanonicalFundamentalMetric::IntangibleAmortization)
        .copied()?;
    rev.checked_sub(opex)
        .and_then(|v| v.checked_sub(dep))
        .and_then(|v| v.checked_sub(amort))
        .ok()
}

pub(crate) fn is_annual_duration(period: EconomicPeriod) -> bool {
    let days = period.end().days_since(period.start()) + 1;
    (MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS).contains(&days)
}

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

pub(crate) fn matches_canonical_schema(
    obs: &NormalizedObservation,
    metric: CanonicalFundamentalMetric,
) -> bool {
    let shape_matches = match metric.temporal_shape() {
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

    let mapping_matches = |mapping: &scuro::MetricMapping| {
        let measurement = mapping.measurement();
        measurement.unit_family() == metric.unit_family()
            && measurement.temporal_shape() == metric.temporal_shape()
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

pub(crate) fn effective_observed_at(obs: &NormalizedObservation) -> Option<KnowledgeTime> {
    match obs.resolution() {
        AppliedPanelCollision::Unique | AppliedPanelCollision::Precedence => obs
            .selected_provenance()
            .map(scuro::NormalizedObservationProvenance::observed_at),
        AppliedPanelCollision::Sum => obs
            .provenance()
            .map(scuro::NormalizedObservationProvenance::observed_at)
            .max(),
    }
}

pub(crate) fn all_provenance_at_or_after(obs: &NormalizedObservation, min_date: CivilDate) -> bool {
    match obs.resolution() {
        AppliedPanelCollision::Unique | AppliedPanelCollision::Precedence => obs
            .selected_provenance()
            .is_some_and(|prov| prov.observed_at().utc_date() >= min_date),
        AppliedPanelCollision::Sum => {
            let mut saw_any = false;
            for prov in obs.provenance() {
                saw_any = true;
                if prov.observed_at().utc_date() < min_date {
                    return false;
                }
            }
            saw_any
        }
    }
}
