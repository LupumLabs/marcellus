use std::str::FromStr;

use rust_decimal::Decimal;

use super::*;

mod collision_policy;
mod panel;
use crate::{
    AnalyticalPolarity, CurrencyResolutionEvidence, CurrencyResolutionStream, EconomicTimeEvidence,
    EconomicTimeStream, EconomicTimes, EconomicValidity, EntityBindingEvidence,
    EntityBindingRevision, EntityBindingStream, EntityBindings, IncomeStatementSection,
    InitialUsdNormalizationProfile, MetricDisposition, MetricDispositionEntry,
    MetricDispositionKey, MetricDispositions, MetricMeasurement, MonetaryTranslation,
    MonetaryUnitFamily, Month, NormalizationProfileVersion, PeriodRatePolicyId, VendorDatasetId,
    VendorDecimal, VendorFundamentalsHistory, VendorFundamentalsSelection, VendorMetric,
    VendorMetricId, VendorMetricRole, VendorMetricSchemaId, VendorNumericContext,
    VendorNumericGrammar, VendorObservation, VendorPeriod, VendorPeriodId, VendorSource,
    VendorStatement, VendorStatementKind, VendorStatementSection, VendorValueKind,
};

fn time(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn economic_time() -> EconomicTime {
    EconomicTime::duration(
        crate::CivilDate::new(2025, Month::JANUARY, 1).unwrap(),
        crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap(),
    )
    .unwrap()
}

fn statement(vendor: &str, entity: &str, dataset: &str, value: &str) -> VendorStatement {
    statement_at(vendor, entity, dataset, value, "2026-01-15T00:00:00Z")
}

fn statement_at(
    vendor: &str,
    entity: &str,
    dataset: &str,
    value: &str,
    observed_at: &str,
) -> VendorStatement {
    let metric = VendorMetricId::new("revenue").unwrap();
    let period = VendorPeriodId::new("fy-2025").unwrap();
    VendorStatement::try_new(
        VendorSource::new(
            VendorId::new(vendor).unwrap(),
            VendorEntityKey::new(entity).unwrap(),
            VendorDatasetId::new(dataset).unwrap(),
            time(observed_at),
        ),
        VendorMetricSchemaId::new("financial-v1").unwrap(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [VendorMetric::primary(
            metric.clone(),
            "Revenue",
            "Income Statement",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            VendorValueKind::Amount,
        )
        .unwrap()],
        [VendorPeriod::annual(
            period.clone(),
            crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap(),
        )],
        [VendorObservation::numeric(
            metric,
            period,
            VendorDecimal::parse(
                value,
                VendorNumericGrammar::ChiaroV1,
                VendorNumericContext::Lexeme,
            )
            .unwrap(),
        )],
    )
    .unwrap()
}

fn source(statement: &VendorStatement) -> EconomicTimeCoordinate {
    EconomicTimeCoordinate::for_observation(statement.bound_observations().next().unwrap())
}

fn target() -> NormalizedObservationCoordinate {
    NormalizedObservationCoordinate::new(
        FirmId::new("firm-a").unwrap(),
        AnalyticalMetricId::new("revenue").unwrap(),
        VendorPeriodicity::Annual,
        economic_time(),
    )
}

fn profile(
    statements: &[VendorStatement],
    collision_policies: PanelCollisionPolicies,
) -> InitialUsdNormalizationProfile {
    let mut bindings = Vec::new();
    let mut dispositions = Vec::new();
    let mut times = Vec::new();
    let mut currencies = Vec::new();
    for statement in statements {
        let observation = statement.bound_observations().next().unwrap();
        bindings.push(
            EntityBindingStream::try_new(
                statement.source().vendor().clone(),
                statement.source().entity().clone(),
                EntityBindingId::new("registry-primary").unwrap(),
                [EntityBindingRevision::bind(
                    time("2026-01-01T00:00:00Z"),
                    EntityBindingEvidence::new("issuer-registry:2026-01").unwrap(),
                    FirmId::new("firm-a").unwrap(),
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );
        dispositions.push(MetricDispositionEntry::new(
            MetricDispositionKey::new(
                statement.source().vendor().clone(),
                statement.metric_schema().clone(),
                VendorStatementKind::IncomeStatement,
                VendorMetricId::new("revenue").unwrap(),
            ),
            MetricDisposition::Map(
                MetricMapping::try_new(
                    AnalyticalMetricId::new("revenue").unwrap(),
                    VendorMetricRole::Primary {
                        value_kind: VendorValueKind::Amount,
                    },
                    MetricMeasurement::Monetary {
                        unit: MonetaryUnitFamily::Amount,
                        translation: MonetaryTranslation::Duration {
                            rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
                        },
                    },
                    AnalyticalPolarity::Preserve,
                )
                .unwrap(),
            ),
        ));
        times.push(
            EconomicTimeStream::try_new(
                EconomicTimeCoordinate::for_observation(observation),
                [EconomicTimeRevision::set(
                    time("2026-01-01T00:00:00Z"),
                    EconomicTimeEvidence::new("calendar:fy-2025").unwrap(),
                    economic_time(),
                )],
            )
            .unwrap(),
        );
        currencies.push(
            CurrencyResolutionStream::try_new(
                CurrencyResolutionCoordinate::for_observation(observation).unwrap(),
                [CurrencyResolutionRevision::resolve(
                    time("2026-01-01T00:00:00Z"),
                    CurrencyResolutionEvidence::new("currency-registry:usd").unwrap(),
                    Currency::USD,
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );
    }
    InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new("panel-usd-v1").unwrap(),
        EntityBindings::try_new(bindings).unwrap(),
        MetricDispositions::try_new(dispositions).unwrap(),
        EconomicTimes::try_new(times).unwrap(),
        crate::CurrencyResolutions::try_new(currencies).unwrap(),
        collision_policies,
    )
    .unwrap()
}

fn views(
    histories: &[VendorFundamentalsHistory],
    as_of: KnowledgeTime,
) -> Vec<VendorFundamentalsAt<'_>> {
    histories
        .iter()
        .map(|history| match history.latest_known_at(as_of) {
            VendorFundamentalsSelection::Available(view) => view,
            VendorFundamentalsSelection::Unavailable { .. } => panic!("fixture is available"),
        })
        .collect()
}

fn normalized_panel(
    statements: &[VendorStatement],
    policies: PanelCollisionPolicies,
) -> NormalizedPanel {
    let profile = profile(statements, policies);
    let histories = statements
        .iter()
        .cloned()
        .map(|statement| VendorFundamentalsHistory::try_new([statement]).unwrap())
        .collect::<Vec<_>>();
    let cutoff = time("2026-02-01T00:00:00Z");
    let views = views(&histories, cutoff);
    NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), views.iter()).unwrap()
}
