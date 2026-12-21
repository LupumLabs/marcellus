use std::str::FromStr;

use rust_decimal::Decimal;

use super::*;

mod fx;
mod identity;
mod observation;
use crate::{
    AnalyticalMetricId, AnalyticalPolarity, CurrencyResolutionCoordinate,
    CurrencyResolutionEvidence, CurrencyResolutionRevision, CurrencyResolutionStream, EconomicTime,
    EconomicTimeCoordinate, EconomicTimeEvidence, EconomicTimeRevision, EconomicTimeStream,
    EconomicValidity, EntityBindingEvidence, EntityBindingId, EntityBindingRevision,
    EntityBindingStream, FirmId, IncomeStatementSection, MetricDisposition, MetricDispositionEntry,
    MetricDispositionKey, MetricExclusionReason, MetricMapping, MetricMeasurement,
    MonetaryTranslation, MonetaryUnitFamily, Month, PeriodRatePolicyId, UsdOnlyCurrencyError,
    VendorDatasetId, VendorDecimal, VendorEntityKey, VendorId, VendorMetric, VendorMetricId,
    VendorMetricRole, VendorMetricSchemaId, VendorNumericContext, VendorNumericGrammar,
    VendorObservation, VendorPeriod, VendorPeriodId, VendorPeriodicity, VendorSource,
    VendorStatement, VendorStatementKind, VendorStatementObservation, VendorStatementSection,
    VendorValueKind,
};

fn date(year: u16, month: Month, day: u8) -> crate::CivilDate {
    crate::CivilDate::new(year, month, day).unwrap()
}

fn time(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn statement() -> VendorStatement {
    statement_at("2026-01-01T00:00:00Z")
}

fn statement_at(observed_at: &str) -> VendorStatement {
    let metric = VendorMetricId::new("revenue").unwrap();
    let period = VendorPeriodId::new("fy-2025").unwrap();
    VendorStatement::try_new(
        VendorSource::new(
            VendorId::new("chiaro").unwrap(),
            VendorEntityKey::new("vendor-entity-1").unwrap(),
            VendorDatasetId::new("dataset-2025").unwrap(),
            time(observed_at),
        ),
        VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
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
            date(2025, Month::DECEMBER, 31),
        )],
        [VendorObservation::numeric(
            metric,
            period,
            VendorDecimal::parse(
                "$1.25MM",
                VendorNumericGrammar::ChiaroV1,
                VendorNumericContext::Lexeme,
            )
            .unwrap(),
        )],
    )
    .unwrap()
}

fn only_observation(statement: &VendorStatement) -> VendorStatementObservation<'_> {
    statement.bound_observations().next().unwrap()
}

fn binding_revision(known_at: &str, firm: &str) -> EntityBindingRevision {
    EntityBindingRevision::bind(
        time(known_at),
        EntityBindingEvidence::new(&format!("registry:{known_at}")).unwrap(),
        FirmId::new(firm).unwrap(),
        EconomicValidity::unbounded(),
    )
}

fn fixture(
    version: &str,
    currency: Currency,
    entity_revisions: impl IntoIterator<Item = EntityBindingRevision>,
    excluded: bool,
    future_policy: bool,
) -> (InitialUsdNormalizationProfile, VendorStatement) {
    let statement = statement();
    let observation = only_observation(&statement);
    let entity_bindings = EntityBindings::try_new([EntityBindingStream::try_new(
        VendorId::new("chiaro").unwrap(),
        VendorEntityKey::new("vendor-entity-1").unwrap(),
        EntityBindingId::new("primary-registry").unwrap(),
        entity_revisions,
    )
    .unwrap()])
    .unwrap();
    let disposition = if excluded {
        MetricDisposition::Exclude(MetricExclusionReason::NotInCanonicalVocabulary)
    } else {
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
        )
    };
    let metric_dispositions = MetricDispositions::try_new([MetricDispositionEntry::new(
        MetricDispositionKey::new(
            VendorId::new("chiaro").unwrap(),
            VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
            VendorStatementKind::IncomeStatement,
            VendorMetricId::new("revenue").unwrap(),
        ),
        disposition,
    )])
    .unwrap();
    let mut economic_revisions = vec![EconomicTimeRevision::set(
        time("2026-01-01T00:00:00Z"),
        EconomicTimeEvidence::new("calendar:fy-2025").unwrap(),
        EconomicTime::duration(
            date(2025, Month::JANUARY, 1),
            date(2025, Month::DECEMBER, 31),
        )
        .unwrap(),
    )];
    if future_policy {
        economic_revisions.push(EconomicTimeRevision::set(
            time("2026-03-01T00:00:00Z"),
            EconomicTimeEvidence::new("calendar:fy-2025-correction").unwrap(),
            EconomicTime::duration(
                date(2025, Month::JANUARY, 2),
                date(2025, Month::DECEMBER, 31),
            )
            .unwrap(),
        ));
    }
    let economic_times = EconomicTimes::try_new([EconomicTimeStream::try_new(
        EconomicTimeCoordinate::for_observation(observation),
        economic_revisions,
    )
    .unwrap()])
    .unwrap();
    let mut currency_revisions = vec![CurrencyResolutionRevision::resolve(
        time("2026-01-01T00:00:00Z"),
        CurrencyResolutionEvidence::new("currency-registry:initial").unwrap(),
        currency,
        EconomicValidity::unbounded(),
    )];
    if future_policy {
        currency_revisions.push(CurrencyResolutionRevision::resolve(
            time("2026-03-01T00:00:00Z"),
            CurrencyResolutionEvidence::new("currency-registry:correction").unwrap(),
            Currency::EUR,
            EconomicValidity::unbounded(),
        ));
    }
    let currency_resolutions = CurrencyResolutions::try_new([CurrencyResolutionStream::try_new(
        CurrencyResolutionCoordinate::for_observation(observation).unwrap(),
        currency_revisions,
    )
    .unwrap()])
    .unwrap();
    let profile = InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new(version).unwrap(),
        entity_bindings,
        metric_dispositions,
        economic_times,
        currency_resolutions,
        PanelCollisionPolicies::default(),
    )
    .unwrap();
    (profile, statement)
}
