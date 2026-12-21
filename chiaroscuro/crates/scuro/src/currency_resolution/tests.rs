use std::cell::Cell;

use serde_json::{Value, json};

use super::*;
use crate::{
    AnalyticalMetricId, AnalyticalPolarity, CivilDate, Currency, Decimal, EconomicTime,
    EconomicTimeCoordinate, EconomicTimeEvidence, EconomicTimeRevision, EconomicTimeStream,
    EconomicTimes, EconomicValidity, IncomeStatementSection, KnowledgeTime, MetricDisposition,
    MetricDispositionEntry, MetricDispositionKey, MetricDispositions, MetricMapping,
    MetricMeasurement, MonetaryTranslation, MonetaryUnitFamily, Money, Month,
    ObservationDisposition, PeriodRatePolicyId, TimedMonetaryObservation, VendorCurrencyMarker,
    VendorCurrencyScale, VendorDatasetId, VendorDecimal, VendorDisplayedUnit, VendorEntityKey,
    VendorId, VendorMetric, VendorMetricId, VendorMetricRole, VendorMetricSchemaId,
    VendorNumericContext, VendorNumericGrammar, VendorObservation, VendorPeriod, VendorPeriodId,
    VendorPeriodicity, VendorSource, VendorStatement, VendorStatementKind,
    VendorStatementObservation, VendorStatementSection, VendorValueKind,
};

mod application;
mod identity;
mod registry;
mod selection;

fn time(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn date(year: u16, month: Month, day: u8) -> CivilDate {
    CivilDate::new(year, month, day).unwrap()
}

fn metric_id() -> VendorMetricId {
    VendorMetricId::new("revenue").unwrap()
}

fn period_id() -> VendorPeriodId {
    VendorPeriodId::new("fy-2025").unwrap()
}

fn statement(observation: VendorObservation) -> VendorStatement {
    statement_at(observation, "2026-01-01T00:00:00Z")
}

fn statement_at(observation: VendorObservation, observed_at: &str) -> VendorStatement {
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
            metric_id(),
            "Revenue",
            "Income Statement",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            VendorValueKind::Amount,
        )
        .unwrap()],
        [VendorPeriod::annual(
            period_id(),
            date(2025, Month::DECEMBER, 31),
        )],
        [observation],
    )
    .unwrap()
}

fn numeric_observation(raw: &str) -> VendorObservation {
    VendorObservation::numeric(
        metric_id(),
        period_id(),
        VendorDecimal::parse(
            raw,
            VendorNumericGrammar::ChiaroV1,
            VendorNumericContext::Lexeme,
        )
        .unwrap(),
    )
}

fn coordinate(marker: VendorCurrencyMarker) -> CurrencyResolutionCoordinate {
    let statement = statement_for_marker(marker);
    CurrencyResolutionCoordinate::for_observation(only_observation(&statement)).unwrap()
}

fn statement_for_marker(marker: VendorCurrencyMarker) -> VendorStatement {
    let raw = match marker {
        VendorCurrencyMarker::Dollar => "$1",
        VendorCurrencyMarker::Yen => "¥1",
        _ => panic!("test helper supports only dollar and yen markers"),
    };
    statement(numeric_observation(raw))
}

fn only_observation(statement: &VendorStatement) -> VendorStatementObservation<'_> {
    statement.bound_observations().next().unwrap()
}

fn dispositions(polarity: AnalyticalPolarity) -> MetricDispositions {
    dispositions_with_translation(polarity, MonetaryTranslation::InstantClosing)
}

fn duration_dispositions(polarity: AnalyticalPolarity) -> MetricDispositions {
    dispositions_with_translation(
        polarity,
        MonetaryTranslation::Duration {
            rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
        },
    )
}

fn dispositions_with_translation(
    polarity: AnalyticalPolarity,
    translation: MonetaryTranslation,
) -> MetricDispositions {
    MetricDispositions::try_new([MetricDispositionEntry::new(
        MetricDispositionKey::new(
            VendorId::new("chiaro").unwrap(),
            VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
            VendorStatementKind::IncomeStatement,
            metric_id(),
        ),
        MetricDisposition::Map(
            MetricMapping::try_new(
                AnalyticalMetricId::new("revenue").unwrap(),
                VendorMetricRole::Primary {
                    value_kind: VendorValueKind::Amount,
                },
                MetricMeasurement::Monetary {
                    unit: MonetaryUnitFamily::Amount,
                    translation,
                },
                polarity,
            )
            .unwrap(),
        ),
    )])
    .unwrap()
}

fn economic_times(statement: &VendorStatement, value: EconomicTime) -> EconomicTimes {
    EconomicTimes::try_new([EconomicTimeStream::try_new(
        EconomicTimeCoordinate::for_observation(only_observation(statement)),
        [EconomicTimeRevision::set(
            time("2026-01-01T00:00:00Z"),
            EconomicTimeEvidence::new("test-economic-calendar").unwrap(),
            value,
        )],
    )
    .unwrap()])
    .unwrap()
}

fn timed<'profile, 'observation>(
    times: &'profile EconomicTimes,
    dispositions: &'profile MetricDispositions,
    statement: &'observation VendorStatement,
    as_of: KnowledgeTime,
) -> TimedMonetaryObservation<'profile, 'observation> {
    let ObservationDisposition::Mapped(mapped) = dispositions
        .disposition_for(only_observation(statement))
        .unwrap()
    else {
        panic!("test disposition must map");
    };
    times
        .resolve(mapped, as_of)
        .unwrap()
        .into_monetary()
        .unwrap()
}

fn evidence(value: &str) -> CurrencyResolutionEvidence {
    CurrencyResolutionEvidence::new(value).unwrap()
}

fn revision(
    known_at: &str,
    currency: Currency,
    validity: EconomicValidity,
) -> CurrencyResolutionRevision {
    CurrencyResolutionRevision::resolve(
        time(known_at),
        evidence(&format!("currency-registry:{known_at}")),
        currency,
        validity,
    )
}

fn stream(
    coordinate: CurrencyResolutionCoordinate,
    revisions: impl IntoIterator<Item = CurrencyResolutionRevision>,
) -> CurrencyResolutionStream {
    CurrencyResolutionStream::try_new(coordinate, revisions).unwrap()
}
