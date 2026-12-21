use std::cell::Cell;

use proptest::prelude::*;
use serde_json::{Value, json};

use super::*;
use crate::{
    AnalyticalMetricId, AnalyticalPolarity, CivilDate, IncomeStatementSection, KnowledgeTime,
    MappedObservation, MetricDisposition, MetricDispositionEntry, MetricDispositionKey,
    MetricDispositions, MetricMapping, MetricMeasurement, MetricTemporalShape, MonetaryTranslation,
    MonetaryUnitFamily, Month, ObservationDisposition, PeriodRatePolicyId, VendorCurrencyScale,
    VendorDatasetId, VendorDecimal, VendorEntityKey, VendorId, VendorMetric, VendorMetricId,
    VendorMetricRole, VendorMetricSchemaId, VendorNumericContext, VendorNumericGrammar,
    VendorObservation, VendorPeriod, VendorPeriodId, VendorPeriodKind, VendorPeriodicity,
    VendorSource, VendorStatement, VendorStatementKind, VendorStatementObservation,
    VendorStatementSection, VendorValueKind,
};

mod identity;
mod registry;
mod resolution;
mod selection;

fn date(year: u16, month: Month, day: u8) -> CivilDate {
    CivilDate::new(year, month, day).unwrap()
}

fn time(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn metric_id() -> VendorMetricId {
    VendorMetricId::new("revenue").unwrap()
}

fn period_id() -> VendorPeriodId {
    VendorPeriodId::new("fy-2025").unwrap()
}

fn ltm_period_id() -> VendorPeriodId {
    VendorPeriodId::new("ltm-2025").unwrap()
}

fn statement(period: VendorPeriod, observed_at: &str) -> VendorStatement {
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
        [period],
        [VendorObservation::numeric(
            metric_id(),
            period_id(),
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

fn annual_statement(observed_at: &str) -> VendorStatement {
    statement(
        VendorPeriod::annual(period_id(), date(2025, Month::DECEMBER, 31)),
        observed_at,
    )
}

fn ltm_statement() -> VendorStatement {
    VendorStatement::try_new(
        VendorSource::new(
            VendorId::new("chiaro").unwrap(),
            VendorEntityKey::new("vendor-entity-1").unwrap(),
            VendorDatasetId::new("dataset-2025").unwrap(),
            time("2026-01-01T00:00:00Z"),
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
        [
            VendorPeriod::annual(period_id(), date(2025, Month::DECEMBER, 31)),
            VendorPeriod::ltm(ltm_period_id()),
        ],
        [
            VendorObservation::numeric(
                metric_id(),
                period_id(),
                VendorDecimal::parse(
                    "$1.00MM",
                    VendorNumericGrammar::ChiaroV1,
                    VendorNumericContext::Lexeme,
                )
                .unwrap(),
            ),
            VendorObservation::numeric(
                metric_id(),
                ltm_period_id(),
                VendorDecimal::parse(
                    "$1.25MM",
                    VendorNumericGrammar::ChiaroV1,
                    VendorNumericContext::Lexeme,
                )
                .unwrap(),
            ),
        ],
    )
    .unwrap()
}

fn only_observation(statement: &VendorStatement) -> VendorStatementObservation<'_> {
    statement.bound_observations().next().unwrap()
}

fn ltm_observation(statement: &VendorStatement) -> VendorStatementObservation<'_> {
    statement
        .bound_observations()
        .find(|observation| observation.period().kind() == VendorPeriodKind::Ltm)
        .unwrap()
}

fn dispositions(shape: MetricTemporalShape) -> MetricDispositions {
    let translation = match shape {
        MetricTemporalShape::Instant => MonetaryTranslation::InstantClosing,
        MetricTemporalShape::Duration => MonetaryTranslation::Duration {
            rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
        },
    };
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
                AnalyticalPolarity::Preserve,
            )
            .unwrap(),
        ),
    )])
    .unwrap()
}

fn mapped<'profile, 'observation>(
    dispositions: &'profile MetricDispositions,
    statement: &'observation VendorStatement,
) -> MappedObservation<'profile, 'observation> {
    let ObservationDisposition::Mapped(mapped) = dispositions
        .disposition_for(only_observation(statement))
        .unwrap()
    else {
        panic!("test disposition must map");
    };
    mapped
}

fn evidence(value: &str) -> EconomicTimeEvidence {
    EconomicTimeEvidence::new(value).unwrap()
}

fn revision(known_at: &str, value: EconomicTime) -> EconomicTimeRevision {
    EconomicTimeRevision::set(
        time(known_at),
        evidence(&format!("calendar:{known_at}")),
        value,
    )
}

fn stream(
    coordinate: EconomicTimeCoordinate,
    revisions: impl IntoIterator<Item = EconomicTimeRevision>,
) -> EconomicTimeStream {
    EconomicTimeStream::try_new(coordinate, revisions).unwrap()
}

proptest! {
    #[test]
    fn ordered_january_periods_round_trip(start_day in 1u8..=31, end_day in 1u8..=31) {
        let (start_day, end_day) = if start_day <= end_day {
            (start_day, end_day)
        } else {
            (end_day, start_day)
        };
        let value = EconomicTime::duration(
            date(2025, Month::JANUARY, start_day),
            date(2025, Month::JANUARY, end_day),
        ).unwrap();
        let encoded = serde_json::to_string(&value).unwrap();
        prop_assert_eq!(serde_json::from_str::<EconomicTime>(&encoded).unwrap(), value);
    }
}
