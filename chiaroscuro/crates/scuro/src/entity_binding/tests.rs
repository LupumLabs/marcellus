use super::*;
use crate::{
    AnalyticalMetricId, AnalyticalPolarity, CivilDate, EconomicTime, EconomicTimeCoordinate,
    EconomicTimeEvidence, EconomicTimeRevision, EconomicTimeStream, EconomicTimes,
    EconomicValidity, FirmId, IncomeStatementSection, KnowledgeTime, MetricDisposition,
    MetricDispositionEntry, MetricDispositionKey, MetricDispositions, MetricMapping,
    MetricMeasurement, MonetaryTranslation, MonetaryUnitFamily, Month, ObservationDisposition,
    PeriodRatePolicyId, VendorDatasetId, VendorDecimal, VendorMetric, VendorMetricId,
    VendorMetricRole, VendorMetricSchemaId, VendorNumericContext, VendorNumericGrammar,
    VendorObservation, VendorPeriod, VendorPeriodId, VendorPeriodicity, VendorSource,
    VendorStatement, VendorStatementKind, VendorStatementObservation, VendorStatementSection,
    VendorValueKind,
};

mod registry;
mod resolution;
mod revision;
mod stream;

fn time(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn date(year: u16, month: Month, day: u8) -> CivilDate {
    CivilDate::new(year, month, day).unwrap()
}

fn evidence(value: &str) -> EntityBindingEvidence {
    EntityBindingEvidence::new(value).unwrap()
}

fn revision(known_at: &str, firm: &str, validity: EconomicValidity) -> EntityBindingRevision {
    EntityBindingRevision::bind(
        time(known_at),
        evidence(&format!("registry:{firm}:{known_at}")),
        FirmId::new(firm).unwrap(),
        validity,
    )
}

fn stream(
    id: &str,
    revisions: impl IntoIterator<Item = EntityBindingRevision>,
) -> EntityBindingStream {
    EntityBindingStream::try_new(
        VendorId::new("chiaro").unwrap(),
        VendorEntityKey::new("vendor-entity-1").unwrap(),
        EntityBindingId::new(id).unwrap(),
        revisions,
    )
    .unwrap()
}

struct TimeFixture {
    statement: VendorStatement,
    dispositions: MetricDispositions,
    times: EconomicTimes,
}

impl TimeFixture {
    fn new(economic_time: EconomicTime) -> Self {
        let metric = VendorMetricId::new("revenue").unwrap();
        let period = VendorPeriodId::new("period-1").unwrap();
        let statement = VendorStatement::try_new(
            VendorSource::new(
                VendorId::new("chiaro").unwrap(),
                VendorEntityKey::new("vendor-entity-1").unwrap(),
                VendorDatasetId::new("dataset-1").unwrap(),
                time("2026-01-01T00:00:00Z"),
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
            [VendorPeriod::annual(period.clone(), economic_time.end())],
            [VendorObservation::numeric(
                metric.clone(),
                period,
                VendorDecimal::parse(
                    "$1",
                    VendorNumericGrammar::ChiaroV1,
                    VendorNumericContext::Lexeme,
                )
                .unwrap(),
            )],
        )
        .unwrap();
        let translation = match economic_time {
            EconomicTime::Instant { .. } => MonetaryTranslation::InstantClosing,
            EconomicTime::Duration { .. } => MonetaryTranslation::Duration {
                rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
            },
        };
        let dispositions = MetricDispositions::try_new([MetricDispositionEntry::new(
            MetricDispositionKey::new(
                VendorId::new("chiaro").unwrap(),
                VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
                VendorStatementKind::IncomeStatement,
                metric,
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
        .unwrap();
        let times = EconomicTimes::try_new([EconomicTimeStream::try_new(
            EconomicTimeCoordinate::for_observation(only_observation(&statement)),
            [EconomicTimeRevision::set(
                time("2026-01-01T00:00:00Z"),
                EconomicTimeEvidence::new("test-calendar").unwrap(),
                economic_time,
            )],
        )
        .unwrap()])
        .unwrap();
        Self {
            statement,
            dispositions,
            times,
        }
    }

    fn resolved_time(&self, as_of: KnowledgeTime) -> ResolvedEconomicTime<'_, '_> {
        let ObservationDisposition::Mapped(mapped) = self
            .dispositions
            .disposition_for(only_observation(&self.statement))
            .unwrap()
        else {
            panic!("test disposition must map");
        };
        self.times.resolve(mapped, as_of).unwrap()
    }
}

fn only_observation(statement: &VendorStatement) -> VendorStatementObservation<'_> {
    statement.bound_observations().next().unwrap()
}
