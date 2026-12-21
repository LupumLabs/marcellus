use scuro::{
    AnalyticalPolarity, BalanceSheetSection, CivilDate, Currency, CurrencyResolutionCoordinate,
    CurrencyResolutionEvidence, CurrencyResolutionRevision, CurrencyResolutionStream,
    CurrencyResolutions, EconomicTimeCoordinate, EconomicTimeEvidence, EconomicTimeRevision,
    EconomicTimeStream, EconomicTimes, EconomicValidity, EntityBindingEvidence, EntityBindingId,
    EntityBindingRevision, EntityBindingStream, EntityBindings, IncomeStatementSection,
    InitialUsdNormalizationProfile, KnowledgeTime, MetricDisposition, MetricDispositionEntry,
    MetricDispositionKey, MetricDispositions, MetricMapping, MetricMeasurement,
    MonetaryTranslation, MonetaryUnitFamily, Month, NormalizationProfileVersion,
    PanelCollisionPolicies, PeriodRatePolicyId, VendorDatasetId, VendorDecimal, VendorEntityKey,
    VendorFundamentalsHistory, VendorFundamentalsSelection, VendorId, VendorMetric, VendorMetricId,
    VendorMetricRole, VendorMetricSchemaId, VendorNumericContext, VendorNumericGrammar,
    VendorObservation, VendorPeriod, VendorPeriodId, VendorSource, VendorStatement,
    VendorStatementSection, VendorValueKind,
};

use super::*;

#[derive(Clone, Copy)]
pub(super) enum FixtureTime {
    AnnualDuration(u16),
    FirstQuarterDuration(u16),
    AnnualInstant(u16),
}

impl FixtureTime {
    pub(super) fn economic_time(self) -> EconomicTime {
        match self {
            Self::AnnualDuration(year) => EconomicTime::duration(
                CivilDate::new(year, Month::JANUARY, 1).unwrap(),
                CivilDate::new(year, Month::DECEMBER, 31).unwrap(),
            )
            .unwrap(),
            Self::FirstQuarterDuration(year) => EconomicTime::duration(
                CivilDate::new(year, Month::JANUARY, 1).unwrap(),
                CivilDate::new(year, Month::MARCH, 31).unwrap(),
            )
            .unwrap(),
            Self::AnnualInstant(year) => {
                EconomicTime::instant(CivilDate::new(year, Month::DECEMBER, 31).unwrap())
            }
        }
    }

    const fn periodicity(self) -> VendorPeriodicity {
        match self {
            Self::AnnualDuration(_) | Self::AnnualInstant(_) => VendorPeriodicity::Annual,
            Self::FirstQuarterDuration(_) => VendorPeriodicity::Quarterly,
        }
    }

    fn period(self) -> VendorPeriod {
        match self {
            Self::AnnualDuration(year) | Self::AnnualInstant(year) => VendorPeriod::annual(
                VendorPeriodId::new(&format!("fy-{year}")).unwrap(),
                CivilDate::new(year, Month::DECEMBER, 31).unwrap(),
            ),
            Self::FirstQuarterDuration(year) => VendorPeriod::quarterly(
                VendorPeriodId::new(&format!("q1-{year}")).unwrap(),
                CivilDate::new(year, Month::MARCH, 31).unwrap(),
            ),
        }
    }

    const fn section(self) -> VendorStatementSection {
        match self {
            Self::AnnualInstant(_) => {
                VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets)
            }
            Self::AnnualDuration(_) | Self::FirstQuarterDuration(_) => {
                VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary)
            }
        }
    }

    fn translation(self) -> MonetaryTranslation {
        match self {
            Self::AnnualInstant(_) => MonetaryTranslation::InstantClosing,
            Self::AnnualDuration(_) | Self::FirstQuarterDuration(_) => {
                MonetaryTranslation::Duration {
                    rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Spec {
    vendor: &'static str,
    entity: &'static str,
    dataset: &'static str,
    metric: &'static str,
    firm: &'static str,
    time: FixtureTime,
    value: &'static str,
}

const SPECS: [Spec; 4] = [
    Spec {
        vendor: "alpha",
        entity: "entity-a",
        dataset: "revenue-2024",
        metric: "revenue",
        firm: "firm-a",
        time: FixtureTime::AnnualDuration(2024),
        value: "$0",
    },
    Spec {
        vendor: "beta",
        entity: "entity-b",
        dataset: "expenses-2025",
        metric: "expenses",
        firm: "firm-a",
        time: FixtureTime::AnnualDuration(2025),
        value: "$-5",
    },
    Spec {
        vendor: "gamma",
        entity: "entity-c",
        dataset: "revenue-q1-2025",
        metric: "revenue",
        firm: "firm-b",
        time: FixtureTime::FirstQuarterDuration(2025),
        value: "$10",
    },
    Spec {
        vendor: "delta",
        entity: "entity-d",
        dataset: "assets-2025",
        metric: "assets",
        firm: "firm-b",
        time: FixtureTime::AnnualInstant(2025),
        value: "$20",
    },
];

fn knowledge_time(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn statement(spec: Spec) -> VendorStatement {
    let metric = VendorMetricId::new(spec.metric).unwrap();
    let period = spec.time.period();
    let section = spec.time.section();
    let title = match section {
        VendorStatementSection::BalanceSheet(_) => "Balance Sheet",
        VendorStatementSection::IncomeStatement(_) => "Income Statement",
        _ => unreachable!("fixture has only balance-sheet and income-statement metrics"),
    };
    VendorStatement::try_new(
        VendorSource::new(
            VendorId::new(spec.vendor).unwrap(),
            VendorEntityKey::new(spec.entity).unwrap(),
            VendorDatasetId::new(spec.dataset).unwrap(),
            knowledge_time("2026-01-15T00:00:00Z"),
        ),
        VendorMetricSchemaId::new("financial-v1").unwrap(),
        title,
        spec.time.periodicity(),
        [VendorMetric::primary(
            metric.clone(),
            spec.metric,
            title,
            section,
            VendorValueKind::Amount,
        )
        .unwrap()],
        [period.clone()],
        [VendorObservation::numeric(
            metric,
            period.id().clone(),
            VendorDecimal::parse(
                spec.value,
                VendorNumericGrammar::ChiaroV1,
                VendorNumericContext::Lexeme,
            )
            .unwrap(),
        )],
    )
    .unwrap()
}

fn profile(statements: &[VendorStatement]) -> InitialUsdNormalizationProfile {
    let mut bindings = Vec::new();
    let mut dispositions = Vec::new();
    let mut times = Vec::new();
    let mut currencies = Vec::new();
    for (spec, statement) in SPECS.into_iter().zip(statements) {
        let observation = statement.bound_observations().next().unwrap();
        bindings.push(
            EntityBindingStream::try_new(
                statement.source().vendor().clone(),
                statement.source().entity().clone(),
                EntityBindingId::new("registry-primary").unwrap(),
                [EntityBindingRevision::bind(
                    knowledge_time("2026-01-01T00:00:00Z"),
                    EntityBindingEvidence::new("issuer-registry:2026-01").unwrap(),
                    FirmId::new(spec.firm).unwrap(),
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );
        dispositions.push(MetricDispositionEntry::new(
            MetricDispositionKey::new(
                statement.source().vendor().clone(),
                statement.metric_schema().clone(),
                statement.kind(),
                VendorMetricId::new(spec.metric).unwrap(),
            ),
            MetricDisposition::Map(
                MetricMapping::try_new(
                    AnalyticalMetricId::new(spec.metric).unwrap(),
                    VendorMetricRole::Primary {
                        value_kind: VendorValueKind::Amount,
                    },
                    MetricMeasurement::Monetary {
                        unit: MonetaryUnitFamily::Amount,
                        translation: spec.time.translation(),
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
                    knowledge_time("2026-01-01T00:00:00Z"),
                    EconomicTimeEvidence::new("fiscal-calendar:reviewed").unwrap(),
                    spec.time.economic_time(),
                )],
            )
            .unwrap(),
        );
        currencies.push(
            CurrencyResolutionStream::try_new(
                CurrencyResolutionCoordinate::for_observation(observation).unwrap(),
                [CurrencyResolutionRevision::resolve(
                    knowledge_time("2026-01-01T00:00:00Z"),
                    CurrencyResolutionEvidence::new("currency-registry:usd").unwrap(),
                    Currency::USD,
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );
    }
    InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new("feature-panel-usd-v1").unwrap(),
        EntityBindings::try_new(bindings).unwrap(),
        MetricDispositions::try_new(dispositions).unwrap(),
        EconomicTimes::try_new(times).unwrap(),
        CurrencyResolutions::try_new(currencies).unwrap(),
        PanelCollisionPolicies::default(),
    )
    .unwrap()
}

pub(crate) fn normalized_panel() -> NormalizedPanel {
    normalized_panel_at(knowledge_time("2026-02-01T00:00:00Z"))
}

pub(crate) fn normalized_panel_at(cutoff: KnowledgeTime) -> NormalizedPanel {
    let statements = SPECS.into_iter().map(statement).collect::<Vec<_>>();
    let profile = profile(&statements);
    let histories = statements
        .into_iter()
        .map(|statement| VendorFundamentalsHistory::try_new([statement]).unwrap())
        .collect::<Vec<_>>();
    let views = histories
        .iter()
        .map(|history| match history.latest_known_at(cutoff) {
            VendorFundamentalsSelection::Available(view) => view,
            VendorFundamentalsSelection::Unavailable { .. } => {
                panic!("fixture must be available")
            }
        })
        .collect::<Vec<_>>();
    NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), views.iter()).unwrap()
}
