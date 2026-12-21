use super::*;
use crate::{
    CivilDate, IncomeStatementSection, KnowledgeTime, Month, VendorCurrencyScale, VendorDecimal,
    VendorDerivedStatistic, VendorEntityKey, VendorId, VendorMetric, VendorMetricId,
    VendorMetricRole, VendorMetricSchemaId, VendorNumericContext, VendorNumericGrammar,
    VendorObservation, VendorPeriod, VendorPeriodId, VendorPeriodicity, VendorSource,
    VendorStatement, VendorStatementKind, VendorStatementObservation, VendorStatementSection,
    VendorValueKind,
};
mod identity;
mod mapping;
mod registry;

fn id(value: &str) -> VendorMetricId {
    VendorMetricId::new(value).unwrap()
}

fn key(metric: &str) -> MetricDispositionKey {
    MetricDispositionKey::new(
        VendorId::new("chiaro").unwrap(),
        VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
        VendorStatementKind::IncomeStatement,
        id(metric),
    )
}

fn amount_mapping(metric: &str) -> MetricMapping {
    MetricMapping::try_new(
        AnalyticalMetricId::new(metric).unwrap(),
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
    .unwrap()
}

fn entry(metric: &str) -> MetricDispositionEntry {
    MetricDispositionEntry::new(key(metric), MetricDisposition::Map(amount_mapping(metric)))
}

fn statement_metric(role: VendorMetricRole) -> VendorMetric {
    match role {
        VendorMetricRole::Primary { value_kind } => VendorMetric::primary(
            id("revenue"),
            "Revenue",
            "Income Statement",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            value_kind,
        )
        .unwrap(),
        VendorMetricRole::Derived {
            statistic,
            owner_metric,
        } => VendorMetric::derived(
            id("revenue"),
            "Revenue",
            "Income Statement",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            statistic,
            owner_metric,
        )
        .unwrap(),
    }
}

fn statement(metric: VendorMetric) -> VendorStatement {
    statement_with_observation(
        metric,
        VendorObservation::numeric(
            id("revenue"),
            VendorPeriodId::new("fy-2025").unwrap(),
            VendorDecimal::parse(
                "1,000",
                VendorNumericGrammar::ChiaroV1,
                VendorNumericContext::Lexeme,
            )
            .unwrap(),
        ),
    )
}

fn statement_with_raw(metric: VendorMetric, raw: &str) -> VendorStatement {
    statement_with_observation(
        metric,
        VendorObservation::numeric(
            id("revenue"),
            VendorPeriodId::new("fy-2025").unwrap(),
            VendorDecimal::parse(
                raw,
                VendorNumericGrammar::ChiaroV1,
                VendorNumericContext::Lexeme,
            )
            .unwrap(),
        ),
    )
}

fn statement_with_observation(
    metric: VendorMetric,
    observation: VendorObservation,
) -> VendorStatement {
    let period = VendorPeriod::annual(
        VendorPeriodId::new("fy-2025").unwrap(),
        CivilDate::new(2025, Month::DECEMBER, 31).unwrap(),
    );
    VendorStatement::try_new(
        VendorSource::new(
            VendorId::new("chiaro").unwrap(),
            VendorEntityKey::new("vendor-firm").unwrap(),
            crate::VendorDatasetId::new("dataset").unwrap(),
            "2026-01-01T00:00:00Z".parse::<KnowledgeTime>().unwrap(),
        ),
        VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [metric],
        [period],
        [observation],
    )
    .unwrap()
}

fn only_observation(statement: &VendorStatement) -> VendorStatementObservation<'_> {
    statement.bound_observations().next().unwrap()
}

#[test]
fn registry_is_canonical_and_uses_the_complete_source_key() {
    let excluded = MetricDispositionEntry::new(
        key("other"),
        MetricDisposition::Exclude(MetricExclusionReason::NotInCanonicalVocabulary),
    );
    let dispositions = MetricDispositions::try_new([excluded, entry("revenue")]).unwrap();

    let keys: Vec<_> = dispositions
        .entries()
        .map(|entry| entry.key().metric().as_str())
        .collect();
    assert_eq!(keys, ["other", "revenue"]);

    let source_metric = statement_metric(VendorMetricRole::Primary {
        value_kind: VendorValueKind::Amount,
    });
    let source_statement = statement(source_metric.clone());
    assert!(matches!(
        dispositions.disposition_for(only_observation(&source_statement)),
        Ok(ObservationDisposition::Mapped(_))
    ));

    let balance_metric = VendorMetric::primary(
        id("revenue"),
        "Revenue",
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(crate::BalanceSheetSection::CurrentAssets),
        VendorValueKind::Amount,
    )
    .unwrap();
    let balance_statement = statement(balance_metric);
    assert!(matches!(
        dispositions.disposition_for(only_observation(&balance_statement)),
        Err(MetricDispositionError::Missing { .. })
    ));
}

#[test]
fn mapped_source_role_drift_fails_closed() {
    let dispositions = MetricDispositions::try_new([entry("revenue")]).unwrap();
    let source_metric = statement_metric(VendorMetricRole::Primary {
        value_kind: VendorValueKind::Count,
    });
    let source_statement = statement(source_metric.clone());

    assert!(matches!(
        dispositions.disposition_for(only_observation(&source_statement)),
        Err(MetricDispositionError::SourceMismatch { .. })
    ));
}

#[test]
fn disposition_binds_policy_to_the_exact_source_observation() {
    let source = statement_with_raw(
        statement_metric(VendorMetricRole::Primary {
            value_kind: VendorValueKind::Amount,
        }),
        "$1.25MM",
    );
    let dispositions = MetricDispositions::try_new([entry("revenue")]).unwrap();
    let ObservationDisposition::Mapped(mapped) = dispositions
        .disposition_for(only_observation(&source))
        .unwrap()
    else {
        panic!("revenue must map");
    };

    let monetary = mapped.into_monetary().unwrap();
    assert!(std::ptr::eq(
        monetary.observation().statement(),
        only_observation(&source).statement()
    ));
    assert!(std::ptr::eq(
        monetary.observation().observation(),
        only_observation(&source).observation()
    ));
    let MetricDisposition::Map(expected_mapping) =
        dispositions.entries().next().unwrap().disposition()
    else {
        panic!("test disposition must map");
    };
    assert!(std::ptr::eq(monetary.mapping(), expected_mapping));
    assert_eq!(monetary.decimal().raw_value(), "$1.25MM");
    assert_eq!(monetary.display_scale(), VendorCurrencyScale::Millions);
    assert!(matches!(
        monetary.translation(),
        MonetaryTranslation::Duration { rate_policy }
            if rate_policy.as_str() == "daily-mean-v1"
    ));
    assert!(!format!("{monetary:?}").contains("1.25"));
}

#[test]
fn exclusions_and_non_monetary_states_cannot_enter_the_monetary_path() {
    let source = statement(statement_metric(VendorMetricRole::Primary {
        value_kind: VendorValueKind::Amount,
    }));
    let excluded = MetricDispositions::try_new([MetricDispositionEntry::new(
        key("revenue"),
        MetricDisposition::Exclude(MetricExclusionReason::NotInCanonicalVocabulary),
    )])
    .unwrap();
    let ObservationDisposition::Excluded(excluded_source) =
        excluded.disposition_for(only_observation(&source)).unwrap()
    else {
        panic!("revenue must be excluded");
    };
    assert!(std::ptr::eq(
        excluded_source.observation().statement(),
        only_observation(&source).statement()
    ));
    assert!(std::ptr::eq(
        excluded_source.observation().observation(),
        only_observation(&source).observation()
    ));
    assert_eq!(
        excluded_source.reason(),
        &MetricExclusionReason::NotInCanonicalVocabulary
    );

    let count_source = statement(statement_metric(VendorMetricRole::Primary {
        value_kind: VendorValueKind::Count,
    }));
    let non_monetary = MetricDispositions::try_new([MetricDispositionEntry::new(
        key("revenue"),
        MetricDisposition::Map(
            MetricMapping::try_new(
                AnalyticalMetricId::new("employees").unwrap(),
                VendorMetricRole::Primary {
                    value_kind: VendorValueKind::Count,
                },
                MetricMeasurement::NonMonetary {
                    unit: NonMonetaryUnitFamily::Count,
                    temporal_shape: MetricTemporalShape::Instant,
                },
                AnalyticalPolarity::Preserve,
            )
            .unwrap(),
        ),
    )])
    .unwrap();
    let ObservationDisposition::Mapped(non_monetary) = non_monetary
        .disposition_for(only_observation(&count_source))
        .unwrap()
    else {
        panic!("count source must map");
    };
    assert!(matches!(
        non_monetary.into_monetary(),
        Err(MappedMonetaryObservationError::NonMonetaryMapping { .. })
    ));

    let missing_source = statement_with_observation(
        statement_metric(VendorMetricRole::Primary {
            value_kind: VendorValueKind::Amount,
        }),
        VendorObservation::missing(id("revenue"), VendorPeriodId::new("fy-2025").unwrap(), "-")
            .unwrap(),
    );
    let mapped = MetricDispositions::try_new([entry("revenue")]).unwrap();
    let ObservationDisposition::Mapped(missing) = mapped
        .disposition_for(only_observation(&missing_source))
        .unwrap()
    else {
        panic!("missing source still has a metric mapping");
    };
    assert!(matches!(
        missing.into_monetary(),
        Err(MappedMonetaryObservationError::NonNumeric { .. })
    ));
}
