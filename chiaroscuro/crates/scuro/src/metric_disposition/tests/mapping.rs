use super::*;

#[test]
fn mapping_rejects_source_kind_and_unit_disagreement() {
    let result = MetricMapping::try_new(
        AnalyticalMetricId::new("revenue").unwrap(),
        VendorMetricRole::Primary {
            value_kind: VendorValueKind::Percentage,
        },
        MetricMeasurement::Monetary {
            unit: MonetaryUnitFamily::Amount,
            translation: MonetaryTranslation::InstantClosing,
        },
        AnalyticalPolarity::Preserve,
    );

    assert_eq!(
        result,
        Err(InvalidMetricMapping::ValueKindMismatch {
            expected: VendorValueKind::Percentage,
            unit: CanonicalUnitFamily::Monetary(MonetaryUnitFamily::Amount),
        })
    );

    let mut json = serde_json::to_value(amount_mapping("revenue")).unwrap();
    json["expected_role"]["value_kind"] = serde_json::json!("percentage");
    assert!(serde_json::from_value::<MetricMapping>(json).is_err());
}

#[test]
fn derived_mapping_retains_statistic_and_owner_expectation() {
    let expected_role = VendorMetricRole::Derived {
        statistic: VendorDerivedStatistic::Margin,
        owner_metric: id("revenue"),
    };
    let mapping = MetricMapping::try_new(
        AnalyticalMetricId::new("revenue-margin").unwrap(),
        expected_role.clone(),
        MetricMeasurement::NonMonetary {
            unit: NonMonetaryUnitFamily::Ratio,
            temporal_shape: MetricTemporalShape::Duration,
        },
        AnalyticalPolarity::Preserve,
    )
    .unwrap();
    let metric = VendorMetric::derived(
        id("revenue-margin"),
        "Revenue Margin",
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        VendorDerivedStatistic::Margin,
        id("revenue"),
    )
    .unwrap();

    assert_eq!(mapping.expected_role(), &expected_role);
    assert!(mapping.validate_source(&metric).is_ok());

    let wrong_owner = VendorMetric::derived(
        id("revenue-margin"),
        "Revenue Margin",
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        VendorDerivedStatistic::Margin,
        id("gross-profit"),
    )
    .unwrap();
    assert!(mapping.validate_source(&wrong_owner).is_err());
}
