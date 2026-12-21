use proptest::prelude::*;

use super::*;

#[test]
fn identities_are_bounded_and_revalidated() {
    assert_eq!(
        AnalyticalMetricId::new("  "),
        Err(InvalidAnalyticalMetricId::Empty)
    );
    assert_eq!(
        PeriodRatePolicyId::new(""),
        Err(InvalidPeriodRatePolicyId::Empty)
    );
    assert!(AnalyticalMetricId::new(&"m".repeat(AnalyticalMetricId::MAX_BYTES)).is_ok());
    assert!(AnalyticalMetricId::new(&"m".repeat(AnalyticalMetricId::MAX_BYTES + 1)).is_err());
    assert!(serde_json::from_str::<AnalyticalMetricId>(r#"""#).is_err());
}

#[test]
fn monetary_translation_encodes_temporal_fx_coupling() {
    let instant = MetricMeasurement::Monetary {
        unit: MonetaryUnitFamily::Price,
        translation: MonetaryTranslation::InstantClosing,
    };
    let duration = MetricMeasurement::Monetary {
        unit: MonetaryUnitFamily::Amount,
        translation: MonetaryTranslation::Duration {
            rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
        },
    };

    assert_eq!(instant.temporal_shape(), MetricTemporalShape::Instant);
    assert_eq!(duration.temporal_shape(), MetricTemporalShape::Duration);
    assert!(matches!(
        duration,
        MetricMeasurement::Monetary {
            translation: MonetaryTranslation::Duration { .. },
            ..
        }
    ));
}

proptest! {
    #[test]
    fn analytical_metric_ids_round_trip(value in "[A-Za-z0-9._:-]{1,256}") {
        let metric = AnalyticalMetricId::new(&value).unwrap();
        let json = serde_json::to_string(&metric).unwrap();
        prop_assert_eq!(serde_json::from_str::<AnalyticalMetricId>(&json).unwrap(), metric);
    }
}
