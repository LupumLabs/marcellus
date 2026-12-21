use std::cell::Cell;

use proptest::prelude::*;
use rust_decimal::Decimal;
use serde_json::{Value, json};

use super::statement::{BoundedVec, RetainedPayload, initial_retained_bytes};
use super::*;

mod bounds;
mod statement;
mod value;

fn id(value: &str) -> VendorMetricId {
    VendorMetricId::new(value).unwrap()
}

fn period_id(value: &str) -> VendorPeriodId {
    VendorPeriodId::new(value).unwrap()
}

fn metric_schema() -> VendorMetricSchemaId {
    VendorMetricSchemaId::new("chiaro-financial-v1").unwrap()
}

fn source() -> VendorSource {
    VendorSource::new(
        VendorId::new("chiaro").unwrap(),
        VendorEntityKey::new("lucy").unwrap(),
        VendorDatasetId::new("income-annual").unwrap(),
        "2026-07-13T12:00:00Z".parse().unwrap(),
    )
}

fn primary_metric() -> VendorMetric {
    VendorMetric::primary(
        id("revenue"),
        "Revenue",
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        VendorValueKind::Amount,
    )
    .unwrap()
}

fn derived_metric() -> VendorMetric {
    VendorMetric::derived(
        id("revenue-yoy"),
        "Revenue · YoY",
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        VendorDerivedStatistic::YearOverYearChange,
        id("revenue"),
    )
    .unwrap()
}

fn periods() -> Vec<VendorPeriod> {
    vec![
        VendorPeriod::annual(period_id("2024"), "2024-12-31".parse().unwrap()),
        VendorPeriod::annual(period_id("2025"), "2025-12-31".parse().unwrap()),
        VendorPeriod::ltm(period_id("ltm")),
    ]
}

fn numeric(metric: &str, period: &str, value: f64, unit: VendorDisplayedUnit) -> VendorObservation {
    let suffix = match unit {
        VendorDisplayedUnit::Number => "",
        VendorDisplayedUnit::Percent => "%",
        VendorDisplayedUnit::BasisPoints => "bps",
        VendorDisplayedUnit::Multiple => "x",
        VendorDisplayedUnit::Currency { .. } => {
            panic!("test helper requires an unscaled non-currency unit")
        }
    };
    let raw_value = format!("{value}{suffix}");
    let decimal = VendorDecimal::parse(
        &raw_value,
        VendorNumericGrammar::ChiaroV1,
        VendorNumericContext::Lexeme,
    )
    .unwrap();
    VendorObservation::numeric(id(metric), period_id(period), decimal)
}

fn observations() -> Vec<VendorObservation> {
    vec![
        numeric("revenue-yoy", "ltm", 10.0, VendorDisplayedUnit::Percent),
        numeric("revenue", "2025", 120.0, VendorDisplayedUnit::Number),
        numeric("revenue-yoy", "2024", 5.0, VendorDisplayedUnit::Percent),
        VendorObservation::missing(id("revenue"), period_id("ltm"), "-").unwrap(),
        numeric("revenue", "2024", 100.0, VendorDisplayedUnit::Number),
        numeric("revenue-yoy", "2025", 20.0, VendorDisplayedUnit::Percent),
    ]
}

fn statement() -> VendorStatement {
    VendorStatement::try_new(
        source(),
        metric_schema(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [primary_metric(), derived_metric()],
        periods(),
        observations(),
    )
    .unwrap()
}

proptest! {
    #[test]
    fn chiaro_numeric_grammar_preserves_representable_decimals(
        mantissa in -9_000_000_000_000_000_000_i64..=9_000_000_000_000_000_000_i64,
        scale in 0_u32..=18,
    ) {
        let expected = Decimal::new(mantissa, scale);
        let raw = expected.to_string();
        let parsed = VendorDecimal::parse(
            &raw,
            VendorNumericGrammar::ChiaroV1,
            VendorNumericContext::Lexeme,
        )
        .unwrap();

        prop_assert_eq!(parsed.value(), expected);
        prop_assert_eq!(parsed.unit(), VendorDisplayedUnit::Number);
        let encoded = serde_json::to_string(&parsed).unwrap();
        prop_assert_eq!(serde_json::from_str::<VendorDecimal>(&encoded).unwrap(), parsed);
    }
}
