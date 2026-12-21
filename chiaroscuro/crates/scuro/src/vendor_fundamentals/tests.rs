use std::cell::Cell;

use serde_json::{Value, json};

use super::*;
use crate::{
    BalanceSheetSection, CivilDate, IncomeStatementSection, VendorDecimal, VendorMetric,
    VendorMetricId, VendorMetricSchemaId, VendorNumericContext, VendorNumericGrammar,
    VendorObservation, VendorPeriod, VendorPeriodId, VendorSource, VendorStatementSection,
    VendorValueKind,
};

fn source(vendor: &str, entity: &str, dataset: &str, observed_at: &str) -> VendorSource {
    VendorSource::new(
        VendorId::new(vendor).unwrap(),
        VendorEntityKey::new(entity).unwrap(),
        VendorDatasetId::new(dataset).unwrap(),
        observed_at.parse().unwrap(),
    )
}

fn statement(
    source: VendorSource,
    kind: VendorStatementKind,
    periodicity: VendorPeriodicity,
) -> VendorStatement {
    let metric_id = VendorMetricId::new("total").unwrap();
    let section = match kind {
        VendorStatementKind::IncomeStatement => {
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary)
        }
        VendorStatementKind::BalanceSheet => {
            VendorStatementSection::BalanceSheet(BalanceSheetSection::BalanceTotal)
        }
        VendorStatementKind::CashFlowStatement
        | VendorStatementKind::Ratios
        | VendorStatementKind::Segments => panic!("test helper only uses two families"),
    };
    let metric = VendorMetric::primary(
        metric_id.clone(),
        "Total",
        "Primary",
        section,
        VendorValueKind::Amount,
    )
    .unwrap();
    let period_id = VendorPeriodId::new("2025").unwrap();
    let end = "2025-12-31".parse::<CivilDate>().unwrap();
    let period = match periodicity {
        VendorPeriodicity::Annual => VendorPeriod::annual(period_id.clone(), end),
        VendorPeriodicity::Quarterly => VendorPeriod::quarterly(period_id.clone(), end),
    };
    let observation = VendorObservation::numeric(
        metric_id,
        period_id,
        VendorDecimal::parse(
            "100",
            VendorNumericGrammar::ChiaroV1,
            VendorNumericContext::Lexeme,
        )
        .unwrap(),
    );
    VendorStatement::try_new(
        source,
        VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
        "Statement",
        periodicity,
        [metric],
        [period],
        [observation],
    )
    .unwrap()
}

fn income(dataset: &str, observed_at: &str) -> VendorStatement {
    statement(
        source("chiaro", "lucy", dataset, observed_at),
        VendorStatementKind::IncomeStatement,
        VendorPeriodicity::Annual,
    )
}

#[test]
fn aggregate_canonicalizes_views_and_preserves_independent_clocks() {
    let balance = statement(
        source(
            "chiaro",
            "lucy",
            "balance-quarterly",
            "2026-07-13T12:00:02Z",
        ),
        VendorStatementKind::BalanceSheet,
        VendorPeriodicity::Quarterly,
    );
    let income = income("income-annual", "2026-07-13T12:00:01Z");

    let fundamentals = VendorFundamentals::try_new([balance, income]).unwrap();

    assert_eq!(fundamentals.vendor().as_str(), "chiaro");
    assert_eq!(fundamentals.entity().as_str(), "lucy");
    assert_eq!(
        fundamentals
            .statements()
            .map(|statement| (statement.kind(), statement.periodicity()))
            .collect::<Vec<_>>(),
        [
            (
                VendorStatementKind::IncomeStatement,
                VendorPeriodicity::Annual,
            ),
            (
                VendorStatementKind::BalanceSheet,
                VendorPeriodicity::Quarterly,
            ),
        ]
    );
    assert_eq!(
        fundamentals
            .statement(
                VendorStatementKind::BalanceSheet,
                VendorPeriodicity::Quarterly,
            )
            .unwrap()
            .source()
            .observed_at()
            .to_string(),
        "2026-07-13T12:00:02Z"
    );
    assert!(fundamentals.retained_bytes() > 0);

    let encoded = serde_json::to_string(&fundamentals).unwrap();
    assert!(!encoded.contains("retained_bytes"));
    assert_eq!(
        serde_json::from_str::<VendorFundamentals>(&encoded).unwrap(),
        fundamentals
    );
}

#[test]
fn aggregate_rejects_mixed_ownership_and_duplicate_views() {
    assert_eq!(
        VendorFundamentals::try_new(std::iter::empty()),
        Err(InvalidVendorFundamentals::Empty)
    );

    let too_many = std::iter::repeat_with(|| income("income-a", "2026-07-13T12:00:01Z"))
        .take(VendorFundamentals::MAX_STATEMENTS + 1);
    assert_eq!(
        VendorFundamentals::try_new(too_many),
        Err(InvalidVendorFundamentals::TooManyStatements {
            maximum: VendorFundamentals::MAX_STATEMENTS,
        })
    );

    let mixed_vendor = VendorFundamentals::try_new([
        income("income-a", "2026-07-13T12:00:01Z"),
        statement(
            source("other", "lucy", "balance-a", "2026-07-13T12:00:02Z"),
            VendorStatementKind::BalanceSheet,
            VendorPeriodicity::Annual,
        ),
    ])
    .unwrap_err();
    assert!(matches!(
        mixed_vendor,
        InvalidVendorFundamentals::MixedVendor { .. }
    ));

    let mixed_entity = VendorFundamentals::try_new([
        income("income-a", "2026-07-13T12:00:01Z"),
        statement(
            source("chiaro", "other", "balance-a", "2026-07-13T12:00:02Z"),
            VendorStatementKind::BalanceSheet,
            VendorPeriodicity::Annual,
        ),
    ])
    .unwrap_err();
    assert!(matches!(
        mixed_entity,
        InvalidVendorFundamentals::MixedEntity { .. }
    ));

    let duplicate_view = VendorFundamentals::try_new([
        income("income-a", "2026-07-13T12:00:01Z"),
        income("income-b", "2026-07-13T12:00:02Z"),
    ])
    .unwrap_err();
    assert!(matches!(
        duplicate_view,
        InvalidVendorFundamentals::DuplicateView { .. }
    ));

    let income_statement = income("income-a", "2026-07-13T12:00:01Z");
    let duplicate_dataset = VendorFundamentals::try_new([
        income_statement.clone(),
        statement(
            income_statement.source().clone(),
            VendorStatementKind::BalanceSheet,
            VendorPeriodicity::Annual,
        ),
    ])
    .unwrap_err();
    assert!(matches!(
        duplicate_dataset,
        InvalidVendorFundamentals::DuplicateDataset { .. }
    ));
}

#[test]
fn aggregate_bounds_iteration_before_retaining_an_extra_statement() {
    let statement = income("income-a", "2026-07-13T12:00:01Z");
    let retained_limit = mem::size_of::<VendorFundamentals>() + statement.retained_bytes();
    let pulls = Cell::new(0usize);
    let statements = std::iter::from_fn(|| {
        pulls.set(pulls.get() + 1);
        Some(statement.clone())
    });

    let error =
        VendorFundamentals::try_new_with_retained_limit(statements, retained_limit).unwrap_err();

    assert_eq!(
        error,
        InvalidVendorFundamentals::TooManyBytes {
            maximum: retained_limit,
        }
    );
    assert_eq!(pulls.get(), 2);
}

#[test]
fn deserialization_revalidates_collection_invariants_and_bounds() {
    let fundamentals =
        VendorFundamentals::try_new([income("income-a", "2026-07-13T12:00:01Z")]).unwrap();
    let mut value = serde_json::to_value(&fundamentals).unwrap();
    let Value::Array(statements) = &mut value["statements"] else {
        panic!("statements must serialize as an array");
    };
    statements.push(statements[0].clone());
    assert!(serde_json::from_value::<VendorFundamentals>(value).is_err());

    let statement = serde_json::to_value(income("income-a", "2026-07-13T12:00:01Z")).unwrap();
    let oversized = json!({
        "statements": vec![statement; VendorFundamentals::MAX_STATEMENTS + 1]
    });
    assert!(serde_json::from_value::<VendorFundamentals>(oversized).is_err());
}
