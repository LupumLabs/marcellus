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

fn selected_datasets(selection: &VendorFundamentalsSelection<'_>) -> Vec<String> {
    let VendorFundamentalsSelection::Available(view) = selection else {
        return Vec::new();
    };
    view.statements()
        .map(|statement| statement.source().dataset().as_str().to_owned())
        .collect()
}

#[test]
fn latest_known_selection_excludes_future_captures_and_preserves_views() {
    let income_v1 = income("income-v1", "2026-07-13T12:00:01Z");
    let income_v2 = income("income-v2", "2026-07-13T12:00:03Z");
    let balance = statement(
        source("chiaro", "lucy", "balance-v1", "2026-07-13T12:00:02Z"),
        VendorStatementKind::BalanceSheet,
        VendorPeriodicity::Annual,
    );
    let history =
        VendorFundamentalsHistory::try_new([income_v2.clone(), balance.clone(), income_v1.clone()])
            .unwrap();

    let before: KnowledgeTime = "2026-07-13T12:00:00Z".parse().unwrap();
    let unavailable = history.latest_known_at(before);
    assert!(matches!(
        unavailable,
        VendorFundamentalsSelection::Unavailable { as_of } if as_of == before
    ));

    let cutoff: KnowledgeTime = "2026-07-13T12:00:02Z".parse().unwrap();
    let selected = history.latest_known_at(cutoff);
    assert_eq!(selected.as_of(), cutoff);
    assert_eq!(selected_datasets(&selected), ["income-v1", "balance-v1"]);
    let VendorFundamentalsSelection::Available(view) = selected else {
        panic!("selection must be available");
    };
    assert_eq!(view.statements().len(), 2);
    assert_eq!(view.vendor().as_str(), "chiaro");
    assert!(
        view.statement(
            VendorStatementKind::IncomeStatement,
            VendorPeriodicity::Annual,
        )
        .is_some()
    );

    let after: KnowledgeTime = "2026-07-13T12:00:03Z".parse().unwrap();
    assert_eq!(
        selected_datasets(&history.latest_known_at(after)),
        ["income-v2", "balance-v1"]
    );
}

#[test]
fn history_is_canonical_and_future_additions_do_not_change_past_selection() {
    let first = income("income-v1", "2026-07-13T12:00:01Z");
    let future = income("income-v2", "2026-07-13T12:00:03Z");
    let cutoff: KnowledgeTime = "2026-07-13T12:00:02Z".parse().unwrap();
    let earlier = VendorFundamentalsHistory::try_new([first.clone()]).unwrap();
    let extended = VendorFundamentalsHistory::try_new([future, first]).unwrap();

    assert_eq!(
        selected_datasets(&earlier.latest_known_at(cutoff)),
        selected_datasets(&extended.latest_known_at(cutoff))
    );
    let encoded = serde_json::to_string(&extended).unwrap();
    assert!(!encoded.contains("retained_bytes"));
    assert_eq!(
        serde_json::from_str::<VendorFundamentalsHistory>(&encoded).unwrap(),
        extended
    );
}

#[test]
fn history_rejects_ambiguous_and_mixed_capture_ownership() {
    assert_eq!(
        VendorFundamentalsHistory::try_new(std::iter::empty()),
        Err(InvalidVendorFundamentalsHistory::Empty)
    );

    let tied = VendorFundamentalsHistory::try_new([
        income("income-a", "2026-07-13T12:00:01Z"),
        income("income-b", "2026-07-13T12:00:01Z"),
    ])
    .unwrap_err();
    assert!(matches!(
        tied,
        InvalidVendorFundamentalsHistory::AmbiguousCapture { .. }
    ));

    let mixed = VendorFundamentalsHistory::try_new([
        income("income-a", "2026-07-13T12:00:01Z"),
        statement(
            source("other", "lucy", "balance-a", "2026-07-13T12:00:02Z"),
            VendorStatementKind::BalanceSheet,
            VendorPeriodicity::Annual,
        ),
    ])
    .unwrap_err();
    assert!(matches!(
        mixed,
        InvalidVendorFundamentalsHistory::MixedVendor { .. }
    ));

    let capture = income("income-a", "2026-07-13T12:00:01Z");
    assert!(matches!(
        VendorFundamentalsHistory::try_new([capture.clone(), capture]),
        Err(InvalidVendorFundamentalsHistory::DuplicateDataset { .. })
    ));
}

#[test]
fn history_bounds_retention_count_selection_and_deserialization() {
    let capture = income("income-a", "2026-07-13T12:00:01Z");
    let retained_limit = mem::size_of::<VendorFundamentalsHistory>() + capture.retained_bytes();
    let pulls = Cell::new(0usize);
    let captures = std::iter::from_fn(|| {
        pulls.set(pulls.get() + 1);
        Some(capture.clone())
    });
    assert_eq!(
        VendorFundamentalsHistory::try_new_with_limits(
            captures,
            retained_limit,
            VendorFundamentals::MAX_RETAINED_BYTES,
        ),
        Err(InvalidVendorFundamentalsHistory::TooManyBytes {
            maximum: retained_limit,
        })
    );
    assert_eq!(pulls.get(), 2);

    let selection_limit = mem::size_of::<VendorFundamentals>();
    assert_eq!(
        VendorFundamentalsHistory::try_new_with_limits(
            [capture.clone()],
            VendorFundamentalsHistory::MAX_RETAINED_BYTES,
            selection_limit,
        ),
        Err(InvalidVendorFundamentalsHistory::SelectionTooLarge {
            maximum: selection_limit,
        })
    );

    let history = VendorFundamentalsHistory::try_new([capture.clone()]).unwrap();
    let mut value = serde_json::to_value(history).unwrap();
    let Value::Array(captures) = &mut value["captures"] else {
        panic!("captures must serialize as an array");
    };
    captures.push(captures[0].clone());
    assert!(serde_json::from_value::<VendorFundamentalsHistory>(value).is_err());

    let serialized = serde_json::to_value(capture).unwrap();
    let oversized = json!({
        "captures": vec![serialized; VendorFundamentalsHistory::MAX_CAPTURES + 1]
    });
    assert!(serde_json::from_value::<VendorFundamentalsHistory>(oversized).is_err());

    let too_many = std::iter::repeat_with(|| income("income-a", "2026-07-13T12:00:01Z"))
        .take(VendorFundamentalsHistory::MAX_CAPTURES + 1);
    assert_eq!(
        VendorFundamentalsHistory::try_new(too_many),
        Err(InvalidVendorFundamentalsHistory::TooManyCaptures {
            maximum: VendorFundamentalsHistory::MAX_CAPTURES,
        })
    );
}
