use super::*;
use crate::{
    ArcElementName, LinkElementName, LinkRoleUri, SourceDocument, SourcePackage, SourcePackagePath,
};
use num_bigint::BigInt;
use rust_decimal::Decimal;

#[test]
fn accuracy_radius_rejects_unrepresentable_extremes_without_iteration() {
    assert_eq!(accuracy_radius(i64::MIN), None);
    assert_eq!(accuracy_radius(i64::MAX), None);
    assert_eq!(
        accuracy_radius(28),
        Some(ExactDecimal::new(BigInt::from(5u8), 29))
    );
}

#[test]
fn exact_multiplication_preserves_a_round_trip_stable_inexact_product() {
    let operand = Decimal::from_str_exact("1.234567890123456").unwrap();
    let product = ExactDecimal::from_decimal(operand).multiply_decimal(operand);
    let rounded = ExactDecimal::from_decimal(
        Decimal::from_str_exact("1.5241578753238817268709213839").unwrap(),
    );

    assert!(product > rounded);
}

#[test]
fn exact_arithmetic_cancels_only_available_decimal_factors() {
    assert_eq!(
        ExactDecimal::from_decimal(Decimal::new(2, 28)).multiply_decimal(Decimal::new(5, 0)),
        ExactDecimal::from_decimal(Decimal::new(1, 27))
    );
    assert_eq!(
        ExactDecimal::from_decimal(Decimal::MAX).add(&ExactDecimal::from_decimal(Decimal::MIN)),
        ExactDecimal::from_decimal(Decimal::ZERO)
    );
}

#[test]
fn overflowing_partial_sums_can_cancel_to_a_representable_result() {
    let maximum = ExactDecimal::from_decimal(Decimal::MAX);
    let partial = maximum.add(&maximum);

    assert_eq!(partial.subtract(&maximum), maximum);
}

#[test]
fn absent_total_scans_are_rejected_before_work_begins() {
    let mut budget = ComparisonBudget(ReconciliationProfile::MAX_EVALUATION_COMPARISONS);

    assert_eq!(
        budget.charge_product(
            ReconciliationProfile::MAX_ASSERTIONS,
            SemanticFactCollection::MAX_FACTS
        ),
        Err(InvalidReconciliationEvaluation::TooManyComparisons {
            maximum: ReconciliationProfile::MAX_EVALUATION_COMPARISONS
        })
    );
}

#[test]
fn unselected_assertions_reserve_no_fact_scans() {
    let mut budget = ComparisonBudget(ReconciliationProfile::MAX_EVALUATION_COMPARISONS);

    assert_eq!(
        budget.charge_product(0, SemanticFactCollection::MAX_FACTS),
        Ok(())
    );
    assert_eq!(budget.0, ReconciliationProfile::MAX_EVALUATION_COMPARISONS);
}

#[test]
fn distinct_empty_networks_have_an_independent_capacity() {
    let package = SourcePackage::new(
        SourceDocument::package(
            SourcePackagePath::new("report.xml").unwrap(),
            b"x".as_slice().into(),
        )
        .unwrap(),
        [],
    )
    .unwrap();
    let networks = (0..=ReconciliationProfile::MAX_NETWORKS)
        .map(|index| {
            CalculationNetwork::new(
                package.id(),
                LinkElementName::new("http://www.xbrl.org/2003/linkbase", "calculationLink")
                    .unwrap(),
                ArcElementName::new("http://www.xbrl.org/2003/linkbase", "calculationArc").unwrap(),
                LinkRoleUri::new(&format!("https://example.com/role/{index}")).unwrap(),
                ArcroleUri::new(ArcroleUri::SUMMATION_ITEM).unwrap(),
                [],
            )
            .unwrap()
        })
        .collect::<Vec<_>>();

    assert_eq!(
        ReconciliationProfile::from_calculation_networks(&networks),
        Err(InvalidReconciliationProfile::TooManyNetworks {
            maximum: ReconciliationProfile::MAX_NETWORKS
        })
    );
}

#[test]
fn assertion_capacity_is_reserved_before_group_insertion() {
    let mut count = ReconciliationProfile::MAX_ASSERTIONS;

    assert_eq!(
        reserve_assertion(&mut count),
        Err(InvalidReconciliationProfile::TooManyAssertions {
            maximum: ReconciliationProfile::MAX_ASSERTIONS
        })
    );
    assert_eq!(count, ReconciliationProfile::MAX_ASSERTIONS);
}

#[test]
fn profile_payload_bytes_are_charged_before_retention() {
    let mut retained = ReconciliationProfile::MAX_RETAINED_BYTES - 1;

    assert_eq!(
        charge_profile_bytes(&mut retained, 2),
        Err(InvalidReconciliationProfile::TooManyBytes {
            maximum: ReconciliationProfile::MAX_RETAINED_BYTES
        })
    );
    assert_eq!(retained, ReconciliationProfile::MAX_RETAINED_BYTES - 1);
}
