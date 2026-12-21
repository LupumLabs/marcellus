use super::*;
use proptest::prelude::*;

const EXTENSION_NAMESPACE: &str = "https://example.com/taxonomy/2026";

fn extension_measure(local_name: &str) -> MeasureId {
    MeasureId::new(EXTENSION_NAMESPACE, local_name).unwrap()
}

#[test]
fn known_measures_have_expanded_identity() {
    let usd = MeasureId::currency(Currency::USD);
    assert_eq!(usd.namespace_uri(), MeasureId::ISO_4217_NAMESPACE);
    assert_eq!(usd.local_name(), "USD");
    assert_eq!(usd.as_currency(), Some(Currency::USD));
    assert_eq!(usd.to_string(), "{http://www.xbrl.org/2003/iso4217}USD");

    assert!(MeasureId::shares().is_shares());
    assert!(MeasureId::pure().is_pure());
    assert!(!extension_measure("shares").is_shares());
}

#[test]
fn measure_validation_is_structural_and_bounded() {
    assert_eq!(
        MeasureId::new("", "USD"),
        Err(InvalidExpandedName::EmptyNamespace)
    );
    assert_eq!(
        MeasureId::new("https://example.com/with space", "USD"),
        Err(InvalidExpandedName::InvalidNamespaceCharacter { index: 24 })
    );
    assert_eq!(
        MeasureId::new(EXTENSION_NAMESPACE, "bad:name"),
        Err(InvalidExpandedName::InvalidLocalNameCharacter { index: 3 })
    );
    assert_eq!(
        MeasureId::new(EXTENSION_NAMESPACE, "1bad"),
        Err(InvalidExpandedName::InvalidLocalNameStart)
    );
    assert!(matches!(
        MeasureId::new(&"n".repeat(MeasureId::MAX_NAMESPACE_BYTES + 1), "x"),
        Err(InvalidExpandedName::NamespaceTooLong { .. })
    ));
    assert!(matches!(
        MeasureId::new(
            EXTENSION_NAMESPACE,
            &"x".repeat(MeasureId::MAX_LOCAL_NAME_BYTES + 1)
        ),
        Err(InvalidExpandedName::LocalNameTooLong { .. })
    ));
}

#[test]
fn known_units_remain_dimensionally_distinct() {
    assert_eq!(
        UnitExpr::money(Currency::USD).as_money(),
        Some(Currency::USD)
    );
    assert!(UnitExpr::shares().is_shares());
    assert!(UnitExpr::pure().is_pure());
    assert_eq!(
        UnitExpr::money_per_share(Currency::EUR).as_money_per_share(),
        Some(Currency::EUR)
    );
    assert_ne!(UnitExpr::money(Currency::USD), UnitExpr::shares());
    assert_ne!(
        UnitExpr::money(Currency::USD),
        UnitExpr::money(Currency::EUR)
    );
}

#[test]
fn factor_order_is_canonical_but_multiplicity_is_preserved() {
    let a = extension_measure("a");
    let b = extension_measure("b");
    let left =
        UnitExpr::try_from_factors([b.clone(), a.clone(), a.clone()], [b.clone(), a.clone()])
            .unwrap();
    let right =
        UnitExpr::try_from_factors([a.clone(), b.clone(), a.clone()], [a.clone(), b.clone()])
            .unwrap();
    assert_eq!(left, right);
    assert_eq!(left.numerators().collect::<Vec<_>>(), [&a, &a, &b]);

    let without_duplicate = UnitExpr::try_from_factors([a.clone(), b.clone()], [a, b]).unwrap();
    assert_ne!(left, without_duplicate);
}

#[test]
fn empty_and_oversized_units_are_rejected() {
    assert_eq!(
        UnitExpr::try_from_factors([], []),
        Err(InvalidUnitExpr::EmptyNumerator)
    );

    let oversized =
        (0..=UnitExpr::MAX_FACTORS_PER_SIDE).map(|index| extension_measure(&format!("m{index}")));
    assert_eq!(
        UnitExpr::try_from_factors(oversized, []),
        Err(InvalidUnitExpr::TooManyNumeratorFactors {
            maximum: UnitExpr::MAX_FACTORS_PER_SIDE,
        })
    );

    let oversized =
        (0..=UnitExpr::MAX_FACTORS_PER_SIDE).map(|index| extension_measure(&format!("d{index}")));
    assert_eq!(
        UnitExpr::try_from_factors([MeasureId::pure()], oversized),
        Err(InvalidUnitExpr::TooManyDenominatorFactors {
            maximum: UnitExpr::MAX_FACTORS_PER_SIDE,
        })
    );
}

#[test]
fn deserialization_revalidates_measure_and_unit_invariants() {
    let empty = r#"{"numerator":[],"denominator":[]}"#;
    assert!(serde_json::from_str::<UnitExpr>(empty).is_err());

    let invalid_measure = r#"{
        "numerator":[{"namespace_uri":"https://example.com","local_name":"bad:name"}],
        "denominator":[]
    }"#;
    assert!(serde_json::from_str::<UnitExpr>(invalid_measure).is_err());

    let measures = vec![MeasureId::shares(); UnitExpr::MAX_FACTORS_PER_SIDE + 1];
    let oversized = serde_json::json!({
        "numerator": measures,
        "denominator": [],
    });
    assert!(serde_json::from_value::<UnitExpr>(oversized).is_err());
}

proptest! {
    #[test]
    fn measure_json_round_trips(
        namespace_suffix in "[a-z]{1,24}",
        local_name in "[A-Za-z_][A-Za-z0-9_.-]{0,31}",
    ) {
        let namespace = format!("https://example.com/{namespace_suffix}");
        let measure = MeasureId::new(&namespace, &local_name).unwrap();
        let json = serde_json::to_string(&measure).unwrap();
        prop_assert_eq!(serde_json::from_str::<MeasureId>(&json).unwrap(), measure);
    }

    #[test]
    fn unit_json_round_trips_and_factor_order_is_irrelevant(
        numerator_names in prop::collection::vec("[A-Z][A-Za-z0-9]{0,8}", 1..12),
        denominator_names in prop::collection::vec("[A-Z][A-Za-z0-9]{0,8}", 0..12),
    ) {
        let numerators = numerator_names
            .iter()
            .map(|name| extension_measure(name))
            .collect::<Vec<_>>();
        let denominators = denominator_names
            .iter()
            .map(|name| extension_measure(name))
            .collect::<Vec<_>>();
        let unit = UnitExpr::try_from_factors(numerators.clone(), denominators.clone()).unwrap();

        let json = serde_json::to_string(&unit).unwrap();
        prop_assert_eq!(serde_json::from_str::<UnitExpr>(&json).unwrap(), unit.clone());

        let reversed = UnitExpr::try_from_factors(
            numerators.into_iter().rev(),
            denominators.into_iter().rev(),
        ).unwrap();
        prop_assert_eq!(reversed, unit);
    }
}
