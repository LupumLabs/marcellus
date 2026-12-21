use super::*;

#[test]
fn value_and_identity_boundaries_revalidate() {
    assert!(FxRate::new(Decimal::ZERO).is_err());
    assert!(FxRate::new(Decimal::NEGATIVE_ONE).is_err());
    let positive = rate("1.234567890123456789");
    let encoded = serde_json::to_string(&positive).unwrap();
    assert_eq!(serde_json::from_str::<FxRate>(&encoded).unwrap(), positive);
    assert!(serde_json::from_str::<FxRate>(r#""0""#).is_err());
    // Exact 28-fractional-digit rate succeeds; excess precision requiring rounding is rejected.
    assert_eq!(
        serde_json::from_str::<FxRate>(r#""1.0000000000000000000000000001""#).unwrap(),
        rate("1.0000000000000000000000000001")
    );
    assert!(serde_json::from_str::<FxRate>(r#""0.00000000000000000000000000006""#).is_err());
    assert!(serde_json::from_str::<FxRate>(r#""1.00000000000000000000000000006""#).is_err());
    assert!(serde_json::from_str::<FxRate>(r#""1.1e0""#).is_err());
    let oversized = format!("\"1.{}\"", "0".repeat(FxRate::MAX_TEXT_BYTES));
    let oversized_err = serde_json::from_str::<FxRate>(&oversized)
        .unwrap_err()
        .to_string();
    assert!(oversized_err.len() <= 160);
    assert_eq!(
        FxRateCoordinate::instant_closing(
            series(),
            Currency::USD,
            Currency::USD,
            date(2025, Month::DECEMBER, 31),
        ),
        Err(InvalidFxRateCoordinate::Identity {
            currency: Currency::USD,
        })
    );
    assert!(
        serde_json::from_value::<FxRateCoordinate>(json!({
            "series": "ecb-reference-v1",
            "source": "USD",
            "target": "USD",
            "basis": { "kind": "instant_closing", "date": "2025-12-31" }
        }))
        .is_err()
    );
}

#[test]
fn temporal_basis_cannot_cross_instant_and_period_policy() {
    let closing = FxRateBasis::instant_closing(date(2025, Month::DECEMBER, 31));
    assert_eq!(closing.rate_policy(), None);
    let policy = PeriodRatePolicyId::new("daily-mean-v1").unwrap();
    let period = FxRateBasis::exact_period(
        date(2025, Month::JANUARY, 1),
        date(2025, Month::DECEMBER, 31),
        policy.clone(),
    )
    .unwrap();
    assert_eq!(period.rate_policy(), Some(&policy));
    assert!(
        FxRateBasis::exact_period(
            date(2025, Month::DECEMBER, 31),
            date(2025, Month::JANUARY, 1),
            policy,
        )
        .is_err()
    );
    assert!(
        serde_json::from_value::<FxRateBasis>(json!({
            "kind": "exact_period",
            "start": "2025-12-31",
            "end": "2025-01-01",
            "rate_policy": "daily-mean-v1"
        }))
        .is_err()
    );
}

#[test]
fn direction_is_exact_and_never_implicitly_inverted() {
    let usd_eur = coordinate(Currency::USD, Currency::EUR);
    let rates = FxRates::try_new([stream(
        usd_eur.clone(),
        [revision("2026-01-01T00:00:00Z", "0.91")],
    )])
    .unwrap();
    assert_eq!(
        rates
            .rate_at(&usd_eur, time("2026-02-01T00:00:00Z"))
            .unwrap()
            .rate(),
        rate("0.91")
    );
    let eur_usd = coordinate(Currency::EUR, Currency::USD);
    assert_eq!(
        rates
            .rate_at(&eur_usd, time("2026-02-01T00:00:00Z"))
            .unwrap_err(),
        FxRateError::MissingCoordinate {
            coordinate: eur_usd,
        }
    );
}
