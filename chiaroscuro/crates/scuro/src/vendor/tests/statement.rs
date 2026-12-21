use super::*;

#[test]
fn statement_canonicalizes_a_complete_grid_and_round_trips() {
    let statement = statement();
    let coordinates = statement
        .observations()
        .map(|observation| {
            (
                observation.metric().as_str().to_owned(),
                observation.period().as_str().to_owned(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        coordinates,
        [
            ("revenue", "2024"),
            ("revenue", "2025"),
            ("revenue", "ltm"),
            ("revenue-yoy", "2024"),
            ("revenue-yoy", "2025"),
            ("revenue-yoy", "ltm"),
        ]
        .map(|(metric, period)| (metric.to_owned(), period.to_owned()))
    );
    assert_eq!(statement.kind(), VendorStatementKind::IncomeStatement);
    assert!(statement.retained_bytes() > 0);
    let bound_coordinates = statement
        .bound_observations()
        .map(|member| {
            assert!(std::ptr::eq(member.statement(), &raw const statement));
            assert_eq!(member.period().id(), member.observation().period());
            (
                member.observation().metric().as_str().to_owned(),
                member.observation().period().as_str().to_owned(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(bound_coordinates, coordinates);

    let json = serde_json::to_string(&statement).unwrap();
    assert!(!json.contains("retained_bytes"));
    assert_eq!(
        serde_json::from_str::<VendorStatement>(&json).unwrap(),
        statement
    );
    assert_eq!(statement.metric_schema().as_str(), "chiaro-financial-v1");
}

#[test]
fn derived_metrics_require_an_earlier_primary_owner_in_the_same_section() {
    let error = VendorStatement::try_new(
        source(),
        metric_schema(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [derived_metric(), primary_metric()],
        periods(),
        observations(),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        InvalidVendorStatement::InvalidDerivedOwner { .. }
    ));

    let derived = VendorMetric::derived(
        id("revenue-yoy"),
        "Revenue · YoY",
        "Other Section",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        VendorDerivedStatistic::YearOverYearChange,
        id("revenue"),
    )
    .unwrap();
    let error = VendorStatement::try_new(
        source(),
        metric_schema(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [primary_metric(), derived],
        periods(),
        observations(),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        InvalidVendorStatement::InvalidDerivedOwner { .. }
    ));
}

#[test]
fn period_cadence_chronology_and_ltm_position_are_closed() {
    assert_eq!(
        VendorPeriod::quarterly(period_id("fiscal-q2"), "2025-05-31".parse().unwrap()).period_end(),
        Some("2025-05-31".parse().unwrap())
    );

    let reversed = vec![
        VendorPeriod::annual(period_id("2025"), "2025-12-31".parse().unwrap()),
        VendorPeriod::annual(period_id("2024"), "2024-12-31".parse().unwrap()),
        VendorPeriod::ltm(period_id("ltm")),
    ];
    let error = VendorStatement::try_new(
        source(),
        metric_schema(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [primary_metric(), derived_metric()],
        reversed,
        observations(),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        InvalidVendorStatement::PeriodsNotChronological { .. }
    ));

    let misplaced_ltm = vec![
        VendorPeriod::ltm(period_id("ltm")),
        VendorPeriod::annual(period_id("2025"), "2025-12-31".parse().unwrap()),
    ];
    let error = VendorStatement::try_new(
        source(),
        metric_schema(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [primary_metric()],
        misplaced_ltm,
        [
            VendorObservation::missing(id("revenue"), period_id("ltm"), "-").unwrap(),
            numeric("revenue", "2025", 120.0, VendorDisplayedUnit::Number),
        ],
    )
    .unwrap_err();
    assert_eq!(error, InvalidVendorStatement::LtmMustBeLast);
}

#[test]
fn coordinates_units_and_exact_decimals_fail_closed() {
    assert_eq!(
        VendorDecimal::parse(
            "NaN",
            VendorNumericGrammar::ChiaroV1,
            VendorNumericContext::Lexeme,
        ),
        Err(InvalidVendorDecimal::InvalidLexeme)
    );
    assert_eq!(
        VendorDecimal::parse(
            "1e1000",
            VendorNumericGrammar::ChiaroV1,
            VendorNumericContext::Lexeme,
        ),
        Err(InvalidVendorDecimal::OutOfRange)
    );

    let mut duplicate = observations();
    duplicate[1] = duplicate[0].clone();
    let error = VendorStatement::try_new(
        source(),
        metric_schema(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [primary_metric(), derived_metric()],
        periods(),
        duplicate,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        InvalidVendorStatement::DuplicateObservation { .. }
    ));

    let mut wrong_unit = observations();
    wrong_unit[0] = numeric("revenue-yoy", "ltm", 10.0, VendorDisplayedUnit::Multiple);
    let error = VendorStatement::try_new(
        source(),
        metric_schema(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [primary_metric(), derived_metric()],
        periods(),
        wrong_unit,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        InvalidVendorStatement::IncompatibleUnit { .. }
    ));
}

#[test]
fn percentage_metrics_retain_basis_point_display_units() {
    let metric = VendorMetric::primary(
        id("margin-change"),
        "Margin Change",
        "Margin Analysis",
        VendorStatementSection::Ratios(RatiosSection::MarginAnalysis),
        VendorValueKind::Percentage,
    )
    .unwrap();
    let period = VendorPeriod::annual(period_id("2025"), "2025-12-31".parse().unwrap());
    let observation = numeric(
        "margin-change",
        "2025",
        125.0,
        VendorDisplayedUnit::BasisPoints,
    );

    let statement = VendorStatement::try_new(
        source(),
        metric_schema(),
        "Ratios",
        VendorPeriodicity::Annual,
        [metric],
        [period],
        [observation],
    )
    .unwrap();

    assert_eq!(
        statement
            .observations()
            .next()
            .and_then(VendorObservation::numeric_value)
            .map(|value| (value.value(), value.unit())),
        Some((Decimal::from(125), VendorDisplayedUnit::BasisPoints,))
    );
}
