use proptest::prelude::*;
use rust_decimal::Decimal;

macro_rules! dec {
    ($lit:expr) => {
        Decimal::from_str_exact(&stringify!($lit).replace(' ', "")).expect("valid decimal literal")
    };
}

use crate::{
    CivilDate, Currency, DebtMaturityLadder, DebtRateType, DebtSeniority, DebtTranche,
    DebtTrancheLabel, InvalidDebtMaturityLadder, InvalidDebtTranche, InvalidDebtTrancheLabel,
    InvalidRefinancingAssessment, InvalidWorkingCapitalCycle, MAX_DEBT_TRANCHE_LABEL_LEN,
    MAX_DEBT_TRANCHES, MAX_REFINANCING_HORIZON_DAYS, MAX_WORKING_CAPITAL_CYCLE_DAYS, Money,
    MoneyError, Month, NonNegativeMoney, OperatingBreakevenAnalysis, OperatingBreakevenInput,
    OperatingBreakevenStatus, RefinancingRateRegime, RefinancingWallAssessment,
    WorkingCapitalCycle, WorkingCapitalCycleInput,
};

fn usd(amount: Decimal) -> Money {
    Money::new(amount, Currency::USD)
}

fn usd_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::try_from(usd(amount)).expect("non-negative USD")
}

fn eur_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::try_from(Money::new(amount, Currency::EUR)).expect("non-negative EUR")
}

fn date(year: u16, month: u8, day: u8) -> CivilDate {
    CivilDate::new(year, Month::try_from(month).expect("valid month"), day).expect("valid date")
}

fn label(s: &str) -> DebtTrancheLabel {
    DebtTrancheLabel::try_new(s).expect("valid label")
}

#[test]
fn debt_maturity_ladder_partitions_buckets_seniority_and_rate_types() {
    let as_of = date(2025, 1, 1);
    let tranches = vec![
        DebtTranche::try_new(
            label("2032 Sub Notes"),
            usd_nn(dec!(200)),
            date(2032, 1, 1), // >5y (2556 days)
            DebtSeniority::Subordinated,
            DebtRateType::try_fixed(dec!(0.065)).unwrap(),
        )
        .unwrap(),
        DebtTranche::try_new(
            label("2024 Past Due Bridge"),
            usd_nn(dec!(50)),
            date(2024, 12, 1), // past due (-31 days -> clamped 0 for WAM)
            DebtSeniority::Secured,
            DebtRateType::try_floating(dec!(0.04), dec!(0.01)).unwrap(),
        )
        .unwrap(),
        DebtTranche::try_new(
            label("2025 Revolver"),
            usd_nn(dec!(150)),
            date(2026, 1, 1), // exactly 365 days -> <= 1y
            DebtSeniority::Secured,
            DebtRateType::try_floating(dec!(0.025), dec!(0.01)).unwrap(),
        )
        .unwrap(),
        DebtTranche::try_new(
            label("2027 Senior Notes"),
            usd_nn(dec!(300)),
            date(2027, 1, 1), // 730 days -> 1y..=3y
            DebtSeniority::SeniorUnsecured,
            DebtRateType::try_fixed(dec!(0.035)).unwrap(),
        )
        .unwrap(),
        DebtTranche::try_new(
            label("2029 Term Loan"),
            usd_nn(dec!(300)),
            date(2029, 1, 1), // 1461 days -> 3y..=5y
            DebtSeniority::SeniorUnsecured,
            DebtRateType::try_fixed(dec!(0.045)).unwrap(),
        )
        .unwrap(),
    ];

    let ladder = DebtMaturityLadder::try_new(as_of, Currency::USD, tranches).unwrap();
    assert_eq!(ladder.total_principal(), usd_nn(dec!(1000)));
    assert_eq!(ladder.past_due_principal(), usd_nn(dec!(50)));
    assert_eq!(ladder.maturing_within_1y_principal(), usd_nn(dec!(150)));
    assert_eq!(ladder.maturing_1y_to_3y_principal(), usd_nn(dec!(300)));
    assert_eq!(ladder.maturing_3y_to_5y_principal(), usd_nn(dec!(300)));
    assert_eq!(ladder.maturing_beyond_5y_principal(), usd_nn(dec!(200)));
    assert_eq!(
        ladder.due_within_1y_including_past_due().unwrap(),
        usd_nn(dec!(200))
    );
    assert_eq!(
        ladder.due_within_3y_including_past_due().unwrap(),
        usd_nn(dec!(500))
    );
    assert!(ladder.has_past_due_debt());

    assert_eq!(ladder.secured_principal(), usd_nn(dec!(200)));
    assert_eq!(ladder.senior_unsecured_principal(), usd_nn(dec!(600)));
    assert_eq!(ladder.subordinated_principal(), usd_nn(dec!(200)));
    assert_eq!(ladder.fixed_rate_principal(), usd_nn(dec!(800)));
    assert_eq!(ladder.floating_rate_principal(), usd_nn(dec!(200)));
    assert_eq!(ladder.secured_share(), Some(dec!(0.2)));
    assert_eq!(ladder.floating_rate_share(), Some(dec!(0.2)));
    assert_eq!(ladder.due_within_1y_share(), Some(dec!(0.2)));
    assert_eq!(ladder.due_within_3y_share(), Some(dec!(0.5)));

    // Canonical order: sorted by maturity_date ascending.
    assert_eq!(
        ladder.tranches()[0].label().as_str(),
        "2024 Past Due Bridge"
    );
    assert_eq!(ladder.tranches()[4].label().as_str(), "2032 Sub Notes");

    // JSON round-trip preserves exact ladder and recomputes derived totals.
    let json = serde_json::to_string(&ladder).unwrap();
    let restored: DebtMaturityLadder = serde_json::from_str(&json).unwrap();
    assert_eq!(restored, ladder);
}

#[test]
fn debt_ladder_wam_clamps_past_due_to_zero_over_365_day_year() {
    let as_of = date(2025, 1, 1);
    let tranches = vec![
        DebtTranche::try_new(
            label("Past Due"),
            usd_nn(dec!(100)),
            date(2024, 1, 1), // -366 days -> clamped to 0
            DebtSeniority::Secured,
            DebtRateType::try_fixed(dec!(0.05)).unwrap(),
        )
        .unwrap(),
        DebtTranche::try_new(
            label("Two Year"),
            usd_nn(dec!(100)),
            date(2027, 1, 1), // 730 days = exactly 2 * 365
            DebtSeniority::SeniorUnsecured,
            DebtRateType::try_fixed(dec!(0.05)).unwrap(),
        )
        .unwrap(),
    ];
    let ladder = DebtMaturityLadder::try_new(as_of, Currency::USD, tranches).unwrap();
    // (100 * 0 + 100 * 730) / (200 * 365) = 1 exactly.
    assert_eq!(ladder.weighted_average_years_to_maturity(), Some(dec!(1)));
}

#[test]
fn mixed_scale_tranches_are_order_independent_in_ladder_and_refinancing() {
    let as_of = date(2025, 1, 1);
    let maturity = date(2025, 7, 1);
    let big = dec!(10000000000000000000000000000); // 10^28
    let expected_total = dec!(10000000000000000000000000001); // 10^28 + 1

    let build_ladder = |labels: [&str; 3]| {
        DebtMaturityLadder::try_new(
            as_of,
            Currency::USD,
            vec![
                DebtTranche::try_new(
                    label(labels[0]),
                    usd_nn(big),
                    maturity,
                    DebtSeniority::Secured,
                    DebtRateType::try_fixed(dec!(0)).unwrap(),
                )
                .unwrap(),
                DebtTranche::try_new(
                    label(labels[1]),
                    usd_nn(dec!(0.1)),
                    maturity,
                    DebtSeniority::Secured,
                    DebtRateType::try_fixed(dec!(0)).unwrap(),
                )
                .unwrap(),
                DebtTranche::try_new(
                    label(labels[2]),
                    usd_nn(dec!(0.9)),
                    maturity,
                    DebtSeniority::Secured,
                    DebtRateType::try_fixed(dec!(0)).unwrap(),
                )
                .unwrap(),
            ],
        )
        .unwrap()
    };

    // Label order A puts 10^28 first; label order B puts 0.1 and 0.9 first.
    let ladder_big_first = build_ladder(["A-big", "B-tenth", "C-nine-tenths"]);
    let ladder_frac_first = build_ladder(["Z-big", "A-tenth", "B-nine-tenths"]);

    assert_eq!(ladder_big_first.total_principal(), usd_nn(expected_total));
    assert_eq!(ladder_frac_first.total_principal(), usd_nn(expected_total));
    assert_eq!(
        ladder_big_first.maturing_within_1y_principal(),
        usd_nn(expected_total)
    );
    assert_eq!(
        ladder_frac_first.maturing_within_1y_principal(),
        usd_nn(expected_total)
    );

    let regime = RefinancingRateRegime::try_new(dec!(0), dec!(0), 365).unwrap();
    let refi_big_first = RefinancingWallAssessment::try_new(
        &ladder_big_first,
        regime,
        usd(dec!(0)),
        usd_nn(dec!(0)),
    )
    .unwrap();
    let refi_frac_first = RefinancingWallAssessment::try_new(
        &ladder_frac_first,
        regime,
        usd(dec!(0)),
        usd_nn(dec!(0)),
    )
    .unwrap();
    assert_eq!(refi_big_first.maturing_principal(), usd_nn(expected_total));
    assert_eq!(refi_frac_first.maturing_principal(), usd_nn(expected_total));
}

#[test]
fn strict_json_rejects_overprecision_monetary_inputs_and_streaming_unknown_rate_fields() {
    // Streaming rejection of unknown field before consuming an invalid/unclosed value.
    let err = serde_json::from_str::<DebtRateType>(r#"{"unknown_field":[unclosed"#).unwrap_err();
    assert!(
        err.to_string().contains("unknown field"),
        "expected early unknown-field rejection before value parsing, got: {err}"
    );

    // Cross-variant field rejection on DebtRateType.
    assert!(
        serde_json::from_str::<DebtRateType>(
            r#"{"kind":"fixed","coupon_rate":"0.05","spread":"0.01"}"#
        )
        .is_err()
    );
    assert!(
        serde_json::from_str::<DebtRateType>(
            r#"{"kind":"floating","spread":"0.02","floor_rate":"0.01","coupon_rate":"0.05"}"#
        )
        .is_err()
    );

    // Over-precision monetary amounts (>28 fractional digits) must fail closed rather than round.
    let overprecise = "1.00000000000000000000000000001";

    let tranche_json = format!(
        r#"{{"label":"N","principal":{{"amount":"{overprecise}","currency":"USD"}},"maturity_date":"2028-01-01","seniority":"secured","rate_type":{{"kind":"fixed","coupon_rate":"0.05"}}}}"#
    );
    assert!(serde_json::from_str::<DebtTranche>(&tranche_json).is_err());

    let cycle_json = format!(
        r#"{{"revenue":{{"amount":"{overprecise}","currency":"USD"}},"cost_of_goods_sold":{{"amount":"1","currency":"USD"}},"receivables":{{"amount":"0","currency":"USD"}},"inventories":{{"amount":"0","currency":"USD"}},"trade_payables":{{"amount":"0","currency":"USD"}},"deferred_revenue":{{"amount":"0","currency":"USD"}},"period_days":365}}"#
    );
    assert!(serde_json::from_str::<WorkingCapitalCycleInput>(&cycle_json).is_err());

    let breakeven_json = format!(
        r#"{{"revenue":{{"amount":"{overprecise}","currency":"USD"}},"variable_operating_costs":{{"amount":"0","currency":"USD"}},"fixed_cash_operating_costs":{{"amount":"1","currency":"USD"}},"depreciation_and_amortization":{{"amount":"0","currency":"USD"}},"fixed_financing_charges":{{"amount":"0","currency":"USD"}}}}"#
    );
    assert!(serde_json::from_str::<OperatingBreakevenInput>(&breakeven_json).is_err());
}

#[test]
fn working_capital_cycle_preserves_unrounded_negative_sign_when_rounded_days_equal_zero() {
    // DPO = 1 * 1 / 7e28 ≈ 1.43e-29, which rounds to 0 at 28-digit Decimal precision,
    // while exact unrounded CCC = -1 / 7e28 < 0.
    let huge_cogs = dec!(70000000000000000000000000000);
    let cycle = WorkingCapitalCycle::try_new(WorkingCapitalCycleInput {
        revenue: usd_nn(dec!(1)),
        cost_of_goods_sold: usd_nn(huge_cogs),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        trade_payables: usd_nn(dec!(1)),
        deferred_revenue: usd_nn(dec!(0)),
        period_days: 1,
    })
    .unwrap();
    assert_eq!(cycle.cash_conversion_cycle_days(), Some(dec!(0)));
    assert_eq!(cycle.all_in_cash_cycle_days(), Some(dec!(0)));
    assert_eq!(cycle.is_negative_cash_conversion_cycle(), Some(true));
    assert_eq!(cycle.is_negative_all_in_cash_cycle(), Some(true));
}

#[test]
fn debt_free_ladder_is_valid_with_none_ratios() {
    let ladder = DebtMaturityLadder::try_new(date(2025, 1, 1), Currency::USD, vec![]).unwrap();
    assert_eq!(ladder.total_principal(), usd_nn(dec!(0)));
    assert!(!ladder.has_past_due_debt());
    assert_eq!(ladder.weighted_average_years_to_maturity(), None);
    assert_eq!(ladder.secured_share(), None);
    assert_eq!(ladder.floating_rate_share(), None);
    assert_eq!(ladder.due_within_1y_share(), None);
    assert_eq!(ladder.due_within_3y_share(), None);

    let regime = RefinancingRateRegime::try_new(dec!(0.05), dec!(0.03), 730).unwrap();
    let assessment =
        RefinancingWallAssessment::try_new(&ladder, regime, usd(dec!(100)), usd_nn(dec!(50)))
            .unwrap();
    assert_eq!(assessment.maturing_principal(), usd_nn(dec!(0)));
    assert_eq!(assessment.refinancing_liquidity_gap(), usd_nn(dec!(0)));
    assert_eq!(assessment.current_annual_interest(), usd_nn(dec!(0)));
    assert_eq!(
        assessment.post_refinancing_annual_interest(),
        usd_nn(dec!(0))
    );
    assert_eq!(assessment.annual_interest_change(), usd(dec!(0)));
    assert_eq!(assessment.current_interest_coverage(), None);
    assert_eq!(assessment.post_refinancing_interest_coverage(), None);
    assert!(assessment.covers_post_refinancing_interest());
    assert!(!assessment.has_refinancing_liquidity_gap());
}

#[test]
fn refinancing_wall_captures_coupon_reset_coverage_breach_and_liquidity_gap() {
    let as_of = date(2025, 1, 1);
    let tranches = vec![
        DebtTranche::try_new(
            label("2026 Low Coupon Notes"),
            usd_nn(dec!(600)),
            date(2026, 6, 30), // within 2y horizon
            DebtSeniority::SeniorUnsecured,
            DebtRateType::try_fixed(dec!(0.03)).unwrap(),
        )
        .unwrap(),
        DebtTranche::try_new(
            label("2030 Fixed Notes"),
            usd_nn(dec!(400)),
            date(2030, 1, 1), // outside 2y horizon -> retains 4% coupon
            DebtSeniority::SeniorUnsecured,
            DebtRateType::try_fixed(dec!(0.04)).unwrap(),
        )
        .unwrap(),
    ];
    let ladder = DebtMaturityLadder::try_new(as_of, Currency::USD, tranches).unwrap();

    // Benchmark 5% + spread 5% = 10% refinancing rate over 2-year horizon.
    let regime = RefinancingRateRegime::try_new(dec!(0.05), dec!(0.05), 730).unwrap();
    let assessment = RefinancingWallAssessment::try_new(
        &ladder,
        regime,
        usd(dec!(60)),     // covers current 34, fails post-refi 76
        usd_nn(dec!(200)), // 400 liquidity gap on 600 maturing
    )
    .unwrap();

    assert_eq!(assessment.maturing_principal(), usd_nn(dec!(600)));
    assert_eq!(assessment.refinancing_liquidity_gap(), usd_nn(dec!(400)));
    assert!(assessment.has_refinancing_liquidity_gap());

    // Current interest: 600*0.03 + 400*0.04 = 18 + 16 = 34
    assert_eq!(assessment.current_annual_interest(), usd_nn(dec!(34)));
    // Post-refi interest: 600*0.10 + 400*0.04 = 60 + 16 = 76
    assert_eq!(
        assessment.post_refinancing_annual_interest(),
        usd_nn(dec!(76))
    );
    assert_eq!(assessment.annual_interest_change(), usd(dec!(42)));
    assert_eq!(
        assessment.current_weighted_average_interest_rate(),
        Some(dec!(0.034))
    );
    assert_eq!(
        assessment.post_refinancing_weighted_average_interest_rate(),
        Some(dec!(0.076))
    );
    assert!(!assessment.covers_post_refinancing_interest());
    assert!(assessment.current_interest_coverage().unwrap() > dec!(1.7));
    assert!(assessment.post_refinancing_interest_coverage().unwrap() < dec!(0.8));
}

#[test]
fn floating_rate_floor_binds_under_negative_benchmark_rate() {
    let as_of = date(2025, 1, 1);
    let tranches = vec![
        DebtTranche::try_new(
            label("2030 Floating Loan"),
            usd_nn(dec!(500)),
            date(2030, 1, 1),
            DebtSeniority::Secured,
            DebtRateType::try_floating(dec!(0.02), dec!(0.03)).unwrap(),
        )
        .unwrap(),
    ];
    let ladder = DebtMaturityLadder::try_new(as_of, Currency::USD, tranches).unwrap();

    // Benchmark -1% + spread 2% = 1%, but floor is 3% -> effective rate 3%.
    let regime = RefinancingRateRegime::try_new(dec!(-0.01), dec!(0.04), 365).unwrap();
    let assessment =
        RefinancingWallAssessment::try_new(&ladder, regime, usd(dec!(30)), usd_nn(dec!(100)))
            .unwrap();
    assert_eq!(assessment.current_annual_interest(), usd_nn(dec!(15)));
    assert_eq!(
        assessment.post_refinancing_annual_interest(),
        usd_nn(dec!(15))
    );
    assert_eq!(assessment.current_interest_coverage(), Some(dec!(2)));
    assert!(assessment.covers_post_refinancing_interest());
}

#[test]
fn debt_validation_and_bounded_serde_reject_invalid_inputs() {
    assert_eq!(
        DebtTrancheLabel::try_new(""),
        Err(InvalidDebtTrancheLabel::Empty)
    );
    assert_eq!(
        DebtTrancheLabel::try_new(" leading"),
        Err(InvalidDebtTrancheLabel::InvalidCharacter)
    );
    assert_eq!(
        DebtTrancheLabel::try_new("a".repeat(MAX_DEBT_TRANCHE_LABEL_LEN + 1)),
        Err(InvalidDebtTrancheLabel::TooLong {
            limit: MAX_DEBT_TRANCHE_LABEL_LEN,
        })
    );

    assert_eq!(
        DebtRateType::try_fixed(dec!(-0.01)),
        Err(InvalidDebtTranche::NegativeCouponRate)
    );
    assert_eq!(
        DebtRateType::try_floating(dec!(-0.01), dec!(0)),
        Err(InvalidDebtTranche::NegativeSpread)
    );
    assert_eq!(
        DebtRateType::try_floating(dec!(0.02), dec!(-0.01)),
        Err(InvalidDebtTranche::NegativeFloorRate)
    );

    let zero_principal = DebtTranche::try_new(
        label("Zero"),
        usd_nn(dec!(0)),
        date(2028, 1, 1),
        DebtSeniority::Secured,
        DebtRateType::try_fixed(dec!(0.05)).unwrap(),
    );
    assert_eq!(zero_principal, Err(InvalidDebtTranche::ZeroPrincipal));

    // Duplicate label rejected.
    let dup = DebtTranche::try_new(
        label("Same"),
        usd_nn(dec!(100)),
        date(2028, 1, 1),
        DebtSeniority::Secured,
        DebtRateType::try_fixed(dec!(0.05)).unwrap(),
    )
    .unwrap();
    assert!(matches!(
        DebtMaturityLadder::try_new(date(2025, 1, 1), Currency::USD, vec![dup.clone(), dup]),
        Err(InvalidDebtMaturityLadder::DuplicateLabel { .. })
    ));

    // Too many tranches rejected.
    let too_many: Vec<DebtTranche> = (0..=MAX_DEBT_TRANCHES)
        .map(|i| {
            DebtTranche::try_new(
                label(&format!("Tranche-{i}")),
                usd_nn(dec!(10)),
                date(2028, 1, 1),
                DebtSeniority::SeniorUnsecured,
                DebtRateType::try_fixed(dec!(0.05)).unwrap(),
            )
            .unwrap()
        })
        .collect();
    assert_eq!(
        DebtMaturityLadder::try_new(date(2025, 1, 1), Currency::USD, too_many),
        Err(InvalidDebtMaturityLadder::TooManyTranches {
            limit: MAX_DEBT_TRANCHES,
        })
    );

    // Currency mismatch rejected.
    let eur_tranche = DebtTranche::try_new(
        label("EUR Note"),
        eur_nn(dec!(100)),
        date(2028, 1, 1),
        DebtSeniority::SeniorUnsecured,
        DebtRateType::try_fixed(dec!(0.04)).unwrap(),
    )
    .unwrap();
    assert!(matches!(
        DebtMaturityLadder::try_new(date(2025, 1, 1), Currency::USD, vec![eur_tranche]),
        Err(InvalidDebtMaturityLadder::Money(
            MoneyError::CurrencyMismatch { .. }
        ))
    ));

    // Invalid refinancing regime bounds.
    assert_eq!(
        RefinancingRateRegime::try_new(dec!(0.05), dec!(-0.01), 365),
        Err(InvalidRefinancingAssessment::NegativeRefinancingSpread)
    );
    assert_eq!(
        RefinancingRateRegime::try_new(dec!(-0.05), dec!(0.02), 365),
        Err(InvalidRefinancingAssessment::NegativeRefinancingRate)
    );
    assert_eq!(
        RefinancingRateRegime::try_new(dec!(0.05), dec!(0.02), 0),
        Err(InvalidRefinancingAssessment::InvalidHorizonDays {
            days: 0,
            max: MAX_REFINANCING_HORIZON_DAYS,
        })
    );

    // Strict serde rejects scientific notation, unknown fields, and over-long decimal strings.
    let sci_json =
        r#"{"benchmark_rate":"5e-2","refinancing_spread":"0.03","refinancing_horizon_days":365}"#;
    assert!(serde_json::from_str::<RefinancingRateRegime>(sci_json).is_err());

    let extra_json = r#"{"benchmark_rate":"0.05","refinancing_spread":"0.03","refinancing_horizon_days":365,"extra":1}"#;
    assert!(serde_json::from_str::<RefinancingRateRegime>(extra_json).is_err());

    let overlong = format!(r#"{{"kind":"fixed","coupon_rate":"0.{}"}}"#, "0".repeat(70));
    assert!(serde_json::from_str::<DebtRateType>(&overlong).is_err());
}

#[test]
fn working_capital_cycle_distinguishes_positive_industrial_and_negative_float_firms() {
    // Positive CCC industrial manufacturer: DSO 36.5, DIO 73, DPO 36.5 -> CCC = 73 days.
    let industrial = WorkingCapitalCycle::try_new(WorkingCapitalCycleInput {
        revenue: usd_nn(dec!(1000)),
        cost_of_goods_sold: usd_nn(dec!(500)),
        receivables: usd_nn(dec!(100)),
        inventories: usd_nn(dec!(100)),
        trade_payables: usd_nn(dec!(50)),
        deferred_revenue: usd_nn(dec!(0)),
        period_days: 365,
    })
    .unwrap();
    assert_eq!(industrial.trade_working_capital(), usd(dec!(150)));
    assert_eq!(industrial.all_in_working_capital(), usd(dec!(150)));
    assert_eq!(industrial.dso_days(), Some(dec!(36.5)));
    assert_eq!(industrial.dio_days(), Some(dec!(73)));
    assert_eq!(industrial.dpo_days(), Some(dec!(36.5)));
    assert_eq!(industrial.cash_conversion_cycle_days(), Some(dec!(73)));
    assert_eq!(industrial.all_in_cash_cycle_days(), Some(dec!(73)));
    assert_eq!(industrial.is_negative_cash_conversion_cycle(), Some(false));
    assert_eq!(industrial.is_negative_all_in_cash_cycle(), Some(false));

    // Customer-funded subscription retailer: DSO 7.3, DIO 36.5, DPO 73, DefRev 73
    // -> CCC = -29.2, All-in = -102.2 days.
    let float_firm = WorkingCapitalCycle::try_new(WorkingCapitalCycleInput {
        revenue: usd_nn(dec!(1000)),
        cost_of_goods_sold: usd_nn(dec!(500)),
        receivables: usd_nn(dec!(20)),
        inventories: usd_nn(dec!(50)),
        trade_payables: usd_nn(dec!(100)),
        deferred_revenue: usd_nn(dec!(200)),
        period_days: 365,
    })
    .unwrap();
    assert_eq!(float_firm.cash_conversion_cycle_days(), Some(dec!(-29.2)));
    assert_eq!(float_firm.all_in_cash_cycle_days(), Some(dec!(-102.2)));
    assert_eq!(float_firm.is_negative_cash_conversion_cycle(), Some(true));
    assert_eq!(float_firm.is_negative_all_in_cash_cycle(), Some(true));

    // Zero COGS software firm: DSO and deferred revenue days defined, DIO/DPO/CCC None.
    let zero_cogs = WorkingCapitalCycle::try_new(WorkingCapitalCycleInput {
        revenue: usd_nn(dec!(365)),
        cost_of_goods_sold: usd_nn(dec!(0)),
        receivables: usd_nn(dec!(30)),
        inventories: usd_nn(dec!(0)),
        trade_payables: usd_nn(dec!(0)),
        deferred_revenue: usd_nn(dec!(120)),
        period_days: 365,
    })
    .unwrap();
    assert_eq!(zero_cogs.dso_days(), Some(dec!(30)));
    assert_eq!(zero_cogs.deferred_revenue_days(), Some(dec!(120)));
    assert_eq!(zero_cogs.dio_days(), None);
    assert_eq!(zero_cogs.dpo_days(), None);
    assert_eq!(zero_cogs.cash_conversion_cycle_days(), None);
    assert_eq!(zero_cogs.is_negative_cash_conversion_cycle(), None);

    // Invalid period_days rejected.
    assert_eq!(
        WorkingCapitalCycle::try_new(WorkingCapitalCycleInput {
            revenue: usd_nn(dec!(100)),
            cost_of_goods_sold: usd_nn(dec!(50)),
            receivables: usd_nn(dec!(10)),
            inventories: usd_nn(dec!(10)),
            trade_payables: usd_nn(dec!(10)),
            deferred_revenue: usd_nn(dec!(0)),
            period_days: 0,
        }),
        Err(InvalidWorkingCapitalCycle::InvalidPeriodDays {
            days: 0,
            max: MAX_WORKING_CAPITAL_CYCLE_DAYS,
        })
    );
}

#[test]
fn operating_breakeven_covers_all_four_statuses_and_exact_identities() {
    // Above breakeven: Rev 1000, Var 600 -> CM 400 (40%), FixedCash 200, DA 40, Fin 40.
    // EBIT = 160, PreTax = 120, BE_EBIT = 240/0.4 = 600, BE_EBITDA = 500, BE_Fin = 700.
    // MOS = 160/400 = 0.4, FinMOS = 120/400 = 0.3, DOL = 400/160 = 2.5.
    let above = OperatingBreakevenAnalysis::try_new(OperatingBreakevenInput {
        revenue: usd_nn(dec!(1000)),
        variable_operating_costs: usd_nn(dec!(600)),
        fixed_cash_operating_costs: usd_nn(dec!(200)),
        depreciation_and_amortization: usd_nn(dec!(40)),
        fixed_financing_charges: usd_nn(dec!(40)),
    })
    .unwrap();
    assert_eq!(above.status(), OperatingBreakevenStatus::AboveBreakeven);
    assert_eq!(above.contribution_margin(), usd(dec!(400)));
    assert_eq!(above.contribution_margin_ratio(), Some(dec!(0.4)));
    assert_eq!(above.operating_ebitda(), usd(dec!(200)));
    assert_eq!(above.operating_ebit(), usd(dec!(160)));
    assert_eq!(above.pre_tax_after_financing(), usd(dec!(120)));
    assert_eq!(above.ebit_breakeven_revenue(), Some(usd_nn(dec!(600))));
    assert_eq!(
        above.cash_ebitda_breakeven_revenue(),
        Some(usd_nn(dec!(500)))
    );
    assert_eq!(above.financing_breakeven_revenue(), Some(usd_nn(dec!(700))));
    assert_eq!(above.revenue_margin_of_safety(), Some(dec!(0.4)));
    assert_eq!(above.financing_revenue_margin_of_safety(), Some(dec!(0.3)));
    assert_eq!(above.degree_of_operating_leverage(), Some(dec!(2.5)));

    // At breakeven: EBIT == 0 -> MOS == 0, DOL == None.
    let at = OperatingBreakevenAnalysis::try_new(OperatingBreakevenInput {
        revenue: usd_nn(dec!(600)),
        variable_operating_costs: usd_nn(dec!(360)),
        fixed_cash_operating_costs: usd_nn(dec!(200)),
        depreciation_and_amortization: usd_nn(dec!(40)),
        fixed_financing_charges: usd_nn(dec!(20)),
    })
    .unwrap();
    assert_eq!(at.status(), OperatingBreakevenStatus::AtBreakeven);
    assert_eq!(at.revenue_margin_of_safety(), Some(dec!(0)));
    assert_eq!(at.degree_of_operating_leverage(), None);

    // Below breakeven: positive CM but EBIT < 0 -> negative MOS, DOL == None.
    let below = OperatingBreakevenAnalysis::try_new(OperatingBreakevenInput {
        revenue: usd_nn(dec!(500)),
        variable_operating_costs: usd_nn(dec!(300)),
        fixed_cash_operating_costs: usd_nn(dec!(200)),
        depreciation_and_amortization: usd_nn(dec!(40)),
        fixed_financing_charges: usd_nn(dec!(20)),
    })
    .unwrap();
    assert_eq!(below.status(), OperatingBreakevenStatus::BelowBreakeven);
    assert_eq!(below.operating_ebit(), usd(dec!(-40)));
    assert_eq!(below.revenue_margin_of_safety(), Some(dec!(-0.2)));
    assert_eq!(below.degree_of_operating_leverage(), None);

    // Negative contribution margin -> breakeven is None.
    let neg_cm = OperatingBreakevenAnalysis::try_new(OperatingBreakevenInput {
        revenue: usd_nn(dec!(500)),
        variable_operating_costs: usd_nn(dec!(550)),
        fixed_cash_operating_costs: usd_nn(dec!(100)),
        depreciation_and_amortization: usd_nn(dec!(20)),
        fixed_financing_charges: usd_nn(dec!(10)),
    })
    .unwrap();
    assert_eq!(
        neg_cm.status(),
        OperatingBreakevenStatus::NonPositiveContributionMargin
    );
    assert_eq!(neg_cm.ebit_breakeven_revenue(), None);
    assert_eq!(neg_cm.revenue_margin_of_safety(), None);
    assert_eq!(neg_cm.degree_of_operating_leverage(), None);
}

proptest! {
    #[test]
    fn breakeven_dol_mos_and_ordering_invariants_hold(
        revenue in 100i64..100_000,
        var_pct in 1i64..95,
        fixed_cash in 0i64..20_000,
        da in 0i64..10_000,
        financing in 0i64..10_000,
    ) {
        let rev = Decimal::from(revenue);
        let var = (rev * Decimal::from(var_pct) / dec!(100)).round_dp(2);
        let input = OperatingBreakevenInput {
            revenue: usd_nn(rev),
            variable_operating_costs: usd_nn(var),
            fixed_cash_operating_costs: usd_nn(Decimal::from(fixed_cash)),
            depreciation_and_amortization: usd_nn(Decimal::from(da)),
            fixed_financing_charges: usd_nn(Decimal::from(financing)),
        };
        let analysis = OperatingBreakevenAnalysis::try_new(input).unwrap();
        let ebitda_be = analysis.cash_ebitda_breakeven_revenue().unwrap().amount();
        let ebit_be = analysis.ebit_breakeven_revenue().unwrap().amount();
        let fin_be = analysis.financing_breakeven_revenue().unwrap().amount();

        prop_assert!(ebitda_be <= ebit_be);
        prop_assert!(ebit_be <= fin_be);

        if analysis.status() == OperatingBreakevenStatus::AboveBreakeven {
            let mos = analysis.revenue_margin_of_safety().unwrap();
            let dol = analysis.degree_of_operating_leverage().unwrap();
            prop_assert!(mos > Decimal::ZERO && mos <= Decimal::ONE);
            prop_assert!(dol >= Decimal::ONE);
            let product = (mos * dol - Decimal::ONE).abs();
            prop_assert!(product <= dec!(0.00000000000000000001));
        }
    }

    #[test]
    fn debt_ladder_bucket_and_seniority_partitions_always_equal_total(
        principals in prop::collection::vec(1i64..10_000, 0..16),
        years in prop::collection::vec(2024u16..2034, 16..=16),
        months in prop::collection::vec(1u8..=12, 16..=16),
        days in prop::collection::vec(1u8..=28, 16..=16),
        seniority_idx in prop::collection::vec(0u8..3, 16..=16),
        is_floating in prop::collection::vec(any::<bool>(), 16..=16),
    ) {
        let as_of = date(2025, 1, 1);
        let tranches: Vec<DebtTranche> = principals
            .iter()
            .enumerate()
            .map(|(i, &p)| {
                let maturity = date(years[i], months[i], days[i]);
                let seniority = match seniority_idx[i] {
                    0 => DebtSeniority::Secured,
                    1 => DebtSeniority::SeniorUnsecured,
                    _ => DebtSeniority::Subordinated,
                };
                let rate_type = if is_floating[i] {
                    DebtRateType::try_floating(dec!(0.03), dec!(0.01)).unwrap()
                } else {
                    DebtRateType::try_fixed(dec!(0.05)).unwrap()
                };
                DebtTranche::try_new(
                    label(&format!("T-{i}")),
                    usd_nn(Decimal::from(p)),
                    maturity,
                    seniority,
                    rate_type,
                )
                .unwrap()
            })
            .collect();

        let ladder = DebtMaturityLadder::try_new(as_of, Currency::USD, tranches).unwrap();
        let bucket_sum = ladder.past_due_principal().amount()
            + ladder.maturing_within_1y_principal().amount()
            + ladder.maturing_1y_to_3y_principal().amount()
            + ladder.maturing_3y_to_5y_principal().amount()
            + ladder.maturing_beyond_5y_principal().amount();
        prop_assert_eq!(bucket_sum, ladder.total_principal().amount());

        let seniority_sum = ladder.secured_principal().amount()
            + ladder.senior_unsecured_principal().amount()
            + ladder.subordinated_principal().amount();
        prop_assert_eq!(seniority_sum, ladder.total_principal().amount());

        let rate_sum = ladder.fixed_rate_principal().amount()
            + ladder.floating_rate_principal().amount();
        prop_assert_eq!(rate_sum, ladder.total_principal().amount());
    }
}
