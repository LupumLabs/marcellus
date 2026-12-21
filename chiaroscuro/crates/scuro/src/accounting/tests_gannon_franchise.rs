use proptest::prelude::*;
use rust_decimal::Decimal;

use crate::{
    AnnualRevenueResilienceObservation, CivilDate, Currency, CustomerConcentrationInput,
    CustomerConcentrationProfile, CustomerGrowthSpendDisposition, CustomerLabel,
    CustomerRetentionEconomics, CustomerRetentionInput, EconomicPeriod,
    InvalidCustomerConcentration, InvalidCustomerLabel, InvalidCustomerRetention,
    InvalidRevenueDrawdownProfile, MAX_CUSTOMER_LABEL_LEN, MAX_MAJOR_CUSTOMERS,
    MAX_RESILIENCE_YEARS, MIN_RESILIENCE_YEARS, MajorCustomerShare, Money, MoneyError, Month,
    NonNegativeMoney, RevenueDrawdownProfile,
};

macro_rules! dec {
    ($lit:expr) => {
        Decimal::from_str_exact(&stringify!($lit).replace(' ', "")).expect("valid decimal")
    };
}

fn usd(amount: Decimal) -> Money {
    Money::new(amount, Currency::USD)
}

fn usd_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::new(amount, Currency::USD).unwrap()
}

fn eur_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::new(amount, Currency::EUR).unwrap()
}

fn date(y: u16, m: u8, d: u8) -> CivilDate {
    CivilDate::new(y, Month::new(m).unwrap(), d).unwrap()
}

fn fy(y: u16) -> EconomicPeriod {
    EconomicPeriod::new(date(y, 1, 1), date(y, 12, 31)).unwrap()
}

#[test]
fn retention_economics_reveals_hidden_growth_opex_and_harvesting_shortfall() {
    // High-retention franchise (r = 0.90 -> 10yr life, 2% same-customer expansion -> NDR = 0.918).
    // Opening recurring revenue = 1000 -> replacement required = 100.
    // Firm adds 250 gross new revenue spending 125 CAC ($0.50 per $1 new rev).
    // Maintenance CAC = 50, Growth CAC = 75.
    // Reported EBIT = 125 -> Pre-CAC EBIT = 250 (25% on 1000 rev), Steady-State EBIT = 200 (20%)!
    // CAC payback = 0.50 / 0.25 = 2.0 years; Undiscounted LTV/CAC = (0.25 * 10) / 0.50 = 5.0x.
    let growing = CustomerRetentionEconomics::try_new(CustomerRetentionInput {
        period: fy(2024),
        annual_customer_retention_rate: dec!(0.90),
        same_customer_expansion_rate: dec!(0.02),
        opening_recurring_revenue: usd_nn(dec!(1000)),
        period_revenue: usd_nn(dec!(1000)),
        gross_new_revenue_added: usd_nn(dec!(250)),
        reported_operating_income: usd(dec!(125)),
        total_customer_acquisition_spend: usd_nn(dec!(125)),
    })
    .unwrap();

    assert_eq!(growing.annual_churn_rate(), dec!(0.1));
    assert_eq!(growing.implied_average_customer_life_years(), dec!(10));
    assert_eq!(growing.net_dollar_retention(), dec!(0.918));
    assert_eq!(growing.replacement_revenue_required(), usd_nn(dec!(100)));
    assert_eq!(growing.reported_operating_margin(), dec!(0.125));
    assert_eq!(growing.pre_acquisition_operating_income(), usd(dec!(250)));
    assert_eq!(growing.pre_acquisition_operating_margin(), dec!(0.25));
    assert_eq!(growing.cac_per_new_revenue_dollar(), Some(dec!(0.5)));
    assert_eq!(growing.cac_payback_years(), Some(dec!(2)));
    assert_eq!(growing.undiscounted_ltv_to_cac(), Some(dec!(5)));
    assert_eq!(
        growing.growth_spend_disposition(),
        CustomerGrowthSpendDisposition::GrowingCustomerBase {
            maintenance_acquisition_spend: usd_nn(dec!(50)),
            growth_acquisition_spend: usd_nn(dec!(75)),
        }
    );
    assert_eq!(
        growing.steady_state_operating_income(),
        Some(usd(dec!(200)))
    );
    assert_eq!(growing.steady_state_operating_margin(), Some(dec!(0.2)));

    // Reverse warning (harvesting customer base): firm only replaces 40 of 100 churned revenue
    // at the same $0.50 CAC (spending 20 instead of 50), inflating reported EBIT from 200 to 230.
    // Steady-state zero-growth EBIT deducts the 30 replacement shortfall -> 200!
    let harvesting = CustomerRetentionEconomics::try_new(CustomerRetentionInput {
        period: fy(2024),
        annual_customer_retention_rate: dec!(0.90),
        same_customer_expansion_rate: dec!(0),
        opening_recurring_revenue: usd_nn(dec!(1000)),
        period_revenue: usd_nn(dec!(1000)),
        gross_new_revenue_added: usd_nn(dec!(40)),
        reported_operating_income: usd(dec!(230)),
        total_customer_acquisition_spend: usd_nn(dec!(20)),
    })
    .unwrap();
    assert_eq!(
        harvesting.growth_spend_disposition(),
        CustomerGrowthSpendDisposition::HarvestingCustomerBase {
            actual_acquisition_spend: usd_nn(dec!(20)),
            replacement_shortfall_spend: usd_nn(dec!(30)),
        }
    );
    assert_eq!(
        harvesting.steady_state_operating_income(),
        Some(usd(dec!(200)))
    );

    // Exact maintenance and zero-new-acquisition boundary cases.
    let maintaining = CustomerRetentionEconomics::try_new(CustomerRetentionInput {
        period: fy(2024),
        annual_customer_retention_rate: dec!(0.90),
        same_customer_expansion_rate: dec!(0),
        opening_recurring_revenue: usd_nn(dec!(1000)),
        period_revenue: usd_nn(dec!(1000)),
        gross_new_revenue_added: usd_nn(dec!(100)),
        reported_operating_income: usd(dec!(200)),
        total_customer_acquisition_spend: usd_nn(dec!(50)),
    })
    .unwrap();
    assert_eq!(
        maintaining.growth_spend_disposition(),
        CustomerGrowthSpendDisposition::MaintainingCustomerBase {
            maintenance_acquisition_spend: usd_nn(dec!(50)),
        }
    );
    assert_eq!(
        maintaining.steady_state_operating_income(),
        Some(usd(dec!(200)))
    );

    let no_new = CustomerRetentionEconomics::try_new(CustomerRetentionInput {
        period: fy(2024),
        annual_customer_retention_rate: dec!(0.90),
        same_customer_expansion_rate: dec!(0),
        opening_recurring_revenue: usd_nn(dec!(1000)),
        period_revenue: usd_nn(dec!(1000)),
        gross_new_revenue_added: usd_nn(dec!(0)),
        reported_operating_income: usd(dec!(250)),
        total_customer_acquisition_spend: usd_nn(dec!(0)),
    })
    .unwrap();
    assert_eq!(
        no_new.growth_spend_disposition(),
        CustomerGrowthSpendDisposition::NoNewCustomerAcquisitions
    );
    assert_eq!(no_new.steady_state_operating_income(), None);
    assert_eq!(no_new.cac_payback_years(), None);
    assert_eq!(no_new.undiscounted_ltv_to_cac(), None);
}

#[test]
fn retention_economics_rejects_invalid_bounds_non_annual_periods_and_lossy_serde() {
    let q1 = EconomicPeriod::new(date(2024, 1, 1), date(2024, 3, 31)).unwrap();
    let base = CustomerRetentionInput {
        period: fy(2024),
        annual_customer_retention_rate: dec!(0.90),
        same_customer_expansion_rate: dec!(0.05),
        opening_recurring_revenue: usd_nn(dec!(1000)),
        period_revenue: usd_nn(dec!(1000)),
        gross_new_revenue_added: usd_nn(dec!(200)),
        reported_operating_income: usd(dec!(150)),
        total_customer_acquisition_spend: usd_nn(dec!(50)),
    };

    assert!(matches!(
        CustomerRetentionEconomics::try_new(CustomerRetentionInput { period: q1, ..base }),
        Err(InvalidCustomerRetention::NonAnnualPeriod { .. })
    ));
    assert_eq!(
        CustomerRetentionEconomics::try_new(CustomerRetentionInput {
            annual_customer_retention_rate: dec!(1),
            ..base
        }),
        Err(InvalidCustomerRetention::RetentionRateOutOfRange)
    );
    assert_eq!(
        CustomerRetentionEconomics::try_new(CustomerRetentionInput {
            same_customer_expansion_rate: dec!(-1.01),
            ..base
        }),
        Err(InvalidCustomerRetention::ExpansionRateOutOfRange)
    );
    assert_eq!(
        CustomerRetentionEconomics::try_new(CustomerRetentionInput {
            opening_recurring_revenue: usd_nn(dec!(0)),
            ..base
        }),
        Err(InvalidCustomerRetention::NonPositiveOpeningRecurringRevenue)
    );
    assert!(matches!(
        CustomerRetentionEconomics::try_new(CustomerRetentionInput {
            period_revenue: eur_nn(dec!(1000)),
            ..base
        }),
        Err(InvalidCustomerRetention::Money(
            MoneyError::CurrencyMismatch(_)
        ))
    ));

    // Exact-or-error monetary contract: repeating 1/3 split and half-unit 1e-28 split
    // fail closed with MoneyError::Inexact instead of silently rounding components to zero.
    assert_eq!(
        CustomerRetentionEconomics::try_new(CustomerRetentionInput {
            gross_new_revenue_added: usd_nn(dec!(300)),
            total_customer_acquisition_spend: usd_nn(dec!(100)),
            ..base
        }),
        Err(InvalidCustomerRetention::Money(MoneyError::Inexact {
            currency: Currency::USD,
        }))
    );
    let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").unwrap();
    assert_eq!(
        CustomerRetentionEconomics::try_new(CustomerRetentionInput {
            period: fy(2024),
            annual_customer_retention_rate: dec!(0.5),
            same_customer_expansion_rate: dec!(0),
            opening_recurring_revenue: usd_nn(dec!(1)),
            period_revenue: usd_nn(dec!(1)),
            gross_new_revenue_added: usd_nn(dec!(1)),
            reported_operating_income: usd(dec!(0)),
            total_customer_acquisition_spend: usd_nn(tiny),
        }),
        Err(InvalidCustomerRetention::Money(MoneyError::Inexact {
            currency: Currency::USD,
        }))
    );
    // Differing-scale monetary addition (10 + 1e-28) also fails closed as Inexact.
    assert_eq!(
        CustomerRetentionEconomics::try_new(CustomerRetentionInput {
            reported_operating_income: usd(dec!(10)),
            total_customer_acquisition_spend: usd_nn(tiny),
            ..base
        }),
        Err(InvalidCustomerRetention::Money(MoneyError::Inexact {
            currency: Currency::USD,
        }))
    );

    // Bounded exact-decimal serde round-trip and over-precision monetary rejection.
    let json = serde_json::to_string(&base).unwrap();
    assert_eq!(
        serde_json::from_str::<CustomerRetentionInput>(&json).unwrap(),
        base
    );
    let mut bad_rate: serde_json::Value = serde_json::from_str(&json).unwrap();
    bad_rate["annual_customer_retention_rate"] = serde_json::json!("0.9e0");
    assert!(serde_json::from_value::<CustomerRetentionInput>(bad_rate).is_err());
    let mut lossy_money: serde_json::Value = serde_json::from_str(&json).unwrap();
    lossy_money["gross_new_revenue_added"]["amount"] =
        serde_json::json!("0.00000000000000000000000000001");
    assert!(serde_json::from_value::<CustomerRetentionInput>(lossy_money).is_err());
}

#[test]
fn customer_concentration_exposes_operating_leverage_ebit_fragility() {
    // Revenue = 1000, Variable Cost Ratio = 0.50 (Contribution Margin = 50%),
    // Reported EBIT = 125 (12.5% margin -> Fixed Costs = 375).
    // Customer A = 20% of revenue -> CM = 100 -> 80% of EBIT! Post-loss EBIT = 25 (survives).
    // Customer B = 15% of revenue -> Combined = 35% -> CM = 175 -> Post-all-loss EBIT = -50 (loss!).
    // Breakeven revenue loss = 125 / 500 = 25%.
    // HHI lower bound = 0.20^2 + 0.15^2 = 0.04 + 0.0225 = 0.0625.
    let profile = CustomerConcentrationProfile::try_new(&CustomerConcentrationInput {
        period_revenue: usd_nn(dec!(1000)),
        reported_operating_income: usd(dec!(125)),
        variable_cost_ratio: dec!(0.50),
        major_customers: vec![
            MajorCustomerShare::try_new(CustomerLabel::try_new("Customer B").unwrap(), dec!(0.15))
                .unwrap(),
            MajorCustomerShare::try_new(CustomerLabel::try_new("Customer A").unwrap(), dec!(0.20))
                .unwrap(),
        ],
    })
    .unwrap();

    assert_eq!(profile.disclosed_customer_count(), 2);
    assert_eq!(profile.disclosed_major_revenue_share(), dec!(0.35));
    assert_eq!(profile.largest_customer_label().as_str(), "Customer A");
    assert_eq!(profile.largest_customer_share(), dec!(0.2));
    assert_eq!(profile.disclosed_hhi_lower_bound(), dec!(0.0625));
    assert_eq!(profile.contribution_margin_ratio(), dec!(0.5));
    assert_eq!(
        profile.largest_customer_contribution_margin(),
        usd_nn(dec!(100))
    );
    assert_eq!(profile.ebit_after_largest_customer_loss(), usd(dec!(25)));
    assert_eq!(
        profile.ebit_after_all_major_customers_loss(),
        usd(dec!(-50))
    );
    assert_eq!(
        profile.largest_customer_ebit_impact_fraction(),
        Some(dec!(0.8))
    );
    assert_eq!(
        profile.revenue_loss_fraction_to_ebit_breakeven(),
        Some(dec!(0.25))
    );
    assert!(profile.survives_largest_customer_loss());
    assert!(!profile.survives_all_major_customers_loss());
}

#[test]
fn customer_concentration_validates_labels_shares_bounds_and_streaming_serde() {
    assert_eq!(CustomerLabel::try_new(""), Err(InvalidCustomerLabel::Empty));
    assert_eq!(
        CustomerLabel::try_new(" leading"),
        Err(InvalidCustomerLabel::InvalidCharacter)
    );
    assert_eq!(
        CustomerLabel::try_new("x".repeat(MAX_CUSTOMER_LABEL_LEN + 1)),
        Err(InvalidCustomerLabel::TooLong {
            limit: MAX_CUSTOMER_LABEL_LEN,
        })
    );
    assert_eq!(
        MajorCustomerShare::try_new(CustomerLabel::try_new("A").unwrap(), dec!(0)),
        Err(InvalidCustomerConcentration::ShareOutOfRange)
    );
    assert_eq!(
        MajorCustomerShare::try_new(CustomerLabel::try_new("A").unwrap(), dec!(1.01)),
        Err(InvalidCustomerConcentration::ShareOutOfRange)
    );

    let dup_a =
        MajorCustomerShare::try_new(CustomerLabel::try_new("A").unwrap(), dec!(0.30)).unwrap();
    assert_eq!(
        CustomerConcentrationProfile::try_new(&CustomerConcentrationInput {
            period_revenue: usd_nn(dec!(100)),
            reported_operating_income: usd(dec!(10)),
            variable_cost_ratio: dec!(0.5),
            major_customers: vec![dup_a.clone(), dup_a],
        }),
        Err(InvalidCustomerConcentration::DuplicateCustomer {
            label: CustomerLabel::try_new("A").unwrap(),
        })
    );

    let sum_gt_1 = vec![
        MajorCustomerShare::try_new(CustomerLabel::try_new("A").unwrap(), dec!(0.6)).unwrap(),
        MajorCustomerShare::try_new(CustomerLabel::try_new("B").unwrap(), dec!(0.5)).unwrap(),
    ];
    assert_eq!(
        CustomerConcentrationProfile::try_new(&CustomerConcentrationInput {
            period_revenue: usd_nn(dec!(100)),
            reported_operating_income: usd(dec!(10)),
            variable_cost_ratio: dec!(0.5),
            major_customers: sum_gt_1,
        }),
        Err(InvalidCustomerConcentration::TotalShareExceedsOne)
    );

    // Exact-or-error half-unit 1e-28 and differing-scale regressions on concentration.
    let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").unwrap();
    assert_eq!(
        CustomerConcentrationProfile::try_new(&CustomerConcentrationInput {
            period_revenue: usd_nn(tiny),
            reported_operating_income: usd(tiny),
            variable_cost_ratio: dec!(0),
            major_customers: vec![
                MajorCustomerShare::try_new(CustomerLabel::try_new("Half").unwrap(), dec!(0.5))
                    .unwrap(),
            ],
        }),
        Err(InvalidCustomerConcentration::Money(MoneyError::Inexact {
            currency: Currency::USD,
        }))
    );

    // Over-precision monetary JSON is rejected on CustomerConcentrationInput.
    let lossy_conc_json = serde_json::json!({
        "period_revenue": { "amount": "0.00000000000000000000000000001", "currency": "USD" },
        "reported_operating_income": { "amount": "10", "currency": "USD" },
        "variable_cost_ratio": "0.5",
        "major_customers": [{ "label": "C1", "revenue_share": "0.2" }],
    });
    assert!(serde_json::from_value::<CustomerConcentrationInput>(lossy_conc_json).is_err());

    // Streaming SeqAccess bound rejects > MAX_MAJOR_CUSTOMERS during JSON deserialization.
    let too_many_json = serde_json::json!({
        "period_revenue": { "amount": "1000", "currency": "USD" },
        "reported_operating_income": { "amount": "100", "currency": "USD" },
        "variable_cost_ratio": "0.5",
        "major_customers": (0..=MAX_MAJOR_CUSTOMERS)
            .map(|i| serde_json::json!({ "label": format!("C{i}"), "revenue_share": "0.01" }))
            .collect::<Vec<_>>(),
    });
    assert!(serde_json::from_value::<CustomerConcentrationInput>(too_many_json).is_err());
}

#[test]
fn revenue_drawdown_profile_tracks_peak_to_trough_and_streaks() {
    let obs = [
        AnnualRevenueResilienceObservation {
            period: fy(2019),
            revenue: usd_nn(dec!(100)),
            operating_income: usd(dec!(15)),
        },
        AnnualRevenueResilienceObservation {
            period: fy(2020),
            revenue: usd_nn(dec!(120)), // Peak 120
            operating_income: usd(dec!(20)),
        },
        AnnualRevenueResilienceObservation {
            period: fy(2021),
            revenue: usd_nn(dec!(90)), // -25% drawdown from 120
            operating_income: usd(dec!(-5)),
        },
        AnnualRevenueResilienceObservation {
            period: fy(2022),
            revenue: usd_nn(dec!(110)),
            operating_income: usd(dec!(12)),
        },
        AnnualRevenueResilienceObservation {
            period: fy(2023),
            revenue: usd_nn(dec!(140)),
            operating_income: usd(dec!(25)),
        },
        AnnualRevenueResilienceObservation {
            period: fy(2024),
            revenue: usd_nn(dec!(150)),
            operating_income: usd(dec!(30)),
        },
    ];
    let prof = RevenueDrawdownProfile::try_new(&obs).unwrap();
    assert_eq!(prof.years_observed(), 6);
    assert_eq!(prof.max_peak_to_trough_revenue_drawdown(), dec!(-0.25));
    assert_eq!(prof.drawdown_peak_period(), Some(fy(2020)));
    assert_eq!(prof.drawdown_trough_period(), Some(fy(2021)));
    assert_eq!(prof.operating_profitable_years(), 5);
    assert_eq!(prof.max_consecutive_operating_profit_streak(), 3);
    assert!(!prof.unbroken_operating_profitability());
    assert_eq!(prof.revenue_growth_years(), 4);
    assert_eq!(prof.max_consecutive_revenue_growth_streak(), 3);

    // Validation boundaries: too few, too many, non-contiguous.
    assert_eq!(
        RevenueDrawdownProfile::try_new(&obs[..1]),
        Err(InvalidRevenueDrawdownProfile::TooFewPeriods {
            minimum: MIN_RESILIENCE_YEARS,
        })
    );
    let gapped = [obs[0], obs[2]];
    assert!(matches!(
        RevenueDrawdownProfile::try_new(&gapped),
        Err(InvalidRevenueDrawdownProfile::NonContiguousPeriods { .. })
    ));
    let too_many: Vec<_> = (0..=MAX_RESILIENCE_YEARS)
        .map(|i| AnnualRevenueResilienceObservation {
            period: fy(2000 + u16::try_from(i).unwrap()),
            revenue: usd_nn(dec!(100)),
            operating_income: usd(dec!(10)),
        })
        .collect();
    assert_eq!(
        RevenueDrawdownProfile::try_new(&too_many),
        Err(InvalidRevenueDrawdownProfile::TooManyPeriods {
            limit: MAX_RESILIENCE_YEARS,
        })
    );

    // Over-precision monetary JSON is rejected on AnnualRevenueResilienceObservation.
    let lossy_obs_json = serde_json::json!({
        "period": { "start": "2024-01-01", "end": "2024-12-31" },
        "revenue": { "amount": "100.00000000000000000000000000001", "currency": "USD" },
        "operating_income": { "amount": "10", "currency": "USD" },
    });
    assert!(serde_json::from_value::<AnnualRevenueResilienceObservation>(lossy_obs_json).is_err());
}

proptest! {
    #[test]
    fn prop_retention_steady_state_ebit_is_exact_and_monotone(
        retention_pct in 50u32..=98,
        gross_new in prop_oneof![
            Just(10u32), Just(20), Just(25), Just(40), Just(50),
            Just(80), Just(100), Just(125), Just(200), Just(250), Just(400), Just(500)
        ],
        total_cac in 1u32..=300,
        reported_ebit in -200i32..=500,
    ) {
        let retention = Decimal::new(i64::from(retention_pct), 2);
        let opening_rev = dec!(1000);
        let replacement = opening_rev * (Decimal::ONE - retention);
        let res = CustomerRetentionEconomics::try_new(CustomerRetentionInput {
            period: fy(2024),
            annual_customer_retention_rate: retention,
            same_customer_expansion_rate: dec!(0),
            opening_recurring_revenue: usd_nn(opening_rev),
            period_revenue: usd_nn(opening_rev),
            gross_new_revenue_added: usd_nn(Decimal::from(gross_new)),
            reported_operating_income: usd(Decimal::from(reported_ebit)),
            total_customer_acquisition_spend: usd_nn(Decimal::from(total_cac)),
        }).unwrap();
        let steady = res.steady_state_operating_income().unwrap().amount();
        let rep = Decimal::from(reported_ebit);
        match res.growth_spend_disposition() {
            CustomerGrowthSpendDisposition::GrowingCustomerBase {
                maintenance_acquisition_spend,
                growth_acquisition_spend,
            } => {
                prop_assert!(Decimal::from(gross_new) > replacement);
                prop_assert_eq!(
                    maintenance_acquisition_spend.amount() + growth_acquisition_spend.amount(),
                    Decimal::from(total_cac)
                );
                prop_assert_eq!(rep + growth_acquisition_spend.amount(), steady);
            }
            CustomerGrowthSpendDisposition::MaintainingCustomerBase {
                maintenance_acquisition_spend,
            } => {
                prop_assert_eq!(Decimal::from(gross_new), replacement);
                prop_assert_eq!(maintenance_acquisition_spend.amount(), Decimal::from(total_cac));
                prop_assert_eq!(steady, rep);
            }
            CustomerGrowthSpendDisposition::HarvestingCustomerBase {
                actual_acquisition_spend,
                replacement_shortfall_spend,
            } => {
                prop_assert!(Decimal::from(gross_new) < replacement);
                prop_assert_eq!(actual_acquisition_spend.amount(), Decimal::from(total_cac));
                prop_assert_eq!(rep - replacement_shortfall_spend.amount(), steady);
            }
            CustomerGrowthSpendDisposition::NoNewCustomerAcquisitions => {
                prop_assert!(false, "gross_new is strictly positive");
            }
        }
    }

    #[test]
    fn prop_concentration_hhi_and_ebit_ordering_hold(
        s1_pct in 1u32..=50,
        s2_pct in 1u32..=49,
        var_pct in 0u32..=95,
    ) {
        let s1 = Decimal::new(i64::from(s1_pct), 2);
        let s2 = Decimal::new(i64::from(s2_pct), 2);
        let var = Decimal::new(i64::from(var_pct), 2);
        let p = CustomerConcentrationProfile::try_new(&CustomerConcentrationInput {
            period_revenue: usd_nn(dec!(1000)),
            reported_operating_income: usd(dec!(200)),
            variable_cost_ratio: var,
            major_customers: vec![
                MajorCustomerShare::try_new(CustomerLabel::try_new("C1").unwrap(), s1).unwrap(),
                MajorCustomerShare::try_new(CustomerLabel::try_new("C2").unwrap(), s2).unwrap(),
            ],
        }).unwrap();
        // Losing all major customers is always at least as severe as losing only the largest.
        prop_assert!(
            p.ebit_after_all_major_customers_loss().amount()
                <= p.ebit_after_largest_customer_loss().amount()
        );
        prop_assert!(p.ebit_after_largest_customer_loss().amount() <= dec!(200));
        // HHI lower bound <= total_share^2 and >= largest_share^2.
        prop_assert!(p.disclosed_hhi_lower_bound() >= p.largest_customer_share() * p.largest_customer_share());
        prop_assert!(p.disclosed_hhi_lower_bound() <= p.disclosed_major_revenue_share() * p.disclosed_major_revenue_share());
    }
}
