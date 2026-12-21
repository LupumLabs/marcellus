use proptest::prelude::*;
use rust_decimal::Decimal;

use super::*;
use crate::{
    BasicWeightedAverageShares, CivilDate, Currency, EconomicPeriod, Money, MoneyError, Month,
    NonNegativeMoney, ShareQuantity, ShareQuantityArithmeticError,
};

fn civil(year: u16, month: u8, day: u8) -> CivilDate {
    CivilDate::new(year, Month::new(month).unwrap(), day).unwrap()
}

const USD: Currency = Currency::USD;
const EUR: Currency = Currency::EUR;

fn usd(amount: i64) -> Money {
    Money::new(Decimal::from(amount), USD)
}

fn non_negative_usd(amount: i64) -> NonNegativeMoney {
    NonNegativeMoney::try_from(usd(amount)).unwrap()
}

enum Inventory {}

fn inventory(amount: i64) -> NonNegativeMonetaryStock<Inventory> {
    NonNegativeMonetaryStock::new(non_negative_usd(amount))
}

#[test]
fn balance_sheet_derives_assets_and_rejects_mixed_currency() {
    let equation = BalanceSheetEquation::try_new(usd(60), usd(40)).unwrap();
    assert_eq!(equation.assets(), usd(100));
    assert!(matches!(
        BalanceSheetEquation::try_new(usd(60), Money::new(Decimal::from(40), EUR)),
        Err(MoneyError::CurrencyMismatch(_))
    ));
}

#[test]
fn cash_bridge_derives_a_non_negative_ending_stock() {
    let bridge = CashBridge::try_new(
        non_negative_usd(100),
        usd(40),
        usd(-25),
        usd(-10),
        usd(2),
        usd(-1),
    )
    .unwrap();
    assert_eq!(bridge.ending_cash(), non_negative_usd(106));
}

#[test]
fn cash_bridge_rejects_a_negative_ending_stock() {
    assert_eq!(
        CashBridge::try_new(non_negative_usd(1), usd(-2), usd(0), usd(0), usd(0), usd(0),),
        Err(InvalidCashBridge::NegativeEndingCash { currency: USD })
    );
}

#[test]
fn bridges_preserve_movement_currency_mismatch() {
    let eur = Money::new(Decimal::ONE, EUR);
    assert!(matches!(
        CashBridge::try_new(non_negative_usd(1), eur, usd(0), usd(0), usd(0), usd(0),),
        Err(InvalidCashBridge::Arithmetic(MoneyError::CurrencyMismatch(
            _
        )))
    ));
    assert!(matches!(
        EquityBridge::try_new(usd(1), eur, usd(0), usd(0), usd(0), usd(0)),
        Err(MoneyError::CurrencyMismatch(_))
    ));
}

#[test]
fn wide_cash_sum_allows_cancelling_intermediate_overflow() {
    let maximum = Money::new(Decimal::MAX, USD);
    let bridge = CashBridge::try_new(
        NonNegativeMoney::try_from(maximum).unwrap(),
        maximum,
        -maximum,
        Money::zero(USD),
        Money::zero(USD),
        Money::zero(USD),
    )
    .unwrap();
    assert_eq!(bridge.ending_cash().money(), maximum);
}

#[test]
fn equity_bridge_preserves_signed_equity() {
    let bridge =
        EquityBridge::try_new(usd(-20), usd(5), usd(-2), usd(10), usd(0), usd(-1)).unwrap();
    assert_eq!(bridge.ending_equity(), usd(-8));
}

#[test]
fn nominal_stock_roll_forward_derives_a_non_negative_ending() {
    let movement = NetMonetaryStockMovement::<Inventory>::new(usd(-25));
    let roll_forward = MonetaryStockRollForward::try_new(inventory(100), movement).unwrap();

    assert_eq!(roll_forward.beginning(), inventory(100));
    assert_eq!(roll_forward.net_movement(), movement);
    assert_eq!(roll_forward.ending(), inventory(75));
    assert_eq!(
        serde_json::to_value(roll_forward).unwrap(),
        serde_json::json!({
            "beginning": { "amount": "100", "currency": "USD" },
            "net_movement": { "amount": "-25", "currency": "USD" },
            "ending": { "amount": "75", "currency": "USD" }
        })
    );
}

#[test]
fn nominal_stock_roll_forward_rejects_floor_and_currency_violations() {
    assert_eq!(
        MonetaryStockRollForward::try_new(
            inventory(10),
            NetMonetaryStockMovement::<Inventory>::new(usd(-11)),
        ),
        Err(InvalidMonetaryStockRollForward::NegativeEndingStock { currency: USD })
    );
    assert!(matches!(
        MonetaryStockRollForward::try_new(
            inventory(10),
            NetMonetaryStockMovement::<Inventory>::new(Money::new(Decimal::ONE, EUR)),
        ),
        Err(InvalidMonetaryStockRollForward::Arithmetic(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
}

proptest! {
    #[test]
    fn balance_sheet_law_holds_by_construction(
        liabilities in any::<i64>(),
        equity in any::<i64>(),
    ) {
        let equation = BalanceSheetEquation::try_new(usd(liabilities), usd(equity)).unwrap();
        prop_assert_eq!(
            equation.assets(),
            equation.liabilities().checked_add(equation.equity()).unwrap()
        );
    }

    #[test]
    fn cash_bridge_law_holds_for_admitted_values(
        beginning in 0i64..=1_000_000,
        operating in -100_000i64..=100_000,
        investing in -100_000i64..=100_000,
        financing in -100_000i64..=100_000,
        translation in -100_000i64..=100_000,
        other in -100_000i64..=100_000,
    ) {
        let inputs = [operating, investing, financing, translation, other];
        let expected = i128::from(beginning) + inputs.iter().copied().map(i128::from).sum::<i128>();
        let result = CashBridge::try_new(
            non_negative_usd(beginning),
            usd(operating),
            usd(investing),
            usd(financing),
            usd(translation),
            usd(other),
        );
        if expected < 0 {
            prop_assert_eq!(
                result,
                Err(InvalidCashBridge::NegativeEndingCash { currency: USD })
            );
        } else {
            let bridge = result.unwrap();
            prop_assert_eq!(bridge.ending_cash().amount(), Decimal::from_i128_with_scale(expected, 0));
        }
    }

    #[test]
    fn monetary_stock_roll_forward_law_holds_for_admitted_values(
        beginning in 0i64..=1_000_000,
        movement in -1_000_000i64..=1_000_000,
    ) {
        let expected = i128::from(beginning) + i128::from(movement);
        let result = MonetaryStockRollForward::try_new(
            inventory(beginning),
            NetMonetaryStockMovement::<Inventory>::new(usd(movement)),
        );
        if expected < 0 {
            prop_assert_eq!(
                result,
                Err(InvalidMonetaryStockRollForward::NegativeEndingStock {
                    currency: USD
                })
            );
        } else {
            prop_assert_eq!(
                result.unwrap().ending().value().amount(),
                Decimal::from_i128_with_scale(expected, 0)
            );
        }
    }

    #[test]
    fn equity_bridge_law_holds_by_construction(
        beginning in any::<i32>(),
        net_income in any::<i32>(),
        other_comprehensive_income in any::<i32>(),
        owner_transactions in any::<i32>(),
        reclassifications in any::<i32>(),
        corrections in any::<i32>(),
    ) {
        let bridge = EquityBridge::try_new(
            usd(i64::from(beginning)),
            usd(i64::from(net_income)),
            usd(i64::from(other_comprehensive_income)),
            usd(i64::from(owner_transactions)),
            usd(i64::from(reclassifications)),
            usd(i64::from(corrections)),
        ).unwrap();
        let expected = i64::from(beginning)
            + i64::from(net_income)
            + i64::from(other_comprehensive_income)
            + i64::from(owner_transactions)
            + i64::from(reclassifications)
            + i64::from(corrections);
        prop_assert_eq!(bridge.ending_equity(), usd(expected));
    }

    #[test]
    fn asset_floors_obey_monotonic_ladder_and_liquidation_bound(
        cash in 0i64..=1_000_000,
        receivables in 0i64..=1_000_000,
        inventories in 0i64..=1_000_000,
        other_current in 0i64..=1_000_000,
        fixed_tangible in 0i64..=1_000_000,
        intangibles in 0i64..=1_000_000,
        trade_cl in 0i64..=1_000_000,
        st_debt in 0i64..=1_000_000,
        ncl in 0i64..=1_000_000,
        prior_eq in 0i64..=1_000_000,
        rec_pct in 0u32..=100,
        inv_pct in 0u32..=100,
        fix_pct in 0u32..=100,
    ) {
        let floors = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
            cash_assets: non_negative_usd(cash),
            receivables: non_negative_usd(receivables),
            inventories: non_negative_usd(inventories),
            other_current_assets: non_negative_usd(other_current),
            net_fixed_and_misc_tangible_assets: non_negative_usd(fixed_tangible),
            intangible_assets: non_negative_usd(intangibles),
            trade_and_accrued_current_liabilities: non_negative_usd(trade_cl),
            short_term_debt: non_negative_usd(st_debt),
            non_current_liabilities: non_negative_usd(ncl),
            prior_equity_claims: non_negative_usd(prior_eq),
        }).unwrap();

        prop_assert!(floors.cash_asset_value().amount() <= floors.net_current_asset_value().amount());
        prop_assert!(floors.net_current_asset_value().amount() <= floors.net_tangible_asset_value().amount());
        prop_assert!(floors.net_tangible_asset_value().amount() <= floors.common_book_equity().amount());
        prop_assert!(floors.quick_working_capital().amount() <= floors.net_working_capital().amount());
        prop_assert!(floors.net_current_asset_value().amount() <= floors.net_working_capital().amount());

        let equation = floors.balance_sheet_equation().unwrap();
        prop_assert_eq!(equation.assets(), floors.total_assets().money());

        let schedule = LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::try_new(Decimal::new(i64::from(rec_pct), 2)).unwrap(),
            inventories: RealizationFactor::try_new(Decimal::new(i64::from(inv_pct), 2)).unwrap(),
            other_current_assets: RealizationFactor::ZERO,
            net_fixed_and_misc_tangible_assets: RealizationFactor::try_new(Decimal::new(i64::from(fix_pct), 2)).unwrap(),
            intangible_assets: RealizationFactor::ZERO,
        };
        let liquidating = floors.estimated_liquidating_value(schedule).unwrap();
        prop_assert!(liquidating.amount() <= floors.common_book_equity().amount());
        prop_assert!(liquidating.amount() >= floors.cash_asset_value().amount());
    }

    #[test]
    fn senior_waterfall_overall_coverage_is_monotonically_non_increasing(
        earnings in 0i64..=10_000_000,
        tier1 in 1i64..=1_000_000,
        tier2 in 0i64..=1_000_000,
        tier3 in 0i64..=1_000_000,
    ) {
        let waterfall = SeniorClaimWaterfall::try_new(
            usd(earnings),
            [
                SeniorClaimTier {
                    kind: SeniorClaimKind::FixedInterest,
                    periodic_charge: non_negative_usd(tier1),
                },
                SeniorClaimTier {
                    kind: SeniorClaimKind::PriorPreferredDividend,
                    periodic_charge: non_negative_usd(tier2),
                },
                SeniorClaimTier {
                    kind: SeniorClaimKind::JuniorPreferredDividend,
                    periodic_charge: non_negative_usd(tier3),
                },
            ],
        ).unwrap();

        let r0 = waterfall.tiers()[0].coverage().ratio().unwrap();
        let r1 = waterfall.tiers()[1].coverage().ratio().unwrap();
        let r2 = waterfall.tiers()[2].coverage().ratio().unwrap();
        prop_assert!(r1.cmp_multiple(r0).is_le());
        prop_assert!(r2.cmp_multiple(r1).is_le());
        prop_assert_eq!(
            waterfall.balance_for_common(),
            waterfall.earnings_before_charges()
                .checked_sub(waterfall.total_prior_charges().money())
                .unwrap()
        );
    }

    #[test]
    fn clean_surplus_identity_reconciles_bypass_charges_exactly(
        start in -100_000i64..=100_000,
        periods in prop::collection::vec(
            (-50_000i64..=50_000, -50_000i64..=50_000, -50_000i64..=50_000, -50_000i64..=50_000, -50_000i64..=50_000),
            1..=8,
        ),
    ) {
        let mut cursor = usd(start);
        let mut bridges = Vec::with_capacity(periods.len());
        for (ni, oci, owner, reclass, corr) in periods {
            let bridge = EquityBridge::try_new(
                cursor,
                usd(ni),
                usd(oci),
                usd(owner),
                usd(reclass),
                usd(corr),
            ).unwrap();
            cursor = bridge.ending_equity();
            bridges.push(bridge);
        }
        let check = CleanSurplusCheck::try_new(bridges).unwrap();
        let bypass_sum = check
            .cumulative_other_comprehensive_income()
            .checked_add(check.cumulative_reclassifications())
            .unwrap()
            .checked_add(check.cumulative_corrections())
            .unwrap();
        prop_assert_eq!(check.bypass_surplus_discrepancy(), bypass_sum);
        prop_assert_eq!(
            check
                .beginning_equity()
                .checked_add(check.balance_sheet_adjusted_earnings())
                .unwrap()
                .checked_add(check.cumulative_owner_transactions())
                .unwrap(),
            check.ending_equity()
        );
    }

    #[test]
    fn fixed_asset_roll_forward_enforces_non_negative_ending_stock(
        beginning in 0i64..=1_000_000,
        capex in 0i64..=500_000,
        depreciation in 0i64..=500_000,
        disposals in 0i64..=500_000,
        impairment in -500_000i64..=500_000,
    ) {
        let expected = i128::from(beginning)
            + i128::from(capex)
            - i128::from(depreciation)
            - i128::from(disposals)
            + i128::from(impairment);
        let result = FixedAssetRollForward::try_new(
            non_negative_usd(beginning),
            non_negative_usd(capex),
            non_negative_usd(depreciation),
            non_negative_usd(disposals),
            usd(impairment),
        );
        if expected < 0 {
            prop_assert_eq!(
                result,
                Err(InvalidFixedAssetRollForward::NegativeEndingFixedAssets { currency: USD })
            );
        } else {
            let rf = result.unwrap();
            prop_assert_eq!(
                rf.ending_net_ppe().amount(),
                Decimal::from_i128_with_scale(expected, 0)
            );
            prop_assert_eq!(
                rf.net_reinvestment().unwrap(),
                usd(capex - depreciation)
            );
        }
    }
}

#[test]
fn otis_company_asset_floors_match_graham_and_dodd_ch42() {
    // Graham & Dodd (1940), Ch. 42, pp. 553-554 (Otis Company, June 29, 1929).
    // Voluntary inventory reserve ($425k) restored to inventories; voluntary
    // equipment reserve ($210k) kept in equity rather than deducted as liability.
    let floors = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: non_negative_usd(1_732_000),
        receivables: non_negative_usd(1_090_000),
        inventories: non_negative_usd(1_648_000 + 425_000),
        other_current_assets: non_negative_usd(0),
        net_fixed_and_misc_tangible_assets: non_negative_usd(108_000 + 15_000 + 3_564_000),
        intangible_assets: non_negative_usd(0),
        trade_and_accrued_current_liabilities: non_negative_usd(79_000 + 291_000),
        short_term_debt: non_negative_usd(0),
        non_current_liabilities: non_negative_usd(0),
        prior_equity_claims: non_negative_usd(400_000),
    })
    .unwrap();

    assert_eq!(floors.total_current_assets(), non_negative_usd(4_895_000));
    assert_eq!(floors.total_prior_claims(), non_negative_usd(770_000));
    assert_eq!(floors.cash_asset_value(), usd(962_000));
    assert_eq!(floors.net_current_asset_value(), usd(4_125_000));
    assert_eq!(floors.net_tangible_asset_value(), usd(7_812_000));
    assert_eq!(floors.common_book_equity(), usd(7_812_000));

    // Identity realization schedules reproduce exact floor tiers.
    let ncav_schedule = LiquidationRealizationSchedule {
        cash_assets: RealizationFactor::ONE,
        receivables: RealizationFactor::ONE,
        inventories: RealizationFactor::ONE,
        other_current_assets: RealizationFactor::ONE,
        net_fixed_and_misc_tangible_assets: RealizationFactor::ZERO,
        intangible_assets: RealizationFactor::ZERO,
    };
    assert_eq!(
        floors.estimated_liquidating_value(ncav_schedule).unwrap(),
        floors.net_current_asset_value()
    );
}

#[test]
fn realization_factor_rejects_out_of_range_values_on_construction_and_serde() {
    assert_eq!(
        RealizationFactor::try_new(Decimal::new(-1, 2)),
        Err(InvalidRealizationFactor)
    );
    assert_eq!(
        RealizationFactor::try_new(Decimal::new(101, 2)),
        Err(InvalidRealizationFactor)
    );
    assert!(serde_json::from_str::<RealizationFactor>("\"1.01\"").is_err());
    assert!(serde_json::from_str::<RealizationFactor>("\"-0.01\"").is_err());
    let valid = RealizationFactor::try_new(Decimal::new(80, 2)).unwrap();
    let json = serde_json::to_string(&valid).unwrap();
    assert_eq!(
        serde_json::from_str::<RealizationFactor>(&json).unwrap(),
        valid
    );

    // Excess precision immediately above 1 or below 0 must fail rather than rounding into [0, 1].
    assert!(
        serde_json::from_str::<RealizationFactor>("\"1.00000000000000000000000000001\"").is_err()
    );
    assert!(
        serde_json::from_str::<RealizationFactor>("\"-0.00000000000000000000000000001\"").is_err()
    );
}

#[test]
fn west_penn_electric_overall_coverage_eliminates_prior_deductions_fallacy() {
    // Graham & Dodd (1940), Ch. 15, p. 194 (West Penn Electric, 1937).
    let waterfall = SeniorClaimWaterfall::try_new(
        usd(13_604_000),
        [
            SeniorClaimTier {
                kind: SeniorClaimKind::FixedInterest,
                periodic_charge: non_negative_usd(8_113_000),
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::PriorPreferredDividend,
                periodic_charge: non_negative_usd(2_267_000),
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::JuniorPreferredDividend,
                periodic_charge: non_negative_usd(412_000),
            },
        ],
    )
    .unwrap();

    assert_eq!(
        waterfall.total_prior_charges(),
        non_negative_usd(10_792_000)
    );
    assert_eq!(waterfall.balance_for_common(), usd(2_812_000));

    let tier0 = waterfall.tiers()[0].coverage().ratio().unwrap();
    let tier1 = waterfall.tiers()[1].coverage().ratio().unwrap();
    let tier2 = waterfall.tiers()[2].coverage().ratio().unwrap();
    assert!(tier1.cmp_multiple(tier0).is_lt());
    assert!(tier2.cmp_multiple(tier1).is_lt());
    assert_eq!(tier2.cumulative_charges(), non_negative_usd(10_792_000));
    // 13,604,000 / 10,792,000 ~= 1.26x (NOT the fallacious 7.43x prior-deductions figure).
    assert!(tier2.approximate_multiple().unwrap() < Decimal::new(127, 2));
    assert!(tier2.approximate_multiple().unwrap() > Decimal::new(125, 2));
}

#[test]
fn senior_waterfall_treats_operating_deficits_as_qualitative_shortfalls() {
    let waterfall = SeniorClaimWaterfall::try_new(
        usd(-1_000_000),
        [SeniorClaimTier {
            kind: SeniorClaimKind::FixedInterest,
            periodic_charge: non_negative_usd(200_000),
        }],
    )
    .unwrap();

    assert_eq!(
        waterfall.overall_coverage(),
        CoverageOutcome::OperatingDeficit {
            earnings: usd(-1_000_000),
            cumulative_charges: non_negative_usd(200_000),
            shortfall: non_negative_usd(1_200_000),
        }
    );
    assert!(waterfall.overall_coverage().ratio().is_none());
    assert!(!waterfall.overall_coverage().is_fully_covered());
}

#[test]
fn us_industrial_alcohol_clean_surplus_check_exposes_direct_surplus_charges() {
    // Graham & Dodd (1940), Ch. 45, pp. 599-600 (U.S. Industrial Alcohol, 1929-1938).
    let decade = EquityBridge::try_new(
        usd(13_759_000),
        usd(6_782_000),
        usd(0),
        usd(-5_959_000),
        usd(0),
        usd(-8_846_000),
    )
    .unwrap();
    let check = CleanSurplusCheck::try_new([decade]).unwrap();

    assert_eq!(check.ending_equity(), usd(5_736_000));
    assert_eq!(check.indicated_surplus_change(), usd(823_000));
    assert_eq!(check.actual_equity_change(), usd(-8_023_000));
    assert_eq!(check.bypass_surplus_discrepancy(), usd(-8_846_000));
    assert_eq!(check.balance_sheet_adjusted_earnings(), usd(-2_064_000));
}

#[test]
fn clean_surplus_check_rejects_empty_discontinuous_and_mixed_currency() {
    assert_eq!(
        CleanSurplusCheck::try_new(std::iter::empty()),
        Err(InvalidCleanSurplusCheck::Empty)
    );
    let p1 = EquityBridge::try_new(usd(100), usd(10), usd(0), usd(0), usd(0), usd(0)).unwrap();
    let p2_gap = EquityBridge::try_new(usd(115), usd(5), usd(0), usd(0), usd(0), usd(0)).unwrap();
    assert_eq!(
        CleanSurplusCheck::try_new([p1, p2_gap]),
        Err(InvalidCleanSurplusCheck::DiscontinuousEquity {
            period_index: 1,
            expected_beginning: usd(110),
            actual_beginning: usd(115),
        })
    );
    let eur_bridge = EquityBridge::try_new(
        Money::new(Decimal::from(110), EUR),
        Money::zero(EUR),
        Money::zero(EUR),
        Money::zero(EUR),
        Money::zero(EUR),
        Money::zero(EUR),
    )
    .unwrap();
    assert!(matches!(
        CleanSurplusCheck::try_new([p1, eur_bridge]),
        Err(InvalidCleanSurplusCheck::Arithmetic(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
}

#[test]
fn pennsylvania_railroad_ttm_matches_graham_and_dodd_ch49() {
    // Graham & Dodd (1940), Ch. 49, p. 656 (Pennsylvania Railroad, 12m ended June 1939).
    let d = |y: u16, m: u8, day: u8| CivilDate::new(y, Month::new(m).unwrap(), day).unwrap();
    let fy1938 = EconomicPeriod::new(d(1938, 1, 1), d(1938, 12, 31)).unwrap();
    let h1_1938 = EconomicPeriod::new(d(1938, 1, 1), d(1938, 6, 30)).unwrap();
    let h1_1939 = EconomicPeriod::new(d(1939, 1, 1), d(1939, 6, 30)).unwrap();

    let ttm = TrailingTwelveMonthFlow::try_new(
        fy1938,
        usd(360_384_000),
        h1_1938,
        usd(167_524_000),
        h1_1939,
        usd(189_623_000),
    )
    .unwrap();

    assert_eq!(ttm.ttm_amount(), usd(382_483_000));
    assert_eq!(
        ttm.derived_period(),
        EconomicPeriod::new(d(1938, 7, 1), d(1939, 6, 30)).unwrap()
    );

    // Reject misaligned interim month.
    let q1_1939 = EconomicPeriod::new(d(1939, 1, 1), d(1939, 3, 31)).unwrap();
    assert!(matches!(
        TrailingTwelveMonthFlow::try_new(
            fy1938,
            usd(360_384_000),
            h1_1938,
            usd(167_524_000),
            q1_1939,
            usd(90_000_000),
        ),
        Err(InvalidTrailingTwelveMonthFlow::UnalignedInterimEnd { .. })
    ));
}

#[test]
fn american_airlines_convertible_dilution_matches_graham_and_dodd_ch39() {
    // Graham & Dodd (1940), Ch. 39, p. 504 (American Airlines, 12m ended Sept 30, 1939).
    let basic_shares =
        BasicWeightedAverageShares::new(ShareQuantity::new(Decimal::from(300_000)).unwrap());
    let dilutive_debentures = ConvertibleSeniorClaim {
        avoided_periodic_charge: non_negative_usd(117_000),
        incremental_shares: ShareQuantity::new(Decimal::from(208_000)).unwrap(),
    };
    let antidilutive_preferred = ConvertibleSeniorClaim {
        avoided_periodic_charge: non_negative_usd(500_000),
        incremental_shares: ShareQuantity::new(Decimal::from(50_000)).unwrap(), // $10/sh > $3.76/sh
    };

    let result = DilutedEarningPower::try_new(
        usd(1_128_000),
        basic_shares,
        [antidilutive_preferred, dilutive_debentures],
    )
    .unwrap();

    assert_eq!(result.applied_tranche_count(), 1);
    assert_eq!(result.diluted_earnings(), usd(1_245_000));
    assert_eq!(
        result.diluted_shares().quantity().amount(),
        Decimal::from(508_000)
    );
    let diluted_eps = result.diluted().approximate_per_share().unwrap();
    assert!(diluted_eps > Decimal::new(245, 2) && diluted_eps < Decimal::new(246, 2));
    assert!(
        result
            .diluted()
            .cmp_non_negative(result.basic())
            .unwrap()
            .unwrap()
            .is_lt()
    );
}

#[test]
fn ttm_rejects_same_month_day_mismatch_and_short_or_extended_fiscal_years_and_handles_leap_years() {
    let d = |y: u16, m: u8, day: u8| CivilDate::new(y, Month::new(m).unwrap(), day).unwrap();

    // Same-month day mismatch (2022-03-31 vs 2023-03-01) would yield 335 days; must fail.
    let fy2022 = EconomicPeriod::new(d(2022, 1, 1), d(2022, 12, 31)).unwrap();
    let q1_2022 = EconomicPeriod::new(d(2022, 1, 1), d(2022, 3, 31)).unwrap();
    let short_mar_2023 = EconomicPeriod::new(d(2023, 1, 1), d(2023, 3, 1)).unwrap();
    assert!(matches!(
        TrailingTwelveMonthFlow::try_new(
            fy2022,
            usd(100),
            q1_2022,
            usd(25),
            short_mar_2023,
            usd(30),
        ),
        Err(InvalidTrailingTwelveMonthFlow::UnalignedInterimEnd { .. })
    ));

    // Short stub prior fiscal year (90 days) and extended prior year (400 days) must fail.
    let stub_fy = EconomicPeriod::new(d(2022, 1, 1), d(2022, 3, 31)).unwrap();
    let stub_ytd = EconomicPeriod::new(d(2022, 1, 1), d(2022, 1, 31)).unwrap();
    let next_ytd = EconomicPeriod::new(d(2022, 4, 1), d(2023, 1, 31)).unwrap();
    assert!(matches!(
        TrailingTwelveMonthFlow::try_new(stub_fy, usd(100), stub_ytd, usd(25), next_ytd, usd(30)),
        Err(InvalidTrailingTwelveMonthFlow::InvalidFullYearDuration { days: 90, .. })
    ));

    let long_fy = EconomicPeriod::new(d(2021, 11, 27), d(2022, 12, 31)).unwrap();
    assert!(matches!(
        TrailingTwelveMonthFlow::try_new(
            long_fy,
            usd(100),
            EconomicPeriod::new(d(2021, 11, 27), d(2022, 3, 31)).unwrap(),
            usd(25),
            EconomicPeriod::new(d(2023, 1, 1), d(2023, 3, 31)).unwrap(),
            usd(30),
        ),
        Err(InvalidTrailingTwelveMonthFlow::InvalidFullYearDuration { days: 400, .. })
    ));

    // Leap-year February month-end alignment: 2024-02-29 -> 2025-02-28 (365 days).
    let fy2024 = EconomicPeriod::new(d(2024, 1, 1), d(2024, 12, 31)).unwrap();
    let feb_2024 = EconomicPeriod::new(d(2024, 1, 1), d(2024, 2, 29)).unwrap();
    let feb_2025 = EconomicPeriod::new(d(2025, 1, 1), d(2025, 2, 28)).unwrap();
    let leap_to_non_leap =
        TrailingTwelveMonthFlow::try_new(fy2024, usd(120), feb_2024, usd(20), feb_2025, usd(25))
            .unwrap();
    assert_eq!(leap_to_non_leap.ttm_amount(), usd(125));
    assert_eq!(
        leap_to_non_leap.derived_period(),
        EconomicPeriod::new(d(2024, 3, 1), d(2025, 2, 28)).unwrap()
    );

    // Non-leap Feb month-end to leap Feb month-end: 2023-02-28 -> 2024-02-29 (366 days),
    // while 2023-02-28 -> 2024-02-28 drops the leap day and is rejected.
    let fy2023 = EconomicPeriod::new(d(2023, 1, 1), d(2023, 12, 31)).unwrap();
    let feb_2023 = EconomicPeriod::new(d(2023, 1, 1), d(2023, 2, 28)).unwrap();
    let non_leap_to_leap =
        TrailingTwelveMonthFlow::try_new(fy2023, usd(120), feb_2023, usd(20), feb_2024, usd(25))
            .unwrap();
    assert_eq!(
        non_leap_to_leap.derived_period(),
        EconomicPeriod::new(d(2023, 3, 1), d(2024, 2, 29)).unwrap()
    );
    assert!(matches!(
        TrailingTwelveMonthFlow::try_new(
            fy2023,
            usd(120),
            feb_2023,
            usd(20),
            EconomicPeriod::new(d(2024, 1, 1), d(2024, 2, 28)).unwrap(),
            usd(25),
        ),
        Err(InvalidTrailingTwelveMonthFlow::UnalignedInterimEnd { .. })
    ));
}

#[test]
fn per_share_comparison_rejects_mixed_currencies_and_zero_shares() {
    let one_share = ShareQuantity::new(Decimal::ONE).unwrap();
    let zero_shares = ShareQuantity::new(Decimal::ZERO).unwrap();

    let usd_eps = PerShareEarningPower::NonNegative {
        earnings: non_negative_usd(10),
        shares: one_share,
    };
    let eur_eps = PerShareEarningPower::NonNegative {
        earnings: NonNegativeMoney::try_from(Money::new(Decimal::from(10), EUR)).unwrap(),
        shares: one_share,
    };
    let zero_eps = PerShareEarningPower::NonNegative {
        earnings: non_negative_usd(0),
        shares: zero_shares,
    };
    let deficit = PerShareEarningPower::Deficit {
        loss: non_negative_usd(5),
        shares: one_share,
    };

    assert!(matches!(
        usd_eps.cmp_non_negative(eur_eps),
        Err(PerShareComparisonError::CurrencyMismatch(_))
    ));
    assert_eq!(
        zero_eps.cmp_non_negative(usd_eps),
        Err(PerShareComparisonError::ZeroShares)
    );
    assert_eq!(
        usd_eps.cmp_non_negative(zero_eps),
        Err(PerShareComparisonError::ZeroShares)
    );
    assert_eq!(usd_eps.cmp_non_negative(deficit), Ok(None));
}

#[test]
fn dilution_excludes_antidilutive_claims_at_arithmetic_limits_without_overflow() {
    // Basic earnings = 1, basic shares = Decimal::MAX; claim saving 1 for 1 share is
    // strictly anti-dilutive (1/1 > 1/Decimal::MAX) and must be excluded without
    // overflowing share addition.
    let max_shares = BasicWeightedAverageShares::new(ShareQuantity::new(Decimal::MAX).unwrap());
    let claim = ConvertibleSeniorClaim {
        avoided_periodic_charge: non_negative_usd(1),
        incremental_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
    };
    let result = DilutedEarningPower::try_new(usd(1), max_shares, [claim]).unwrap();
    assert_eq!(result.applied_tranche_count(), 0);
    assert_eq!(result.diluted_earnings(), usd(1));
    assert_eq!(result.diluted_shares().quantity().amount(), Decimal::MAX);

    // Preliminary currency check must not overflow when basic earnings are at Decimal::MAX
    // and an anti-dilutive claim carries Decimal::MAX avoided charge.
    let max_money = Money::new(Decimal::MAX, USD);
    let max_non_neg = NonNegativeMoney::try_from(max_money).unwrap();
    let two_shares = BasicWeightedAverageShares::new(ShareQuantity::new(Decimal::TWO).unwrap());
    let max_claim = ConvertibleSeniorClaim {
        avoided_periodic_charge: max_non_neg,
        incremental_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
    };
    let result = DilutedEarningPower::try_new(max_money, two_shares, [max_claim]).unwrap();
    assert_eq!(result.applied_tranche_count(), 0);
    assert_eq!(result.diluted_earnings(), max_money);
}

#[test]
fn dilution_equal_eps_tranches_are_order_independent_at_decimal_limit() {
    let basic_shares =
        BasicWeightedAverageShares::new(ShareQuantity::new(Decimal::new(5, 1)).unwrap());
    let large = ConvertibleSeniorClaim {
        avoided_periodic_charge: non_negative_usd(0),
        incremental_shares: ShareQuantity::new(Decimal::MAX - Decimal::ONE).unwrap(),
    };
    let small = ConvertibleSeniorClaim {
        avoided_periodic_charge: non_negative_usd(0),
        incremental_shares: ShareQuantity::new(Decimal::new(5, 1)).unwrap(),
    };

    let forward = DilutedEarningPower::try_new(usd(1), basic_shares, [large, small]).unwrap();
    let reverse = DilutedEarningPower::try_new(usd(1), basic_shares, [small, large]).unwrap();
    assert_eq!(forward, reverse);
    assert_eq!(forward.applied_tranche_count(), 2);
    assert_eq!(forward.diluted_shares().quantity().amount(), Decimal::MAX);
}

#[test]
fn kress_vs_hudson_cycle_distinguishes_modal_stability_from_disconnected_average() {
    // Graham & Dodd (1940), Ch. 37, p. 473 (S. H. Kress vs. Hudson Motors, 1923-1932, cents/share).
    let d = |y: u16, m: u8, day: u8| CivilDate::new(y, Month::new(m).unwrap(), day).unwrap();
    let kress_eps = [339, 306, 412, 465, 526, 576, 592, 449, 419, 280];
    let hudson_eps = [556, 509, 1339, 337, 904, 843, 726, 20, -125, -354];

    let build_cycle = |series: &[i64]| {
        let obs = series.iter().enumerate().map(|(i, &val)| {
            let year = 1923 + u16::try_from(i).unwrap();
            AnnualCapitalReturnObservation {
                period: EconomicPeriod::new(d(year, 1, 1), d(year, 12, 31)).unwrap(),
                operating_earnings: usd(val),
                common_earnings: usd(val),
                total_invested_capital: non_negative_usd(4_000 + i64::try_from(i).unwrap() * 200),
                common_equity: usd(4_000 + i64::try_from(i).unwrap() * 200),
            }
        });
        EarningPowerCycle::try_new(obs).unwrap()
    };

    let kress = build_cycle(&kress_eps);
    let hudson = build_cycle(&hudson_eps);

    assert_eq!(kress.deficit_year_count(), 0);
    assert_eq!(hudson.deficit_year_count(), 2);
    // Similar averages (~$4.36 vs ~$4.75), wildly different modal dispersion.
    assert!(
        kress.mean_absolute_deviation_common().amount() * Decimal::from(3)
            < hudson.mean_absolute_deviation_common().amount()
    );
    assert!(kress.average_return_on_total_capital().is_some());
    assert!(kress.incremental_return_on_reinvested_capital().is_some());
}

#[test]
fn earning_power_cycle_validates_annual_durations_and_handles_extreme_equity_and_tiny_reinvestment()
{
    let d = |y: u16, m: u8, day: u8| CivilDate::new(y, Month::new(m).unwrap(), day).unwrap();

    // Reject daily and quarterly periods as non-annual.
    let daily_a = AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(2024, 1, 1), d(2024, 1, 1)).unwrap(),
        operating_earnings: usd(10),
        common_earnings: usd(10),
        total_invested_capital: non_negative_usd(100),
        common_equity: usd(100),
    };
    let daily_b = AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(2024, 1, 2), d(2024, 1, 2)).unwrap(),
        ..daily_a
    };
    assert!(matches!(
        EarningPowerCycle::try_new([daily_a, daily_b]),
        Err(InvalidEarningPowerCycle::NonAnnualPeriod { days: 1, .. })
    ));

    let q1 = AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(2024, 1, 1), d(2024, 3, 31)).unwrap(),
        ..daily_a
    };
    let q2 = AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(2024, 4, 1), d(2024, 6, 30)).unwrap(),
        ..daily_a
    };
    assert!(matches!(
        EarningPowerCycle::try_new([q1, q2]),
        Err(InvalidEarningPowerCycle::NonAnnualPeriod { days: 91, .. })
    ));

    // Accept 52-week (364-day) and 53-week (371-day) fiscal years, and reject 363-day / 372-day.
    let fy_52w = AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(2022, 1, 30), d(2023, 1, 28)).unwrap(), // 364 days
        operating_earnings: usd(-1),
        common_earnings: usd(-1),
        total_invested_capital: non_negative_usd(100),
        common_equity: Money::new(Decimal::MAX, USD),
    };
    let fy_53w = AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(2023, 1, 29), d(2024, 2, 3)).unwrap(), // 371 days
        operating_earnings: usd(5),
        common_earnings: usd(5),
        total_invested_capital: non_negative_usd(110),
        common_equity: Money::new(Decimal::MAX, USD),
    };
    // Also exercises extreme same-currency common_equity (Decimal::MAX) with negative
    // first operating_earnings (-1), ensuring currency validation never overflows.
    let cycle = EarningPowerCycle::try_new([fy_52w, fy_53w]).unwrap();
    assert_eq!(cycle.period_count(), 2);
    assert_eq!(cycle.deficit_year_count(), 1);

    let too_long = AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(2023, 1, 29), d(2024, 2, 4)).unwrap(), // 372 days
        ..fy_53w
    };
    assert!(matches!(
        EarningPowerCycle::try_new([fy_52w, too_long]),
        Err(InvalidEarningPowerCycle::NonAnnualPeriod { days: 372, .. })
    ));

    // Exact incremental return when the half-period capital increase is smaller than
    // either half-period average's representable decimal precision (6 observations:
    // five years at 1, final year at 1 + 10^-28 -> exact incremental return = 1).
    let tiny_plus_one = Decimal::ONE + Decimal::new(1, 28);
    let tiny_obs = (0u16..6).map(|i| {
        let year = 2018 + i;
        let val = if i == 5 { tiny_plus_one } else { Decimal::ONE };
        AnnualCapitalReturnObservation {
            period: EconomicPeriod::new(d(year, 1, 1), d(year, 12, 31)).unwrap(),
            operating_earnings: Money::new(val, USD),
            common_earnings: Money::new(val, USD),
            total_invested_capital: NonNegativeMoney::try_from(Money::new(val, USD)).unwrap(),
            common_equity: Money::new(val, USD),
        }
    });
    let tiny_cycle = EarningPowerCycle::try_new(tiny_obs).unwrap();
    assert_eq!(
        tiny_cycle.incremental_return_on_reinvested_capital(),
        Some(Decimal::ONE)
    );
}

#[test]
fn earning_power_cycle_uses_wide_exact_sums_for_averages_and_mad() {
    let d = |y: u16, m: u8, day: u8| CivilDate::new(y, Month::new(m).unwrap(), day).unwrap();

    // Representable average and MAD whose intermediate Decimal sum (10 + 2e-28) is inexact.
    let five = Decimal::from(5);
    let five_plus = five + Decimal::new(2, 28);
    let inexact_sum_cycle = EarningPowerCycle::try_new([
        AnnualCapitalReturnObservation {
            period: EconomicPeriod::new(d(2020, 1, 1), d(2020, 12, 31)).unwrap(),
            operating_earnings: Money::new(five, USD),
            common_earnings: Money::new(five, USD),
            total_invested_capital: NonNegativeMoney::try_from(Money::new(five, USD)).unwrap(),
            common_equity: Money::new(five, USD),
        },
        AnnualCapitalReturnObservation {
            period: EconomicPeriod::new(d(2021, 1, 1), d(2021, 12, 31)).unwrap(),
            operating_earnings: Money::new(five_plus, USD),
            common_earnings: Money::new(five_plus, USD),
            total_invested_capital: NonNegativeMoney::try_from(Money::new(five_plus, USD)).unwrap(),
            common_equity: Money::new(five_plus, USD),
        },
    ])
    .unwrap();
    assert_eq!(
        inexact_sum_cycle.average_common_earnings().amount(),
        five + Decimal::new(1, 28)
    );
    assert_eq!(
        inexact_sum_cycle.mean_absolute_deviation_common().amount(),
        Decimal::new(1, 28)
    );

    // Repeated Decimal::MAX observations have a representable average of Decimal::MAX.
    let max_usd = Money::new(Decimal::MAX, USD);
    let max_non_neg = NonNegativeMoney::try_from(max_usd).unwrap();
    let max_cycle = EarningPowerCycle::try_new([
        AnnualCapitalReturnObservation {
            period: EconomicPeriod::new(d(2020, 1, 1), d(2020, 12, 31)).unwrap(),
            operating_earnings: max_usd,
            common_earnings: max_usd,
            total_invested_capital: max_non_neg,
            common_equity: max_usd,
        },
        AnnualCapitalReturnObservation {
            period: EconomicPeriod::new(d(2021, 1, 1), d(2021, 12, 31)).unwrap(),
            operating_earnings: max_usd,
            common_earnings: max_usd,
            total_invested_capital: max_non_neg,
            common_equity: max_usd,
        },
    ])
    .unwrap();
    assert_eq!(max_cycle.average_operating_earnings(), max_usd);
    assert_eq!(
        max_cycle.average_return_on_total_capital(),
        Some(Decimal::ONE)
    );

    // Exact MAD around unrounded rational mean: four 100s and one (100 + 2e-26) -> 6.4e-27.
    let hundred = Decimal::from(100);
    let hundred_plus = hundred + Decimal::new(2, 26);
    let dispersion_obs = (0u16..5).map(|i| {
        let year = 2019 + i;
        let com = if i == 4 { hundred_plus } else { hundred };
        AnnualCapitalReturnObservation {
            period: EconomicPeriod::new(d(year, 1, 1), d(year, 12, 31)).unwrap(),
            operating_earnings: Money::new(com, USD),
            common_earnings: Money::new(com, USD),
            total_invested_capital: NonNegativeMoney::try_from(Money::new(hundred, USD)).unwrap(),
            common_equity: Money::new(hundred, USD),
        }
    });
    let dispersion_cycle = EarningPowerCycle::try_new(dispersion_obs).unwrap();
    assert_eq!(
        dispersion_cycle.mean_absolute_deviation_common().amount(),
        Decimal::new(64, 28)
    );
}

#[test]
fn earning_power_cycle_rejects_incremental_return_beyond_decimal_bounds() {
    let d = |y: u16, m: u8, day: u8| CivilDate::new(y, Month::new(m).unwrap(), day).unwrap();

    // Exact ratio immediately beyond +Decimal::MAX (Decimal::MAX + 0.4) and -Decimal::MAX
    // (-(Decimal::MAX + 0.4)) must fail with overflow rather than rounding down into range.
    let positive_overflow_obs = [
        (2020, Decimal::new(-2, 1), Decimal::ZERO),
        (2021, Decimal::ZERO, Decimal::ZERO),
        (2022, Decimal::MAX, Decimal::ONE),
        (2023, Decimal::new(2, 1), Decimal::ZERO),
    ]
    .into_iter()
    .map(|(year, op, cap)| AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(year, 1, 1), d(year, 12, 31)).unwrap(),
        operating_earnings: Money::new(op, USD),
        common_earnings: Money::new(op, USD),
        total_invested_capital: NonNegativeMoney::try_from(Money::new(cap, USD)).unwrap(),
        common_equity: Money::new(cap, USD),
    });
    assert!(matches!(
        EarningPowerCycle::try_new(positive_overflow_obs),
        Err(InvalidEarningPowerCycle::Arithmetic(MoneyError::Overflow {
            currency: USD
        }))
    ));

    let negative_overflow_obs = [
        (2020, Decimal::new(2, 1), Decimal::ZERO),
        (2021, Decimal::ZERO, Decimal::ZERO),
        (2022, -Decimal::MAX, Decimal::ONE),
        (2023, Decimal::new(-2, 1), Decimal::ZERO),
    ]
    .into_iter()
    .map(|(year, op, cap)| AnnualCapitalReturnObservation {
        period: EconomicPeriod::new(d(year, 1, 1), d(year, 12, 31)).unwrap(),
        operating_earnings: Money::new(op, USD),
        common_earnings: Money::new(op, USD),
        total_invested_capital: NonNegativeMoney::try_from(Money::new(cap, USD)).unwrap(),
        common_equity: Money::new(cap, USD),
    });
    assert!(matches!(
        EarningPowerCycle::try_new(negative_overflow_obs),
        Err(InvalidEarningPowerCycle::Arithmetic(MoneyError::Overflow {
            currency: USD
        }))
    ));
}

proptest! {
    #[test]
    fn diluted_earning_power_never_exceeds_basic_for_non_negative_earnings(
        earnings in 0i64..=10_000_000,
        basic_sh in 1i64..=1_000_000,
        charge_a in 0i64..=1_000_000,
        shares_a in 1i64..=500_000,
        charge_b in 0i64..=1_000_000,
        shares_b in 1i64..=500_000,
    ) {
        let result = DilutedEarningPower::try_new(
            usd(earnings),
            BasicWeightedAverageShares::new(ShareQuantity::new(Decimal::from(basic_sh)).unwrap()),
            [
                ConvertibleSeniorClaim {
                    avoided_periodic_charge: non_negative_usd(charge_a),
                    incremental_shares: ShareQuantity::new(Decimal::from(shares_a)).unwrap(),
                },
                ConvertibleSeniorClaim {
                    avoided_periodic_charge: non_negative_usd(charge_b),
                    incremental_shares: ShareQuantity::new(Decimal::from(shares_b)).unwrap(),
                },
            ],
        ).unwrap();

        prop_assert!(
            result
                .diluted()
                .cmp_non_negative(result.basic())
                .unwrap()
                .unwrap()
                .is_le()
        );
    }

    #[test]
    fn share_roll_forward_preserves_split_adjusted_conservation_law(
        begin in 100_i64..=100_000,
        issue_pre in 1_i64..=10_000,
        repurchase_post in 1_i64..=20,
        split_num in 1_u64..=5,
        split_den_idx in 0_usize..=3,
    ) {
        let split_den = [1_u64, 2, 4, 5][split_den_idx];
        let ratio = SplitRatio::try_new(split_num, split_den).unwrap();
        let coord = ShareCoordinate::new(
            crate::FirmId::new("firm-prop").unwrap(),
            ShareClassId::try_new("common-a").unwrap(),
        );
        let period = EconomicPeriod::new(civil(2025, 1, 1), civil(2025, 12, 31)).unwrap();
        let rf = CorporateActionShareRollForward::try_new(
            coord,
            period,
            crate::OutstandingShares::new(ShareQuantity::new(Decimal::from(begin)).unwrap()),
            [
                CorporateActionEvent::Issuance {
                    effective_date: civil(2025, 4, 1),
                    shares: ShareQuantity::new(Decimal::from(issue_pre)).unwrap(),
                },
                CorporateActionEvent::Split {
                    effective_date: civil(2025, 7, 1),
                    ratio,
                },
                CorporateActionEvent::Repurchase {
                    effective_date: civil(2025, 10, 1),
                    shares: ShareQuantity::new(Decimal::from(repurchase_post)).unwrap(),
                },
            ],
        )
        .unwrap();

        let lhs = rf
            .split_adjusted_beginning_shares()
            .quantity()
            .checked_add(rf.total_split_adjusted_issuances())
            .unwrap()
            .checked_sub(rf.total_split_adjusted_repurchases())
            .unwrap();
        prop_assert_eq!(lhs, rf.ending_shares().quantity());
        prop_assert_eq!(rf.cumulative_split_factor(), ratio);
        let (share_days, days) = rf.exact_basic_weighted_average_components();
        prop_assert_eq!(days, 365);
        prop_assert!(share_days.amount() >= Decimal::ZERO);
    }

    #[test]
    fn oci_reclassification_leaves_comprehensive_income_and_ending_equity_invariant(
        begin_equity in -10_000_000_i64..=10_000_000,
        begin_aoci in -1_000_000_i64..=1_000_000,
        ni_pre in -2_000_000_i64..=2_000_000,
        oci_arising in -1_000_000_i64..=1_000_000,
        reclass_a in -1_000_000_i64..=1_000_000,
        reclass_b in -1_000_000_i64..=1_000_000,
        owner_tx in -500_000_i64..=500_000,
    ) {
        let aoci_a = AccumulatedOciRollForward::try_new(
            usd(begin_aoci),
            usd(oci_arising),
            usd(reclass_a),
        )
        .unwrap();
        let ci_a = ComprehensiveIncomeBridge::try_new(usd(ni_pre), aoci_a).unwrap();
        let eq_a = ci_a
            .into_equity_bridge(usd(begin_equity), usd(owner_tx), usd(0), usd(0))
            .unwrap();

        let aoci_b = AccumulatedOciRollForward::try_new(
            usd(begin_aoci),
            usd(oci_arising),
            usd(reclass_b),
        )
        .unwrap();
        let ci_b = ComprehensiveIncomeBridge::try_new(usd(ni_pre), aoci_b).unwrap();
        let eq_b = ci_b
            .into_equity_bridge(usd(begin_equity), usd(owner_tx), usd(0), usd(0))
            .unwrap();

        prop_assert_eq!(ci_a.comprehensive_income(), ci_b.comprehensive_income());
        prop_assert_eq!(eq_a.ending_equity(), eq_b.ending_equity());
        // Recycling changes net income and ending AOCI by equal and opposite amounts.
        let ni_delta = ci_b.net_income().checked_sub(ci_a.net_income()).unwrap();
        let aoci_delta = aoci_b
            .ending_aoci()
            .checked_sub(aoci_a.ending_aoci())
            .unwrap();
        prop_assert_eq!(ni_delta.checked_add(aoci_delta).unwrap(), usd(0));
    }

    #[test]
    fn eps_derivation_obeys_monotonicity_and_exact_split_invariance(
        net_income in 1_i64..=10_000_000,
        pref_div in 0_i64..=500_000,
        basic_sh in 10_i64..=1_000_000,
        award_sh in 1_i64..=100_000,
        conv_charge in 0_i64..=1_000_000,
        conv_sh in 1_i64..=500_000,
        split_k in 2_u64..=5,
    ) {
        let award = DilutiveEquityAward::try_new(ShareQuantity::new(Decimal::from(award_sh)).unwrap())
            .unwrap();
        let conv = ConvertibleSeniorClaim {
            avoided_periodic_charge: non_negative_usd(conv_charge),
            incremental_shares: ShareQuantity::new(Decimal::from(conv_sh)).unwrap(),
        };
        let eps = EarningsPerShareDerivation::try_new(&EarningsPerShareInput {
            net_income: usd(net_income),
            preferred_dividends: non_negative_usd(pref_div),
            participating_securities_allocation: non_negative_usd(0),
            basic_shares: BasicWeightedAverageShares::new(
                ShareQuantity::new(Decimal::from(basic_sh)).unwrap(),
            ),
            equity_awards: &[award],
            convertible_claims: &[conv],
        })
        .unwrap();

        if eps.earnings_available_to_common().amount() >= Decimal::ZERO {
            prop_assert!(
                eps.diluted()
                    .cmp_non_negative(eps.basic())
                    .unwrap()
                    .unwrap()
                    .is_le()
            );
        } else {
            prop_assert_eq!(eps.applied_equity_award_count(), 0);
            prop_assert_eq!(eps.applied_convertible_count(), 0);
            prop_assert_eq!(eps.diluted(), eps.basic());
        }

        // Exact split invariance: scaling all share counts by split_k preserves
        // which tranches are dilutive and multiplies diluted_shares by split_k.
        let ratio = SplitRatio::try_new(split_k, 1).unwrap();
        let split_award =
            DilutiveEquityAward::try_new(ratio.apply_exact(award.incremental_shares()).unwrap())
                .unwrap();
        let split_conv = ConvertibleSeniorClaim {
            avoided_periodic_charge: conv.avoided_periodic_charge,
            incremental_shares: ratio.apply_exact(conv.incremental_shares).unwrap(),
        };
        let eps_split = EarningsPerShareDerivation::try_new(&EarningsPerShareInput {
            net_income: usd(net_income),
            preferred_dividends: non_negative_usd(pref_div),
            participating_securities_allocation: non_negative_usd(0),
            basic_shares: BasicWeightedAverageShares::new(
                ratio
                    .apply_exact(ShareQuantity::new(Decimal::from(basic_sh)).unwrap())
                    .unwrap(),
            ),
            equity_awards: &[split_award],
            convertible_claims: &[split_conv],
        })
        .unwrap();

        prop_assert_eq!(
            eps_split.applied_equity_award_count(),
            eps.applied_equity_award_count()
        );
        prop_assert_eq!(
            eps_split.applied_convertible_count(),
            eps.applied_convertible_count()
        );
        prop_assert_eq!(eps_split.diluted_earnings(), eps.diluted_earnings());
        prop_assert_eq!(
            eps_split.diluted_shares().quantity(),
            ratio.apply_exact(eps.diluted_shares().quantity()).unwrap()
        );
    }
}

#[test]
fn share_class_split_ratio_and_roll_forward_enforce_chronology_and_asc260_weighting() {
    assert_eq!(ShareClassId::try_new(""), Err(InvalidShareClassId::Empty));
    assert_eq!(
        ShareClassId::try_new("bad space"),
        Err(InvalidShareClassId::InvalidCharacter)
    );
    assert_eq!(
        ShareClassId::try_new("a".repeat(MAX_SHARE_CLASS_ID_LEN + 1)),
        Err(InvalidShareClassId::TooLong {
            limit: MAX_SHARE_CLASS_ID_LEN
        })
    );
    assert!(serde_json::from_str::<ShareClassId>("\"bad space\"").is_err());

    // Canonical reduction and exact inverse / compose.
    let r = SplitRatio::try_new(6, 4).unwrap();
    assert_eq!(r.numerator().get(), 3);
    assert_eq!(r.denominator().get(), 2);
    assert_eq!(
        r.checked_compose(r.inverse()).unwrap(),
        SplitRatio::identity()
    );
    assert_eq!(SplitRatio::try_new(0, 2), Err(InvalidSplitRatio::ZeroTerm));
    assert_eq!(SplitRatio::try_new(2, 0), Err(InvalidSplitRatio::ZeroTerm));
    assert!(serde_json::from_str::<SplitRatio>(r#"{"numerator":0,"denominator":2}"#).is_err());

    // Non-terminating 1-for-3 reverse split on 100 shares fails closed with Inexact.
    let one_for_three = SplitRatio::try_new(1, 3).unwrap();
    assert_eq!(
        one_for_three.apply_exact(ShareQuantity::new(Decimal::from(100)).unwrap()),
        Err(ShareQuantityArithmeticError::Inexact)
    );
    assert_eq!(
        one_for_three
            .apply_exact(ShareQuantity::new(Decimal::from(300)).unwrap())
            .unwrap()
            .amount(),
        Decimal::from(100)
    );
}

#[test]
fn share_roll_forward_enforces_chronology_same_day_order_and_asc260_weighting() {
    // Same-date ordering: issuance BEFORE 2-for-1 split vs AFTER 2-for-1 split.
    let coord = ShareCoordinate::new(
        crate::FirmId::new("firm-acme").unwrap(),
        ShareClassId::try_new("common").unwrap(),
    );
    let period = EconomicPeriod::new(civil(2024, 1, 1), civil(2024, 12, 31)).unwrap(); // leap year: 366 days
    let two_for_one = SplitRatio::try_new(2, 1).unwrap();
    let begin = crate::OutstandingShares::new(ShareQuantity::new(Decimal::from(1_000)).unwrap());
    let mid = civil(2024, 7, 2); // 183 days remaining (Jul 2 .. Dec 31 inclusive = exactly half of 366!)

    let issue_then_split = CorporateActionShareRollForward::try_new(
        coord.clone(),
        period,
        begin,
        [
            CorporateActionEvent::Issuance {
                effective_date: mid,
                shares: ShareQuantity::new(Decimal::from(200)).unwrap(),
            },
            CorporateActionEvent::Split {
                effective_date: mid,
                ratio: two_for_one,
            },
        ],
    )
    .unwrap();
    // (1000 + 200) * 2 = 2400 ending; weighted avg = 2000 + (400 * 183 / 366) = 2200 exact!
    assert_eq!(
        issue_then_split.ending_shares().quantity().amount(),
        Decimal::from(2_400)
    );
    assert_eq!(
        issue_then_split
            .basic_weighted_average_exact()
            .unwrap()
            .quantity()
            .amount(),
        Decimal::from(2_200)
    );

    let split_then_issue = CorporateActionShareRollForward::try_new(
        coord.clone(),
        period,
        begin,
        [
            CorporateActionEvent::Split {
                effective_date: mid,
                ratio: two_for_one,
            },
            CorporateActionEvent::Issuance {
                effective_date: mid,
                shares: ShareQuantity::new(Decimal::from(200)).unwrap(),
            },
        ],
    )
    .unwrap();
    // 1000 * 2 + 200 = 2200 ending; weighted avg = 2000 + (200 * 183 / 366) = 2100 exact!
    assert_eq!(
        split_then_issue.ending_shares().quantity().amount(),
        Decimal::from(2_200)
    );
    assert_eq!(
        split_then_issue
            .basic_weighted_average_exact()
            .unwrap()
            .quantity()
            .amount(),
        Decimal::from(2_100)
    );
}

#[test]
fn share_roll_forward_rejects_out_of_period_unsorted_zero_and_negative_events() {
    let coord = ShareCoordinate::new(
        crate::FirmId::new("firm-acme").unwrap(),
        ShareClassId::try_new("common").unwrap(),
    );
    let period = EconomicPeriod::new(civil(2024, 1, 1), civil(2024, 12, 31)).unwrap();
    let begin = crate::OutstandingShares::new(ShareQuantity::new(Decimal::from(1_000)).unwrap());
    // Out-of-period, out-of-order, zero-share, and below-zero repurchases fail closed.
    assert!(matches!(
        CorporateActionShareRollForward::try_new(
            coord.clone(),
            period,
            begin,
            [CorporateActionEvent::Issuance {
                effective_date: civil(2025, 1, 1),
                shares: ShareQuantity::new(Decimal::from(10)).unwrap(),
            }],
        ),
        Err(InvalidShareRollForward::EventOutsidePeriod { .. })
    ));
    assert!(matches!(
        CorporateActionShareRollForward::try_new(
            coord.clone(),
            period,
            begin,
            [
                CorporateActionEvent::Issuance {
                    effective_date: civil(2024, 8, 1),
                    shares: ShareQuantity::new(Decimal::from(10)).unwrap(),
                },
                CorporateActionEvent::Repurchase {
                    effective_date: civil(2024, 7, 1),
                    shares: ShareQuantity::new(Decimal::from(5)).unwrap(),
                },
            ],
        ),
        Err(InvalidShareRollForward::OutOfOrderEvent { .. })
    ));
    assert_eq!(
        CorporateActionShareRollForward::try_new(
            coord.clone(),
            period,
            begin,
            [CorporateActionEvent::Repurchase {
                effective_date: civil(2024, 6, 1),
                shares: ShareQuantity::new(Decimal::from(1_001)).unwrap(),
            }],
        ),
        Err(InvalidShareRollForward::Shares(
            ShareQuantityArithmeticError::Negative
        ))
    );
    assert_eq!(
        CorporateActionShareRollForward::try_new(
            coord,
            period,
            begin,
            [CorporateActionEvent::FractionalShareCashOut {
                effective_date: civil(2024, 6, 1),
                retired_shares: ShareQuantity::zero(),
            }],
        ),
        Err(InvalidShareRollForward::ZeroEventShares)
    );
}

#[test]
fn comprehensive_income_and_eps_derivation_cover_treasury_stock_preferreds_and_deficits() {
    // 1. OCI reclassification: firm starts with $100 AOCI, has $40 new OCI gains,
    //    and recycles $30 of previously unrealized AFS gains into net income.
    let aoci = AccumulatedOciRollForward::try_new(usd(100), usd(40), usd(30)).unwrap();
    assert_eq!(aoci.net_other_comprehensive_income(), usd(10));
    assert_eq!(aoci.ending_aoci(), usd(110));

    let ci = ComprehensiveIncomeBridge::try_new(usd(200), aoci).unwrap();
    assert_eq!(ci.net_income(), usd(230));
    assert_eq!(ci.comprehensive_income(), usd(240));
    let eq = ci
        .into_equity_bridge(usd(1_000), usd(-50), usd(0), usd(0))
        .unwrap();
    assert_eq!(eq.ending_equity(), usd(1_190));

    // Currency mismatch fails closed.
    assert!(
        AccumulatedOciRollForward::try_new(usd(100), Money::new(Decimal::from(10), EUR), usd(0))
            .is_err()
    );
}

#[test]
fn eps_derivation_covers_treasury_stock_preferreds_convertibles_and_deficits() {
    // 2. Treasury-stock method: 100 options at $10 strike when avg market price is $25 -> 60 shares.
    let itm = DilutiveEquityAward::from_treasury_stock_exact(
        ShareQuantity::new(Decimal::from(100)).unwrap(),
        non_negative_usd(10),
        non_negative_usd(25),
    )
    .unwrap()
    .unwrap();
    assert_eq!(itm.incremental_shares().amount(), Decimal::from(60));

    // Out-of-the-money ($30 strike >= $25 market) -> None (anti-dilutive).
    assert_eq!(
        DilutiveEquityAward::from_treasury_stock_exact(
            ShareQuantity::new(Decimal::from(100)).unwrap(),
            non_negative_usd(30),
            non_negative_usd(25),
        )
        .unwrap(),
        None
    );

    // RSU (exercise price = $0) -> full granted shares.
    let rsu = DilutiveEquityAward::from_treasury_stock_exact(
        ShareQuantity::new(Decimal::from(40)).unwrap(),
        non_negative_usd(0),
        non_negative_usd(25),
    )
    .unwrap()
    .unwrap();
    assert_eq!(rsu.incremental_shares().amount(), Decimal::from(40));

    // Non-terminating treasury-stock ratio (100 * (30 - 10) / 30 = 66.666...) fails exact
    // and succeeds with explicit banker's rounding.
    assert_eq!(
        DilutiveEquityAward::from_treasury_stock_exact(
            ShareQuantity::new(Decimal::from(100)).unwrap(),
            non_negative_usd(10),
            non_negative_usd(30),
        ),
        Err(InvalidEarningsPerShare::Shares(
            ShareQuantityArithmeticError::Inexact
        ))
    );
    let rounded = DilutiveEquityAward::from_treasury_stock_rounded(
        ShareQuantity::new(Decimal::from(100)).unwrap(),
        non_negative_usd(10),
        non_negative_usd(30),
        2,
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        rounded.incremental_shares().amount(),
        Decimal::from_str_exact("66.67").unwrap()
    );

    // Zero-share DilutiveEquityAward rejected by serde Deserialize too.
    assert!(serde_json::from_str::<DilutiveEquityAward>(r#"{"incremental_shares":"0"}"#).is_err());

    // 3. Combined EPS derivation:
    //    Net income = $1,200, preferred dividends = $200 -> $1,000 common earnings.
    //    Basic shares = 100 -> Basic EPS = $10.00.
    //    Equity awards (60 + 40 = 100 shares, $0 charge) dilute first -> $1,000 / 200 = $5.00.
    //    Convertible A ($400 charge / 100 shares = $4.00/sh < $5.00) -> DILUTIVE -> $1,400 / 300 = $4.666...
    //    Convertible B ($600 charge / 100 shares = $6.00/sh > $4.666...) -> ANTI-DILUTIVE (excluded)!
    //    Note: without equity awards first, Convertible B ($6 < $10) would have appeared dilutive!
    let eps = EarningsPerShareDerivation::try_new(&EarningsPerShareInput {
        net_income: usd(1_200),
        preferred_dividends: non_negative_usd(200),
        participating_securities_allocation: non_negative_usd(0),
        basic_shares: BasicWeightedAverageShares::new(
            ShareQuantity::new(Decimal::from(100)).unwrap(),
        ),
        equity_awards: &[itm, rsu],
        convertible_claims: &[
            ConvertibleSeniorClaim {
                avoided_periodic_charge: non_negative_usd(400),
                incremental_shares: ShareQuantity::new(Decimal::from(100)).unwrap(),
            },
            ConvertibleSeniorClaim {
                avoided_periodic_charge: non_negative_usd(600),
                incremental_shares: ShareQuantity::new(Decimal::from(100)).unwrap(),
            },
        ],
    })
    .unwrap();
    assert_eq!(eps.earnings_available_to_common(), usd(1_000));
    assert_eq!(eps.applied_equity_award_count(), 2);
    assert_eq!(eps.applied_convertible_count(), 1);
    assert_eq!(eps.diluted_earnings(), usd(1_400));
    assert_eq!(eps.diluted_shares().quantity().amount(), Decimal::from(300));

    // 4. Positive net income turned into common deficit by preferred dividends -> no dilution.
    let pref_deficit = EarningsPerShareDerivation::try_new(&EarningsPerShareInput {
        net_income: usd(150),
        preferred_dividends: non_negative_usd(200),
        participating_securities_allocation: non_negative_usd(0),
        basic_shares: BasicWeightedAverageShares::new(
            ShareQuantity::new(Decimal::from(100)).unwrap(),
        ),
        equity_awards: &[itm],
        convertible_claims: &[ConvertibleSeniorClaim {
            avoided_periodic_charge: non_negative_usd(10),
            incremental_shares: ShareQuantity::new(Decimal::from(50)).unwrap(),
        }],
    })
    .unwrap();
    assert_eq!(pref_deficit.earnings_available_to_common(), usd(-50));
    assert_eq!(pref_deficit.applied_equity_award_count(), 0);
    assert_eq!(pref_deficit.applied_convertible_count(), 0);
    assert!(matches!(
        pref_deficit.diluted(),
        PerShareEarningPower::Deficit { .. }
    ));
}

#[test]
fn share_roll_forward_and_eps_handle_event_grouping_scale_limits_and_award_order() {
    // 1. Grouped vs separate same-day pre-split issuances before a 1-for-3 reverse split
    //    must produce identical exact roll-forward results.
    let coord = ShareCoordinate::new(
        crate::FirmId::new("firm-split").unwrap(),
        ShareClassId::try_new("common").unwrap(),
    );
    let period = EconomicPeriod::new(civil(2024, 1, 1), civil(2024, 12, 31)).unwrap();
    let one_for_three = SplitRatio::try_new(1, 3).unwrap();
    let begin = crate::OutstandingShares::new(ShareQuantity::new(Decimal::from(3)).unwrap());
    let mid = civil(2024, 7, 2);

    let separate = CorporateActionShareRollForward::try_new(
        coord.clone(),
        period,
        begin,
        [
            CorporateActionEvent::Issuance {
                effective_date: mid,
                shares: ShareQuantity::new(Decimal::from(1)).unwrap(),
            },
            CorporateActionEvent::Issuance {
                effective_date: mid,
                shares: ShareQuantity::new(Decimal::from(2)).unwrap(),
            },
            CorporateActionEvent::Split {
                effective_date: mid,
                ratio: one_for_three,
            },
        ],
    )
    .unwrap();
    let grouped = CorporateActionShareRollForward::try_new(
        coord.clone(),
        period,
        begin,
        [
            CorporateActionEvent::Issuance {
                effective_date: mid,
                shares: ShareQuantity::new(Decimal::from(3)).unwrap(),
            },
            CorporateActionEvent::Split {
                effective_date: mid,
                ratio: one_for_three,
            },
        ],
    )
    .unwrap();
    assert_eq!(separate.ending_shares(), grouped.ending_shares());
    assert_eq!(
        separate.total_split_adjusted_issuances(),
        grouped.total_split_adjusted_issuances()
    );
    assert_eq!(
        separate.basic_weighted_average_exact().unwrap(),
        grouped.basic_weighted_average_exact().unwrap()
    );

    // 2. High-scale rounding (scale = 28) on integer balances strips trailing zeros
    //    and succeeds instead of returning Overflow.
    let constant_rf = CorporateActionShareRollForward::try_new(
        coord,
        period,
        crate::OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
        [],
    )
    .unwrap();
    assert_eq!(
        constant_rf
            .basic_weighted_average_rounded(28)
            .unwrap()
            .quantity()
            .amount(),
        Decimal::from(10)
    );
    let rounded_high_scale = DilutiveEquityAward::from_treasury_stock_rounded(
        ShareQuantity::new(Decimal::from(10)).unwrap(),
        non_negative_usd(0),
        non_negative_usd(10),
        28,
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        rounded_high_scale.incremental_shares().amount(),
        Decimal::from(10)
    );
}

#[test]
fn eps_handles_invalid_scale_disparate_price_scales_and_award_order_at_decimal_limit() {
    // 3. Invalid scale (> 28) is rejected for both in-the-money and out-of-the-money awards.
    assert_eq!(
        DilutiveEquityAward::from_treasury_stock_rounded(
            ShareQuantity::new(Decimal::from(10)).unwrap(),
            non_negative_usd(5),
            non_negative_usd(10),
            29,
        ),
        Err(InvalidEarningsPerShare::Shares(
            ShareQuantityArithmeticError::Overflow
        ))
    );
    assert_eq!(
        DilutiveEquityAward::from_treasury_stock_rounded(
            ShareQuantity::new(Decimal::from(10)).unwrap(),
            non_negative_usd(20),
            non_negative_usd(10),
            29,
        ),
        Err(InvalidEarningsPerShare::Shares(
            ShareQuantityArithmeticError::Overflow
        ))
    );

    // 4. Disparate price scales (10 vs 2e-28): exact, rounded, and out-of-the-money.
    let tiny = NonNegativeMoney::try_from(Money::new(Decimal::new(2, 28), USD)).unwrap();
    let ten = non_negative_usd(10);
    let exact_disparate = DilutiveEquityAward::from_treasury_stock_exact(
        ShareQuantity::new(Decimal::from(5)).unwrap(),
        tiny,
        ten,
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        exact_disparate.incremental_shares().amount(),
        Decimal::from_str_exact("4.9999999999999999999999999999").unwrap()
    );
    let rounded_disparate = DilutiveEquityAward::from_treasury_stock_rounded(
        ShareQuantity::new(Decimal::from(5)).unwrap(),
        tiny,
        ten,
        2,
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        rounded_disparate.incremental_shares().amount(),
        Decimal::from(5)
    );
    // Reversed prices (exercise 10 > market 2e-28) -> Ok(None), never Inexact.
    assert_eq!(
        DilutiveEquityAward::from_treasury_stock_exact(
            ShareQuantity::new(Decimal::from(5)).unwrap(),
            ten,
            tiny,
        )
        .unwrap(),
        None
    );

    // 5. Equity award order independence at Decimal::MAX boundary.
    let half = ShareQuantity::new(Decimal::new(5, 1)).unwrap();
    let max_minus_one = ShareQuantity::new(Decimal::MAX - Decimal::ONE).unwrap();
    let award_large = DilutiveEquityAward::try_new(max_minus_one).unwrap();
    let award_half = DilutiveEquityAward::try_new(half).unwrap();
    let order_a = EarningsPerShareDerivation::try_new(&EarningsPerShareInput {
        net_income: usd(100),
        preferred_dividends: non_negative_usd(0),
        participating_securities_allocation: non_negative_usd(0),
        basic_shares: BasicWeightedAverageShares::new(half),
        equity_awards: &[award_large, award_half],
        convertible_claims: &[],
    })
    .unwrap();
    let order_b = EarningsPerShareDerivation::try_new(&EarningsPerShareInput {
        net_income: usd(100),
        preferred_dividends: non_negative_usd(0),
        participating_securities_allocation: non_negative_usd(0),
        basic_shares: BasicWeightedAverageShares::new(half),
        equity_awards: &[award_half, award_large],
        convertible_claims: &[],
    })
    .unwrap();
    assert_eq!(order_a.diluted_shares().quantity().amount(), Decimal::MAX);
    assert_eq!(order_a, order_b);
}
