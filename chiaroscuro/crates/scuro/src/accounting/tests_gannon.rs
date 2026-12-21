use num_bigint::BigInt;
use proptest::prelude::*;
use rust_decimal::Decimal;

use super::gannon_quality::{ExactRational, exact_median_and_mad};
use super::*;
use crate::{
    CivilDate, Currency, EconomicPeriod, Money, MoneyError, Month, NonNegativeMoney, ShareQuantity,
};

const USD: Currency = Currency::USD;
const EUR: Currency = Currency::EUR;

fn usd(amount: i64) -> Money {
    Money::new(Decimal::from(amount), USD)
}

fn nn_usd(amount: i64) -> NonNegativeMoney {
    NonNegativeMoney::new(Decimal::from(amount), USD).unwrap()
}

fn nn_eur(amount: i64) -> NonNegativeMoney {
    NonNegativeMoney::new(Decimal::from(amount), EUR).unwrap()
}

fn fy(year: u16) -> EconomicPeriod {
    EconomicPeriod::new(
        CivilDate::new(year, Month::JANUARY, 1).unwrap(),
        CivilDate::new(year, Month::DECEMBER, 31).unwrap(),
    )
    .unwrap()
}

fn shares(n: i64) -> ShareQuantity {
    ShareQuantity::new(Decimal::from(n)).unwrap()
}

#[test]
fn bank_frost_style_net_non_interest_expense_and_rate_regime_normalization() {
    // Frost-style deposit franchise: 10_000 deposits, 140 net non-interest expense (1.4% of deposits).
    let bank = BankFundamentalSnapshot::try_new(BankFundamentalSnapshotInput {
        total_deposits: nn_usd(10_000),
        core_deposits: nn_usd(9_000),
        net_interest_income: usd(300),
        non_interest_income: usd(160),
        non_interest_expense: nn_usd(300),
        loan_loss_provision: usd(20),
        loan_loss_allowance: nn_usd(120),
        non_performing_loans: nn_usd(60),
        tangible_common_equity: usd(1_000),
        tangible_assets: nn_usd(11_500),
    })
    .unwrap();

    assert_eq!(bank.net_non_interest_expense().unwrap(), usd(140));
    assert_eq!(
        bank.net_non_interest_expense_to_deposits().unwrap(),
        Some(Decimal::new(14, 3))
    );
    // Cash deposit interest of 150 (1.5%) + 140 NNIE (1.4%) = 2.9% all-in cost of funds.
    assert_eq!(
        bank.total_economic_cost_of_funds(nn_usd(150)).unwrap(),
        Some(Decimal::new(29, 3))
    );

    // Rate regime: FFR = 3%, deposit beta = 0.5 -> 1.5% deposit rate;
    // earning assets = 11_000 at 5% yield = 550; loans = 6_000 at 0.5% credit loss = 30.
    // Normalized pre-tax = 550 - 150 - 140 - 30 = 230.
    let regime = BankRateRegimeSpec::try_new(
        Decimal::new(3, 2),
        RealizationFactor::try_new(Decimal::new(5, 1)).unwrap(),
        Decimal::ZERO,
        Decimal::new(5, 2),
        RealizationFactor::try_new(Decimal::new(5, 3)).unwrap(),
    )
    .unwrap();
    let json = serde_json::to_string(&regime).unwrap();
    assert_eq!(
        serde_json::from_str::<BankRateRegimeSpec>(&json).unwrap(),
        regime
    );

    let norm = BankNormalizedEarningPower::try_new(
        &bank,
        BankBalanceSheetEarningBase {
            earning_assets: nn_usd(11_000),
            gross_loans: nn_usd(6_000),
        },
        regime,
    )
    .unwrap();
    assert_eq!(norm.effective_deposit_rate(), Decimal::new(15, 3));
    assert_eq!(norm.normalized_interest_income(), usd(550));
    assert_eq!(norm.normalized_deposit_interest_expense(), nn_usd(150));
    assert_eq!(norm.normalized_credit_loss(), nn_usd(30));
    assert_eq!(norm.normalized_pre_tax_earnings(), usd(230));
    assert_eq!(norm.loan_to_deposit_ratio(), Some(Decimal::new(6, 1)));
    assert_eq!(
        norm.total_normalized_cost_of_funds(),
        Some(Decimal::new(29, 3))
    );
    assert_eq!(
        norm.normalized_pre_tax_return_on_deposits(),
        Some(Decimal::new(23, 3))
    );
    assert_eq!(
        norm.normalized_pre_tax_return_on_tangible_equity(),
        Some(Decimal::new(23, 2))
    );
}

#[test]
fn bank_rate_regime_enforces_deposit_floor_and_rejects_contradictory_bases() {
    let bank = BankFundamentalSnapshot::try_new(BankFundamentalSnapshotInput {
        total_deposits: nn_usd(10_000),
        core_deposits: nn_usd(9_000),
        net_interest_income: usd(300),
        non_interest_income: usd(160),
        non_interest_expense: nn_usd(300),
        loan_loss_provision: usd(20),
        loan_loss_allowance: nn_usd(120),
        non_performing_loans: nn_usd(60),
        tangible_common_equity: usd(1_000),
        tangible_assets: nn_usd(11_500),
    })
    .unwrap();
    let regime = BankRateRegimeSpec::try_new(
        Decimal::new(3, 2),
        RealizationFactor::try_new(Decimal::new(5, 1)).unwrap(),
        Decimal::ZERO,
        Decimal::new(5, 2),
        RealizationFactor::try_new(Decimal::new(5, 3)).unwrap(),
    )
    .unwrap();

    // Negative policy rate (Japan/Europe) is floored at deposit_rate_floor = 0%.
    let neg_regime = BankRateRegimeSpec::try_new(
        Decimal::new(-5, 3),
        RealizationFactor::try_new(Decimal::new(5, 1)).unwrap(),
        Decimal::ZERO,
        Decimal::new(2, 2),
        RealizationFactor::ZERO,
    )
    .unwrap();
    let neg_norm = BankNormalizedEarningPower::try_new(
        &bank,
        BankBalanceSheetEarningBase {
            earning_assets: nn_usd(10_000),
            gross_loans: nn_usd(5_000),
        },
        neg_regime,
    )
    .unwrap();
    assert_eq!(neg_norm.effective_deposit_rate(), Decimal::ZERO);
    assert_eq!(neg_norm.normalized_deposit_interest_expense(), nn_usd(0));

    // Validation failures: loans below NPL, loans > earning assets, earning assets > tangible assets.
    assert_eq!(
        BankNormalizedEarningPower::try_new(
            &bank,
            BankBalanceSheetEarningBase {
                earning_assets: nn_usd(5_000),
                gross_loans: nn_usd(0), // < 60 NPLs!
            },
            regime,
        ),
        Err(InvalidBankNormalizedEarningPower::LoansBelowNonPerformingLoans)
    );
    assert_eq!(
        BankNormalizedEarningPower::try_new(
            &bank,
            BankBalanceSheetEarningBase {
                earning_assets: nn_usd(5_000),
                gross_loans: nn_usd(6_000),
            },
            regime,
        ),
        Err(InvalidBankNormalizedEarningPower::LoansExceedEarningAssets)
    );
    assert_eq!(
        BankNormalizedEarningPower::try_new(
            &bank,
            BankBalanceSheetEarningBase {
                earning_assets: nn_usd(12_000),
                gross_loans: nn_usd(6_000),
            },
            regime,
        ),
        Err(InvalidBankNormalizedEarningPower::EarningAssetsExceedTangibleAssets)
    );
    let lossy = r#"{"policy_rate":"0.00000000000000000000000000001","deposit_beta":"0.5","deposit_rate_floor":"0","normalized_earning_asset_yield":"0.05","normalized_credit_loss_rate":"0.005"}"#;
    assert!(serde_json::from_str::<BankRateRegimeSpec>(lossy).is_err());
}

#[test]
fn bank_rate_spec_bounds_all_rate_fields_and_handles_oversized_cost_of_funds_numerator() {
    // Oversized (>64-byte leading-zero) rate strings must fail on EVERY bank rate field
    // even when the underlying value (0.03) is otherwise representable.
    let huge_zeros = format!("{}0.03", "0".repeat(65));
    for field in [
        "policy_rate",
        "deposit_beta",
        "deposit_rate_floor",
        "normalized_earning_asset_yield",
        "normalized_credit_loss_rate",
    ] {
        let mut obj = serde_json::json!({
            "policy_rate": "0.03",
            "deposit_beta": "0.5",
            "deposit_rate_floor": "0",
            "normalized_earning_asset_yield": "0.05",
            "normalized_credit_loss_rate": "0.005",
        });
        obj[field] = serde_json::Value::String(huge_zeros.clone());
        assert!(
            serde_json::from_value::<BankRateRegimeSpec>(obj).is_err(),
            "expected oversized {field} to fail deserialization"
        );
    }

    // Representable total_economic_cost_of_funds with oversized intermediate numerator:
    // deposits = Decimal::MAX, non_interest_expense = Decimal::MAX, deposit_interest = Decimal::MAX -> ratio = 2.
    let max_nn = NonNegativeMoney::new(Decimal::MAX, USD).unwrap();
    let max_bank = BankFundamentalSnapshot::try_new(BankFundamentalSnapshotInput {
        total_deposits: max_nn,
        core_deposits: max_nn,
        net_interest_income: usd(0),
        non_interest_income: usd(0),
        non_interest_expense: max_nn,
        loan_loss_provision: usd(0),
        loan_loss_allowance: nn_usd(0),
        non_performing_loans: nn_usd(0),
        tangible_common_equity: usd(0),
        tangible_assets: max_nn,
    })
    .unwrap();
    assert_eq!(
        max_bank.total_economic_cost_of_funds(max_nn),
        Ok(Some(Decimal::from(2)))
    );
}

#[test]
fn insurer_accident_year_separates_reserve_releases_and_two_bucket_normalization() {
    // Calendar-year combined ratio looks like 96% (660 losses + 300 expenses on 1000 premiums),
    // but includes -100 favorable prior-year reserve releases -> true accident-year combined ratio is 106%!
    let insurer = InsurerFundamentalSnapshot::try_new(InsurerFundamentalSnapshotInput {
        earned_premiums: nn_usd(1_000),
        incurred_losses_and_lae: nn_usd(660),
        underwriting_expenses: nn_usd(300),
        unearned_premiums: nn_usd(500),
        loss_reserves: nn_usd(1_500),
        prior_year_reserve_development: usd(-100),
        investment_income: usd(90),
    })
    .unwrap();

    assert_eq!(insurer.combined_ratio(), Some(Decimal::new(96, 2)));
    assert_eq!(insurer.accident_year_incurred_losses().unwrap(), usd(760));
    assert_eq!(
        insurer.accident_year_underwriting_profit().unwrap(),
        usd(-60)
    );
    assert_eq!(
        insurer.accident_year_loss_ratio().unwrap(),
        Some(Decimal::new(76, 2))
    );
    assert_eq!(
        insurer.accident_year_combined_ratio().unwrap(),
        Some(Decimal::new(106, 2))
    );
    // Accident-year cost of float = +60 / 2000 = +3% (positive cost despite calendar profit!).
    assert_eq!(
        insurer.accident_year_cost_of_float().unwrap(),
        Some(Decimal::new(3, 2))
    );
    assert_eq!(
        insurer.float_to_earned_premiums().unwrap(),
        Some(Decimal::from(2))
    );

    // Two-bucket normalization: 95% combined ratio (+50 underwriting profit, -2.5% cost of float)
    // + 4% yield on (500 TCE + 2000 float = 2500) = +100 investment income -> +150 pre-tax.
    let spec = InsurerTwoBucketSpec::try_new(Decimal::new(95, 2), Decimal::new(4, 2)).unwrap();
    let json = serde_json::to_string(&spec).unwrap();
    assert_eq!(
        serde_json::from_str::<InsurerTwoBucketSpec>(&json).unwrap(),
        spec
    );

    let norm = InsurerNormalizedEarningPower::try_new(&insurer, usd(500), spec).unwrap();
    assert_eq!(norm.investable_float_and_equity(), nn_usd(2_500));
    assert_eq!(norm.normalized_underwriting_profit(), usd(50));
    assert_eq!(norm.normalized_investment_income(), usd(100));
    assert_eq!(norm.normalized_pre_tax_earnings(), usd(150));
    assert_eq!(norm.float_to_tangible_equity(), Some(Decimal::from(4)));
    assert_eq!(norm.premiums_to_tangible_equity(), Some(Decimal::from(2)));
    assert_eq!(norm.normalized_cost_of_float(), Some(Decimal::new(-25, 3)));

    assert_eq!(
        InsurerTwoBucketSpec::try_new(Decimal::ZERO, Decimal::new(4, 2)),
        Err(InvalidInsurerNormalizedEarningPower::NonPositiveCombinedRatio)
    );
    let lossy = r#"{"normalized_combined_ratio":"0.95000000000000000000000000001","normalized_investment_yield":"0.04"}"#;
    assert!(serde_json::from_str::<InsurerTwoBucketSpec>(lossy).is_err());

    // Exact-or-error monetary contract: 1e-28 premiums and 1e-28 investable with 0.5
    // margins would round each component to 0 while summing to 1e-28 -> must fail Inexact!
    let tiny = NonNegativeMoney::new(
        Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
        USD,
    )
    .unwrap();
    let tiny_insurer = InsurerFundamentalSnapshot::try_new(InsurerFundamentalSnapshotInput {
        earned_premiums: tiny,
        incurred_losses_and_lae: nn_usd(0),
        underwriting_expenses: nn_usd(0),
        unearned_premiums: tiny,
        loss_reserves: nn_usd(0),
        prior_year_reserve_development: usd(0),
        investment_income: usd(0),
    })
    .unwrap();
    let half_spec = InsurerTwoBucketSpec::try_new(Decimal::new(5, 1), Decimal::new(5, 1)).unwrap();
    assert_eq!(
        InsurerNormalizedEarningPower::try_new(&tiny_insurer, usd(0), half_spec),
        Err(InvalidInsurerNormalizedEarningPower::Arithmetic(
            MoneyError::Inexact { currency: USD }
        ))
    );

    // Extreme-scale ratio overflow returns Err(MoneyError::Overflow) rather than Ok(None).
    let overflow_insurer = InsurerFundamentalSnapshot::try_new(InsurerFundamentalSnapshotInput {
        earned_premiums: tiny,
        incurred_losses_and_lae: nn_usd(0),
        underwriting_expenses: nn_usd(0),
        unearned_premiums: nn_usd(10),
        loss_reserves: nn_usd(0),
        prior_year_reserve_development: usd(0),
        investment_income: usd(0),
    })
    .unwrap();
    assert_eq!(
        overflow_insurer.float_to_earned_premiums(),
        Err(MoneyError::Overflow { currency: USD })
    );
}

#[test]
fn ptronca_and_cost_of_growth_distinguish_free_growth_self_funded_and_capital_hungry() {
    let p = PtroncaSnapshot::try_new(PtroncaInput {
        total_assets: nn_usd(1_200),
        cash_and_equivalents: nn_usd(200),
        pre_tax_income: usd(250),
    })
    .unwrap();
    assert_eq!(p.non_cash_assets(), nn_usd(1_000));
    assert_eq!(p.ptronca(), Some(Decimal::new(25, 2)));
    assert!(matches!(
        PtroncaSnapshot::try_new(PtroncaInput {
            total_assets: nn_usd(100),
            cash_and_equivalents: nn_usd(200),
            pre_tax_income: usd(10),
        }),
        Err(InvalidPtronca::CashExceedsTotalAssets { .. })
    ));

    // Omnicom-style negative working capital float -> FreeGrowth!
    let float_cap = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: nn_usd(100),
        inventories: nn_usd(0),
        net_operating_ppe: nn_usd(50),
        trade_payables_and_accruals: nn_usd(200),
        deferred_revenue: nn_usd(150),
        revenue: nn_usd(1_000),
        recurring_ebit: usd(150),
    })
    .unwrap();
    let free =
        CostOfGrowthProfile::from_operating_capital(&float_cap, Decimal::new(10, 2)).unwrap();
    assert!(matches!(
        free.outcome(),
        GrowthFundingOutcome::FreeGrowth {
            net_float_surplus,
            recurring_ebit,
        } if net_float_surplus == nn_usd(200) && recurring_ebit == nn_usd(150)
    ));
    assert!(free.is_self_funded_at_target_growth());

    // 20% URONTA (NTA = 500, EBIT = 100): $5 retained per $1 incremental EBIT.
    let pos_cap = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: nn_usd(200),
        inventories: nn_usd(200),
        net_operating_ppe: nn_usd(300),
        trade_payables_and_accruals: nn_usd(200),
        deferred_revenue: nn_usd(0),
        revenue: nn_usd(1_000),
        recurring_ebit: usd(100),
    })
    .unwrap();
    let self_funded =
        CostOfGrowthProfile::from_operating_capital(&pos_cap, Decimal::new(10, 2)).unwrap();
    assert!(self_funded.is_self_funded_at_target_growth());
    assert_eq!(
        self_funded.outcome(),
        GrowthFundingOutcome::PositiveCapitalRequired {
            pre_tax_ronta: Decimal::new(2, 1),
            capital_retained_per_unit_ebit_growth: Decimal::from(5),
            required_reinvestment_rate: Decimal::new(5, 1),
            distributable_earnings_share: Decimal::new(5, 1),
        }
    );

    // Growing 30% on 20% URONTA consumes 150% of earnings -> needs external capital (-50% distributable).
    let capital_hungry =
        CostOfGrowthProfile::from_operating_capital(&pos_cap, Decimal::new(30, 2)).unwrap();
    assert!(!capital_hungry.is_self_funded_at_target_growth());
    assert_eq!(
        capital_hungry.outcome(),
        GrowthFundingOutcome::PositiveCapitalRequired {
            pre_tax_ronta: Decimal::new(2, 1),
            capital_retained_per_unit_ebit_growth: Decimal::from(5),
            required_reinvestment_rate: Decimal::new(15, 1),
            distributable_earnings_share: Decimal::new(-5, 1),
        }
    );

    assert_eq!(
        CostOfGrowthProfile::from_operating_capital(&pos_cap, Decimal::new(-1, 2)),
        Err(InvalidCostOfGrowth::NegativeGrowthRate)
    );

    // Exact rational self-funding boundary: NTA = 3, EBIT = 2 -> URONTA = 2/3.
    // Target growth = 0.6666666666666666666666666667 yields exact distributable share = -5e-29
    // which rounds to 0 in Decimal, yet is strictly NOT self-funded!
    let boundary_cap = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: nn_usd(3),
        inventories: nn_usd(0),
        net_operating_ppe: nn_usd(0),
        trade_payables_and_accruals: nn_usd(0),
        deferred_revenue: nn_usd(0),
        revenue: nn_usd(10),
        recurring_ebit: usd(2),
    })
    .unwrap();
    let slightly_above = Decimal::from_str_exact("0.6666666666666666666666666667").unwrap();
    let over_threshold =
        CostOfGrowthProfile::from_operating_capital(&boundary_cap, slightly_above).unwrap();
    assert!(!over_threshold.is_self_funded_at_target_growth());
}

fn serial_acquirer_observations() -> Vec<AnnualCashConversionObservation> {
    vec![
        AnnualCashConversionObservation {
            period: fy(2023),
            revenue: nn_usd(1_000),
            gross_profit: usd(400),
            recurring_ebit: usd(100), // 10% margin
            net_income: usd(80),
            operating_cash_flow: usd(120),
            capital_expenditures: nn_usd(40),
            acquisition_activity: PeriodAcquisitionActivity::Occurred {
                cash_acquisitions: nn_usd(60),
                non_cash_acquisitions: nn_usd(0),
                acquired_net_tangible_operating_assets: usd(20),
            },
            depreciation_and_amortization: nn_usd(30),
            net_tangible_operating_assets: usd(400),
            common_dividends_paid: nn_usd(10),
            net_share_repurchases: usd(20),
            split_adjusted_ending_shares: shares(100),
        },
        AnnualCashConversionObservation {
            period: fy(2024),
            revenue: nn_usd(1_000),
            gross_profit: usd(420),
            recurring_ebit: usd(120), // 12% margin (median)
            net_income: usd(90),
            operating_cash_flow: usd(130),
            capital_expenditures: nn_usd(40),
            acquisition_activity: PeriodAcquisitionActivity::Occurred {
                cash_acquisitions: nn_usd(80),
                non_cash_acquisitions: nn_usd(0),
                acquired_net_tangible_operating_assets: usd(20),
            },
            depreciation_and_amortization: nn_usd(30),
            net_tangible_operating_assets: usd(420),
            common_dividends_paid: nn_usd(10),
            net_share_repurchases: usd(20),
            split_adjusted_ending_shares: shares(95),
        },
        AnnualCashConversionObservation {
            period: fy(2025),
            revenue: nn_usd(1_000),
            gross_profit: usd(500),
            recurring_ebit: usd(180), // 18% peak overearning (1.5x median!)
            net_income: usd(130),
            operating_cash_flow: usd(150),
            capital_expenditures: nn_usd(40),
            acquisition_activity: PeriodAcquisitionActivity::Occurred {
                cash_acquisitions: nn_usd(120),
                non_cash_acquisitions: nn_usd(0),
                acquired_net_tangible_operating_assets: usd(30),
            },
            depreciation_and_amortization: nn_usd(40),
            net_tangible_operating_assets: usd(450),
            common_dividends_paid: nn_usd(10),
            net_share_repurchases: usd(20),
            split_adjusted_ending_shares: shares(90),
        },
    ]
}

#[test]
fn multi_year_cash_conversion_exposes_serial_acquirer_overearning_and_cannibalism() {
    // 3-year serial acquirer with peak-cycle year 3 overearning and consistent share cannibalism.
    let cycle = MultiYearCashConversionCycle::try_new(serial_acquirer_observations()).unwrap();
    let json = serde_json::to_string(&cycle).unwrap();
    assert_eq!(
        serde_json::from_str::<MultiYearCashConversionCycle>(&json).unwrap(),
        cycle
    );

    // Organic FCF = (80 + 90 + 110) = 280 vs EBIT 400 -> 70% conversion.
    // All-in FCF = 280 - (60 + 80 + 120) = 20 -> only 5% conversion once acquisitions count as CapEx!
    assert_eq!(cycle.cumulative_organic_fcf(), usd(280));
    assert_eq!(cycle.cumulative_all_in_fcf(), usd(20));
    assert_eq!(
        cycle.organic_fcf_to_ebit().unwrap(),
        Some(Decimal::new(7, 1))
    );
    assert_eq!(
        cycle.all_in_fcf_to_ebit().unwrap(),
        Some(Decimal::new(5, 2))
    );
    assert_eq!(
        cycle.capex_to_depreciation().unwrap(),
        Some(Decimal::new(12, 1))
    );
    assert_eq!(cycle.profitable_ebit_years(), 3);
    assert_eq!(cycle.positive_organic_fcf_years(), 3);
    assert_eq!(cycle.positive_all_in_fcf_years(), 2); // Year 3 all-in FCF = -10!

    // Margin persistence: sorted EBIT margins [0.10, 0.12, 0.18] -> median 0.12, MAD 0.02,
    // relative dispersion = 0.02 / 0.12 = 1/6, latest/median = 0.18 / 0.12 = 1.5!
    assert_eq!(cycle.ebit_margin_median(), Some(Decimal::new(12, 2)));
    assert_eq!(cycle.ebit_margin_mad(), Some(Decimal::new(2, 2)));
    assert_eq!(
        cycle.latest_to_median_ebit_margin(),
        Some(Decimal::new(15, 1))
    );

    // Because post-base acquisitions occurred, organic ROIIC is None (no acquired-EBIT attribution).
    // All-in incremental capital = ΔNTA (50) - acquired_NTA (20 + 30) + cash_acq (80 + 120) = 200 -> 80/200 = 40%!
    assert_eq!(cycle.organic_roiic(), None);
    assert_eq!(
        cycle.all_in_roiic(),
        Some(IncrementalCapitalOutcome::PositiveCapitalDeployed {
            delta_ebit: usd(80),
            incremental_capital: nn_usd(200),
            roiic: Decimal::new(4, 1),
        })
    );

    // Share cannibalism: 100 -> 95 -> 90 (-10% cumulative, 2/2 = 100% consistent shrinking).
    assert_eq!(
        cycle.cumulative_share_count_change_ratio(),
        Some(Decimal::new(-1, 1))
    );
    assert_eq!(cycle.share_shrinking_transitions(), 2);
    assert_eq!(cycle.share_shrinking_consistency(), Some(Decimal::ONE));
    // Capital returned = 90 vs all-in FCF 20 -> 4.5x (funded by debt/cash rather than all-in FCF).
    assert_eq!(
        cycle.capital_return_to_all_in_fcf().unwrap(),
        Some(Decimal::new(45, 1))
    );
}

#[test]
fn cash_conversion_handles_stock_acquisitions_mixed_scale_cancellations_and_overflow() {
    let base = AnnualCashConversionObservation {
        period: fy(2023),
        revenue: nn_usd(0),
        gross_profit: usd(0),
        recurring_ebit: usd(0),
        net_income: usd(0),
        operating_cash_flow: usd(0),
        capital_expenditures: nn_usd(0),
        acquisition_activity: PeriodAcquisitionActivity::None,
        depreciation_and_amortization: nn_usd(0),
        net_tangible_operating_assets: usd(0),
        common_dividends_paid: nn_usd(0),
        net_share_repurchases: usd(0),
        split_adjusted_ending_shares: shares(100),
    };

    // 1. Pure asset acquisition: cost 100, acquired NTA 100, EBIT +10 -> all-in ROIIC = 10%, organic = None.
    let pure_acq = AnnualCashConversionObservation {
        period: fy(2024),
        revenue: nn_usd(100),
        gross_profit: usd(40),
        recurring_ebit: usd(10),
        net_income: usd(8),
        operating_cash_flow: usd(10),
        capital_expenditures: nn_usd(0),
        acquisition_activity: PeriodAcquisitionActivity::Occurred {
            cash_acquisitions: nn_usd(100),
            non_cash_acquisitions: nn_usd(0),
            acquired_net_tangible_operating_assets: usd(100),
        },
        depreciation_and_amortization: nn_usd(0),
        net_tangible_operating_assets: usd(100),
        common_dividends_paid: nn_usd(0),
        net_share_repurchases: usd(0),
        split_adjusted_ending_shares: shares(100),
    };
    let cycle = MultiYearCashConversionCycle::try_new(vec![base, pure_acq]).unwrap();
    assert_eq!(cycle.organic_roiic(), None);
    assert_eq!(
        cycle.all_in_roiic(),
        Some(IncrementalCapitalOutcome::PositiveCapitalDeployed {
            delta_ebit: usd(10),
            incremental_capital: nn_usd(100),
            roiic: Decimal::new(1, 1),
        })
    );

    // 2. Stock-funded zero-NTA acquisition: cash = 0, acquired NTA = 0, non_cash = 100, EBIT +10
    //    must suppress organic_roiic and price all-in ROIIC against the 100 stock consideration.
    let stock_acq = AnnualCashConversionObservation {
        acquisition_activity: PeriodAcquisitionActivity::Occurred {
            cash_acquisitions: nn_usd(0),
            non_cash_acquisitions: nn_usd(100),
            acquired_net_tangible_operating_assets: usd(0),
        },
        net_tangible_operating_assets: usd(0),
        ..pure_acq
    };
    let stock_cycle = MultiYearCashConversionCycle::try_new(vec![base, stock_acq]).unwrap();
    assert_eq!(stock_cycle.organic_roiic(), None);
    assert_eq!(
        stock_cycle.all_in_roiic(),
        Some(IncrementalCapitalOutcome::PositiveCapitalDeployed {
            delta_ebit: usd(10),
            incremental_capital: nn_usd(100),
            roiic: Decimal::new(1, 1),
        })
    );

    // 3. Acquisition-free window populates organic_roiic == all_in_roiic, and missing years fail closed.
    let pure_org = AnnualCashConversionObservation {
        acquisition_activity: PeriodAcquisitionActivity::None,
        ..pure_acq
    };
    let org_cycle = MultiYearCashConversionCycle::try_new(vec![base, pure_org]).unwrap();
    assert_eq!(org_cycle.organic_roiic(), org_cycle.all_in_roiic());

    let fy2025 = AnnualCashConversionObservation {
        period: fy(2025),
        split_adjusted_ending_shares: shares(90),
        ..pure_org
    };
    assert_eq!(
        MultiYearCashConversionCycle::try_new(vec![base, fy2025]),
        Err(InvalidCashConversionCycle::NonContiguousPeriods {
            previous: fy(2023),
            next: fy(2025),
        })
    );
}

#[test]
fn cash_conversion_wide_sums_cancel_mixed_scales_and_ratio_overflow_errors() {
    let ten_28 = Decimal::from_str_exact("10000000000000000000000000000").unwrap();
    let half = Decimal::new(5, 1);

    // Beginning NTA = 0.5, ending NTA = 10^28, cash_acq = 0.5, acquired_nta = 0 ->
    // all-in incremental capital = 10^28 - 0.5 + 0.5 = 10^28; and capital returned cancels
    // (10^28 + 0.5) + (-0.5) = 10^28 across years without intermediate failure.
    let y1 = AnnualCashConversionObservation {
        period: fy(2023),
        revenue: nn_usd(100),
        gross_profit: usd(50),
        recurring_ebit: usd(10),
        net_income: usd(10),
        operating_cash_flow: usd(10),
        capital_expenditures: nn_usd(0),
        acquisition_activity: PeriodAcquisitionActivity::None,
        depreciation_and_amortization: nn_usd(0),
        net_tangible_operating_assets: Money::new(half, USD),
        common_dividends_paid: NonNegativeMoney::new(ten_28, USD).unwrap(),
        net_share_repurchases: Money::new(half, USD),
        split_adjusted_ending_shares: shares(100),
    };
    let y2 = AnnualCashConversionObservation {
        period: fy(2024),
        revenue: nn_usd(100),
        gross_profit: usd(50),
        recurring_ebit: usd(20),
        net_income: usd(20),
        operating_cash_flow: usd(20),
        capital_expenditures: nn_usd(0),
        acquisition_activity: PeriodAcquisitionActivity::Occurred {
            cash_acquisitions: NonNegativeMoney::new(half, USD).unwrap(),
            non_cash_acquisitions: nn_usd(0),
            acquired_net_tangible_operating_assets: usd(0),
        },
        depreciation_and_amortization: nn_usd(0),
        net_tangible_operating_assets: Money::new(ten_28, USD),
        common_dividends_paid: nn_usd(0),
        net_share_repurchases: Money::new(-half, USD),
        split_adjusted_ending_shares: shares(100),
    };
    let cancel_cycle = MultiYearCashConversionCycle::try_new(vec![y1, y2]).unwrap();
    assert_eq!(cancel_cycle.cumulative_capital_returned().amount(), ten_28);
    assert!(matches!(
        cancel_cycle.all_in_roiic(),
        Some(IncrementalCapitalOutcome::PositiveCapitalDeployed {
            incremental_capital,
            ..
        }) if incremental_capital.amount() == ten_28
    ));

    // Extreme-scale ratio overflow returns Err(MoneyError::Overflow) rather than Ok(None).
    let tiny_ebit = AnnualCashConversionObservation {
        period: fy(2025),
        revenue: nn_usd(10),
        gross_profit: usd(10),
        recurring_ebit: Money::new(
            Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
            USD,
        ),
        net_income: usd(1),
        operating_cash_flow: usd(10),
        capital_expenditures: nn_usd(0),
        acquisition_activity: PeriodAcquisitionActivity::None,
        depreciation_and_amortization: nn_usd(0),
        net_tangible_operating_assets: usd(10),
        common_dividends_paid: nn_usd(0),
        net_share_repurchases: usd(0),
        split_adjusted_ending_shares: shares(100),
    };
    let tiny_cycle = MultiYearCashConversionCycle::try_new(vec![tiny_ebit]).unwrap();
    assert_eq!(
        tiny_cycle.organic_fcf_to_ebit(),
        Err(MoneyError::Overflow { currency: USD })
    );
}

#[test]
fn cash_conversion_rejects_extra_fields_on_none_activity_base_year_acq_and_invalid_cycles() {
    // Serde must reject extra acquisition fields supplied with kind = "none".
    let bogus_none = r#"{"kind":"none","cash_acquisitions":{"amount":"100","currency":"USD"}}"#;
    assert!(serde_json::from_str::<PeriodAcquisitionActivity>(bogus_none).is_err());

    // Base-year-only acquisition must still suppress organic_roiic because a
    // late-year base acquisition adds NTA at year 1 end and EBIT in year 2.
    let base_with_acq = AnnualCashConversionObservation {
        period: fy(2023),
        revenue: nn_usd(100),
        gross_profit: usd(40),
        recurring_ebit: usd(10),
        net_income: usd(8),
        operating_cash_flow: usd(10),
        capital_expenditures: nn_usd(0),
        acquisition_activity: PeriodAcquisitionActivity::Occurred {
            cash_acquisitions: nn_usd(50),
            non_cash_acquisitions: nn_usd(0),
            acquired_net_tangible_operating_assets: usd(50),
        },
        depreciation_and_amortization: nn_usd(0),
        net_tangible_operating_assets: usd(100),
        common_dividends_paid: nn_usd(0),
        net_share_repurchases: usd(0),
        split_adjusted_ending_shares: shares(100),
    };
    let y2_organic = AnnualCashConversionObservation {
        period: fy(2024),
        recurring_ebit: usd(25),
        acquisition_activity: PeriodAcquisitionActivity::None,
        net_tangible_operating_assets: usd(110),
        ..base_with_acq
    };
    let base_acq_cycle =
        MultiYearCashConversionCycle::try_new(vec![base_with_acq, y2_organic]).unwrap();
    assert_eq!(base_acq_cycle.organic_roiic(), None);
    assert!(base_acq_cycle.all_in_roiic().is_some());

    // Empty, overlapping, currency-mismatched acquisition, and >64-year serde limits fail closed.
    assert_eq!(
        MultiYearCashConversionCycle::try_new(vec![]),
        Err(InvalidCashConversionCycle::Empty)
    );
    assert_eq!(
        MultiYearCashConversionCycle::try_new(vec![y2_organic, base_with_acq]),
        Err(InvalidCashConversionCycle::NonChronologicalOrOverlapping)
    );
    let bad_acq_ccy = AnnualCashConversionObservation {
        acquisition_activity: PeriodAcquisitionActivity::Occurred {
            cash_acquisitions: nn_eur(10),
            non_cash_acquisitions: nn_usd(0),
            acquired_net_tangible_operating_assets: usd(0),
        },
        ..base_with_acq
    };
    assert!(matches!(
        MultiYearCashConversionCycle::try_new(vec![bad_acq_ccy]),
        Err(InvalidCashConversionCycle::Arithmetic(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
    let oversized: Vec<AnnualCashConversionObservation> = (0..=MAX_CASH_CONVERSION_YEARS)
        .map(|i| AnnualCashConversionObservation {
            period: fy(2000 + u16::try_from(i).unwrap()),
            ..y2_organic
        })
        .collect();
    let oversized_json = serde_json::json!({ "observations": oversized }).to_string();
    assert!(serde_json::from_str::<MultiYearCashConversionCycle>(&oversized_json).is_err());
}

#[test]
fn net_net_survival_assessment_checks_burn_runway_off_balance_claims_and_contradictions() {
    let floors = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: nn_usd(500),
        receivables: nn_usd(300),
        inventories: nn_usd(200),
        other_current_assets: nn_usd(0),
        net_fixed_and_misc_tangible_assets: nn_usd(400),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(100),
        short_term_debt: nn_usd(50),
        non_current_liabilities: nn_usd(150),
        prior_equity_claims: nn_usd(50),
    })
    .unwrap();
    // Raw NCAV = 1000 - (100 + 50 + 150 + 50) = 650.

    // 1. Profitable cash-rich net-net with pre-ASC 842 leases (100) and preferred arrears (50) ->
    //    adjusted NCAV = 500, SelfFunding, YoY preservation = 500 / 400 = 1.25.
    let layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: nn_usd(500),
        restricted_cash: nn_usd(0),
        cross_shareholdings_and_investments: nn_usd(0),
        equity_method_investments: nn_usd(0),
        non_depreciable_land: nn_usd(0),
        lifo_reserve: nn_usd(0),
        right_of_use_assets: nn_usd(0),
        lease_liabilities: nn_usd(100),
        lease_regime: LeaseAccountingRegime::PreCapitalizationOffBalanceSheet,
        subsidiary_debt: nn_usd(100),
        parent_debt: nn_usd(100),
        underfunded_pension_liability: nn_usd(0),
        non_controlling_interest: nn_usd(20),
        preferred_equity_effective_par: nn_usd(30),
        cumulative_preferred_arrears: nn_usd(50),
    })
    .unwrap();
    let adj = NetNetClaimAdjustments::from_corporate_structure_layer(
        &layer,
        NetNetCashConvention::ExcludedFromCashAssets,
        PensionBalanceSheetRecognition::OffBalanceSheet,
        PreferredArrearsRecognition::ExcludedFromPriorEquityClaims,
    )
    .unwrap();
    let healthy = NetNetSurvivalAssessment::try_new(&floors, adj, usd(40), Some(usd(400))).unwrap();
    assert_eq!(healthy.adjusted_ncav(), usd(500));
    assert_eq!(
        healthy.unrestricted_cash_share_of_current_assets(),
        Some(Decimal::new(5, 1))
    );
    assert_eq!(
        healthy.receivables_share_of_current_assets(),
        Some(Decimal::new(3, 1))
    );
    assert_eq!(
        healthy.inventory_share_of_current_assets(),
        Some(Decimal::new(2, 1))
    );
    assert_eq!(
        healthy.burn_runway(),
        NetNetBurnRunway::SelfFunding {
            adjusted_ncav: nn_usd(500),
            annual_free_cash_flow: nn_usd(40),
        }
    );
    assert_eq!(healthy.yoy_ncav_change(), Some(usd(100)));
    assert_eq!(
        healthy.yoy_ncav_preservation_ratio(),
        Some(Decimal::new(125, 2))
    );

    // 2. Burning $100/year -> Eroding with 5-year runway.
    let burning = NetNetSurvivalAssessment::try_new(&floors, adj, usd(-100), None).unwrap();
    assert_eq!(
        burning.burn_runway(),
        NetNetBurnRunway::Eroding {
            adjusted_ncav: nn_usd(500),
            annual_cash_burn: nn_usd(100),
            runway_years: Decimal::from(5),
        }
    );
}

#[test]
fn net_net_survival_assessment_handles_included_arrears_and_pension_coverage() {
    let floors = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: nn_usd(500),
        receivables: nn_usd(300),
        inventories: nn_usd(200),
        other_current_assets: nn_usd(0),
        net_fixed_and_misc_tangible_assets: nn_usd(400),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(100),
        short_term_debt: nn_usd(50),
        non_current_liabilities: nn_usd(150),
        prior_equity_claims: nn_usd(100), // includes 20 NCI + 30 pref par + 50 arrears
    })
    .unwrap();

    // When floors.prior_equity_claims() already includes arrears, IncludedInPriorEquityClaims
    // validates full coverage without double-deducting arrears (600 - 100 lease = 500).
    let layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: nn_usd(500),
        restricted_cash: nn_usd(0),
        cross_shareholdings_and_investments: nn_usd(0),
        equity_method_investments: nn_usd(0),
        non_depreciable_land: nn_usd(0),
        lifo_reserve: nn_usd(0),
        right_of_use_assets: nn_usd(0),
        lease_liabilities: nn_usd(100),
        lease_regime: LeaseAccountingRegime::PreCapitalizationOffBalanceSheet,
        subsidiary_debt: nn_usd(100),
        parent_debt: nn_usd(100),
        underfunded_pension_liability: nn_usd(0),
        non_controlling_interest: nn_usd(20),
        preferred_equity_effective_par: nn_usd(30),
        cumulative_preferred_arrears: nn_usd(50),
    })
    .unwrap();
    let adj_inc = NetNetClaimAdjustments::from_corporate_structure_layer(
        &layer,
        NetNetCashConvention::ExcludedFromCashAssets,
        PensionBalanceSheetRecognition::OffBalanceSheet,
        PreferredArrearsRecognition::IncludedInPriorEquityClaims,
    )
    .unwrap();
    let assessed = NetNetSurvivalAssessment::try_new(&floors, adj_inc, usd(10), None).unwrap();
    assert_eq!(assessed.adjusted_ncav(), usd(500));

    // Contradictory on-sheet pension with zero non_current_liabilities fails closed even
    // when short_term_debt alone would cover the aggregate.
    let zero_ncl = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: nn_usd(500),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_and_misc_tangible_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(100),
        non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
    })
    .unwrap();
    let bad_pension = NetNetClaimAdjustments {
        covered_non_current_pension: nn_usd(100),
        ..NetNetClaimAdjustments::zero(USD)
    };
    assert_eq!(
        NetNetSurvivalAssessment::try_new(&zero_ncl, bad_pension, usd(0), None),
        Err(InvalidNetNetAssessment::NonCurrentPensionExceedsBalance {
            claimed: nn_usd(100),
            non_current_liabilities: nn_usd(0),
        })
    );
}

#[test]
fn net_net_survival_assessment_rejects_contradictory_covered_claims_and_currency_mismatch() {
    let floors = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: nn_usd(500),
        receivables: nn_usd(300),
        inventories: nn_usd(200),
        other_current_assets: nn_usd(0),
        net_fixed_and_misc_tangible_assets: nn_usd(400),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(100),
        short_term_debt: nn_usd(50),
        non_current_liabilities: nn_usd(150),
        prior_equity_claims: nn_usd(50),
    })
    .unwrap();

    // Contradictory covered liabilities or prior equity claims fail closed.
    let bad_claims = NetNetClaimAdjustments {
        covered_debt_and_leases: nn_usd(250), // > short_term (50) + non_current (150) = 200
        ..NetNetClaimAdjustments::zero(USD)
    };
    assert_eq!(
        NetNetSurvivalAssessment::try_new(&floors, bad_claims, usd(0), None),
        Err(InvalidNetNetAssessment::NonTradeLiabilitiesExceedBalance {
            covered_debt_and_leases: nn_usd(250),
            covered_non_current_pension: nn_usd(0),
            short_term_debt: nn_usd(50),
            non_current_liabilities: nn_usd(150),
        })
    );

    // Sub-ULP excess (covered debt 10 + pension 1e-28 vs 10 non-current liabilities)
    // still returns NonTradeLiabilitiesExceedBalance with exact unrounded constituents.
    let tiny = NonNegativeMoney::new(
        Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
        USD,
    )
    .unwrap();
    let ten_floor = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: nn_usd(100),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_and_misc_tangible_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        non_current_liabilities: nn_usd(10),
        prior_equity_claims: nn_usd(0),
    })
    .unwrap();
    let sub_ulp_excess = NetNetClaimAdjustments {
        covered_debt_and_leases: nn_usd(10),
        covered_non_current_pension: tiny,
        ..NetNetClaimAdjustments::zero(USD)
    };
    assert_eq!(
        NetNetSurvivalAssessment::try_new(&ten_floor, sub_ulp_excess, usd(0), None),
        Err(InvalidNetNetAssessment::NonTradeLiabilitiesExceedBalance {
            covered_debt_and_leases: nn_usd(10),
            covered_non_current_pension: tiny,
            short_term_debt: nn_usd(0),
            non_current_liabilities: nn_usd(10),
        })
    );
    let bad_prior = NetNetClaimAdjustments {
        covered_prior_equity_claims: nn_usd(80), // > prior_equity_claims (50)
        ..NetNetClaimAdjustments::zero(USD)
    };
    assert_eq!(
        NetNetSurvivalAssessment::try_new(&floors, bad_prior, usd(0), None),
        Err(InvalidNetNetAssessment::PriorEquityClaimsExceedBalance {
            claimed: nn_usd(80),
            prior_equity_claims: nn_usd(50),
        })
    );
    let bad_ccy = NetNetClaimAdjustments {
        restricted_cash_encumbrance: nn_eur(10),
        ..NetNetClaimAdjustments::zero(USD)
    };
    assert!(matches!(
        NetNetSurvivalAssessment::try_new(&floors, bad_ccy, usd(0), None),
        Err(InvalidNetNetAssessment::Arithmetic(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
}

#[test]
fn net_net_survival_assessment_rejects_mismatched_corporate_layer_cash_under_both_conventions() {
    // Contradictory corporate-layer cash balance fails closed under both conventions:
    // layer has 100 unrestricted + 20 restricted (120 combined) vs floor with 20 cash.
    let cash_layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: nn_usd(100),
        restricted_cash: nn_usd(20),
        cross_shareholdings_and_investments: nn_usd(0),
        equity_method_investments: nn_usd(0),
        non_depreciable_land: nn_usd(0),
        lifo_reserve: nn_usd(0),
        right_of_use_assets: nn_usd(0),
        lease_liabilities: nn_usd(0),
        lease_regime: LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
        subsidiary_debt: nn_usd(0),
        parent_debt: nn_usd(0),
        underfunded_pension_liability: nn_usd(0),
        non_controlling_interest: nn_usd(0),
        preferred_equity_effective_par: nn_usd(0),
        cumulative_preferred_arrears: nn_usd(0),
    })
    .unwrap();
    let low_cash_floor = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: nn_usd(20),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_and_misc_tangible_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
    })
    .unwrap();
    let adj_inc_cash = NetNetClaimAdjustments::from_corporate_structure_layer(
        &cash_layer,
        NetNetCashConvention::IncludedInCashAssets,
        PensionBalanceSheetRecognition::OffBalanceSheet,
        PreferredArrearsRecognition::ExcludedFromPriorEquityClaims,
    )
    .unwrap();
    assert_eq!(
        NetNetSurvivalAssessment::try_new(&low_cash_floor, adj_inc_cash, usd(0), None),
        Err(InvalidNetNetAssessment::CashBalanceMismatch {
            expected: nn_usd(120),
            actual: nn_usd(20),
        })
    );
    let adj_excl_cash = NetNetClaimAdjustments::from_corporate_structure_layer(
        &cash_layer,
        NetNetCashConvention::ExcludedFromCashAssets,
        PensionBalanceSheetRecognition::OffBalanceSheet,
        PreferredArrearsRecognition::ExcludedFromPriorEquityClaims,
    )
    .unwrap();
    assert_eq!(
        NetNetSurvivalAssessment::try_new(&low_cash_floor, adj_excl_cash, usd(0), None),
        Err(InvalidNetNetAssessment::CashBalanceMismatch {
            expected: nn_usd(100),
            actual: nn_usd(20),
        })
    );

    // Mixed-scale valid balance sheet (trade 0.5, short-term 0.5, non-current 10^28 ->
    // total liabilities 10^28 + 1) succeeds with NetNetClaimAdjustments::zero even though
    // intermediate short_term + non_current (10^28 + 0.5) cannot fit in Decimal.
    let ten_28 = Decimal::from_str_exact("10000000000000000000000000000").unwrap();
    let half = Decimal::new(5, 1);
    let mixed_floor = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: nn_usd(0),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_and_misc_tangible_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: NonNegativeMoney::new(half, USD).unwrap(),
        short_term_debt: NonNegativeMoney::new(half, USD).unwrap(),
        non_current_liabilities: NonNegativeMoney::new(ten_28, USD).unwrap(),
        prior_equity_claims: nn_usd(0),
    })
    .unwrap();
    let mixed_res = NetNetSurvivalAssessment::try_new(
        &mixed_floor,
        NetNetClaimAdjustments::zero(USD),
        usd(0),
        None,
    )
    .unwrap();
    assert_eq!(mixed_res.adjusted_ncav().amount(), -(ten_28 + Decimal::ONE));
}

#[test]
fn exact_rational_rejects_magnitude_overflow_and_handles_scale_boundary_nearest_even() {
    // Decimal::MAX + 0.1 must return None rather than saturating to Decimal::MAX.
    let over = ExactRational::from_decimal(Decimal::MAX)
        .add(&ExactRational::from_decimal(Decimal::new(1, 1)));
    assert_eq!(over.to_rounded_decimal(), None);

    // Scale-boundary precision: 3.9614081257132168796771975168 / 0.5 =
    // 7.9228162514264337593543950336, closer to 7.9228162514264337593543950335 (dist 1e-28)
    // than 7.922816251426433759354395034 (dist 4e-28), for both signs.
    let num = Decimal::from_str_exact("3.9614081257132168796771975168").unwrap();
    let half = Decimal::new(5, 1);
    let expected_low = Decimal::from_str_exact("7.9228162514264337593543950335").unwrap();
    assert_eq!(
        ExactRational::from_decimal_ratio(num, half)
            .unwrap()
            .to_rounded_decimal(),
        Some(expected_low)
    );
    assert_eq!(
        ExactRational::from_decimal_ratio(-num, half)
            .unwrap()
            .to_rounded_decimal(),
        Some(-expected_low)
    );

    // Exact midpoint 7.92281625142643375935439503375 ties to even -> 7.922816251426433759354395034.
    let expected_high = Decimal::from_str_exact("7.922816251426433759354395034").unwrap();
    let mid_pos = ExactRational::from_decimal(expected_low)
        .average(&ExactRational::from_decimal(expected_high));
    assert_eq!(mid_pos.to_rounded_decimal(), Some(expected_high));
    assert_eq!(
        ExactRational::zero().sub(&mid_pos).to_rounded_decimal(),
        Some(-expected_high)
    );

    let vals = vec![
        ExactRational::from_decimal(Decimal::from(1)),
        ExactRational::from_decimal(Decimal::from(2)),
        ExactRational::from_decimal(Decimal::from(10)),
    ];
    let (med, mad) = exact_median_and_mad(&vals).unwrap();
    assert_eq!(med.to_rounded_decimal(), Some(Decimal::from(2)));
    assert_eq!(mad.to_rounded_decimal(), Some(Decimal::from(1)));
}

#[test]
fn cost_of_growth_scale_boundary_regression_matches_exact_rounded_reference() {
    // Regression for scale-26 + scale-27 rounding boundary: nta=2390, ebit=3, growth=0.1
    // produces exact 239/3 and -236/3, whose rounded outputs match exact references individually.
    let cap = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: nn_usd(2_390),
        inventories: nn_usd(0),
        net_operating_ppe: nn_usd(0),
        trade_payables_and_accruals: nn_usd(0),
        deferred_revenue: nn_usd(0),
        revenue: nn_usd(100_000),
        recurring_ebit: usd(3),
    })
    .unwrap();
    let g = Decimal::new(1_000, 4);
    let profile = CostOfGrowthProfile::from_operating_capital(&cap, g).unwrap();
    let expected_reinv = ExactRational::from_decimal_ratio(Decimal::from(239), Decimal::from(3))
        .unwrap()
        .to_rounded_decimal()
        .unwrap();
    let expected_dist = ExactRational::from_decimal_ratio(Decimal::from(-236), Decimal::from(3))
        .unwrap()
        .to_rounded_decimal()
        .unwrap();
    assert!(!profile.is_self_funded_at_target_growth());
    assert!(matches!(
        profile.outcome(),
        GrowthFundingOutcome::PositiveCapitalRequired {
            required_reinvestment_rate,
            distributable_earnings_share,
            ..
        } if required_reinvestment_rate == expected_reinv
            && distributable_earnings_share == expected_dist
    ));
}

proptest! {
    #[test]
    fn cost_of_growth_reinvestment_and_distributable_shares_satisfy_independent_integer_oracle(
        nta in 1_i64..100_000,
        ebit in 1_i64..100_000,
        growth_bps in 0_i64..5_000,
    ) {
        let cap = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
            receivables: nn_usd(nta),
            inventories: nn_usd(0),
            net_operating_ppe: nn_usd(0),
            trade_payables_and_accruals: nn_usd(0),
            deferred_revenue: nn_usd(0),
            revenue: nn_usd(100_000),
            recurring_ebit: usd(ebit),
        })
        .unwrap();
        let g = Decimal::new(growth_bps, 4);
        let profile = CostOfGrowthProfile::from_operating_capital(&cap, g).unwrap();

        // Independent raw-BigInt cross-product oracle (not reusing ExactRational):
        // exact reinvestment = (nta * growth_bps) / (ebit * 10_000),
        // exact distributable = (ebit * 10_000 - nta * growth_bps) / (ebit * 10_000).
        let exact_den = BigInt::from(ebit) * BigInt::from(10_000_i64);
        let reinv_num = BigInt::from(nta) * BigInt::from(growth_bps);
        let dist_num = &exact_den - &reinv_num;
        prop_assert_eq!(
            profile.is_self_funded_at_target_growth(),
            dist_num >= BigInt::from(0_i64)
        );
        if let GrowthFundingOutcome::PositiveCapitalRequired {
            required_reinvestment_rate,
            distributable_earnings_share,
            ..
        } = profile.outcome()
        {
            let check_half_ulp = |out: Decimal, num: &BigInt| -> bool {
                // Verify |out - num/exact_den| <= 0.5 * 10^(-out.scale())
                // i.e. 2 * |out.mantissa() * exact_den - num * 10^scale| <= exact_den.
                let ten_s = BigInt::from(10_u8).pow(out.scale());
                let lhs = (BigInt::from(out.mantissa()) * &exact_den - num * &ten_s).magnitude().clone();
                (lhs << 1usize) <= *exact_den.magnitude()
            };
            prop_assert!(check_half_ulp(required_reinvestment_rate, &reinv_num));
            prop_assert!(check_half_ulp(distributable_earnings_share, &dist_num));
        } else {
            prop_assert!(false, "expected PositiveCapitalRequired");
        }
    }
}
