use proptest::prelude::*;
use rust_decimal::Decimal;

use crate::{
    BalanceSheetEquation, CashBridge, Currency, DebtRollForward, EarningsCashBacking, EquityBridge,
    FixedAssetRollForward, IntangibleRollForward, InvalidDebtRollForward,
    InvalidIntangibleRollForward, InvalidThreeStatementArticulation, Money, MoneyError,
    NonNegativeMoney, OperatingCashFlowArticulation, OperatingCashFlowArticulationInput,
    ThreeStatementArticulation, ThreeStatementArticulationInput,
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

#[test]
fn intangible_and_debt_roll_forwards_enforce_non_negative_floors_and_currency() {
    let intang = IntangibleRollForward::try_new(
        usd_nn(dec!(200)),
        usd_nn(dec!(80)),
        usd_nn(dec!(20)),
        usd_nn(dec!(10)),
        usd(dec!(-5)),
    )
    .unwrap();
    assert_eq!(intang.ending_intangibles(), usd_nn(dec!(245)));
    assert_eq!(intang.net_additions_after_charges().unwrap(), usd(dec!(50)));

    assert_eq!(
        IntangibleRollForward::try_new(
            usd_nn(dec!(50)),
            usd_nn(dec!(0)),
            usd_nn(dec!(30)),
            usd_nn(dec!(25)),
            usd(dec!(0)),
        ),
        Err(InvalidIntangibleRollForward::NegativeEndingIntangibles {
            currency: Currency::USD,
        })
    );

    let debt = DebtRollForward::try_new(
        usd_nn(dec!(400)),
        usd_nn(dec!(100)),
        usd_nn(dec!(180)),
        usd(dec!(30)), // e.g., new capitalized lease
    )
    .unwrap();
    assert_eq!(debt.ending_debt(), usd_nn(dec!(350)));
    assert_eq!(debt.net_cash_debt_flow().unwrap(), usd(dec!(-80)));

    assert_eq!(
        DebtRollForward::try_new(
            usd_nn(dec!(100)),
            usd_nn(dec!(0)),
            usd_nn(dec!(120)),
            usd(dec!(0)),
        ),
        Err(InvalidDebtRollForward::NegativeEndingDebt {
            currency: Currency::USD,
        })
    );

    assert!(matches!(
        DebtRollForward::try_new(
            usd_nn(dec!(100)),
            eur_nn(dec!(10)),
            usd_nn(dec!(0)),
            usd(dec!(0)),
        ),
        Err(InvalidDebtRollForward::Arithmetic(
            MoneyError::CurrencyMismatch { .. }
        ))
    ));
}

#[test]
fn operating_cash_flow_articulation_separates_cash_backed_sbc_and_accrual_heavy_firms() {
    // High-SBC cash-backed software firm: NI 100, Dep 20, Amort 10, SBC 40, DefRev +30 -> OCF 200,
    // SBC-adjusted OCF = 160, Accruals = -100, Sloan ratio = -100 / 1000 = -0.10.
    let software = OperatingCashFlowArticulation::try_new(OperatingCashFlowArticulationInput {
        net_income: usd(dec!(100)),
        depreciation_ppe: usd_nn(dec!(20)),
        intangible_amortization: usd_nn(dec!(10)),
        intangible_and_ppe_impairments: usd_nn(dec!(0)),
        stock_based_compensation: usd_nn(dec!(40)),
        deferred_income_tax_expense: usd(dec!(0)),
        undistributed_affiliate_income: usd(dec!(0)),
        delta_receivables: usd(dec!(0)),
        delta_inventories: usd(dec!(0)),
        delta_other_current_assets: usd(dec!(0)),
        delta_trade_payables_and_accruals: usd(dec!(0)),
        delta_deferred_revenue: usd(dec!(30)),
        delta_other_operating_liabilities: usd(dec!(0)),
        other_non_cash_operating_adjustments: usd(dec!(0)),
        beginning_total_assets: usd_nn(dec!(900)),
        ending_total_assets: usd_nn(dec!(1100)),
    })
    .unwrap();
    assert_eq!(software.derived_operating_cash_flow(), usd(dec!(200)));
    assert_eq!(software.sbc_adjusted_operating_cash_flow(), usd(dec!(160)));
    assert_eq!(software.total_accruals(), usd(dec!(-100)));
    assert_eq!(software.sloan_accrual_ratio(), Some(dec!(-0.1)));
    assert_eq!(software.cash_conversion_ratio(), Some(dec!(2)));
    assert_eq!(
        software.sbc_adjusted_cash_conversion_ratio(),
        Some(dec!(1.6))
    );
    assert_eq!(software.sbc_share_of_operating_cash_flow(), Some(dec!(0.2)));
    assert_eq!(
        software.earnings_cash_backing(),
        EarningsCashBacking::CashBacked
    );

    // Accrual-heavy distributor: NI 100, AR +90, Inv +60, AP +20, Dep 10 -> OCF = 100 + 10 - 130 = -20.
    let accrual_heavy =
        OperatingCashFlowArticulation::try_new(OperatingCashFlowArticulationInput {
            net_income: usd(dec!(100)),
            depreciation_ppe: usd_nn(dec!(10)),
            intangible_amortization: usd_nn(dec!(0)),
            intangible_and_ppe_impairments: usd_nn(dec!(0)),
            stock_based_compensation: usd_nn(dec!(0)),
            deferred_income_tax_expense: usd(dec!(0)),
            undistributed_affiliate_income: usd(dec!(0)),
            delta_receivables: usd(dec!(90)),
            delta_inventories: usd(dec!(60)),
            delta_other_current_assets: usd(dec!(0)),
            delta_trade_payables_and_accruals: usd(dec!(20)),
            delta_deferred_revenue: usd(dec!(0)),
            delta_other_operating_liabilities: usd(dec!(0)),
            other_non_cash_operating_adjustments: usd(dec!(0)),
            beginning_total_assets: usd_nn(dec!(1000)),
            ending_total_assets: usd_nn(dec!(1000)),
        })
        .unwrap();
    assert_eq!(accrual_heavy.derived_operating_cash_flow(), usd(dec!(-20)));
    assert_eq!(accrual_heavy.total_accruals(), usd(dec!(120)));
    assert_eq!(accrual_heavy.sloan_accrual_ratio(), Some(dec!(0.12)));
    assert_eq!(
        accrual_heavy.earnings_cash_backing(),
        EarningsCashBacking::AccrualHeavy
    );
    assert_eq!(accrual_heavy.sbc_share_of_operating_cash_flow(), None);

    // Strict JSON rejects over-precision monetary amounts.
    let input_json = serde_json::to_string(&OperatingCashFlowArticulationInput {
        net_income: usd(dec!(100)),
        depreciation_ppe: usd_nn(dec!(0)),
        intangible_amortization: usd_nn(dec!(0)),
        intangible_and_ppe_impairments: usd_nn(dec!(0)),
        stock_based_compensation: usd_nn(dec!(0)),
        deferred_income_tax_expense: usd(dec!(0)),
        undistributed_affiliate_income: usd(dec!(0)),
        delta_receivables: usd(dec!(0)),
        delta_inventories: usd(dec!(0)),
        delta_other_current_assets: usd(dec!(0)),
        delta_trade_payables_and_accruals: usd(dec!(0)),
        delta_deferred_revenue: usd(dec!(0)),
        delta_other_operating_liabilities: usd(dec!(0)),
        other_non_cash_operating_adjustments: usd(dec!(0)),
        beginning_total_assets: usd_nn(dec!(100)),
        ending_total_assets: usd_nn(dec!(100)),
    })
    .unwrap();
    let bad = input_json.replace("\"100\"", "\"1.00000000000000000000000000001\"");
    assert!(serde_json::from_str::<OperatingCashFlowArticulationInput>(&bad).is_err());
}

fn sample_articulation_input() -> ThreeStatementArticulationInput {
    // Opening: Cash 200, AR 100, Inv 100, PP&E 400, Intangibles 200 -> Assets 1000;
    // Payables 100, Debt 400 -> Liab 500; Equity 500.
    // Flows: NI 120, Dep 40, IntangAmort 15, SBC 25, AR +30, Inv +10, AP +20 -> OCF 180;
    // CapEx 60, IntangAdd 25 -> ICF -85; Debt repaid 50, Div 30 -> FCF -80;
    // Ending: Cash 215, AR 130, Inv 110, PP&E 420, Intang 210 -> Assets 1085;
    // AP 120, Debt 350 -> Liab 470; Equity 500 + 120 + (25 - 30) = 615.
    let beg_bs = BalanceSheetEquation::try_new(usd(dec!(500)), usd(dec!(500))).unwrap();
    let end_bs = BalanceSheetEquation::try_new(usd(dec!(470)), usd(dec!(615))).unwrap();
    let cash_bridge = CashBridge::try_new(
        usd_nn(dec!(200)),
        usd(dec!(180)),
        usd(dec!(-85)),
        usd(dec!(-80)),
        usd(dec!(0)),
        usd(dec!(0)),
    )
    .unwrap();
    let equity_bridge = EquityBridge::try_new(
        usd(dec!(500)),
        usd(dec!(120)),
        usd(dec!(0)),
        usd(dec!(-5)),
        usd(dec!(0)),
        usd(dec!(0)),
    )
    .unwrap();
    let ppe_rf = FixedAssetRollForward::try_new(
        usd_nn(dec!(400)),
        usd_nn(dec!(60)),
        usd_nn(dec!(40)),
        usd_nn(dec!(0)),
        usd(dec!(0)),
    )
    .unwrap();
    let intang_rf = IntangibleRollForward::try_new(
        usd_nn(dec!(200)),
        usd_nn(dec!(25)),
        usd_nn(dec!(15)),
        usd_nn(dec!(0)),
        usd(dec!(0)),
    )
    .unwrap();
    let debt_rf = DebtRollForward::try_new(
        usd_nn(dec!(400)),
        usd_nn(dec!(0)),
        usd_nn(dec!(50)),
        usd(dec!(0)),
    )
    .unwrap();
    let ocf = OperatingCashFlowArticulation::try_new(OperatingCashFlowArticulationInput {
        net_income: usd(dec!(120)),
        depreciation_ppe: usd_nn(dec!(40)),
        intangible_amortization: usd_nn(dec!(15)),
        intangible_and_ppe_impairments: usd_nn(dec!(0)),
        stock_based_compensation: usd_nn(dec!(25)),
        deferred_income_tax_expense: usd(dec!(0)),
        undistributed_affiliate_income: usd(dec!(0)),
        delta_receivables: usd(dec!(30)),
        delta_inventories: usd(dec!(10)),
        delta_other_current_assets: usd(dec!(0)),
        delta_trade_payables_and_accruals: usd(dec!(20)),
        delta_deferred_revenue: usd(dec!(0)),
        delta_other_operating_liabilities: usd(dec!(0)),
        other_non_cash_operating_adjustments: usd(dec!(0)),
        beginning_total_assets: usd_nn(dec!(1000)),
        ending_total_assets: usd_nn(dec!(1085)),
    })
    .unwrap();

    ThreeStatementArticulationInput {
        beginning_balance_sheet: beg_bs,
        ending_balance_sheet: end_bs,
        cash_bridge,
        equity_bridge,
        fixed_asset_roll_forward: ppe_rf,
        intangible_roll_forward: intang_rf,
        debt_roll_forward: debt_rf,
        ocf_articulation: ocf,
        other_non_cash_asset_change: usd(dec!(0)),
        other_non_debt_liability_change: usd(dec!(0)),
    }
}

#[test]
fn three_statement_articulation_proves_zero_plug_and_rejects_leaks() {
    let base = sample_articulation_input();
    let articulated = ThreeStatementArticulation::try_new(base).unwrap();
    assert_eq!(articulated.free_cash_flow(), usd(dec!(120))); // 180 - 60
    assert_eq!(articulated.sbc_adjusted_free_cash_flow(), usd(dec!(95))); // 180 - 25 - 60
    assert_eq!(articulated.net_debt_change(), usd(dec!(-65))); // debt -50, cash +15 -> net debt -65

    // Inject a 1-cent asset plug leak -> must fail closed with AssetArticulationResidual!
    let mut leaked = base;
    leaked.other_non_cash_asset_change = usd(dec!(0.01));
    assert_eq!(
        ThreeStatementArticulation::try_new(leaked),
        Err(
            InvalidThreeStatementArticulation::AssetArticulationResidual {
                residual: usd(dec!(0.01)),
            }
        )
    );

    // Inject a 1-cent liability plug leak -> must fail closed with LiabilityArticulationResidual!
    let mut liab_leak = base;
    liab_leak.other_non_debt_liability_change = usd(dec!(-0.01));
    assert_eq!(
        ThreeStatementArticulation::try_new(liab_leak),
        Err(
            InvalidThreeStatementArticulation::LiabilityArticulationResidual {
                residual: usd(dec!(-0.01)),
            }
        )
    );

    // Cross-statement OCF mismatch rejected.
    let mut bad_ocf = base;
    bad_ocf.cash_bridge = CashBridge::try_new(
        usd_nn(dec!(200)),
        usd(dec!(179)),
        usd(dec!(-85)),
        usd(dec!(-80)),
        usd(dec!(0)),
        usd(dec!(0)),
    )
    .unwrap();
    assert!(matches!(
        ThreeStatementArticulation::try_new(bad_ocf),
        Err(InvalidThreeStatementArticulation::OperatingCashFlowMismatch { .. })
    ));

    // Cross-statement Asset boundary mismatch rejected.
    let mut bad_assets = base;
    bad_assets.ending_balance_sheet =
        BalanceSheetEquation::try_new(usd(dec!(471)), usd(dec!(615))).unwrap();
    assert!(matches!(
        ThreeStatementArticulation::try_new(bad_assets),
        Err(InvalidThreeStatementArticulation::AssetBoundaryMismatch { .. })
    ));
}

#[test]
fn three_statement_rejects_constant_offset_stocks_da_discrepancies_and_inexact_residuals() {
    let base = sample_articulation_input();

    // 1) Constant cash offset (+1800) leaves every delta identical, but cash (2000) > total assets (1000).
    let mut inflated_cash = base;
    inflated_cash.cash_bridge = CashBridge::try_new(
        usd_nn(dec!(2000)),
        usd(dec!(180)),
        usd(dec!(-85)),
        usd(dec!(-80)),
        usd(dec!(0)),
        usd(dec!(0)),
    )
    .unwrap();
    assert_eq!(
        ThreeStatementArticulation::try_new(inflated_cash),
        Err(InvalidThreeStatementArticulation::AssetStockExceedsTotalAssets)
    );

    // 2) Constant debt offset (+200) leaves delta debt identical, but debt (600) > total liabilities (500).
    let mut inflated_debt = base;
    inflated_debt.debt_roll_forward = DebtRollForward::try_new(
        usd_nn(dec!(600)),
        usd_nn(dec!(0)),
        usd_nn(dec!(50)),
        usd(dec!(0)),
    )
    .unwrap();
    assert_eq!(
        ThreeStatementArticulation::try_new(inflated_debt),
        Err(InvalidThreeStatementArticulation::DebtExceedsTotalLiabilities)
    );

    // 3) Offsetting D&A shift in OCF (dep 40->55, amort 15->0) keeps OCF at 180,
    // but conflicts with PP&E and intangible roll-forwards -> must fail closed!
    let mut shifted_da = base;
    shifted_da.ocf_articulation =
        OperatingCashFlowArticulation::try_new(OperatingCashFlowArticulationInput {
            net_income: usd(dec!(120)),
            depreciation_ppe: usd_nn(dec!(55)),
            intangible_amortization: usd_nn(dec!(0)),
            intangible_and_ppe_impairments: usd_nn(dec!(0)),
            stock_based_compensation: usd_nn(dec!(25)),
            deferred_income_tax_expense: usd(dec!(0)),
            undistributed_affiliate_income: usd(dec!(0)),
            delta_receivables: usd(dec!(30)),
            delta_inventories: usd(dec!(10)),
            delta_other_current_assets: usd(dec!(0)),
            delta_trade_payables_and_accruals: usd(dec!(20)),
            delta_deferred_revenue: usd(dec!(0)),
            delta_other_operating_liabilities: usd(dec!(0)),
            other_non_cash_operating_adjustments: usd(dec!(0)),
            beginning_total_assets: usd_nn(dec!(1000)),
            ending_total_assets: usd_nn(dec!(1085)),
        })
        .unwrap();
    assert!(matches!(
        ThreeStatementArticulation::try_new(shifted_da),
        Err(InvalidThreeStatementArticulation::DepreciationMismatch { .. })
    ));

    // 4) Mixed-scale residual (10 - 1e-28 = 9.999...9999, 29 digits > 96-bit Decimal)
    // cannot be represented without rounding -> propagates MoneyError::Inexact!
    let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").unwrap();
    let mut mixed_residual = base;
    // Change intangible delta from +10 to -1e-28 while adding other_non_cash_asset_change = 20:
    // residual = (-1e-28 + 20) - 10 = 10 - 1e-28 (exact rational, unrepresentable in Decimal!).
    mixed_residual.intangible_roll_forward = IntangibleRollForward::try_new(
        usd_nn(tiny),
        usd_nn(dec!(15)),
        usd_nn(dec!(15)),
        usd_nn(dec!(0)),
        usd(-tiny),
    )
    .unwrap();
    mixed_residual.other_non_cash_asset_change = usd(dec!(20));
    assert_eq!(
        ThreeStatementArticulation::try_new(mixed_residual),
        Err(InvalidThreeStatementArticulation::Money(
            MoneyError::Inexact {
                currency: Currency::USD,
            }
        ))
    );
}

proptest! {
    #[test]
    fn double_entry_constructed_three_statements_always_articulate_with_zero_plug(
        beg_cash in 500i64..5_000,
        beg_ppe in 200i64..2_000,
        beg_intang in 100i64..1_000,
        beg_debt in 100i64..1_500,
        net_income in -200i64..600,
        dep in 0i64..100,
        amort in 0i64..50,
        sbc in 0i64..80,
        d_ar in -50i64..100,
        d_ap in -50i64..100,
        capex in 0i64..200,
        intang_add in 0i64..100,
        debt_issue in 0i64..150,
        debt_repay in 0i64..100,
        dividends in 0i64..100,
    ) {
        let beg_assets = beg_cash + 100 + beg_ppe + beg_intang;
        let beg_liab = 100 + beg_debt;
        let beg_eq = beg_assets - beg_liab;

        let ocf_amt = net_income + dep + amort + sbc - d_ar + d_ap;
        let icf_amt = -(capex + intang_add);
        let fcf_amt = debt_issue - debt_repay - dividends;
        let end_cash = beg_cash + ocf_amt + icf_amt + fcf_amt;
        prop_assume!(end_cash >= 0);

        let end_ppe = beg_ppe + capex - dep;
        let end_intang = beg_intang + intang_add - amort;
        let end_debt = beg_debt + debt_issue - debt_repay;
        let end_liab = (100 + d_ap) + end_debt;
        let end_eq = beg_eq + net_income + (sbc - dividends);
        let end_assets = end_cash + (100 + d_ar) + end_ppe + end_intang;
        prop_assert_eq!(end_assets, end_liab + end_eq);

        let beg_bs = BalanceSheetEquation::try_new(
            usd(Decimal::from(beg_liab)),
            usd(Decimal::from(beg_eq)),
        ).unwrap();
        let end_bs = BalanceSheetEquation::try_new(
            usd(Decimal::from(end_liab)),
            usd(Decimal::from(end_eq)),
        ).unwrap();
        let cash_bridge = CashBridge::try_new(
            usd_nn(Decimal::from(beg_cash)),
            usd(Decimal::from(ocf_amt)),
            usd(Decimal::from(icf_amt)),
            usd(Decimal::from(fcf_amt)),
            usd(dec!(0)),
            usd(dec!(0)),
        ).unwrap();
        let equity_bridge = EquityBridge::try_new(
            usd(Decimal::from(beg_eq)),
            usd(Decimal::from(net_income)),
            usd(dec!(0)),
            usd(Decimal::from(sbc - dividends)),
            usd(dec!(0)),
            usd(dec!(0)),
        ).unwrap();
        let ppe_rf = FixedAssetRollForward::try_new(
            usd_nn(Decimal::from(beg_ppe)),
            usd_nn(Decimal::from(capex)),
            usd_nn(Decimal::from(dep)),
            usd_nn(dec!(0)),
            usd(dec!(0)),
        ).unwrap();
        let intang_rf = IntangibleRollForward::try_new(
            usd_nn(Decimal::from(beg_intang)),
            usd_nn(Decimal::from(intang_add)),
            usd_nn(Decimal::from(amort)),
            usd_nn(dec!(0)),
            usd(dec!(0)),
        ).unwrap();
        let debt_rf = DebtRollForward::try_new(
            usd_nn(Decimal::from(beg_debt)),
            usd_nn(Decimal::from(debt_issue)),
            usd_nn(Decimal::from(debt_repay)),
            usd(dec!(0)),
        ).unwrap();
        let ocf = OperatingCashFlowArticulation::try_new(OperatingCashFlowArticulationInput {
            net_income: usd(Decimal::from(net_income)),
            depreciation_ppe: usd_nn(Decimal::from(dep)),
            intangible_amortization: usd_nn(Decimal::from(amort)),
            intangible_and_ppe_impairments: usd_nn(dec!(0)),
            stock_based_compensation: usd_nn(Decimal::from(sbc)),
            deferred_income_tax_expense: usd(dec!(0)),
            undistributed_affiliate_income: usd(dec!(0)),
            delta_receivables: usd(Decimal::from(d_ar)),
            delta_inventories: usd(dec!(0)),
            delta_other_current_assets: usd(dec!(0)),
            delta_trade_payables_and_accruals: usd(Decimal::from(d_ap)),
            delta_deferred_revenue: usd(dec!(0)),
            delta_other_operating_liabilities: usd(dec!(0)),
            other_non_cash_operating_adjustments: usd(dec!(0)),
            beginning_total_assets: usd_nn(Decimal::from(beg_assets)),
            ending_total_assets: usd_nn(Decimal::from(end_assets)),
        }).unwrap();

        let articulated = ThreeStatementArticulation::try_new(ThreeStatementArticulationInput {
            beginning_balance_sheet: beg_bs,
            ending_balance_sheet: end_bs,
            cash_bridge,
            equity_bridge,
            fixed_asset_roll_forward: ppe_rf,
            intangible_roll_forward: intang_rf,
            debt_roll_forward: debt_rf,
            ocf_articulation: ocf,
            other_non_cash_asset_change: usd(dec!(0)),
            other_non_debt_liability_change: usd(dec!(0)),
        }).unwrap();
        prop_assert_eq!(articulated.free_cash_flow(), usd(Decimal::from(ocf_amt - capex)));
        prop_assert_eq!(
            articulated.net_debt_change(),
            usd(Decimal::from((end_debt - end_cash) - (beg_debt - beg_cash)))
        );
    }
}
