use std::cmp::Ordering;
use std::str::FromStr;

use rust_decimal::Decimal;

use super::bond_coverage::{evaluate_audit_fallback, try_audit_via_kernel as try_cov_via_kernel};
use super::clean_surplus::{evaluate_clean_surplus_money, try_clean_surplus_via_kernel};
use super::convertible_antidilution::compute_adjusted_rational_bigint;
use super::corporate_pyramid::evaluate_pyramid_tiers_bigint;
use super::covenants::{evaluate_audit_bigint, try_audit_via_kernel as try_covenant_via_kernel};
use super::gannon_quality::ExactRational;
use super::income_bond::{evaluate_schedule_money, try_schedule_via_kernel};
use super::participating::{evaluate_allocation_exact, try_allocation_via_kernel};
use super::subsidiary_earnings::{evaluate_reconciliation_bigint, try_reconciliation_via_kernel};
use crate::{
    BasicWeightedAverageShares, CleanSurplusCheck, ConvertibleAntiDilutionAdjustment,
    ConvertibleAntiDilutionClause, ConvertibleAntiDilutionInput, ConvertibleCorporateAction,
    ConvertibleSeniorClaim, CorporatePyramid, CorporatePyramidInput, CovenantRemedy,
    CoverageOutcome, CoveragePeriodSpec, Currency, DilutedEarningPower, EquityBridge,
    IncomeBondAccrualPolicy, IncomeBondPeriodSpec, IncomeBondSchedule, IncomeBondScheduleInput,
    IndentureCovenantAudit, IndentureCovenantAuditInput, IndentureCovenantClause,
    IndentureCovenantKind, InvalidConvertibleAntiDilution, InvalidCorporatePyramid,
    InvalidIncomeBondSchedule, InvalidIndentureCovenantAudit, InvalidMultiYearCoverageAudit,
    InvalidParticipatingAllocation, InvalidSubsidiaryReconciliation, MAX_COVENANT_CLAUSES,
    MAX_COVERAGE_PERIODS, MAX_INCOME_BOND_PERIODS, MAX_PYRAMID_TIERS,
    MAX_UNCONSOLIDATED_SUBSIDIARIES, Money, MultiYearCoverageAudit, MultiYearCoverageInput,
    NonNegativeMoney, ParticipatingCap, ParticipatingSeniorAllocation, ParticipatingSeniorInput,
    PyramidCoverageStatus, PyramidTierLabel, PyramidTierSpec, SeniorClaimKind, SeniorClaimTier,
    SeniorClaimWaterfall, ShareQuantity, ShareQuantityArithmeticError,
    SubsidiaryEarningsDisposition, SubsidiaryHoldingSpec, SubsidiaryLabel, TangibleAssetFloors,
    TangibleAssetFloorsInput, UnconsolidatedSubsidiaryInput,
    UnconsolidatedSubsidiaryReconciliation,
};

fn usd(amount: &str) -> Money {
    Money::new(Decimal::from_str(amount).unwrap(), Currency::USD)
}

fn usd_nn(amount: &str) -> NonNegativeMoney {
    NonNegativeMoney::try_from(usd(amount)).unwrap()
}

fn shares(amount: &str) -> ShareQuantity {
    ShareQuantity::new(Decimal::from_str(amount).unwrap()).unwrap()
}

#[test]
fn central_states_electric_chained_stock_dividends_compose_without_rounding_drift() {
    // Graham and Dodd Ch. 24, p. 314: $118 conversion price followed by a 100%
    // stock dividend (O -> 2O) and a 200% stock dividend (2O -> 6O) gives exact
    // 59/3 ($19.666...) without intermediate decimal drift.
    let step1 = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::WeightedAverage,
        conversion_price_per_share: usd_nn("118"),
        existing_shares: shares("1000"),
        action: ConvertibleCorporateAction::StockSplitOrDividend {
            added_shares: shares("1000"),
        },
    })
    .unwrap();
    assert!(step1.was_adjusted());
    assert_eq!(step1.adjusted_conversion_price_ratio_string(), "59");
    assert_eq!(step1.adjusted_conversion_price_exact(), Some(usd_nn("59")));

    let step2 = step1
        .chain_action(ConvertibleCorporateAction::StockSplitOrDividend {
            added_shares: shares("4000"),
        })
        .unwrap();
    assert_eq!(step2.adjusted_conversion_price_ratio_string(), "59/3");
    assert_eq!(step2.adjusted_conversion_price_exact(), None);

    let direct = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::WeightedAverage,
        conversion_price_per_share: usd_nn("118"),
        existing_shares: shares("1000"),
        action: ConvertibleCorporateAction::StockSplitOrDividend {
            added_shares: shares("5000"),
        },
    })
    .unwrap();
    assert_eq!(step2.cmp_adjusted_price(&direct).unwrap(), Ordering::Equal);
    assert_eq!(
        step2.conversion_shares_rounded(usd_nn("1180")).unwrap(),
        shares("60")
    );
}

#[test]
fn full_ratchet_dominates_weighted_average_and_ignores_accretive_issuances() {
    let base = ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::WeightedAverage,
        conversion_price_per_share: usd_nn("100"),
        existing_shares: shares("1000"),
        action: ConvertibleCorporateAction::ShareIssuance {
            new_shares: shares("500"),
            issue_price_per_share: usd_nn("40"),
        },
    };
    let wa = ConvertibleAntiDilutionAdjustment::try_new(base).unwrap();
    let fr = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::FullRatchet,
        ..base
    })
    .unwrap();

    assert_eq!(wa.adjusted_conversion_price_exact(), Some(usd_nn("80")));
    assert_eq!(fr.adjusted_conversion_price_exact(), Some(usd_nn("40")));
    assert_eq!(fr.cmp_adjusted_price(&wa).unwrap(), Ordering::Less);

    // Accretive issuance at $120 > $100 must not raise the conversion price.
    let accretive = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        action: ConvertibleCorporateAction::ShareIssuance {
            new_shares: shares("500"),
            issue_price_per_share: usd_nn("120"),
        },
        ..base
    })
    .unwrap();
    assert!(!accretive.was_adjusted());
    assert_eq!(
        accretive.adjusted_conversion_price_exact(),
        Some(usd_nn("100"))
    );

    assert_eq!(
        ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
            conversion_price_per_share: usd_nn("0"),
            ..base
        }),
        Err(InvalidConvertibleAntiDilution::ZeroConversionPrice)
    );
}

#[test]
fn antidilution_serde_rejects_overprecision_and_unknown_fields() {
    let over_precision = r#"{
        "clause": "weighted_average",
        "conversion_price_per_share": {"amount": "0.00000000000000000000000000001", "currency": "USD"},
        "existing_shares": "1000",
        "action": {"kind": "stock_split_or_dividend", "added_shares": "1000"}
    }"#;
    assert!(serde_json::from_str::<ConvertibleAntiDilutionInput>(over_precision).is_err());

    let unknown_field = r#"{
        "clause": "weighted_average",
        "conversion_price_per_share": {"amount": "100", "currency": "USD"},
        "existing_shares": "1000",
        "action": {"kind": "stock_split_or_dividend", "added_shares": "1000"},
        "extra": 1
    }"#;
    assert!(serde_json::from_str::<ConvertibleAntiDilutionInput>(unknown_field).is_err());
}

#[test]
fn corporate_pyramid_captures_control_equity_divergence_and_subordination_default() {
    // 4-tier Van Sweringen style pyramid: 51% majority control at every link
    // yields only 0.51^3 = 13.2651% economic equity at the top holding company,
    // while tier-level fixed charges and pari passu guarantees cause top-tier
    // default even though the operating railway covers its own debt 2.5x.
    let input = CorporatePyramidInput {
        operating_income: usd("100"),
        tiers: vec![
            PyramidTierSpec {
                label: PyramidTierLabel::try_new("Operating Railway").unwrap(),
                ownership_of_subsidiary: Decimal::ONE,
                own_fixed_charges: usd_nn("40"),
                joint_and_several_guarantee_charges: usd_nn("0"),
            },
            PyramidTierSpec {
                label: PyramidTierLabel::try_new("Mid HoldCo").unwrap(),
                ownership_of_subsidiary: Decimal::from_str("0.51").unwrap(),
                own_fixed_charges: usd_nn("10"),
                joint_and_several_guarantee_charges: usd_nn("5"),
            },
            PyramidTierSpec {
                label: PyramidTierLabel::try_new("Upper HoldCo").unwrap(),
                ownership_of_subsidiary: Decimal::from_str("0.51").unwrap(),
                own_fixed_charges: usd_nn("5"),
                joint_and_several_guarantee_charges: usd_nn("0"),
            },
            PyramidTierSpec {
                label: PyramidTierLabel::try_new("Top Pyramid Corp").unwrap(),
                ownership_of_subsidiary: Decimal::from_str("0.51").unwrap(),
                own_fixed_charges: usd_nn("4"),
                joint_and_several_guarantee_charges: usd_nn("0"),
            },
        ],
    };

    let pyramid = CorporatePyramid::try_new(&input).unwrap();
    assert!(pyramid.top_tier().is_majority_controlled_chain());
    assert_eq!(
        pyramid.top_tier().cumulative_economic_equity_rounded(),
        Decimal::from_str("0.132651").unwrap()
    );
    assert!(pyramid.has_holding_tier_subordination_default());
    assert!(!pyramid.operating_tier().is_common_equity_wiped_out());
    assert!(pyramid.top_tier().is_common_equity_wiped_out());

    // Overall-basis consolidated coverage must strictly decrease at every
    // leveraged holding tier.
    for pair in pyramid.tiers().windows(2) {
        assert_eq!(pair[1].cmp_overall_coverage(&pair[0]), Some(Ordering::Less));
    }

    // Operating deficit triggers qualitative OperatingDeficit at every tier
    // and cuts off all upstream cash.
    let deficit_pyramid = CorporatePyramid::try_new(&CorporatePyramidInput {
        operating_income: usd("-20"),
        tiers: input.tiers.clone(),
    })
    .unwrap();
    assert!(matches!(
        deficit_pyramid.top_tier().overall_coverage(),
        PyramidCoverageStatus::OperatingDeficit { .. }
    ));
    assert_eq!(deficit_pyramid.top_tier().upstream_cash_rounded(), usd("0"));
}

#[test]
fn corporate_pyramid_serde_enforces_tier_bound_and_exact_decimals() {
    let mut tiers_json = Vec::new();
    for i in 0..=MAX_PYRAMID_TIERS {
        let own = if i == 0 { "1" } else { "0.6" };
        tiers_json.push(format!(
            r#"{{"label":"Tier {i}","ownership_of_subsidiary":"{own}","own_fixed_charges":{{"amount":"1","currency":"USD"}},"joint_and_several_guarantee_charges":{{"amount":"0","currency":"USD"}}}}"#
        ));
    }
    let too_many_json = format!(
        r#"{{"operating_income":{{"amount":"100","currency":"USD"}},"tiers":[{}]}}"#,
        tiers_json.join(",")
    );
    assert!(serde_json::from_str::<CorporatePyramidInput>(&too_many_json).is_err());

    let bad_op_own = CorporatePyramidInput {
        operating_income: usd("100"),
        tiers: vec![PyramidTierSpec {
            label: PyramidTierLabel::try_new("OpCo").unwrap(),
            ownership_of_subsidiary: Decimal::from_str("0.8").unwrap(),
            own_fixed_charges: usd_nn("10"),
            joint_and_several_guarantee_charges: usd_nn("0"),
        }],
    };
    assert_eq!(
        CorporatePyramid::try_new(&bad_op_own),
        Err(InvalidCorporatePyramid::InvalidOperatingOwnership)
    );
}

#[test]
fn full_ratchet_split_fallback_and_zero_issue_price_and_share_errors() {
    // Forces u128 kernel overflow (10^28 * 10^11 = 10^39 > u128::MAX) under
    // FullRatchet: must still apply proportional split formula C*O/(O+N).
    let huge_split = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::FullRatchet,
        conversion_price_per_share: usd_nn("10000000000000000000000000000"),
        existing_shares: shares("100000000000"),
        action: ConvertibleCorporateAction::StockSplitOrDividend {
            added_shares: shares("1"),
        },
    })
    .unwrap();
    assert_eq!(
        huge_split.adjusted_conversion_price_ratio_string(),
        "1000000000000000000000000000000000000000/100000000001"
    );

    // Zero-price ShareIssuance under FullRatchet is rejected so an unusable
    // zero conversion price can never be constructed.
    let zero_ratchet = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::FullRatchet,
        conversion_price_per_share: usd_nn("100"),
        existing_shares: shares("1000"),
        action: ConvertibleCorporateAction::ShareIssuance {
            new_shares: shares("500"),
            issue_price_per_share: usd_nn("0"),
        },
    });
    assert_eq!(
        zero_ratchet,
        Err(InvalidConvertibleAntiDilution::ZeroIssuePriceUnderFullRatchet)
    );

    // Under WeightedAverage, zero-price issuance reduces proportionally and
    // chains cleanly.
    let zero_wa = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::WeightedAverage,
        conversion_price_per_share: usd_nn("100"),
        existing_shares: shares("1000"),
        action: ConvertibleCorporateAction::ShareIssuance {
            new_shares: shares("1000"),
            issue_price_per_share: usd_nn("0"),
        },
    })
    .unwrap();
    assert_eq!(
        zero_wa.adjusted_conversion_price_exact(),
        Some(usd_nn("50"))
    );
    let chained = zero_wa
        .chain_action(ConvertibleCorporateAction::StockSplitOrDividend {
            added_shares: shares("2000"),
        })
        .unwrap();
    assert_eq!(
        chained.adjusted_conversion_price_exact(),
        Some(usd_nn("25"))
    );

    // ShareQuantityArithmeticError::Inexact vs Overflow are preserved distinctly.
    let inexact_shares = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::WeightedAverage,
        conversion_price_per_share: usd_nn("100"),
        existing_shares: shares("10000000000000000000000000000"),
        action: ConvertibleCorporateAction::StockSplitOrDividend {
            added_shares: shares("0.1"),
        },
    });
    assert_eq!(
        inexact_shares,
        Err(InvalidConvertibleAntiDilution::Shares(
            ShareQuantityArithmeticError::Inexact
        ))
    );

    let overflow_shares =
        ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
            clause: ConvertibleAntiDilutionClause::WeightedAverage,
            conversion_price_per_share: usd_nn("100"),
            existing_shares: ShareQuantity::new(Decimal::MAX).unwrap(),
            action: ConvertibleCorporateAction::StockSplitOrDividend {
                added_shares: shares("1"),
            },
        });
    assert_eq!(
        overflow_shares,
        Err(InvalidConvertibleAntiDilution::Shares(
            ShareQuantityArithmeticError::Overflow
        ))
    );
}

#[test]
fn kernel_paths_preserve_mixed_scale_serialization_and_match_bigint_fallbacks() {
    // SeniorClaimWaterfall mixed-scale wire string preservation:
    // earnings = "100", tiers = ["10", "0.25"] -> tier 0 keeps "100" and "10".
    let wf = SeniorClaimWaterfall::try_new(
        usd("100"),
        [
            SeniorClaimTier {
                kind: SeniorClaimKind::FixedInterest,
                periodic_charge: usd_nn("10"),
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::PriorPreferredDividend,
                periodic_charge: usd_nn("0.25"),
            },
        ],
    )
    .unwrap();
    assert_eq!(
        wf.tiers()[0].cumulative_charges().amount().to_string(),
        "10"
    );
    assert_eq!(
        wf.tiers()[0].residual_after_tier().amount().to_string(),
        "90"
    );
    assert_eq!(
        wf.tiers()[0]
            .coverage()
            .ratio()
            .unwrap()
            .earnings()
            .amount()
            .to_string(),
        "100"
    );
    assert_eq!(
        wf.tiers()[1].cumulative_charges().amount().to_string(),
        "10.25"
    );
}

#[test]
fn kernel_paths_preserve_zero_operand_decimal_scales() {
    // Zero-operand scale preservation matching rust_decimal:
    // earnings = "100", charges = ["10", "0.00"] preserves "10" and "90".
    let wf_zero = SeniorClaimWaterfall::try_new(
        usd("100"),
        [
            SeniorClaimTier {
                kind: SeniorClaimKind::FixedInterest,
                periodic_charge: usd_nn("10"),
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::OtherPriorCharge,
                periodic_charge: usd_nn("0.00"),
            },
        ],
    )
    .unwrap();
    assert_eq!(
        wf_zero.tiers()[1].cumulative_charges().amount().to_string(),
        "10"
    );
    assert_eq!(
        wf_zero.tiers()[1]
            .residual_after_tier()
            .amount()
            .to_string(),
        "90"
    );
    assert_eq!(wf_zero.balance_for_common().amount().to_string(), "90");

    // Zero cash ("0.00") minus prior claims ("10") preserves "-10".
    let zero_cash_floors = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: usd_nn("0.00"),
        receivables: usd_nn("0"),
        inventories: usd_nn("0"),
        other_current_assets: usd_nn("0"),
        net_fixed_and_misc_tangible_assets: usd_nn("0"),
        intangible_assets: usd_nn("0"),
        trade_and_accrued_current_liabilities: usd_nn("10"),
        short_term_debt: usd_nn("0"),
        non_current_liabilities: usd_nn("0"),
        prior_equity_claims: usd_nn("0"),
    })
    .unwrap();
    assert_eq!(
        zero_cash_floors.cash_asset_value().amount().to_string(),
        "-10"
    );

    // TangibleAssetFloors trailing-zero normalization preservation on totals.
    let floors = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
        cash_assets: usd_nn("10.50"),
        receivables: usd_nn("9.50"),
        inventories: usd_nn("0"),
        other_current_assets: usd_nn("0"),
        net_fixed_and_misc_tangible_assets: usd_nn("0"),
        intangible_assets: usd_nn("0"),
        trade_and_accrued_current_liabilities: usd_nn("5.25"),
        short_term_debt: usd_nn("4.75"),
        non_current_liabilities: usd_nn("0"),
        prior_equity_claims: usd_nn("0"),
    })
    .unwrap();
    assert_eq!(floors.total_current_assets().amount().to_string(), "20");
    assert_eq!(
        floors.total_current_liabilities().amount().to_string(),
        "10"
    );
    assert_eq!(floors.net_working_capital().amount().to_string(), "10");
    assert_eq!(floors.quick_working_capital().amount().to_string(), "10");

    // DilutedEarningPower trailing-zero normalization on applied dilution.
    let diluted = DilutedEarningPower::try_new(
        usd("100.50"),
        BasicWeightedAverageShares::new(shares("100.00")),
        [ConvertibleSeniorClaim {
            avoided_periodic_charge: usd_nn("9.50"),
            incremental_shares: shares("20.00"),
        }],
    )
    .unwrap();
    assert_eq!(diluted.diluted_earnings().amount().to_string(), "110");
    assert_eq!(
        diluted.diluted_shares().quantity().amount().to_string(),
        "120"
    );
}

#[test]
fn antidilution_and_pyramid_kernel_paths_match_bigint_fallbacks_and_handle_zero_charge_deficit() {
    // Explicit kernel-vs-BigInt fallback equivalence for antidilution and pyramid.
    let wa_adj = ConvertibleAntiDilutionAdjustment::try_new(ConvertibleAntiDilutionInput {
        clause: ConvertibleAntiDilutionClause::WeightedAverage,
        conversion_price_per_share: usd_nn("100"),
        existing_shares: shares("1000"),
        action: ConvertibleCorporateAction::ShareIssuance {
            new_shares: shares("250"),
            issue_price_per_share: usd_nn("50"),
        },
    })
    .unwrap();
    let wa_bigint = compute_adjusted_rational_bigint(
        ConvertibleAntiDilutionClause::WeightedAverage,
        &ExactRational::from_decimal(Decimal::from(100)),
        Decimal::from(1000),
        Decimal::from(250),
        Some(Decimal::from(50)),
    );
    assert_eq!(
        wa_adj.adjusted_conversion_price_ratio_string(),
        wa_bigint.to_ratio_string()
    );

    // Zero charges with negative operating income emits NoPriorCharges with
    // is_fully_covered() == false, and matches BigInt fallback exactly.
    let zero_charge_input = CorporatePyramidInput {
        operating_income: usd("-15.50"),
        tiers: vec![
            PyramidTierSpec {
                label: PyramidTierLabel::try_new("OpCo").unwrap(),
                ownership_of_subsidiary: Decimal::ONE,
                own_fixed_charges: usd_nn("0"),
                joint_and_several_guarantee_charges: usd_nn("0"),
            },
            PyramidTierSpec {
                label: PyramidTierLabel::try_new("HoldCo").unwrap(),
                ownership_of_subsidiary: Decimal::from_str("0.6").unwrap(),
                own_fixed_charges: usd_nn("0"),
                joint_and_several_guarantee_charges: usd_nn("0"),
            },
        ],
    };
    let pyr = CorporatePyramid::try_new(&zero_charge_input).unwrap();
    assert!(matches!(
        pyr.top_tier().overall_coverage(),
        PyramidCoverageStatus::NoPriorCharges {
            is_non_negative_earnings: false,
            ..
        }
    ));
    assert!(!pyr.top_tier().overall_coverage().is_fully_covered());

    let bigint_tiers = evaluate_pyramid_tiers_bigint(
        zero_charge_input.operating_income.amount(),
        &zero_charge_input.tiers,
        &[usd_nn("0"), usd_nn("0")],
    );
    assert_eq!(
        pyr.top_tier().cumulative_economic_equity_ratio_string(),
        bigint_tiers[1].cumulative_equity.to_ratio_string()
    );
}

#[test]
fn clean_surplus_kernel_fast_path_preserves_mixed_scale_serialization() {
    // EquityBridge::try_new(beginning, net_income, oci, owner_tx, reclass, corrections)
    let b0 = EquityBridge::try_new(
        usd("100.00"),
        usd("10.50"),
        usd("-2.50"),
        usd("0.00"),
        usd("0"),
        usd("0"),
    )
    .unwrap();
    let b1 = EquityBridge::try_new(
        usd("108"),
        usd("12.50"),
        usd("0.00"),
        usd("0"),
        usd("0"),
        usd("-3.00"),
    )
    .unwrap();
    let kernel_check = try_clean_surplus_via_kernel(&[b0, b1]).expect("kernel fast path");
    let check = CleanSurplusCheck::try_new([b0, b1]).unwrap();
    let fallback = evaluate_clean_surplus_money(&[b0, b1]).unwrap();
    assert_eq!(check, kernel_check);
    assert_eq!(
        serde_json::to_string(&check).unwrap(),
        serde_json::to_string(&fallback).unwrap()
    );
    assert_eq!(check.period_count(), 2);
    assert_eq!(check.actual_equity_change().amount().to_string(), "17.50");
    // Money::checked_sum normalizes trailing zeros on cumulative totals.
    assert_eq!(
        check.cumulative_reported_net_income().amount().to_string(),
        "23"
    );
    assert_eq!(
        check.cumulative_owner_transactions().amount().to_string(),
        "0"
    );
    assert_eq!(check.indicated_surplus_change().amount().to_string(), "23");
    assert_eq!(
        check
            .cumulative_other_comprehensive_income()
            .amount()
            .to_string(),
        "-2.5"
    );
    assert_eq!(check.cumulative_corrections().amount().to_string(), "-3");
    assert_eq!(
        check.bypass_surplus_discrepancy().amount().to_string(),
        "-5.50"
    );
    assert_eq!(
        check.balance_sheet_adjusted_earnings().amount().to_string(),
        "17.50"
    );

    // Zero-operand scale preservation on single-period clean-surplus check.
    let single = EquityBridge::try_new(
        usd("0.00"),
        usd("5.00"),
        usd("0.000"),
        usd("0"),
        usd("0"),
        usd("0"),
    )
    .unwrap();
    let single_kernel = try_clean_surplus_via_kernel(&[single]).expect("kernel fast path");
    let single_check = CleanSurplusCheck::try_new([single]).unwrap();
    let single_fallback = evaluate_clean_surplus_money(&[single]).unwrap();
    assert_eq!(single_check, single_kernel);
    assert_eq!(
        serde_json::to_string(&single_check).unwrap(),
        serde_json::to_string(&single_fallback).unwrap()
    );

    // Disparate scales forcing common-scale i128 overflow fall back cleanly to Money.
    // 10^12 * 10^28 = 10^40 > i128::MAX, while offsetting 10^-28 movements stay exact.
    let wide = EquityBridge::try_new(
        usd("1000000000000"),
        usd("0.0000000000000000000000000001"),
        usd("-0.0000000000000000000000000001"),
        usd("0"),
        usd("0"),
        usd("0"),
    )
    .unwrap();
    assert!(try_clean_surplus_via_kernel(&[wide]).is_none());
    let wide_check = CleanSurplusCheck::try_new([wide]).unwrap();
    assert_eq!(wide_check.period_count(), 1);
    assert_eq!(
        wide_check.bypass_surplus_discrepancy().amount().to_string(),
        "-0.0000000000000000000000000001"
    );
}

#[test]
fn unconsolidated_subsidiaries_western_pacific_drain_and_bigint_equivalence() {
    // Western Pacific 1925 (Ch. 33, p. 448) + a loss-making affiliate (p. 449).
    let input = UnconsolidatedSubsidiaryInput {
        parent_reported_earnings: usd("4450.00"),
        holdings: vec![
            SubsidiaryHoldingSpec {
                label: SubsidiaryLabel::try_new("Western Pacific RR").unwrap(),
                ownership_share: Decimal::from_str("1").unwrap(),
                subsidiary_earnings: usd("2450.00"),
                dividends_received_by_parent: usd_nn("4450.00"),
            },
            SubsidiaryHoldingSpec {
                label: SubsidiaryLabel::try_new("Branch Line Affiliate").unwrap(),
                ownership_share: Decimal::from_str("0.5").unwrap(),
                subsidiary_earnings: usd("-300.50"),
                dividends_received_by_parent: usd_nn("0.00"),
            },
        ],
    };

    let kernel_rec = try_reconciliation_via_kernel(&input).expect("kernel fast path");
    let rec = UnconsolidatedSubsidiaryReconciliation::try_new(&input).unwrap();
    let bigint_rec = evaluate_reconciliation_bigint(&input);
    assert_eq!(rec, kernel_rec);
    assert_eq!(
        serde_json::to_string(&rec).unwrap(),
        serde_json::to_string(&bigint_rec).unwrap()
    );
    assert_eq!(
        rec.overall_disposition(),
        SubsidiaryEarningsDisposition::OverstatedBySurplusDrain
    );
    assert_eq!(
        rec.holdings()[0].disposition(),
        SubsidiaryEarningsDisposition::OverstatedBySurplusDrain
    );
    assert_eq!(rec.cmp_full_vs_abandonable(), Ordering::Less);
    assert_eq!(rec.cmp_full_vs_reported(), Ordering::Less);
    assert!(!rec.holdings()[0].is_loss_capped());
    assert!(rec.holdings()[1].is_loss_capped());
    assert_eq!(rec.full_consolidated_earnings_ratio_string(), "9199/4");
    assert_eq!(rec.abandonable_loss_capped_earnings_ratio_string(), "2450");

    // JSON round-trip on input.
    let raw_json = serde_json::to_string(&input).unwrap();
    let parsed_input: UnconsolidatedSubsidiaryInput = serde_json::from_str(&raw_json).unwrap();
    assert_eq!(parsed_input, input);
    assert_eq!(
        UnconsolidatedSubsidiaryReconciliation::try_new(&parsed_input).unwrap(),
        rec
    );
}

#[test]
fn unconsolidated_subsidiaries_validation_duplicate_labels_and_fallback() {
    let base_holding = SubsidiaryHoldingSpec {
        label: SubsidiaryLabel::try_new("Western Pacific RR").unwrap(),
        ownership_share: Decimal::from_str("1").unwrap(),
        subsidiary_earnings: usd("2450.00"),
        dividends_received_by_parent: usd_nn("4450.00"),
    };

    // Duplicate trimmed subsidiary labels are rejected to prevent double counting.
    let dup = UnconsolidatedSubsidiaryInput {
        parent_reported_earnings: usd("100"),
        holdings: vec![
            base_holding.clone(),
            SubsidiaryHoldingSpec {
                label: SubsidiaryLabel::try_new("  Western Pacific RR  ").unwrap(),
                ..base_holding.clone()
            },
        ],
    };
    assert!(matches!(
        UnconsolidatedSubsidiaryReconciliation::try_new(&dup),
        Err(InvalidSubsidiaryReconciliation::DuplicateSubsidiary { label })
            if label.as_str() == "Western Pacific RR"
    ));

    // Common-scale overflow falls back cleanly to exact BigInt rational path.
    let wide_input = UnconsolidatedSubsidiaryInput {
        parent_reported_earnings: usd("100000000000000000000"),
        holdings: vec![SubsidiaryHoldingSpec {
            label: SubsidiaryLabel::try_new("Micro Scale Affiliate").unwrap(),
            ownership_share: Decimal::from_str("0.5").unwrap(),
            subsidiary_earnings: usd("0.000000000000000000000002"),
            dividends_received_by_parent: usd_nn("0"),
        }],
    };
    assert!(try_reconciliation_via_kernel(&wide_input).is_none());
    let wide_rec = UnconsolidatedSubsidiaryReconciliation::try_new(&wide_input).unwrap();
    assert_eq!(
        wide_rec.total_full_distortion_ratio_string(),
        "1/1000000000000000000000000"
    );

    let oversized = UnconsolidatedSubsidiaryInput {
        parent_reported_earnings: usd("0"),
        holdings: vec![base_holding; MAX_UNCONSOLIDATED_SUBSIDIARIES + 1],
    };
    assert!(matches!(
        UnconsolidatedSubsidiaryReconciliation::try_new(&oversized),
        Err(InvalidSubsidiaryReconciliation::TooManyHoldings {
            limit: MAX_UNCONSOLIDATED_SUBSIDIARIES
        })
    ));
    let oversized_json = serde_json::to_string(&oversized).unwrap();
    assert!(serde_json::from_str::<UnconsolidatedSubsidiaryInput>(&oversized_json).is_err());

    let bad_own = UnconsolidatedSubsidiaryInput {
        parent_reported_earnings: usd("100"),
        holdings: vec![SubsidiaryHoldingSpec {
            label: SubsidiaryLabel::try_new("Invalid").unwrap(),
            ownership_share: Decimal::ZERO,
            subsidiary_earnings: usd("10"),
            dividends_received_by_parent: usd_nn("0"),
        }],
    };
    assert!(matches!(
        UnconsolidatedSubsidiaryReconciliation::try_new(&bad_own),
        Err(InvalidSubsidiaryReconciliation::InvalidOwnership {
            holding_index: 0,
            ..
        })
    ));
}

#[test]
fn income_bond_mkt_overall_coverage_and_kernel_fallback_equivalence() {
    // M-K-T 1930 (Ch. 16, p. 206) followed by withholding shortfall and recovery.
    let input = IncomeBondScheduleInput {
        accrual_policy: IncomeBondAccrualPolicy::Cumulative,
        initial_arrears: usd_nn("0"),
        periods: vec![
            IncomeBondPeriodSpec {
                earnings_before_charges: usd("12009"),
                prior_fixed_charges: usd_nn("4230"),
                discretionary_withholding: usd_nn("0.00"),
                scheduled_coupon: usd_nn("696"),
            },
            IncomeBondPeriodSpec {
                earnings_before_charges: usd("4600.50"),
                prior_fixed_charges: usd_nn("4230"),
                discretionary_withholding: usd_nn("200.25"),
                scheduled_coupon: usd_nn("696"),
            },
            IncomeBondPeriodSpec {
                earnings_before_charges: usd("6000"),
                prior_fixed_charges: usd_nn("4230"),
                discretionary_withholding: usd_nn("0"),
                scheduled_coupon: usd_nn("696"),
            },
        ],
    };

    let kernel_sched = try_schedule_via_kernel(&input, true).expect("kernel fast path");
    let sched = IncomeBondSchedule::try_new(&input).unwrap();
    let fallback = evaluate_schedule_money(&input, true).unwrap();
    assert_eq!(sched, kernel_sched);
    assert_eq!(
        serde_json::to_string(&sched).unwrap(),
        serde_json::to_string(&fallback).unwrap()
    );

    // Period 0: overall coverage strictly lower than senior fixed coverage.
    let (CoverageOutcome::NonNegativeEarnings(sr), CoverageOutcome::NonNegativeEarnings(ov)) = (
        sched.periods()[0].senior_fixed_coverage(),
        sched.periods()[0].overall_coverage(),
    ) else {
        panic!("expected non-negative coverage ratios in M-K-T 1930");
    };
    assert_eq!(ov.cmp_multiple(sr), Ordering::Less);
    assert!(!sched.periods()[0].dividend_stopper_active());

    // Period 1 triggers dividend stopper; period 2 clears all cumulative arrears.
    assert!(sched.periods()[1].dividend_stopper_active());
    assert_eq!(
        sched.periods()[1]
            .distributable_income()
            .amount()
            .to_string(),
        "170.25"
    );
    assert_eq!(
        sched.periods()[1].ending_arrears().amount().to_string(),
        "525.75"
    );
    assert!(!sched.periods()[2].dividend_stopper_active());
    assert_eq!(sched.final_arrears().amount().to_string(), "0.00");

    // Input JSON round-trips cleanly.
    let raw_json = serde_json::to_string(&input).unwrap();
    let parsed_input: IncomeBondScheduleInput = serde_json::from_str(&raw_json).unwrap();
    assert_eq!(parsed_input, input);
    assert_eq!(IncomeBondSchedule::try_new(&parsed_input).unwrap(), sched);
}

#[test]
fn income_bond_non_cumulative_bounds_and_money_fallback() {
    let sample = IncomeBondPeriodSpec {
        earnings_before_charges: usd("4600.50"),
        prior_fixed_charges: usd_nn("4230"),
        discretionary_withholding: usd_nn("200.25"),
        scheduled_coupon: usd_nn("696"),
    };

    // Non-cumulative rejects non-zero initial arrears and bounds periods on serde.
    let bad_non_cum = IncomeBondScheduleInput {
        accrual_policy: IncomeBondAccrualPolicy::NonCumulative,
        initial_arrears: usd_nn("1"),
        periods: vec![sample],
    };
    assert_eq!(
        IncomeBondSchedule::try_new(&bad_non_cum),
        Err(InvalidIncomeBondSchedule::NonZeroInitialArrearsForNonCumulative)
    );

    let oversized = IncomeBondScheduleInput {
        accrual_policy: IncomeBondAccrualPolicy::Cumulative,
        initial_arrears: usd_nn("0"),
        periods: vec![sample; MAX_INCOME_BOND_PERIODS + 1],
    };
    assert_eq!(
        IncomeBondSchedule::try_new(&oversized),
        Err(InvalidIncomeBondSchedule::TooManyPeriods {
            limit: MAX_INCOME_BOND_PERIODS
        })
    );
    let oversized_json = serde_json::to_string(&oversized).unwrap();
    assert!(serde_json::from_str::<IncomeBondScheduleInput>(&oversized_json).is_err());

    // Disparate scales across periods forcing common-scale overflow fall back to Money.
    let wide_input = IncomeBondScheduleInput {
        accrual_policy: IncomeBondAccrualPolicy::Cumulative,
        initial_arrears: usd_nn("0"),
        periods: vec![
            IncomeBondPeriodSpec {
                earnings_before_charges: usd("1000000000000"),
                prior_fixed_charges: usd_nn("1"),
                discretionary_withholding: usd_nn("0"),
                scheduled_coupon: usd_nn("1"),
            },
            IncomeBondPeriodSpec {
                earnings_before_charges: usd("0.0000000000000000000000000001"),
                prior_fixed_charges: usd_nn("0"),
                discretionary_withholding: usd_nn("0"),
                scheduled_coupon: usd_nn("0"),
            },
        ],
    };
    assert!(try_schedule_via_kernel(&wide_input, true).is_none());
    let wide_sched = IncomeBondSchedule::try_new(&wide_input).unwrap();
    assert_eq!(wide_sched.total_interest_paid().amount().to_string(), "1");

    // Non-cumulative schedule lapses shortfalls without activating the stopper.
    let non_cum_input = IncomeBondScheduleInput {
        accrual_policy: IncomeBondAccrualPolicy::NonCumulative,
        initial_arrears: usd_nn("0"),
        periods: vec![sample],
    };
    let non_cum_kernel = try_schedule_via_kernel(&non_cum_input, false).expect("kernel fast path");
    let non_cum = IncomeBondSchedule::try_new(&non_cum_input).unwrap();
    let non_cum_fallback = evaluate_schedule_money(&non_cum_input, false).unwrap();
    assert_eq!(non_cum, non_cum_kernel);
    assert_eq!(
        serde_json::to_string(&non_cum).unwrap(),
        serde_json::to_string(&non_cum_fallback).unwrap()
    );
    assert!(non_cum.final_arrears().amount().is_zero());
    assert!(
        non_cum
            .periods()
            .iter()
            .all(|p| !p.dividend_stopper_active() && p.ending_arrears().amount().is_zero())
    );
}

#[test]
fn participating_westinghouse_white_rock_and_kernel_parity() {
    // Westinghouse Electric 7% Participating Preferred (Ch. 23, pp. 304-305):
    // $3.50 prior, $3.50 common catch-up, 1:1 unlimited participation.
    let westinghouse = ParticipatingSeniorInput {
        preferred_shares: shares("100"),
        common_shares: shares("300"),
        prior_dividend_per_preferred: usd_nn("3.50"),
        common_catchup_per_share: usd_nn("3.50"),
        participation_ratio: Decimal::ONE,
        extra_cap: ParticipatingCap::Unlimited,
        distributable_pool: usd_nn("1000"),
    };
    let kernel_alloc = try_allocation_via_kernel(&westinghouse).expect("kernel fast path");
    let alloc = ParticipatingSeniorAllocation::try_new(&westinghouse).unwrap();
    let exact_alloc = evaluate_allocation_exact(&westinghouse);
    assert_eq!(alloc, kernel_alloc);
    assert_eq!(
        serde_json::to_string(&alloc).unwrap(),
        serde_json::to_string(&exact_alloc).unwrap()
    );
    assert!(alloc.conserves_pool());
    assert_eq!(alloc.cmp_preferred_vs_common_per_share(), Ordering::Greater);
    assert_eq!(alloc.preferred_per_share_ratio_string(), "7/2");
    assert_eq!(alloc.common_per_share_ratio_string(), "13/6");

    // White Rock Second Preferred (Ch. 23, p. 303): 5-to-1 unlimited participation.
    let white_rock = ParticipatingSeniorInput {
        preferred_shares: shares("10"),
        common_shares: shares("50"),
        prior_dividend_per_preferred: usd_nn("5"),
        common_catchup_per_share: usd_nn("1"),
        participation_ratio: Decimal::from(5),
        extra_cap: ParticipatingCap::Unlimited,
        distributable_pool: usd_nn("300"),
    };
    let wr = ParticipatingSeniorAllocation::try_new(&white_rock).unwrap();
    assert!(wr.conserves_pool());
    assert_eq!(wr.cmp_preferred_vs_common_per_share(), Ordering::Greater);
    assert_eq!(wr.preferred_per_share_ratio_string(), "15");
    assert_eq!(wr.common_per_share_ratio_string(), "3");

    // Input JSON round-trip and validation rejections.
    let raw = serde_json::to_string(&westinghouse).unwrap();
    let decoded: ParticipatingSeniorInput = serde_json::from_str(&raw).unwrap();
    assert_eq!(decoded, westinghouse);
    assert_eq!(
        ParticipatingSeniorAllocation::try_new(&ParticipatingSeniorInput {
            preferred_shares: shares("0"),
            ..westinghouse
        }),
        Err(InvalidParticipatingAllocation::ZeroPreferredShares)
    );
    assert_eq!(
        ParticipatingSeniorAllocation::try_new(&ParticipatingSeniorInput {
            participation_ratio: Decimal::ZERO,
            ..westinghouse
        }),
        Err(InvalidParticipatingAllocation::NonPositiveParticipationRatio)
    );
}

#[test]
fn participating_capped_and_bigint_fallback() {
    // Bayuk Cigars (Ch. 23, p. 303): $7 prior + $1 max extra cap.
    let bayuk = ParticipatingSeniorInput {
        preferred_shares: shares("100"),
        common_shares: shares("100"),
        prior_dividend_per_preferred: usd_nn("7"),
        common_catchup_per_share: usd_nn("0"),
        participation_ratio: Decimal::ONE,
        extra_cap: ParticipatingCap::Capped {
            max_extra_per_preferred: usd_nn("1"),
        },
        distributable_pool: usd_nn("1100"),
    };
    let alloc = ParticipatingSeniorAllocation::try_new(&bayuk).unwrap();
    assert!(alloc.is_cap_binding());
    assert!(alloc.conserves_pool());
    assert_eq!(alloc.preferred_per_share_ratio_string(), "8");
    assert_eq!(alloc.common_per_share_ratio_string(), "3");

    // Disparate scales forcing common-scale overflow route to exact BigInt fallback.
    let wide_input = ParticipatingSeniorInput {
        preferred_shares: shares("1000000000000000000.0000000001"),
        common_shares: shares("1000000000000000000.0000000001"),
        prior_dividend_per_preferred: usd_nn("1.00000000000000000001"),
        common_catchup_per_share: usd_nn("0"),
        participation_ratio: Decimal::ONE,
        extra_cap: ParticipatingCap::Unlimited,
        distributable_pool: usd_nn("1000000000000000000000"),
    };
    assert!(try_allocation_via_kernel(&wide_input).is_none());
    let wide = ParticipatingSeniorAllocation::try_new(&wide_input).unwrap();
    assert!(wide.conserves_pool());
    assert_eq!(wide.cmp_preferred_vs_common_per_share(), Ordering::Greater);
}

#[test]
fn covenants_fairbanks_morse_us_radiator_and_bigint_fallback() {
    // Fairbanks Morse Debenture 4s + New York Edison 1.75x earnings test (Ch. 19, pp. 244-245).
    let fm = IndentureCovenantAuditInput {
        cash_assets: usd_nn("4000000"),
        current_assets: usd_nn("12000000"),
        current_liabilities: usd_nn("5000000"),
        total_liabilities: usd_nn("10000000"),
        funded_debt: usd_nn("5000000"),
        earnings_before_charges: usd("300000"),
        total_interest_charges: usd_nn("200000"),
        clauses: vec![
            IndentureCovenantClause {
                kind: IndentureCovenantKind::CurrentAssetsToTotalLiabilities,
                remedy: CovenantRemedy::DividendStopper,
                minimum_ratio: Decimal::from_str("1.10").unwrap(),
            },
            IndentureCovenantClause {
                kind: IndentureCovenantKind::CurrentRatioMinimum,
                remedy: CovenantRemedy::DividendStopper,
                minimum_ratio: Decimal::from_str("2.00").unwrap(),
            },
            IndentureCovenantClause {
                kind: IndentureCovenantKind::EarningsCoverageMinimum,
                remedy: CovenantRemedy::NewDebtIssuanceBar,
                minimum_ratio: Decimal::from_str("1.75").unwrap(),
            },
        ],
    };
    let kernel_audit = try_covenant_via_kernel(&fm).expect("kernel fast path");
    let audit = IndentureCovenantAudit::try_new(&fm).unwrap();
    let bigint_audit = evaluate_audit_bigint(&fm).unwrap();
    assert_eq!(audit, kernel_audit);
    assert_eq!(
        serde_json::to_string(&audit).unwrap(),
        serde_json::to_string(&bigint_audit).unwrap()
    );
    assert_eq!(audit.breached_clause_count(), 1);
    assert!(!audit.is_dividend_blocked());
    assert!(!audit.is_event_of_default());
    assert!(audit.is_new_debt_barred());
    assert_eq!(
        audit.max_compliant_dividend().amount(),
        Decimal::from(1_000_000)
    );

    // Bounded serde rejection and validation checks.
    let raw = serde_json::to_string(&fm).unwrap();
    let parsed: IndentureCovenantAuditInput = serde_json::from_str(&raw).unwrap();
    assert_eq!(parsed, fm);
    let oversized = IndentureCovenantAuditInput {
        clauses: vec![fm.clauses[0]; MAX_COVENANT_CLAUSES + 1],
        ..fm.clone()
    };
    assert_eq!(
        IndentureCovenantAudit::try_new(&oversized),
        Err(InvalidIndentureCovenantAudit::TooManyClauses {
            limit: MAX_COVENANT_CLAUSES
        })
    );
    assert!(
        serde_json::from_str::<IndentureCovenantAuditInput>(
            &serde_json::to_string(&oversized).unwrap()
        )
        .is_err()
    );

    // Disparate scales triggering BigInt fallback.
    let wide = IndentureCovenantAuditInput {
        cash_assets: usd_nn("10000000000000000"),
        current_assets: usd_nn("20000000000000000"),
        current_liabilities: usd_nn("5000000000000000"),
        total_liabilities: usd_nn("10000000000000000"),
        funded_debt: usd_nn("5000000000000000"),
        earnings_before_charges: usd("1000000000000000"),
        total_interest_charges: usd_nn("0.0000000000000000000000001"),
        clauses: vec![IndentureCovenantClause {
            kind: IndentureCovenantKind::CurrentRatioMinimum,
            remedy: CovenantRemedy::DividendStopper,
            minimum_ratio: Decimal::from(2),
        }],
    };
    assert!(try_covenant_via_kernel(&wide).is_none());
    let wide_audit = IndentureCovenantAudit::try_new(&wide).unwrap();
    assert!(wide_audit.is_all_satisfied());
    assert_eq!(
        wide_audit.max_compliant_dividend().amount(),
        Decimal::from(10_000_000_000_000_000_i64)
    );
}

#[test]
fn multi_year_coverage_pro_forma_mos_and_fallback_parity() {
    let input = MultiYearCoverageInput {
        periods: vec![
            CoveragePeriodSpec {
                earnings_before_charges: usd("400"),
                fixed_charges: usd_nn("100"),
            },
            CoveragePeriodSpec {
                earnings_before_charges: usd("300"),
                fixed_charges: usd_nn("100"),
            },
            CoveragePeriodSpec {
                earnings_before_charges: usd("-50"),
                fixed_charges: usd_nn("150"),
            },
        ],
        current_fixed_charges: usd_nn("200"),
    };
    let kernel_audit = try_cov_via_kernel(&input).expect("kernel fast path");
    let audit = MultiYearCoverageAudit::try_new(&input).unwrap();
    let fallback_audit = evaluate_audit_fallback(&input).unwrap();
    assert_eq!(audit, kernel_audit);
    assert_eq!(
        serde_json::to_string(&audit).unwrap(),
        serde_json::to_string(&fallback_audit).unwrap()
    );
    assert_eq!(audit.deficit_period_count(), 1);
    assert_eq!(
        audit
            .historical_margin_of_safety()
            .ratio_string()
            .as_deref(),
        Some("6/13")
    );
    assert_eq!(
        audit.pro_forma_margin_of_safety().ratio_string().as_deref(),
        Some("1/13")
    );
    assert_eq!(
        audit
            .historical_margin_of_safety()
            .cmp_ratio(audit.pro_forma_margin_of_safety()),
        Some(Ordering::Greater)
    );
    assert!(matches!(
        audit.historical_min_year_coverage(),
        CoverageOutcome::OperatingDeficit { .. }
    ));

    // Serde round-trip and bounded rejection.
    let raw = serde_json::to_string(&input).unwrap();
    let parsed: MultiYearCoverageInput = serde_json::from_str(&raw).unwrap();
    assert_eq!(parsed, input);
    let oversized = MultiYearCoverageInput {
        periods: vec![input.periods[0]; MAX_COVERAGE_PERIODS + 1],
        current_fixed_charges: usd_nn("100"),
    };
    assert_eq!(
        MultiYearCoverageAudit::try_new(&oversized),
        Err(InvalidMultiYearCoverageAudit::TooManyPeriods {
            limit: MAX_COVERAGE_PERIODS
        })
    );
    assert!(
        serde_json::from_str::<MultiYearCoverageInput>(&serde_json::to_string(&oversized).unwrap())
            .is_err()
    );

    // Disparate scales whose exact sum fits Decimal (via cancellation) while common
    // scaling exceeds i128, exercising fallback + non-positive MoS qualitative state.
    let wide = MultiYearCoverageInput {
        periods: vec![
            CoveragePeriodSpec {
                earnings_before_charges: usd("100000000000000000000"),
                fixed_charges: usd_nn("1"),
            },
            CoveragePeriodSpec {
                earnings_before_charges: usd("-100000000000000000000"),
                fixed_charges: usd_nn("1"),
            },
            CoveragePeriodSpec {
                earnings_before_charges: usd("-0.0000000000000000000000000001"),
                fixed_charges: usd_nn("0"),
            },
        ],
        current_fixed_charges: usd_nn("1"),
    };
    assert!(try_cov_via_kernel(&wide).is_none());
    let wide_audit = MultiYearCoverageAudit::try_new(&wide).unwrap();
    assert!(
        !wide_audit
            .historical_margin_of_safety()
            .is_positive_earnings()
    );
    assert!(
        wide_audit
            .historical_margin_of_safety()
            .non_positive_details()
            .is_some()
    );
}

#[test]
fn covenants_fractional_ceiling_scale_invariance_and_negative_zero() {
    // Cash 1, CA 2, CL 1, min ratio 1.5 -> exact dividend ceiling is 0.5
    // regardless of trailing zeros on unrelated monetary inputs or ratios.
    let base = IndentureCovenantAuditInput {
        cash_assets: usd_nn("1"),
        current_assets: usd_nn("2"),
        current_liabilities: usd_nn("1"),
        total_liabilities: usd_nn("1"),
        funded_debt: usd_nn("0"),
        earnings_before_charges: usd("0"),
        total_interest_charges: usd_nn("0"),
        clauses: vec![IndentureCovenantClause {
            kind: IndentureCovenantKind::CurrentRatioMinimum,
            remedy: CovenantRemedy::DividendStopper,
            minimum_ratio: Decimal::from_str("1.5").unwrap(),
        }],
    };
    let with_trailing = IndentureCovenantAuditInput {
        earnings_before_charges: usd("0.000"),
        clauses: vec![IndentureCovenantClause {
            minimum_ratio: Decimal::from_str("1.50").unwrap(),
            ..base.clauses[0]
        }],
        ..base.clone()
    };
    let a_kernel = try_covenant_via_kernel(&base).expect("kernel fast path");
    let a_bigint = evaluate_audit_bigint(&base).unwrap();
    let b_kernel = try_covenant_via_kernel(&with_trailing).expect("kernel fast path");
    let b_bigint = evaluate_audit_bigint(&with_trailing).unwrap();
    let half = Decimal::from_str("0.5").unwrap();
    assert_eq!(a_kernel.max_compliant_dividend().amount(), half);
    assert_eq!(a_bigint.max_compliant_dividend().amount(), half);
    assert_eq!(b_kernel.max_compliant_dividend().amount(), half);
    assert_eq!(b_bigint.max_compliant_dividend().amount(), half);

    // Negative zero minimum ratio is numerically zero and must be accepted.
    let neg_zero_ratio = IndentureCovenantAuditInput {
        clauses: vec![IndentureCovenantClause {
            minimum_ratio: -Decimal::ZERO,
            ..base.clauses[0]
        }],
        ..base
    };
    let nz_kernel = try_covenant_via_kernel(&neg_zero_ratio).expect("kernel handles -0 ratio");
    let nz = IndentureCovenantAudit::try_new(&neg_zero_ratio).unwrap();
    let nz_bigint = evaluate_audit_bigint(&neg_zero_ratio).unwrap();
    assert_eq!(nz, nz_kernel);
    assert_eq!(nz, nz_bigint);
    assert!(nz.is_all_satisfied());
    assert_eq!(nz.max_compliant_dividend().amount(), Decimal::ONE);
}

#[test]
fn participating_unlimited_cap_rejects_contradictory_cap_field_and_coverage_handles_neg_zero() {
    // Unlimited cap carrying max_extra_per_preferred must be rejected, not silently ignored.
    let contradictory_cap =
        r#"{"kind":"unlimited","max_extra_per_preferred":{"amount":"1","currency":"USD"}}"#;
    assert!(serde_json::from_str::<ParticipatingCap>(contradictory_cap).is_err());
    let unknown_field = r#"{"kind":"unlimited","extra":123}"#;
    assert!(serde_json::from_str::<ParticipatingCap>(unknown_field).is_err());

    // Negative zero earnings must match integer zero across kernel and fallback paths.
    let neg_zero_money = Money::new(-Decimal::ZERO, Currency::USD);
    let input = MultiYearCoverageInput {
        periods: vec![
            CoveragePeriodSpec {
                earnings_before_charges: neg_zero_money,
                fixed_charges: usd_nn("0"),
            },
            CoveragePeriodSpec {
                earnings_before_charges: usd("100"),
                fixed_charges: usd_nn("50"),
            },
        ],
        current_fixed_charges: usd_nn("50"),
    };
    let via_kernel = try_cov_via_kernel(&input).expect("kernel fast path");
    let via_fallback = evaluate_audit_fallback(&input).unwrap();
    assert_eq!(via_kernel.deficit_period_count(), 0);
    assert_eq!(via_fallback.deficit_period_count(), 0);
    assert_eq!(
        via_kernel.historical_min_year_index(),
        via_fallback.historical_min_year_index()
    );
    assert_eq!(
        via_kernel.historical_max_year_index(),
        via_fallback.historical_max_year_index()
    );
    assert_eq!(via_kernel.historical_min_year_index(), 1);
    assert_eq!(via_kernel.historical_max_year_index(), 0);
}

#[test]
fn reserve_smoothing_audit_wilson_swift_and_fallback_parity() {
    use super::reserve_smoothing::{
        evaluate_reserve_audit_fallback_for_test, try_reserve_audit_via_kernel_for_test,
    };
    use crate::{ReservePeriodSpec, ReserveSmoothingAudit, ReserveSmoothingInput};

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    // Wilson & Co. 1934: $750k appropriated from surplus then released to income.
    // Trailing `.00` inputs verify that normalized operands still take the kernel fast path.
    let wilson = ReserveSmoothingInput {
        opening_reserve: usd_nn("0.00"),
        periods: vec![
            ReservePeriodSpec {
                reported_earnings: usd("1000000.00"),
                income_provision: usd_nn("0.00"),
                surplus_appropriation: usd_nn("750000.00"),
                loss_charged_to_reserve: usd_nn("0.00"),
                income_release: usd_nn("0.00"),
                surplus_release: usd_nn("0.00"),
            },
            ReservePeriodSpec {
                reported_earnings: usd("1750000.00"),
                income_provision: usd_nn("0.00"),
                surplus_appropriation: usd_nn("0.00"),
                loss_charged_to_reserve: usd_nn("0.00"),
                income_release: usd_nn("750000.00"),
                surplus_release: usd_nn("0.00"),
            },
        ],
    };
    let via_kernel = try_reserve_audit_via_kernel_for_test(&wilson)
        .unwrap()
        .expect("wilson should take kernel fast path");
    let k = ReserveSmoothingAudit::try_new(&wilson).unwrap();
    let f = evaluate_reserve_audit_fallback_for_test(&wilson).unwrap();
    assert_eq!(via_kernel, k);
    assert_eq!(k, f);
    assert_eq!(k.opening_reserve().amount(), dec("0"));
    assert_eq!(k.ending_reserve().amount(), dec("0"));
    assert_eq!(k.cumulative_earnings_distortion().amount(), dec("750000"));
    assert_eq!(k.net_surplus_pipeline().amount(), dec("750000"));
    assert_eq!(k.total_true_economic_earnings().amount(), dec("2000000"));
    assert!(!k.is_pure_income_cycle());
    assert_eq!(k.max_abs_period_distortion_index(), 1);

    // Pure income-account cycle has zero cumulative distortion.
    let pure = ReserveSmoothingInput {
        opening_reserve: usd_nn("100.50"),
        periods: vec![
            ReservePeriodSpec {
                reported_earnings: usd("500.25"),
                income_provision: usd_nn("200.50"),
                surplus_appropriation: usd_nn("0"),
                loss_charged_to_reserve: usd_nn("0"),
                income_release: usd_nn("0"),
                surplus_release: usd_nn("0"),
            },
            ReservePeriodSpec {
                reported_earnings: usd("450.75"),
                income_provision: usd_nn("0"),
                surplus_appropriation: usd_nn("0"),
                loss_charged_to_reserve: usd_nn("150.25"),
                income_release: usd_nn("50.25"),
                surplus_release: usd_nn("0"),
            },
        ],
    };
    let pk_fast = try_reserve_audit_via_kernel_for_test(&pure)
        .unwrap()
        .expect("pure cycle should take kernel fast path");
    let pk = ReserveSmoothingAudit::try_new(&pure).unwrap();
    let pf = evaluate_reserve_audit_fallback_for_test(&pure).unwrap();
    assert_eq!(pk_fast, pk);
    assert_eq!(pk, pf);
    assert!(pk.is_pure_income_cycle());
    assert_eq!(pk.cumulative_earnings_distortion().amount(), dec("0"));
    assert_eq!(
        pk.total_reported_earnings(),
        pk.total_true_economic_earnings()
    );
}

#[test]
fn depreciation_normalization_audit_artifices_and_fallback_parity() {
    use super::depreciation::{
        evaluate_depreciation_fallback_for_test, try_depreciation_via_kernel_for_test,
    };
    use crate::{
        DepreciationNormalizationAudit, DepreciationNormalizationInput, DepreciationPeriodSpec,
        InvalidDepreciationNormalizationAudit,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    // American Locomotive write-down artifice + fractional decimal plant base with trailing zeros.
    let loco = DepreciationNormalizationInput {
        normalized_rate: dec("0.0500"),
        periods: vec![DepreciationPeriodSpec {
            reported_earnings: usd("4000000.50"),
            gross_plant_original_cost: usd_nn("100000000.00"),
            surplus_plant_writedown: usd_nn("60000000.00"),
            reported_income_depreciation: usd_nn("2000000.00"),
            surplus_charged_depreciation: usd_nn("0.00"),
        }],
    };
    let lk_fast = try_depreciation_via_kernel_for_test(&loco)
        .unwrap()
        .expect("loco should take kernel fast path");
    let lk = DepreciationNormalizationAudit::try_new(&loco).unwrap();
    let lf = evaluate_depreciation_fallback_for_test(&loco).unwrap();
    assert_eq!(lk_fast, lk);
    assert_eq!(lk, lf);
    assert_eq!(lk.total_normalized_depreciation_ratio_string(), "5000000");
    assert_eq!(lk.total_writedown_relief_ratio_string(), "3000000");
    assert_eq!(lk.total_residual_rate_deficiency_ratio_string(), "0");
    assert_eq!(lk.total_earnings_overstatement_ratio_string(), "3000000");
    assert_eq!(lk.total_normalized_earnings_ratio_string(), "2000001/2");
    assert!(lk.has_writedown_artifice());
    assert!(!lk.has_surplus_depreciation_bypass());

    // Hall Printing surplus-charged depreciation bypass.
    let hall = DepreciationNormalizationInput {
        normalized_rate: dec("0.10"),
        periods: vec![DepreciationPeriodSpec {
            reported_earnings: usd("1500000"),
            gross_plant_original_cost: usd_nn("12700000"),
            surplus_plant_writedown: usd_nn("0"),
            reported_income_depreciation: usd_nn("864000"),
            surplus_charged_depreciation: usd_nn("406000"),
        }],
    };
    let hk_fast = try_depreciation_via_kernel_for_test(&hall)
        .unwrap()
        .expect("hall should take kernel fast path");
    let hk = DepreciationNormalizationAudit::try_new(&hall).unwrap();
    let hf = evaluate_depreciation_fallback_for_test(&hall).unwrap();
    assert_eq!(hk_fast, hk);
    assert_eq!(hk, hf);
    assert_eq!(hk.total_earnings_overstatement_ratio_string(), "406000");
    assert_eq!(hk.total_normalized_earnings_ratio_string(), "1094000");
    assert!(!hk.has_writedown_artifice());
    assert!(hk.has_surplus_depreciation_bypass());

    // Invalid rate and write-down exceeding cost fail closed.
    let bad_rate = DepreciationNormalizationInput {
        normalized_rate: dec("0"),
        periods: hall.periods.clone(),
    };
    assert!(matches!(
        DepreciationNormalizationAudit::try_new(&bad_rate),
        Err(InvalidDepreciationNormalizationAudit::InvalidNormalizedRate { .. })
    ));
    let bad_wd = DepreciationNormalizationInput {
        normalized_rate: dec("0.05"),
        periods: vec![DepreciationPeriodSpec {
            reported_earnings: usd("10"),
            gross_plant_original_cost: usd_nn("100"),
            surplus_plant_writedown: usd_nn("100.01"),
            reported_income_depreciation: usd_nn("0"),
            surplus_charged_depreciation: usd_nn("0"),
        }],
    };
    assert_eq!(
        DepreciationNormalizationAudit::try_new(&bad_wd),
        Err(
            InvalidDepreciationNormalizationAudit::WritedownExceedsOriginalCost { period_index: 0 }
        )
    );
}

#[test]
fn capitalization_leverage_and_sensitivity_parity() {
    use std::cmp::Ordering;

    use super::capitalization::{
        evaluate_capitalization_fallback_for_test, evaluate_sensitivity_fallback_for_test,
        try_capitalization_via_kernel_for_test, try_sensitivity_via_kernel_for_test,
    };
    use crate::{
        CapitalizationLeverageAnalysis, CapitalizationLeverageInput, InvalidCapitalizationAnalysis,
        LeverageSensitivityAnalysis, LeverageSensitivityInput,
    };

    // Company B (Ch. 40, pp. 507-508): $6M 4% bonds + $6M equity, $1M EBIT.
    let co_b_in = CapitalizationLeverageInput {
        senior_capital: usd_nn("6000000.00"),
        common_capital: usd_nn("6000000.00"),
        senior_charges: usd_nn("240000.00"),
        operating_earnings: usd("1000000.00"),
    };
    let bk_fast = try_capitalization_via_kernel_for_test(&co_b_in)
        .unwrap()
        .expect("company B should take kernel fast path");
    let bk = CapitalizationLeverageAnalysis::try_new(&co_b_in).unwrap();
    let bf = evaluate_capitalization_fallback_for_test(&co_b_in).unwrap();
    assert_eq!(bk_fast, bk);
    assert_eq!(bk, bf);
    assert_eq!(bk.roic_ratio_string(), "1/12");
    assert_eq!(bk.roe_common_ratio_string(), "19/150");
    assert_eq!(bk.senior_cost_rate_ratio_string().as_deref(), Some("1/25"));
    assert_eq!(bk.leverage_ratio_string(), "1");
    assert_eq!(
        bk.earnings_amplification_factor_ratio_string().as_deref(),
        Some("25/19")
    );
    assert_eq!(bk.is_leverage_accretive(), Some(true));
    assert_eq!(bk.cmp_roe_to_roic(), Ordering::Greater);

    // Unlevered Company A with -0 operating earnings canonicalizes identically.
    let unlevered_in = CapitalizationLeverageInput {
        senior_capital: usd_nn("0.00"),
        common_capital: usd_nn("12000000.00"),
        senior_charges: usd_nn("0.00"),
        operating_earnings: Money::new(-Decimal::ZERO, Currency::USD),
    };
    let ak_fast = try_capitalization_via_kernel_for_test(&unlevered_in)
        .unwrap()
        .expect("unlevered should take kernel fast path");
    let ak = CapitalizationLeverageAnalysis::try_new(&unlevered_in).unwrap();
    let af = evaluate_capitalization_fallback_for_test(&unlevered_in).unwrap();
    assert_eq!(ak_fast, ak);
    assert_eq!(ak, af);
    assert_eq!(ak.is_leverage_accretive(), None);
    assert_eq!(ak.cmp_roe_to_roic(), Ordering::Equal);
    assert_eq!(ak.earnings_amplification_factor_ratio_string(), None);

    // Ch. 40, p. 508 sensitivity table (+/- 25% EBIT -> +/- 25/76 common).
    let sens_in = LeverageSensitivityInput {
        base_operating_earnings: usd("1000000.00"),
        shifted_operating_earnings: usd("750000.00"),
        senior_charges: usd_nn("240000.00"),
    };
    let sk_fast = try_sensitivity_via_kernel_for_test(&sens_in)
        .unwrap()
        .expect("sensitivity should take kernel fast path");
    let sk = LeverageSensitivityAnalysis::try_new(&sens_in).unwrap();
    let sf = evaluate_sensitivity_fallback_for_test(&sens_in).unwrap();
    assert_eq!(sk_fast, sk);
    assert_eq!(sk, sf);
    assert_eq!(sk.amplification_factor_ratio_string(), "25/19");
    assert_eq!(sk.operating_change_pct_ratio_string(), "-1/4");
    assert_eq!(sk.common_change_pct_ratio_string(), "-25/76");

    // Senior charges without senior capital rejected.
    let bad = CapitalizationLeverageInput {
        senior_capital: usd_nn("0"),
        common_capital: usd_nn("100"),
        senior_charges: usd_nn("1"),
        operating_earnings: usd("50"),
    };
    assert_eq!(
        CapitalizationLeverageAnalysis::try_new(&bad),
        Err(InvalidCapitalizationAnalysis::SeniorChargesWithoutSeniorCapital)
    );
}

#[test]
fn batch4_mixed_scale_fallback_succeeds_with_exact_outputs() {
    use super::capitalization::{
        try_capitalization_via_kernel_for_test, try_sensitivity_via_kernel_for_test,
    };
    use super::depreciation::try_depreciation_via_kernel_for_test;
    use super::reserve_smoothing::try_reserve_audit_via_kernel_for_test;
    use crate::{
        CapitalizationLeverageAnalysis, CapitalizationLeverageInput,
        DepreciationNormalizationAudit, DepreciationNormalizationInput, DepreciationPeriodSpec,
        LeverageSensitivityAnalysis, LeverageSensitivityInput, ReservePeriodSpec,
        ReserveSmoothingAudit, ReserveSmoothingInput,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    let tiny = "0.0000000000000000000000000001";

    // Capitalization mixed-scale fallback: 20_000_000_000 * 10^28 overflows u128,
    // but exact BigInt fallback strips trailing decimal zeros and succeeds.
    let cap_mixed = CapitalizationLeverageInput {
        senior_capital: usd_nn("0"),
        common_capital: usd_nn("20000000000"),
        senior_charges: usd_nn("0"),
        operating_earnings: usd(tiny),
    };
    assert_eq!(
        try_capitalization_via_kernel_for_test(&cap_mixed).unwrap(),
        None
    );
    let cap_out = CapitalizationLeverageAnalysis::try_new(&cap_mixed).unwrap();
    assert_eq!(cap_out.total_capital().amount(), dec("20000000000"));
    assert_eq!(cap_out.common_earnings().amount(), dec(tiny));

    // Sensitivity mixed-scale fallback with trailing-zero-stripped exact Decimal results:
    // base_op = 20_000_000_000 at scale 28 overflows i128, but base_common and shifted_common
    // are both exact Decimal values once trailing zeros are stripped.
    let sens_mixed = LeverageSensitivityInput {
        base_operating_earnings: usd("20000000000"),
        shifted_operating_earnings: usd(tiny),
        senior_charges: usd_nn("0"),
    };
    assert_eq!(
        try_sensitivity_via_kernel_for_test(&sens_mixed).unwrap(),
        None
    );
    let sens_out = LeverageSensitivityAnalysis::try_new(&sens_mixed).unwrap();
    assert_eq!(sens_out.base_common_earnings().amount(), dec("20000000000"));
    assert_eq!(sens_out.shifted_common_earnings().amount(), dec(tiny));
    assert_eq!(sens_out.amplification_factor_ratio_string(), "1");
    assert_eq!(
        sens_out.operating_change_pct_ratio_string(),
        sens_out.common_change_pct_ratio_string()
    );

    // Depreciation mixed-scale fallback.
    let dep_mixed = DepreciationNormalizationInput {
        normalized_rate: dec("0.1"),
        periods: vec![DepreciationPeriodSpec {
            reported_earnings: usd(tiny),
            gross_plant_original_cost: usd_nn("20000000000"),
            surplus_plant_writedown: usd_nn("0"),
            reported_income_depreciation: usd_nn("2000000000"),
            surplus_charged_depreciation: usd_nn("0"),
        }],
    };
    assert_eq!(
        try_depreciation_via_kernel_for_test(&dep_mixed).unwrap(),
        None
    );
    let dep_out = DepreciationNormalizationAudit::try_new(&dep_mixed).unwrap();
    assert_eq!(
        dep_out.total_gross_plant_original_cost().amount(),
        dec("20000000000")
    );
    assert_eq!(dep_out.total_earnings_overstatement_ratio_string(), "0");

    // Reserve smoothing mixed-scale fallback.
    let res_mixed = ReserveSmoothingInput {
        opening_reserve: usd_nn("20000000000"),
        periods: vec![ReservePeriodSpec {
            reported_earnings: usd(tiny),
            income_provision: usd_nn("0"),
            surplus_appropriation: usd_nn("0"),
            loss_charged_to_reserve: usd_nn("0"),
            income_release: usd_nn("0"),
            surplus_release: usd_nn("0"),
        }],
    };
    assert_eq!(
        try_reserve_audit_via_kernel_for_test(&res_mixed).unwrap(),
        None
    );
    let res_out = ReserveSmoothingAudit::try_new(&res_mixed).unwrap();
    assert_eq!(res_out.opening_reserve().amount(), dec("20000000000"));
    assert_eq!(res_out.total_reported_earnings().amount(), dec(tiny));
}

#[test]
fn batch4_reserve_overdraft_representation_invariance() {
    use super::reserve_smoothing::{
        evaluate_reserve_audit_fallback_for_test, try_reserve_audit_via_kernel_for_test,
    };
    use crate::{
        InvalidReserveSmoothingAudit, ReservePeriodSpec, ReserveSmoothingAudit,
        ReserveSmoothingInput,
    };

    // Simple overdraft fails closed identically on kernel and fallback.
    let overdraft = ReserveSmoothingInput {
        opening_reserve: usd_nn("10"),
        periods: vec![ReservePeriodSpec {
            reported_earnings: usd("0"),
            income_provision: usd_nn("5"),
            surplus_appropriation: usd_nn("0"),
            loss_charged_to_reserve: usd_nn("20"),
            income_release: usd_nn("0"),
            surplus_release: usd_nn("0"),
        }],
    };
    let expected_p0 = InvalidReserveSmoothingAudit::NegativeReserveBalance { period_index: 0 };
    assert_eq!(
        try_reserve_audit_via_kernel_for_test(&overdraft),
        Err(expected_p0)
    );
    assert_eq!(ReserveSmoothingAudit::try_new(&overdraft), Err(expected_p0));
    assert_eq!(
        evaluate_reserve_audit_fallback_for_test(&overdraft),
        Err(expected_p0)
    );

    // Representation invariance: `1` vs `1.00` must produce identical errors even when
    // period 0 exceeds Decimal::MAX and period 1 triggers NegativeReserveBalance.
    let make_overdraft = |one: &str| ReserveSmoothingInput {
        opening_reserve: NonNegativeMoney::new(Decimal::MAX, Currency::USD).unwrap(),
        periods: vec![
            ReservePeriodSpec {
                reported_earnings: usd("0"),
                income_provision: usd_nn(one),
                surplus_appropriation: usd_nn("0"),
                loss_charged_to_reserve: usd_nn("0"),
                income_release: usd_nn("0"),
                surplus_release: usd_nn("0"),
            },
            ReservePeriodSpec {
                reported_earnings: usd("0"),
                income_provision: usd_nn("0"),
                surplus_appropriation: usd_nn("0"),
                loss_charged_to_reserve: NonNegativeMoney::new(Decimal::MAX, Currency::USD)
                    .unwrap(),
                income_release: usd_nn("10"),
                surplus_release: usd_nn("0"),
            },
        ],
    };
    let expected = Err(InvalidReserveSmoothingAudit::NegativeReserveBalance { period_index: 1 });
    assert_eq!(
        ReserveSmoothingAudit::try_new(&make_overdraft("1")),
        expected
    );
    assert_eq!(
        ReserveSmoothingAudit::try_new(&make_overdraft("1.00")),
        expected
    );
}

#[test]
fn batch4_currency_mismatch_rejections() {
    use crate::{
        CapitalizationLeverageAnalysis, CapitalizationLeverageInput,
        DepreciationNormalizationAudit, DepreciationNormalizationInput, DepreciationPeriodSpec,
        InvalidCapitalizationAnalysis, InvalidDepreciationNormalizationAudit,
        InvalidReserveSmoothingAudit, LeverageSensitivityAnalysis, LeverageSensitivityInput,
        ReservePeriodSpec, ReserveSmoothingAudit, ReserveSmoothingInput,
    };

    let eur = |s: &str| Money::new(Decimal::from_str(s).unwrap(), Currency::EUR);
    let eur_nn =
        |s: &str| NonNegativeMoney::new(Decimal::from_str(s).unwrap(), Currency::EUR).unwrap();

    let res_mismatch = ReserveSmoothingInput {
        opening_reserve: usd_nn("0"),
        periods: vec![ReservePeriodSpec {
            reported_earnings: eur("10"),
            income_provision: usd_nn("0"),
            surplus_appropriation: usd_nn("0"),
            loss_charged_to_reserve: usd_nn("0"),
            income_release: usd_nn("0"),
            surplus_release: usd_nn("0"),
        }],
    };
    assert!(matches!(
        ReserveSmoothingAudit::try_new(&res_mismatch),
        Err(InvalidReserveSmoothingAudit::CurrencyMismatch(_))
    ));

    let dep_mismatch = DepreciationNormalizationInput {
        normalized_rate: Decimal::from_str("0.05").unwrap(),
        periods: vec![DepreciationPeriodSpec {
            reported_earnings: usd("10"),
            gross_plant_original_cost: eur_nn("100"),
            surplus_plant_writedown: usd_nn("0"),
            reported_income_depreciation: usd_nn("5"),
            surplus_charged_depreciation: usd_nn("0"),
        }],
    };
    assert!(matches!(
        DepreciationNormalizationAudit::try_new(&dep_mismatch),
        Err(InvalidDepreciationNormalizationAudit::CurrencyMismatch(_))
    ));

    let cap_mismatch = CapitalizationLeverageInput {
        senior_capital: eur_nn("10"),
        common_capital: usd_nn("10"),
        senior_charges: usd_nn("0"),
        operating_earnings: usd("5"),
    };
    assert!(matches!(
        CapitalizationLeverageAnalysis::try_new(&cap_mismatch),
        Err(InvalidCapitalizationAnalysis::CurrencyMismatch(_))
    ));

    let sens_mismatch = LeverageSensitivityInput {
        base_operating_earnings: usd("100"),
        shifted_operating_earnings: eur("120"),
        senior_charges: usd_nn("10"),
    };
    assert!(matches!(
        LeverageSensitivityAnalysis::try_new(&sens_mismatch),
        Err(InvalidCapitalizationAnalysis::CurrencyMismatch(_))
    ));
}

#[test]
fn batch4_bounded_deserialization_rejections() {
    use crate::{
        DepreciationNormalizationInput, DepreciationPeriodSpec, MAX_DEPRECIATION_PERIODS,
        MAX_RESERVE_PERIODS, ReservePeriodSpec, ReserveSmoothingInput,
    };

    let too_many_res = ReserveSmoothingInput {
        opening_reserve: usd_nn("0"),
        periods: vec![
            ReservePeriodSpec {
                reported_earnings: usd("0"),
                income_provision: usd_nn("0"),
                surplus_appropriation: usd_nn("0"),
                loss_charged_to_reserve: usd_nn("0"),
                income_release: usd_nn("0"),
                surplus_release: usd_nn("0"),
            };
            MAX_RESERVE_PERIODS + 1
        ],
    };
    let res_json = serde_json::to_string(&too_many_res).unwrap();
    assert!(serde_json::from_str::<ReserveSmoothingInput>(&res_json).is_err());
    assert!(
        serde_json::from_str::<ReserveSmoothingInput>(
            r#"{"opening_reserve":{"amount":"0","currency":"USD"},"periods":[],"extra":1}"#
        )
        .is_err()
    );

    let too_many_dep = DepreciationNormalizationInput {
        normalized_rate: Decimal::from_str("0.05").unwrap(),
        periods: vec![
            DepreciationPeriodSpec {
                reported_earnings: usd("0"),
                gross_plant_original_cost: usd_nn("100"),
                surplus_plant_writedown: usd_nn("0"),
                reported_income_depreciation: usd_nn("5"),
                surplus_charged_depreciation: usd_nn("0"),
            };
            MAX_DEPRECIATION_PERIODS + 1
        ],
    };
    let dep_json = serde_json::to_string(&too_many_dep).unwrap();
    assert!(serde_json::from_str::<DepreciationNormalizationInput>(&dep_json).is_err());
    assert!(
        serde_json::from_str::<DepreciationNormalizationInput>(
            r#"{"normalized_rate":"0.05","periods":[],"extra":1}"#
        )
        .is_err()
    );
}

#[test]
fn lease_coverage_fraction_and_cap_rate_validation() {
    use crate::{
        InvalidRentalCapitalizationRate, InvalidRentalInclusionFraction, RentalCapitalizationRate,
        RentalInclusionFraction,
    };

    assert_eq!(
        RentalInclusionFraction::try_new(2, 6).unwrap(),
        RentalInclusionFraction::try_new(1, 3).unwrap()
    );
    assert_eq!(
        RentalInclusionFraction::try_from_decimal(Decimal::from_str("0.50").unwrap()).unwrap(),
        RentalInclusionFraction::try_new(1, 2).unwrap()
    );
    assert_eq!(
        RentalInclusionFraction::try_new(0, 3),
        Err(InvalidRentalInclusionFraction)
    );
    assert_eq!(
        RentalInclusionFraction::try_new(4, 3),
        Err(InvalidRentalInclusionFraction)
    );
    assert_eq!(
        RentalCapitalizationRate::try_from_decimal(Decimal::from_str("0.05").unwrap()).unwrap(),
        RentalCapitalizationRate::try_new(1, 20).unwrap()
    );
    assert_eq!(
        RentalCapitalizationRate::try_new(0, 20),
        Err(InvalidRentalCapitalizationRate)
    );
}

#[test]
fn lease_coverage_swift_loews_and_parity() {
    use std::cmp::Ordering;

    use super::lease_coverage::{
        evaluate_lease_coverage_fallback_for_test, try_lease_coverage_via_kernel_for_test,
    };
    use crate::{
        InvalidLeaseholdCoverageAudit, LeaseholdCoverageAudit, LeaseholdCoverageInput,
        RentalCapitalizationRate, RentalInclusionFraction,
    };

    // Swift & Co. (Ch. 17, p. 224) with trailing-zero decimals to test normalized fast path.
    let swift_in = LeaseholdCoverageInput {
        earnings_after_rentals_before_charges: usd("10737000.00"),
        direct_fixed_charges: usd_nn("2107000.00"),
        annual_rentals: usd_nn("996000.00"),
        rental_inclusion_fraction: RentalInclusionFraction::try_new(1, 1).unwrap(),
        reported_funded_debt: usd_nn("37000000.00"),
        common_book_equity: usd_nn("220000000.00"),
        rental_capitalization_rate: RentalCapitalizationRate::try_new(5, 100).unwrap(),
    };
    let sk_fast = try_lease_coverage_via_kernel_for_test(&swift_in)
        .unwrap()
        .expect("swift should take kernel fast path");
    let sk = LeaseholdCoverageAudit::try_new(&swift_in).unwrap();
    let sf = evaluate_lease_coverage_fallback_for_test(&swift_in).unwrap();
    assert_eq!(sk_fast, sk);
    assert_eq!(sk, sf);
    assert_eq!(sk.included_rental_charge_ratio_string(), "996000");
    assert_eq!(
        sk.lease_adjusted_coverage_ratio_string().as_deref(),
        Some("11733/3103")
    );
    assert_eq!(sk.capitalized_lease_liability_ratio_string(), "19920000");
    assert_eq!(sk.cmp_effective_to_reported_leverage(), Ordering::Greater);

    // Loew's Inc. (Ch. 17, p. 224): exact 1/3 rental inclusion, 1/15 cap rate.
    let loews_in = LeaseholdCoverageInput {
        earnings_after_rentals_before_charges: usd("12711000"),
        direct_fixed_charges: usd_nn("2614000"),
        annual_rentals: usd_nn("3321000"),
        rental_inclusion_fraction: RentalInclusionFraction::try_new(1, 3).unwrap(),
        reported_funded_debt: usd_nn("30000000"),
        common_book_equity: usd_nn("90000000"),
        rental_capitalization_rate: RentalCapitalizationRate::try_new(1, 15).unwrap(),
    };
    let lk_fast = try_lease_coverage_via_kernel_for_test(&loews_in)
        .unwrap()
        .expect("loews should take kernel fast path");
    let lk = LeaseholdCoverageAudit::try_new(&loews_in).unwrap();
    let lf = evaluate_lease_coverage_fallback_for_test(&loews_in).unwrap();
    assert_eq!(lk_fast, lk);
    assert_eq!(lk, lf);
    assert_eq!(
        lk.lease_adjusted_coverage_ratio_string().as_deref(),
        Some("13818/3721")
    );

    // Fractional rental lifting negative EBIT to exact zero coverage.
    let zero_lift = LeaseholdCoverageInput {
        earnings_after_rentals_before_charges: usd("-100"),
        direct_fixed_charges: usd_nn("50"),
        annual_rentals: usd_nn("300"),
        rental_inclusion_fraction: RentalInclusionFraction::try_new(1, 3).unwrap(),
        reported_funded_debt: usd_nn("0"),
        common_book_equity: usd_nn("1000"),
        rental_capitalization_rate: RentalCapitalizationRate::try_new(1, 10).unwrap(),
    };
    let zk = LeaseholdCoverageAudit::try_new(&zero_lift).unwrap();
    let zf = evaluate_lease_coverage_fallback_for_test(&zero_lift).unwrap();
    assert_eq!(zk, zf);
    assert!(!zk.lease_adjusted_deficit());
    assert_eq!(zk.lease_adjusted_available_ratio_string(), "0");
    assert_eq!(
        zk.lease_adjusted_coverage_ratio_string().as_deref(),
        Some("0")
    );

    // Zero equity fails closed.
    let zero_eq = LeaseholdCoverageInput {
        common_book_equity: usd_nn("0"),
        ..zero_lift
    };
    assert_eq!(
        LeaseholdCoverageAudit::try_new(&zero_eq),
        Err(InvalidLeaseholdCoverageAudit::ZeroCommonBookEquity)
    );
}

#[test]
fn nonrecurrent_manhattan_gulf_oil_and_parity() {
    use super::nonrecurrent::{
        evaluate_nonrecurrent_fallback_for_test, try_nonrecurrent_via_kernel_for_test,
    };
    use crate::{
        ItemBooking, ItemNature, NonrecurrentEarningsAudit, NonrecurrentEarningsInput,
        SpecialItemSpec,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();

    // Manhattan Electrical Supply (Ch. 31, p. 414) + tie-breaking on equal distortion magnitude.
    let manhattan = NonrecurrentEarningsInput {
        reported_net_income: usd("882000.00"),
        items: vec![
            SpecialItemSpec {
                amount: usd("400000.00"),
                booking: ItemBooking::IncludedInIncome,
                nature: ItemNature::Nonrecurrent,
            },
            SpecialItemSpec {
                amount: usd("-400000.00"),
                booking: ItemBooking::DirectToSurplus,
                nature: ItemNature::OperatingRecurring,
            },
            SpecialItemSpec {
                amount: usd("-150000.00"),
                booking: ItemBooking::DirectToSurplus,
                nature: ItemNature::Nonrecurrent,
            },
        ],
    };
    let mk_fast = try_nonrecurrent_via_kernel_for_test(&manhattan)
        .unwrap()
        .expect("manhattan should take kernel fast path");
    let mk = NonrecurrentEarningsAudit::try_new(&manhattan).unwrap();
    let mf = evaluate_nonrecurrent_fallback_for_test(&manhattan).unwrap();
    assert_eq!(mk_fast, mk);
    assert_eq!(mk, mf);
    assert!(mk.asymmetric_cherry_picking());
    assert!(!mk.profit_sign_reversal());
    assert_eq!(mk.recurring_operating_earnings().amount(), dec("82000"));
    assert_eq!(mk.all_inclusive_earnings().amount(), dec("332000"));
    assert_eq!(mk.headline_overstatement().amount(), dec("800000"));
    assert_eq!(mk.distorting_item_count(), 2);
    assert_eq!(mk.max_abs_distortion_item().amount(), dec("400000"));
    assert_eq!(mk.max_abs_distortion_index(), Some(0));

    // Gulf Oil 1932 (Ch. 31, p. 418): profit sign reversal.
    let gulf = NonrecurrentEarningsInput {
        reported_net_income: usd("2743000"),
        items: vec![SpecialItemSpec {
            amount: usd("5417000"),
            booking: ItemBooking::IncludedInIncome,
            nature: ItemNature::Nonrecurrent,
        }],
    };
    let gk_fast = try_nonrecurrent_via_kernel_for_test(&gulf)
        .unwrap()
        .expect("gulf should take kernel fast path");
    let gk = NonrecurrentEarningsAudit::try_new(&gulf).unwrap();
    let gf = evaluate_nonrecurrent_fallback_for_test(&gulf).unwrap();
    assert_eq!(gk_fast, gk);
    assert_eq!(gk, gf);
    assert!(gk.profit_sign_reversal());
    assert!(!gk.asymmetric_cherry_picking());
    assert_eq!(gk.recurring_operating_earnings().amount(), dec("-2674000"));

    // Empty item slice is valid and clean.
    let clean = NonrecurrentEarningsInput {
        reported_net_income: usd("125.50"),
        items: Vec::new(),
    };
    let ck = NonrecurrentEarningsAudit::try_new(&clean).unwrap();
    let cf = evaluate_nonrecurrent_fallback_for_test(&clean).unwrap();
    assert_eq!(ck, cf);
    assert_eq!(ck.distorting_item_count(), 0);
    assert_eq!(ck.max_abs_distortion_index(), None);
    assert_eq!(ck.recurring_operating_earnings().amount(), dec("125.5"));
}

#[test]
fn working_capital_us_steel_acid_test_and_parity() {
    use super::working_capital::{
        evaluate_working_capital_fallback_for_test, try_working_capital_via_kernel_for_test,
    };
    use crate::{
        InvalidWorkingCapitalAudit, ShareQuantity, WorkingCapitalLiquidityAudit,
        WorkingCapitalLiquidityInput,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    let shares = |s: &str| ShareQuantity::new(dec(s)).unwrap();

    // U.S. Steel voluntary-reserve restoration + acid-test check + fractional scale parity.
    let steel = WorkingCapitalLiquidityInput {
        cash_and_marketable: usd_nn("150.25"),
        receivables: usd_nn("100.75"),
        inventory: usd_nn("250.00"),
        other_current_assets: usd_nn("0.00"),
        current_liabilities: usd_nn("200.00"),
        common_capital_and_surplus: usd("1100.50"),
        voluntary_reserves: usd_nn("149.50"),
        intangibles: usd_nn("50.00"),
        common_shares: shares("10.00"),
    };
    let sk_fast = try_working_capital_via_kernel_for_test(&steel)
        .unwrap()
        .expect("steel should take kernel fast path");
    let sk = WorkingCapitalLiquidityAudit::try_new(&steel).unwrap();
    let sf = evaluate_working_capital_fallback_for_test(&steel).unwrap();
    assert_eq!(sk_fast, sk);
    assert_eq!(sk, sf);
    assert_eq!(sk.total_current_assets().amount(), dec("501"));
    assert_eq!(sk.quick_assets().amount(), dec("251"));
    assert_eq!(sk.net_working_capital().amount(), dec("301"));
    assert_eq!(sk.cash_ratio_string().as_deref(), Some("601/800"));
    assert_eq!(sk.quick_ratio_string().as_deref(), Some("251/200"));
    assert_eq!(sk.current_ratio_string().as_deref(), Some("501/200"));
    assert_eq!(sk.passes_acid_test(), Some(true));
    assert_eq!(sk.passes_two_to_one_current_ratio(), Some(true));
    assert_eq!(sk.graham_dodd_tangible_book_equity().amount(), dec("1200"));
    assert_eq!(sk.tangible_book_value_per_share_ratio_string(), "120");

    // Share scale > money scale (e.g. fractional shares 12.5, integer money 100) + zero CL.
    let frac_shares = WorkingCapitalLiquidityInput {
        cash_and_marketable: usd_nn("0"),
        receivables: usd_nn("0"),
        inventory: usd_nn("0"),
        other_current_assets: usd_nn("0"),
        current_liabilities: usd_nn("0"),
        common_capital_and_surplus: usd("100"),
        voluntary_reserves: usd_nn("0"),
        intangibles: usd_nn("0"),
        common_shares: shares("12.5"),
    };
    let fk_fast = try_working_capital_via_kernel_for_test(&frac_shares)
        .unwrap()
        .expect("frac_shares should take kernel fast path");
    let fk = WorkingCapitalLiquidityAudit::try_new(&frac_shares).unwrap();
    let ff = evaluate_working_capital_fallback_for_test(&frac_shares).unwrap();
    assert_eq!(fk_fast, fk);
    assert_eq!(fk, ff);
    assert_eq!(fk.cash_ratio_string(), None);
    assert_eq!(fk.passes_acid_test(), None);
    assert_eq!(fk.inventory_share_of_current_assets_ratio_string(), None);
    assert_eq!(fk.inventory_to_working_capital_ratio_string(), None);
    assert_eq!(fk.tangible_book_value_per_share_ratio_string(), "8");

    // Zero common shares rejected.
    let zero_shares = WorkingCapitalLiquidityInput {
        common_shares: ShareQuantity::zero(),
        ..frac_shares
    };
    assert_eq!(
        WorkingCapitalLiquidityAudit::try_new(&zero_shares),
        Err(InvalidWorkingCapitalAudit::ZeroCommonShares)
    );
}

#[test]
fn batch5_mixed_scale_fallback_succeeds_with_exact_outputs() {
    use super::lease_coverage::try_lease_coverage_via_kernel_for_test;
    use super::nonrecurrent::try_nonrecurrent_via_kernel_for_test;
    use super::working_capital::try_working_capital_via_kernel_for_test;
    use crate::{
        ItemBooking, ItemNature, LeaseholdCoverageAudit, LeaseholdCoverageInput,
        NonrecurrentEarningsAudit, NonrecurrentEarningsInput, RentalCapitalizationRate,
        RentalInclusionFraction, ShareQuantity, SpecialItemSpec, WorkingCapitalLiquidityAudit,
        WorkingCapitalLiquidityInput,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    let tiny = "0.0000000000000000000000000001";

    // Lease coverage mixed-scale fallback.
    let lease_mixed = LeaseholdCoverageInput {
        earnings_after_rentals_before_charges: usd("20000000000"),
        direct_fixed_charges: usd_nn("0"),
        annual_rentals: usd_nn(tiny),
        rental_inclusion_fraction: RentalInclusionFraction::try_new(1, 1).unwrap(),
        reported_funded_debt: usd_nn("0"),
        common_book_equity: usd_nn("20000000000"),
        rental_capitalization_rate: RentalCapitalizationRate::try_new(1, 10).unwrap(),
    };
    assert_eq!(
        try_lease_coverage_via_kernel_for_test(&lease_mixed).unwrap(),
        None
    );
    let lease_out = LeaseholdCoverageAudit::try_new(&lease_mixed).unwrap();
    assert_eq!(
        lease_out.capitalized_lease_liability_ratio_string(),
        "1/1000000000000000000000000000"
    );

    // Nonrecurrent mixed-scale fallback with trailing-zero-stripped Decimal outputs.
    let nonrec_mixed = NonrecurrentEarningsInput {
        reported_net_income: usd("20000000000"),
        items: vec![
            SpecialItemSpec {
                amount: usd(tiny),
                booking: ItemBooking::IncludedInIncome,
                nature: ItemNature::Nonrecurrent,
            },
            SpecialItemSpec {
                amount: usd(tiny),
                booking: ItemBooking::DirectToSurplus,
                nature: ItemNature::OperatingRecurring,
            },
            SpecialItemSpec {
                amount: usd("-0.0000000000000000000000000001"),
                booking: ItemBooking::DirectToSurplus,
                nature: ItemNature::Nonrecurrent,
            },
        ],
    };
    assert_eq!(
        try_nonrecurrent_via_kernel_for_test(&nonrec_mixed).unwrap(),
        None
    );
    let nonrec_out = NonrecurrentEarningsAudit::try_new(&nonrec_mixed).unwrap();
    assert_eq!(nonrec_out.headline_overstatement().amount(), dec("0"));
    assert_eq!(
        nonrec_out.recurring_operating_earnings().amount(),
        dec("20000000000")
    );

    // Working capital mixed-scale fallback with exact trailing-zero-stripped Decimal outputs.
    let wc_mixed = WorkingCapitalLiquidityInput {
        cash_and_marketable: usd_nn(tiny),
        receivables: usd_nn("0"),
        inventory: usd_nn("0"),
        other_current_assets: usd_nn("0"),
        current_liabilities: usd_nn(tiny),
        common_capital_and_surplus: usd("20000000000"),
        voluntary_reserves: usd_nn("0"),
        intangibles: usd_nn("0"),
        common_shares: ShareQuantity::new(dec("2")).unwrap(),
    };
    assert_eq!(
        try_working_capital_via_kernel_for_test(&wc_mixed).unwrap(),
        None
    );
    let wc_out = WorkingCapitalLiquidityAudit::try_new(&wc_mixed).unwrap();
    assert_eq!(wc_out.net_working_capital().amount(), dec("0"));
    assert_eq!(wc_out.current_ratio_string().as_deref(), Some("1"));
    assert_eq!(
        wc_out.tangible_book_value_per_share_ratio_string(),
        "10000000000"
    );
}

#[test]
fn batch5_currency_mismatch_and_representation_invariance() {
    use crate::{
        InvalidLeaseholdCoverageAudit, InvalidNonrecurrentEarningsAudit,
        InvalidWorkingCapitalAudit, ItemBooking, ItemNature, LeaseholdCoverageAudit,
        LeaseholdCoverageInput, MoneyError, NonrecurrentEarningsAudit, NonrecurrentEarningsInput,
        RentalCapitalizationRate, RentalInclusionFraction, ShareQuantity, SpecialItemSpec,
        WorkingCapitalLiquidityAudit, WorkingCapitalLiquidityInput,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    let eur = |s: &str| Money::new(dec(s), Currency::EUR);
    let eur_nn = |s: &str| NonNegativeMoney::new(dec(s), Currency::EUR).unwrap();

    // Representation invariance: 100 vs 100.00 produces identical outputs.
    let wc_a = WorkingCapitalLiquidityInput {
        cash_and_marketable: usd_nn("100"),
        receivables: usd_nn("50"),
        inventory: usd_nn("50"),
        other_current_assets: usd_nn("0"),
        current_liabilities: usd_nn("100"),
        common_capital_and_surplus: usd("200"),
        voluntary_reserves: usd_nn("20"),
        intangibles: usd_nn("20"),
        common_shares: ShareQuantity::new(dec("10")).unwrap(),
    };
    let wc_b = WorkingCapitalLiquidityInput {
        cash_and_marketable: usd_nn("100.00"),
        receivables: usd_nn("50.000"),
        inventory: usd_nn("50.0"),
        other_current_assets: usd_nn("0.00"),
        current_liabilities: usd_nn("100.00"),
        common_capital_and_surplus: usd("200.00"),
        voluntary_reserves: usd_nn("20.00"),
        intangibles: usd_nn("20.00"),
        common_shares: ShareQuantity::new(dec("10.00")).unwrap(),
    };
    assert_eq!(
        WorkingCapitalLiquidityAudit::try_new(&wc_a).unwrap(),
        WorkingCapitalLiquidityAudit::try_new(&wc_b).unwrap()
    );

    // Currency mismatches fail closed across all three models.
    let lease_bad_ccy = LeaseholdCoverageInput {
        earnings_after_rentals_before_charges: usd("100"),
        direct_fixed_charges: usd_nn("10"),
        annual_rentals: usd_nn("10"),
        rental_inclusion_fraction: RentalInclusionFraction::try_new(1, 1).unwrap(),
        reported_funded_debt: eur_nn("1"),
        common_book_equity: usd_nn("100"),
        rental_capitalization_rate: RentalCapitalizationRate::try_new(1, 10).unwrap(),
    };
    assert!(matches!(
        LeaseholdCoverageAudit::try_new(&lease_bad_ccy),
        Err(InvalidLeaseholdCoverageAudit::Monetary(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
    let nonrec_bad_ccy = NonrecurrentEarningsInput {
        reported_net_income: usd("100"),
        items: vec![SpecialItemSpec {
            amount: eur("10"),
            booking: ItemBooking::IncludedInIncome,
            nature: ItemNature::Nonrecurrent,
        }],
    };
    assert!(matches!(
        NonrecurrentEarningsAudit::try_new(&nonrec_bad_ccy),
        Err(InvalidNonrecurrentEarningsAudit::Monetary(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
    let wc_bad_ccy = WorkingCapitalLiquidityInput {
        intangibles: eur_nn("1"),
        ..wc_a
    };
    assert!(matches!(
        WorkingCapitalLiquidityAudit::try_new(&wc_bad_ccy),
        Err(InvalidWorkingCapitalAudit::Monetary(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
}

#[test]
fn batch5_monetary_inexact_vs_overflow_classification() {
    use crate::{
        InvalidLeaseholdCoverageAudit, InvalidNonrecurrentEarningsAudit,
        InvalidWorkingCapitalAudit, ItemBooking, ItemNature, LeaseholdCoverageAudit,
        LeaseholdCoverageInput, MoneyError, NonrecurrentEarningsAudit, NonrecurrentEarningsInput,
        RentalCapitalizationRate, RentalInclusionFraction, ShareQuantity, SpecialItemSpec,
        WorkingCapitalLiquidityAudit, WorkingCapitalLiquidityInput,
    };

    let tiny = "0.0000000000000000000000000001";
    let max_usd = Money::new(Decimal::MAX, Currency::USD);
    let max_usd_nn = NonNegativeMoney::new(Decimal::MAX, Currency::USD).unwrap();
    let one_share = ShareQuantity::new(Decimal::ONE).unwrap();
    let inexact = MoneyError::Inexact {
        currency: Currency::USD,
    };
    let overflow = MoneyError::Overflow {
        currency: Currency::USD,
    };

    // Working capital: 10 + 1e-28 is Inexact; Decimal::MAX + 1 is Overflow.
    let wc_inexact = WorkingCapitalLiquidityInput {
        cash_and_marketable: usd_nn("10"),
        receivables: usd_nn(tiny),
        inventory: usd_nn("0"),
        other_current_assets: usd_nn("0"),
        current_liabilities: usd_nn("1"),
        common_capital_and_surplus: usd("100"),
        voluntary_reserves: usd_nn("0"),
        intangibles: usd_nn("0"),
        common_shares: one_share,
    };
    assert_eq!(
        WorkingCapitalLiquidityAudit::try_new(&wc_inexact),
        Err(InvalidWorkingCapitalAudit::Monetary(inexact))
    );
    let wc_overflow = WorkingCapitalLiquidityInput {
        cash_and_marketable: max_usd_nn,
        receivables: usd_nn("1"),
        ..wc_inexact
    };
    assert_eq!(
        WorkingCapitalLiquidityAudit::try_new(&wc_overflow),
        Err(InvalidWorkingCapitalAudit::Monetary(overflow))
    );

    // Nonrecurrent: 10 + 1e-28 is Inexact; Decimal::MAX + 1 is Overflow.
    let nonrec_inexact = NonrecurrentEarningsInput {
        reported_net_income: usd("10"),
        items: vec![SpecialItemSpec {
            amount: usd(tiny),
            booking: ItemBooking::DirectToSurplus,
            nature: ItemNature::Nonrecurrent,
        }],
    };
    assert_eq!(
        NonrecurrentEarningsAudit::try_new(&nonrec_inexact),
        Err(InvalidNonrecurrentEarningsAudit::Monetary(inexact))
    );
    let nonrec_overflow = NonrecurrentEarningsInput {
        reported_net_income: max_usd,
        items: vec![SpecialItemSpec {
            amount: usd("1"),
            booking: ItemBooking::DirectToSurplus,
            nature: ItemNature::Nonrecurrent,
        }],
    };
    assert_eq!(
        NonrecurrentEarningsAudit::try_new(&nonrec_overflow),
        Err(InvalidNonrecurrentEarningsAudit::Monetary(overflow))
    );

    // Lease coverage deficit shortfall: 10 - (-1e-28) is Inexact; 1 - (-Decimal::MAX) is Overflow.
    let lease_inexact = LeaseholdCoverageInput {
        earnings_after_rentals_before_charges: usd("-0.0000000000000000000000000001"),
        direct_fixed_charges: usd_nn("10"),
        annual_rentals: usd_nn("0"),
        rental_inclusion_fraction: RentalInclusionFraction::try_new(1, 1).unwrap(),
        reported_funded_debt: usd_nn("0"),
        common_book_equity: usd_nn("100"),
        rental_capitalization_rate: RentalCapitalizationRate::try_new(1, 10).unwrap(),
    };
    assert_eq!(
        LeaseholdCoverageAudit::try_new(&lease_inexact),
        Err(InvalidLeaseholdCoverageAudit::Monetary(inexact))
    );
    let lease_overflow = LeaseholdCoverageInput {
        earnings_after_rentals_before_charges: Money::new(-Decimal::MAX, Currency::USD),
        direct_fixed_charges: usd_nn("1"),
        ..lease_inexact
    };
    assert_eq!(
        LeaseholdCoverageAudit::try_new(&lease_overflow),
        Err(InvalidLeaseholdCoverageAudit::Monetary(overflow))
    );
}

#[test]
fn batch5_bounded_deserialization_and_unknown_fields() {
    use crate::{
        ItemBooking, ItemNature, LeaseholdCoverageInput, MAX_NONRECURRENT_ITEMS,
        NonrecurrentEarningsInput, RentalCapitalizationRate, RentalInclusionFraction,
        ShareQuantity, SpecialItemSpec, WorkingCapitalLiquidityInput,
    };

    let too_many_items = NonrecurrentEarningsInput {
        reported_net_income: usd("100"),
        items: vec![
            SpecialItemSpec {
                amount: usd("1"),
                booking: ItemBooking::IncludedInIncome,
                nature: ItemNature::Nonrecurrent,
            };
            MAX_NONRECURRENT_ITEMS + 1
        ],
    };
    let json = serde_json::to_string(&too_many_items).unwrap();
    assert!(serde_json::from_str::<NonrecurrentEarningsInput>(&json).is_err());

    let valid_nonrec = NonrecurrentEarningsInput {
        reported_net_income: usd("10"),
        items: Vec::new(),
    };
    let nonrec_json = serde_json::to_string(&valid_nonrec).unwrap();
    assert_eq!(
        serde_json::from_str::<NonrecurrentEarningsInput>(&nonrec_json).unwrap(),
        valid_nonrec
    );
    let nonrec_extra = format!("{},\"extra\":1}}", &nonrec_json[..nonrec_json.len() - 1]);
    assert!(serde_json::from_str::<NonrecurrentEarningsInput>(&nonrec_extra).is_err());

    let valid_lease = LeaseholdCoverageInput {
        earnings_after_rentals_before_charges: usd("100"),
        direct_fixed_charges: usd_nn("10"),
        annual_rentals: usd_nn("30"),
        rental_inclusion_fraction: RentalInclusionFraction::try_new(1, 3).unwrap(),
        reported_funded_debt: usd_nn("50"),
        common_book_equity: usd_nn("200"),
        rental_capitalization_rate: RentalCapitalizationRate::try_new(1, 15).unwrap(),
    };
    let lease_json = serde_json::to_string(&valid_lease).unwrap();
    assert_eq!(
        serde_json::from_str::<LeaseholdCoverageInput>(&lease_json).unwrap(),
        valid_lease
    );
    let lease_extra = format!("{},\"extra\":1}}", &lease_json[..lease_json.len() - 1]);
    assert!(serde_json::from_str::<LeaseholdCoverageInput>(&lease_extra).is_err());

    let valid_wc = WorkingCapitalLiquidityInput {
        cash_and_marketable: usd_nn("50"),
        receivables: usd_nn("30"),
        inventory: usd_nn("20"),
        other_current_assets: usd_nn("0"),
        current_liabilities: usd_nn("40"),
        common_capital_and_surplus: usd("100"),
        voluntary_reserves: usd_nn("10"),
        intangibles: usd_nn("5"),
        common_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
    };
    let wc_json = serde_json::to_string(&valid_wc).unwrap();
    assert_eq!(
        serde_json::from_str::<WorkingCapitalLiquidityInput>(&wc_json).unwrap(),
        valid_wc
    );
    let wc_extra = format!("{},\"extra\":1}}", &wc_json[..wc_json.len() - 1]);
    assert!(serde_json::from_str::<WorkingCapitalLiquidityInput>(&wc_extra).is_err());

    assert!(
        serde_json::from_str::<RentalInclusionFraction>(r#"{"numerator":2,"denominator":1}"#)
            .is_err()
    );
    assert!(
        serde_json::from_str::<RentalInclusionFraction>(
            r#"{"numerator":1,"denominator":3,"extra":1}"#
        )
        .is_err()
    );
    assert!(
        serde_json::from_str::<RentalCapitalizationRate>(r#"{"numerator":0,"denominator":10}"#)
            .is_err()
    );
}

#[test]
fn batch6_debt_discount_associated_gas_parity_and_large_lcm_fallback() {
    use super::debt_discount::{
        evaluate_debt_discount_fallback_for_test, try_debt_discount_via_kernel_for_test,
    };
    use crate::{
        DebtDiscountAudit, DebtDiscountAuditInput, DebtDiscountTrancheSpec, DebtTrancheLabel,
        InvalidDebtDiscountAudit,
    };

    // Associated Gas & Electric 1932 style (Ch. 32, pp. 433-434).
    let age_in = DebtDiscountAuditInput {
        reported_ebit_before_interest: usd("6000000.00"),
        reported_net_income: usd("2000000.00"),
        tranches: vec![DebtDiscountTrancheSpec {
            label: DebtTrancheLabel::try_new("5% Debentures 1952").unwrap(),
            face_value: usd_nn("60000000.00"),
            net_proceeds: usd_nn("54108000.00"),
            term_periods: 20,
            annual_nominal_coupon: usd_nn("3000000.00"),
            reported_amortization_in_income: usd("0.00"),
            discount_written_off_to_surplus: usd_nn("5892000.00"),
        }],
    };
    let fast = try_debt_discount_via_kernel_for_test(&age_in)
        .unwrap()
        .expect("AGE should take kernel fast path");
    let out = DebtDiscountAudit::try_new(&age_in).unwrap();
    let fb = evaluate_debt_discount_fallback_for_test(&age_in).unwrap();
    assert_eq!(fast, out);
    assert_eq!(out, fb);
    assert_eq!(out.total_true_annual_amortization_ratio_string(), "294600");
    assert_eq!(out.total_effective_interest_cost_ratio_string(), "3294600");
    assert_eq!(out.annual_interest_understatement_ratio_string(), "294600");
    assert_eq!(out.restated_net_income_ratio_string(), "1705400");
    assert!(out.surplus_writeoff_artifice());
    assert_eq!(out.reported_coverage_ratio_string().as_deref(), Some("2"));
    assert_eq!(
        out.effective_coverage_ratio_string().as_deref(),
        Some("10000/5491")
    );

    // Duplicate label rejected.
    let dup = DebtDiscountAuditInput {
        tranches: vec![age_in.tranches[0].clone(), age_in.tranches[0].clone()],
        ..age_in
    };
    assert!(matches!(
        DebtDiscountAudit::try_new(&dup),
        Err(InvalidDebtDiscountAudit::DuplicateTrancheLabel(_))
    ));
}

#[test]
fn batch6_debt_discount_large_lcm_bigint_fallback() {
    use super::debt_discount::try_debt_discount_via_kernel_for_test;
    use crate::{
        DebtDiscountAudit, DebtDiscountAuditInput, DebtDiscountTrancheSpec, DebtTrancheLabel,
    };

    // Exact BigInt fallback handles running LCM > u128 seamlessly:
    // 1. [1/(3D), -1/(5D)] with D = 2^125 -> 1/(15 * 2^124).
    let d: u128 = 1_u128 << 125;
    let lcm_pair = DebtDiscountAuditInput {
        reported_ebit_before_interest: usd("0"),
        reported_net_income: usd("0"),
        tranches: vec![
            DebtDiscountTrancheSpec {
                label: DebtTrancheLabel::try_new("t1").unwrap(),
                face_value: usd_nn("1"),
                net_proceeds: usd_nn("0"),
                term_periods: 3 * d,
                annual_nominal_coupon: usd_nn("0"),
                reported_amortization_in_income: usd("0"),
                discount_written_off_to_surplus: usd_nn("0"),
            },
            DebtDiscountTrancheSpec {
                label: DebtTrancheLabel::try_new("t2").unwrap(),
                face_value: usd_nn("0"),
                net_proceeds: usd_nn("1"),
                term_periods: 5 * d,
                annual_nominal_coupon: usd_nn("0"),
                reported_amortization_in_income: usd("0"),
                discount_written_off_to_surplus: usd_nn("0"),
            },
        ],
    };
    assert_eq!(
        try_debt_discount_via_kernel_for_test(&lcm_pair).unwrap(),
        None
    );
    let pair_out = DebtDiscountAudit::try_new(&lcm_pair).unwrap();
    let expected_den = 15_u128 * (1_u128 << 124);
    assert_eq!(
        pair_out.total_true_annual_amortization_ratio_string(),
        format!("1/{expected_den}")
    );

    // 2. [1/5, 1/(2D), -1/(3D), -1/(6D)] with D = 2^125 -> 1/5.
    let lcm_quad = DebtDiscountAuditInput {
        reported_ebit_before_interest: usd("0"),
        reported_net_income: usd("0"),
        tranches: vec![
            DebtDiscountTrancheSpec {
                label: DebtTrancheLabel::try_new("q1").unwrap(),
                face_value: usd_nn("1"),
                net_proceeds: usd_nn("0"),
                term_periods: 5,
                annual_nominal_coupon: usd_nn("0"),
                reported_amortization_in_income: usd("0"),
                discount_written_off_to_surplus: usd_nn("0"),
            },
            DebtDiscountTrancheSpec {
                label: DebtTrancheLabel::try_new("q2").unwrap(),
                face_value: usd_nn("1"),
                net_proceeds: usd_nn("0"),
                term_periods: 2 * d,
                annual_nominal_coupon: usd_nn("0"),
                reported_amortization_in_income: usd("0"),
                discount_written_off_to_surplus: usd_nn("0"),
            },
            DebtDiscountTrancheSpec {
                label: DebtTrancheLabel::try_new("q3").unwrap(),
                face_value: usd_nn("0"),
                net_proceeds: usd_nn("1"),
                term_periods: 3 * d,
                annual_nominal_coupon: usd_nn("0"),
                reported_amortization_in_income: usd("0"),
                discount_written_off_to_surplus: usd_nn("0"),
            },
            DebtDiscountTrancheSpec {
                label: DebtTrancheLabel::try_new("q4").unwrap(),
                face_value: usd_nn("0"),
                net_proceeds: usd_nn("1"),
                term_periods: 6 * d,
                annual_nominal_coupon: usd_nn("0"),
                reported_amortization_in_income: usd("0"),
                discount_written_off_to_surplus: usd_nn("0"),
            },
        ],
    };
    assert_eq!(
        try_debt_discount_via_kernel_for_test(&lcm_quad).unwrap(),
        None
    );
    let quad_out = DebtDiscountAudit::try_new(&lcm_quad).unwrap();
    assert_eq!(
        quad_out.total_true_annual_amortization_ratio_string(),
        "1/5"
    );
}

#[test]
fn batch6_warrant_dilution_petroleum_corp_and_parity() {
    use super::warrant_dilution::{
        evaluate_warrant_dilution_fallback_for_test, try_warrant_dilution_via_kernel_for_test,
    };
    use crate::{
        InvalidWarrantDilutionAudit, ShareQuantity, WarrantDilutionAudit, WarrantDilutionInput,
        WarrantTrancheLabel, WarrantTrancheSpec,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    let input = WarrantDilutionInput {
        common_book_equity: usd("130000000.00"),
        net_income_to_common: usd("13000000.00"),
        basic_shares: ShareQuantity::new(dec("3250000")).unwrap(),
        proceeds_return_rate: dec("0.05"),
        tranches: vec![
            WarrantTrancheSpec {
                label: WarrantTrancheLabel::try_new("Officer Options $50").unwrap(),
                warrant_shares: ShareQuantity::new(dec("500000")).unwrap(),
                exercise_price_per_share: usd_nn("50.00"),
            },
            WarrantTrancheSpec {
                label: WarrantTrancheLabel::try_new("Public Warrants $34").unwrap(),
                warrant_shares: ShareQuantity::new(dec("1625000")).unwrap(),
                exercise_price_per_share: usd_nn("34.00"),
            },
        ],
    };
    let fast = try_warrant_dilution_via_kernel_for_test(&input)
        .unwrap()
        .expect("Petroleum Corp should take kernel fast path");
    let out = WarrantDilutionAudit::try_new(&input).unwrap();
    let fb = evaluate_warrant_dilution_fallback_for_test(&input).unwrap();
    assert_eq!(fast, out);
    assert_eq!(out, fb);
    assert_eq!(out.basic_bvps_ratio_string(), "40");
    assert_eq!(out.min_post_exercise_bvps_ratio_string(), "38");
    assert_eq!(out.dilutive_tranche_count(), 1);
    assert_eq!(out.full_exercise_bvps_ratio_string(), "1682/43");
    assert_eq!(
        out.full_exercise_eps_at_proceeds_rate_ratio_string(),
        "1361/430"
    );

    // 1 vs 1.00 scale invariance.
    let input_scaled = WarrantDilutionInput {
        common_book_equity: usd("130000000"),
        net_income_to_common: usd("13000000"),
        basic_shares: ShareQuantity::new(dec("3250000.00")).unwrap(),
        proceeds_return_rate: dec("0.0500"),
        ..input.clone()
    };
    assert_eq!(WarrantDilutionAudit::try_new(&input_scaled).unwrap(), out);

    // Negative proceeds return rate rejected.
    let neg_rate = WarrantDilutionInput {
        proceeds_return_rate: dec("-0.01"),
        ..input
    };
    assert_eq!(
        WarrantDilutionAudit::try_new(&neg_rate),
        Err(InvalidWarrantDilutionAudit::NegativeProceedsReturnRate)
    );
}

#[test]
fn batch6_dividend_policy_atchison_and_parity() {
    use super::dividend_policy::{
        evaluate_dividend_policy_fallback_for_test, try_dividend_policy_via_kernel_for_test,
    };
    use crate::{
        DividendPolicyAudit, DividendPolicyInput, InvalidDividendPolicyAudit, ShareQuantity,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    let input = DividendPolicyInput {
        opening_common_book_equity: usd_nn("200000000.00"),
        opening_earned_surplus: usd("50000000.00"),
        opening_common_shares: ShareQuantity::new(dec("1000000")).unwrap(),
        net_income_to_common: usd("20000000.00"),
        cash_dividends: usd_nn("6000000.00"),
        stock_dividend_rate: dec("0.10"),
        capitalized_surplus_per_new_share: usd_nn("100.00"),
        sample_holder_shares: ShareQuantity::new(dec("25000")).unwrap(),
    };
    let fast = try_dividend_policy_via_kernel_for_test(&input)
        .unwrap()
        .expect("Atchison should take kernel fast path");
    let out = DividendPolicyAudit::try_new(&input).unwrap();
    let fb = evaluate_dividend_policy_fallback_for_test(&input).unwrap();
    assert_eq!(fast, out);
    assert_eq!(out, fb);
    assert_eq!(out.retained_earnings().amount(), dec("14000000"));
    assert_eq!(out.ending_common_book_equity().amount(), dec("214000000"));
    assert_eq!(out.roe_ratio_string(), "1/10");
    assert_eq!(out.payout_ratio_string().as_deref(), Some("3/10"));
    assert_eq!(out.retention_ratio_string().as_deref(), Some("7/10"));
    assert_eq!(out.sustainable_book_growth_rate_ratio_string(), "7/100");
    assert_eq!(out.holder_ownership_before_ratio_string(), "1/40");
    assert_eq!(out.holder_ownership_after_ratio_string(), "1/40");
    assert!(!out.earned_surplus_depleted());

    // Sample holder exceeding total shares rejected.
    let bad = DividendPolicyInput {
        sample_holder_shares: ShareQuantity::new(dec("1000001")).unwrap(),
        ..input
    };
    assert_eq!(
        DividendPolicyAudit::try_new(&bad),
        Err(InvalidDividendPolicyAudit::SampleHolderExceedsTotalShares)
    );
}

#[test]
fn batch6_monetary_errors_classification() {
    use crate::{
        DebtDiscountAudit, DebtDiscountAuditInput, DebtDiscountTrancheSpec, DebtTrancheLabel,
        DividendPolicyAudit, DividendPolicyInput, InvalidDebtDiscountAudit,
        InvalidDividendPolicyAudit, InvalidWarrantDilutionAudit, MoneyError, ShareQuantity,
        WarrantDilutionAudit, WarrantDilutionInput, WarrantTrancheLabel, WarrantTrancheSpec,
    };

    let tiny = "0.0000000000000000000000000001";
    let inexact = MoneyError::Inexact {
        currency: Currency::USD,
    };
    let overflow = MoneyError::Overflow {
        currency: Currency::USD,
    };
    let max_usd = Money::new(Decimal::MAX, Currency::USD);
    let max_nn = NonNegativeMoney::new(Decimal::MAX, Currency::USD).unwrap();

    let div_base = DividendPolicyInput {
        opening_common_book_equity: usd_nn("100"),
        opening_earned_surplus: usd("50"),
        opening_common_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
        net_income_to_common: usd("10"),
        cash_dividends: usd_nn(tiny),
        stock_dividend_rate: Decimal::ZERO,
        capitalized_surplus_per_new_share: usd_nn("0"),
        sample_holder_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
    };
    assert_eq!(
        DividendPolicyAudit::try_new(&div_base),
        Err(InvalidDividendPolicyAudit::Monetary(inexact))
    );
    assert_eq!(
        DividendPolicyAudit::try_new(&DividendPolicyInput {
            opening_common_book_equity: max_nn,
            net_income_to_common: usd("1"),
            cash_dividends: usd_nn("0"),
            ..div_base
        }),
        Err(InvalidDividendPolicyAudit::Monetary(overflow))
    );

    let w_inexact = WarrantDilutionInput {
        common_book_equity: usd("10"),
        net_income_to_common: usd("1"),
        basic_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
        proceeds_return_rate: Decimal::ZERO,
        tranches: vec![WarrantTrancheSpec {
            label: WarrantTrancheLabel::try_new("tiny").unwrap(),
            warrant_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
            exercise_price_per_share: usd_nn(tiny),
        }],
    };
    assert_eq!(
        WarrantDilutionAudit::try_new(&w_inexact),
        Err(InvalidWarrantDilutionAudit::Monetary(inexact))
    );
    assert_eq!(
        WarrantDilutionAudit::try_new(&WarrantDilutionInput {
            common_book_equity: max_usd,
            tranches: vec![WarrantTrancheSpec {
                label: WarrantTrancheLabel::try_new("one").unwrap(),
                warrant_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
                exercise_price_per_share: usd_nn("1"),
            }],
            ..w_inexact
        }),
        Err(InvalidWarrantDilutionAudit::Monetary(overflow))
    );

    let mk_tranche =
        |lbl: &str, face: NonNegativeMoney, proc: NonNegativeMoney| DebtDiscountTrancheSpec {
            label: DebtTrancheLabel::try_new(lbl).unwrap(),
            face_value: face,
            net_proceeds: proc,
            term_periods: 1,
            annual_nominal_coupon: usd_nn("0"),
            reported_amortization_in_income: usd("0"),
            discount_written_off_to_surplus: usd_nn("0"),
        };
    let dd_inexact = DebtDiscountAuditInput {
        reported_ebit_before_interest: usd("10"),
        reported_net_income: usd("10"),
        tranches: vec![mk_tranche("d1", usd_nn("10"), usd_nn(tiny))],
    };
    assert_eq!(
        DebtDiscountAudit::try_new(&dd_inexact),
        Err(InvalidDebtDiscountAudit::Monetary(inexact))
    );
    assert_eq!(
        DebtDiscountAudit::try_new(&DebtDiscountAuditInput {
            tranches: vec![
                mk_tranche("d1", max_nn, usd_nn("0")),
                mk_tranche("d2", usd_nn("1"), usd_nn("0")),
            ],
            ..dd_inexact
        }),
        Err(InvalidDebtDiscountAudit::Monetary(overflow))
    );
}

#[test]
fn batch6_bounded_deserialization_and_unknown_fields() {
    use crate::{
        DebtDiscountAuditInput, DebtDiscountTrancheSpec, DebtTrancheLabel, DividendPolicyInput,
        MAX_DEBT_DISCOUNT_TRANCHES, MAX_WARRANT_TRANCHES, ShareQuantity, WarrantDilutionInput,
        WarrantTrancheLabel, WarrantTrancheSpec,
    };

    let dd_base = DebtDiscountAuditInput {
        reported_ebit_before_interest: usd("10"),
        reported_net_income: usd("10"),
        tranches: vec![DebtDiscountTrancheSpec {
            label: DebtTrancheLabel::try_new("d1").unwrap(),
            face_value: usd_nn("10"),
            net_proceeds: usd_nn("9"),
            term_periods: 5,
            annual_nominal_coupon: usd_nn("1"),
            reported_amortization_in_income: usd("0"),
            discount_written_off_to_surplus: usd_nn("1"),
        }],
    };
    let w_base = WarrantDilutionInput {
        common_book_equity: usd("100"),
        net_income_to_common: usd("10"),
        basic_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
        proceeds_return_rate: Decimal::ZERO,
        tranches: vec![WarrantTrancheSpec {
            label: WarrantTrancheLabel::try_new("one").unwrap(),
            warrant_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
            exercise_price_per_share: usd_nn("50"),
        }],
    };
    let div_base = DividendPolicyInput {
        opening_common_book_equity: usd_nn("100"),
        opening_earned_surplus: usd("50"),
        opening_common_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
        net_income_to_common: usd("10"),
        cash_dividends: usd_nn("4"),
        stock_dividend_rate: Decimal::ZERO,
        capitalized_surplus_per_new_share: usd_nn("10"),
        sample_holder_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
    };

    // Round-trip JSON + deny_unknown_fields + bounded SeqAccess.
    let dd_json = serde_json::to_string(&dd_base).unwrap();
    assert_eq!(
        serde_json::from_str::<DebtDiscountAuditInput>(&dd_json).unwrap(),
        dd_base
    );
    let dd_extra = format!("{},\"extra\":1}}", &dd_json[..dd_json.len() - 1]);
    assert!(serde_json::from_str::<DebtDiscountAuditInput>(&dd_extra).is_err());

    let w_json = serde_json::to_string(&w_base).unwrap();
    assert_eq!(
        serde_json::from_str::<WarrantDilutionInput>(&w_json).unwrap(),
        w_base
    );
    let w_extra = format!("{},\"extra\":1}}", &w_json[..w_json.len() - 1]);
    assert!(serde_json::from_str::<WarrantDilutionInput>(&w_extra).is_err());

    let div_json = serde_json::to_string(&div_base).unwrap();
    assert_eq!(
        serde_json::from_str::<DividendPolicyInput>(&div_json).unwrap(),
        div_base
    );
    let div_extra = format!("{},\"extra\":1}}", &div_json[..div_json.len() - 1]);
    assert!(serde_json::from_str::<DividendPolicyInput>(&div_extra).is_err());

    let too_many_dd = DebtDiscountAuditInput {
        tranches: vec![dd_base.tranches[0].clone(); MAX_DEBT_DISCOUNT_TRANCHES + 1],
        ..dd_base
    };
    let too_many_dd_json = serde_json::to_string(&too_many_dd).unwrap();
    assert!(serde_json::from_str::<DebtDiscountAuditInput>(&too_many_dd_json).is_err());

    let too_many_w = WarrantDilutionInput {
        tranches: vec![w_base.tranches[0].clone(); MAX_WARRANT_TRANCHES + 1],
        ..w_base
    };
    let too_many_w_json = serde_json::to_string(&too_many_w).unwrap();
    assert!(serde_json::from_str::<WarrantDilutionInput>(&too_many_w_json).is_err());
}

#[test]
fn batch6_warrant_exact_product_fallback_and_share_error_classification() {
    use super::warrant_dilution::{
        evaluate_warrant_dilution_fallback_for_test, try_warrant_dilution_via_kernel_for_test,
    };
    use crate::{
        InvalidWarrantDilutionAudit, ShareQuantity, ShareQuantityArithmeticError,
        WarrantDilutionAudit, WarrantDilutionInput, WarrantTrancheLabel, WarrantTrancheSpec,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    let tiny = "0.0000000000000000000000000001";

    // 10 tranches of 0.1 shares at strike 1e-28: each individual product 0.1 * 1e-28
    // needs 29 decimal places and must bypass the kernel into exact BigInt fallback.
    let mut ten_tranches = Vec::new();
    for i in 0..10 {
        ten_tranches.push(WarrantTrancheSpec {
            label: WarrantTrancheLabel::try_new(format!("t{i}")).unwrap(),
            warrant_shares: ShareQuantity::new(dec("0.1")).unwrap(),
            exercise_price_per_share: usd_nn(tiny),
        });
    }
    let frac_in = WarrantDilutionInput {
        common_book_equity: usd(tiny),
        net_income_to_common: usd("0"),
        basic_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
        proceeds_return_rate: Decimal::ZERO,
        tranches: ten_tranches,
    };
    assert_eq!(
        try_warrant_dilution_via_kernel_for_test(&frac_in).unwrap(),
        None
    );
    let frac_out = WarrantDilutionAudit::try_new(&frac_in).unwrap();
    let frac_fb = evaluate_warrant_dilution_fallback_for_test(&frac_in).unwrap();
    assert_eq!(frac_out, frac_fb);
    assert_eq!(frac_out.total_exercise_proceeds().amount(), dec(tiny));
    assert_eq!(frac_out.dilutive_tranche_count(), 0);
    assert_eq!(
        frac_out.min_post_exercise_bvps_ratio_string(),
        frac_out.basic_bvps_ratio_string()
    );

    // Share Inexact (10 + 1e-28) vs Share Overflow (Decimal::MAX + 1).
    let share_inexact = WarrantDilutionInput {
        common_book_equity: usd("100"),
        net_income_to_common: usd("10"),
        basic_shares: ShareQuantity::new(dec("10")).unwrap(),
        proceeds_return_rate: Decimal::ZERO,
        tranches: vec![WarrantTrancheSpec {
            label: WarrantTrancheLabel::try_new("tiny_sh").unwrap(),
            warrant_shares: ShareQuantity::new(dec(tiny)).unwrap(),
            exercise_price_per_share: usd_nn("0"),
        }],
    };
    assert_eq!(
        WarrantDilutionAudit::try_new(&share_inexact),
        Err(InvalidWarrantDilutionAudit::ShareArithmetic(
            ShareQuantityArithmeticError::Inexact
        ))
    );

    let share_ovf = WarrantDilutionInput {
        basic_shares: ShareQuantity::new(Decimal::MAX).unwrap(),
        tranches: vec![WarrantTrancheSpec {
            label: WarrantTrancheLabel::try_new("one_sh").unwrap(),
            warrant_shares: ShareQuantity::new(Decimal::ONE).unwrap(),
            exercise_price_per_share: usd_nn("0"),
        }],
        ..share_inexact
    };
    assert_eq!(
        WarrantDilutionAudit::try_new(&share_ovf),
        Err(InvalidWarrantDilutionAudit::ShareArithmetic(
            ShareQuantityArithmeticError::Overflow
        ))
    );
}

#[test]
fn batch7_depletion_anaconda_marland_oil_and_fallback_parity() {
    use super::depletion::{
        evaluate_depletion_fallback_for_test, try_depletion_via_kernel_for_test,
    };
    use crate::{DepletionPeriodSpec, WastingAssetDepletionAudit, WastingAssetDepletionInput};

    let dec = |s: &str| Decimal::from_str(s).unwrap();

    // Anaconda Copper-style depletion omission masking return-of-capital dividends.
    let anaconda_in = WastingAssetDepletionInput {
        opening_recoverable_units: dec("1000000"),
        depletable_cost_base: usd_nn("10000000"),
        periods: vec![DepletionPeriodSpec {
            units_extracted: dec("100000"),
            reported_net_income: usd("1200000"),
            reported_depletion_in_income: usd_nn("0"),
            capitalized_development_costs: usd_nn("0"),
            amortized_development_in_income: usd_nn("0"),
            cash_dividends_paid: usd_nn("1000000"),
        }],
    };
    let anaconda = WastingAssetDepletionAudit::try_new(&anaconda_in).unwrap();
    let anaconda_k = try_depletion_via_kernel_for_test(&anaconda_in)
        .unwrap()
        .unwrap();
    let anaconda_fb = evaluate_depletion_fallback_for_test(&anaconda_in).unwrap();
    assert_eq!(anaconda, anaconda_k);
    assert_eq!(anaconda, anaconda_fb);
    assert_eq!(anaconda.unit_depletion_cost_ratio_string(), "10");
    assert_eq!(anaconda.total_true_depletion_ratio_string(), "1000000");
    assert_eq!(anaconda.restated_net_income_ratio_string(), "200000");
    assert_eq!(
        anaconda.true_earnings_funded_dividends_ratio_string(),
        "200000"
    );
    assert_eq!(anaconda.capital_return_dividends_ratio_string(), "800000");
    assert!(anaconda.dividend_contains_return_of_capital());
    assert_eq!(
        anaconda
            .remaining_reserve_life_periods_ratio_string()
            .as_deref(),
        Some("9")
    );

    // Marland Oil 1925-1927 drilling capitalization switch: restated earnings invariant.
    let marland_cap = WastingAssetDepletionAudit::try_new(&WastingAssetDepletionInput {
        opening_recoverable_units: dec("100000"),
        depletable_cost_base: usd_nn("2000000"),
        periods: vec![DepletionPeriodSpec {
            units_extracted: dec("10000"),
            reported_net_income: usd("14799000"),
            reported_depletion_in_income: usd_nn("200000"),
            capitalized_development_costs: usd_nn("9000000"),
            amortized_development_in_income: usd_nn("3000000"),
            cash_dividends_paid: usd_nn("0"),
        }],
    })
    .unwrap();
    let marland_exp = WastingAssetDepletionAudit::try_new(&WastingAssetDepletionInput {
        opening_recoverable_units: dec("100000"),
        depletable_cost_base: usd_nn("2000000"),
        periods: vec![DepletionPeriodSpec {
            units_extracted: dec("10000"),
            reported_net_income: usd("8799000"),
            reported_depletion_in_income: usd_nn("200000"),
            capitalized_development_costs: usd_nn("0"),
            amortized_development_in_income: usd_nn("0"),
            cash_dividends_paid: usd_nn("0"),
        }],
    })
    .unwrap();
    assert_eq!(
        marland_cap.restated_net_income_ratio_string(),
        marland_exp.restated_net_income_ratio_string()
    );
    assert_eq!(
        marland_cap.total_earnings_overstatement_ratio_string(),
        "6000000"
    );
    assert_eq!(marland_exp.total_earnings_overstatement_ratio_string(), "0");
}

#[test]
fn batch7_depletion_overdrawn_precedence_and_bigint_fallback() {
    use super::depletion::{
        evaluate_depletion_fallback_for_test, try_depletion_via_kernel_for_test,
    };
    use crate::{
        DepletionPeriodSpec, InvalidWastingAssetDepletionAudit, WastingAssetDepletionAudit,
        WastingAssetDepletionInput,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    // ReservesOverdrawn wins over scale overflow, and mixed extreme scale triggers BigInt fallback.
    let tiny = "0.0000000000000000000000000001";
    let overdrawn_huge = WastingAssetDepletionInput {
        opening_recoverable_units: dec("1000000000000000000000"),
        depletable_cost_base: usd_nn("1000"),
        periods: vec![
            DepletionPeriodSpec {
                units_extracted: dec("1000000000000000000000"),
                reported_net_income: usd("0"),
                reported_depletion_in_income: usd_nn("0"),
                capitalized_development_costs: usd_nn("0"),
                amortized_development_in_income: usd_nn("0"),
                cash_dividends_paid: usd_nn("0"),
            },
            DepletionPeriodSpec {
                units_extracted: dec(tiny),
                reported_net_income: usd("0"),
                reported_depletion_in_income: usd_nn("0"),
                capitalized_development_costs: usd_nn("0"),
                amortized_development_in_income: usd_nn("0"),
                cash_dividends_paid: usd_nn("0"),
            },
        ],
    };
    assert_eq!(
        WastingAssetDepletionAudit::try_new(&overdrawn_huge),
        Err(InvalidWastingAssetDepletionAudit::ReservesOverdrawn)
    );

    let fallback_in = WastingAssetDepletionInput {
        opening_recoverable_units: dec("100"),
        depletable_cost_base: usd_nn("1000000000000000000000000"),
        periods: vec![DepletionPeriodSpec {
            units_extracted: dec("25"),
            reported_net_income: usd(tiny),
            reported_depletion_in_income: usd_nn("0"),
            capitalized_development_costs: usd_nn("0"),
            amortized_development_in_income: usd_nn("0"),
            cash_dividends_paid: usd_nn("0"),
        }],
    };
    assert_eq!(
        try_depletion_via_kernel_for_test(&fallback_in).unwrap(),
        None
    );
    let fb_out = WastingAssetDepletionAudit::try_new(&fallback_in).unwrap();
    assert_eq!(
        fb_out,
        evaluate_depletion_fallback_for_test(&fallback_in).unwrap()
    );
    assert_eq!(
        fb_out.total_true_depletion_ratio_string(),
        "250000000000000000000000"
    );

    // Negative zero (-0.0) and positive zero (0) units extracted produce identical audits.
    let neg_zero_in = WastingAssetDepletionInput {
        opening_recoverable_units: dec("100"),
        depletable_cost_base: usd_nn("500"),
        periods: vec![DepletionPeriodSpec {
            units_extracted: -Decimal::ZERO,
            reported_net_income: usd("10"),
            reported_depletion_in_income: usd_nn("0"),
            capitalized_development_costs: usd_nn("0"),
            amortized_development_in_income: usd_nn("0"),
            cash_dividends_paid: usd_nn("0"),
        }],
    };
    let pos_zero_in = WastingAssetDepletionInput {
        periods: vec![DepletionPeriodSpec {
            units_extracted: Decimal::ZERO,
            ..neg_zero_in.periods[0]
        }],
        ..neg_zero_in
    };
    assert_eq!(
        WastingAssetDepletionAudit::try_new(&neg_zero_in).unwrap(),
        WastingAssetDepletionAudit::try_new(&pos_zero_in).unwrap()
    );
}

#[test]
fn batch7_debt_maturity_stokely_bmt_fisk_and_fallback_parity() {
    use super::debt_maturity::{
        evaluate_debt_maturity_fallback_for_test, try_debt_maturity_via_kernel_for_test,
    };
    use crate::{DebtMaturityWallAudit, DebtMaturityWallInput, MaturityHorizonSpec};

    // Stokely Brothers 1938: $3M maturing debt turns 2.89x reported CR into 1.51x augmented CR.
    let stokely_in = DebtMaturityWallInput {
        opening_unrestricted_cash: usd_nn("910"),
        other_quick_current_assets: usd_nn("1589"),
        inventory: usd_nn("7000"),
        other_current_assets: usd_nn("0"),
        trade_current_liabilities: usd_nn("1286"),
        short_term_bank_debt: usd_nn("2000"),
        intercompany_current_debt: usd_nn("0"),
        beyond_horizon_funded_debt: usd_nn("1000"),
        horizons: vec![
            MaturityHorizonSpec {
                scheduled_principal_maturing: usd_nn("0"),
                sinking_fund_payment: usd_nn("200"),
                projected_operating_cash_after_capex: usd("400"),
                scheduled_dividends: usd_nn("300"),
            },
            MaturityHorizonSpec {
                scheduled_principal_maturing: usd_nn("2800"),
                sinking_fund_payment: usd_nn("0"),
                projected_operating_cash_after_capex: usd("-200"),
                scheduled_dividends: usd_nn("0"),
            },
        ],
    };
    let stokely = DebtMaturityWallAudit::try_new(&stokely_in).unwrap();
    let stokely_k = try_debt_maturity_via_kernel_for_test(&stokely_in)
        .unwrap()
        .unwrap();
    let stokely_fb = evaluate_debt_maturity_fallback_for_test(&stokely_in).unwrap();
    assert_eq!(stokely, stokely_k);
    assert_eq!(stokely, stokely_fb);
    assert_eq!(
        stokely.reported_current_ratio_string().as_deref(),
        Some("9499/3286")
    );
    assert_eq!(
        stokely.maturity_adjusted_current_ratio_string().as_deref(),
        Some("1357/898")
    );
    assert_eq!(
        stokely
            .bank_debt_share_of_current_liabilities_ratio_string()
            .as_deref(),
        Some("1000/1643")
    );
    assert_eq!(
        stokely
            .near_term_maturity_concentration_ratio_string()
            .as_deref(),
        Some("3/4")
    );
    assert!(stokely.refinancing_required());
    assert_eq!(stokely.first_refinancing_wall_horizon(), Some(1));
    assert_eq!(stokely.peak_refinancing_shortfall(), usd_nn("1890"));

    // Brooklyn-Manhattan Transit 1932: suspending dividends cures the maturity wall.
    let bmt = DebtMaturityWallAudit::try_new(&DebtMaturityWallInput {
        opening_unrestricted_cash: usd_nn("2000"),
        other_quick_current_assets: usd_nn("1000"),
        inventory: usd_nn("0"),
        other_current_assets: usd_nn("0"),
        trade_current_liabilities: usd_nn("500"),
        short_term_bank_debt: usd_nn("0"),
        intercompany_current_debt: usd_nn("0"),
        beyond_horizon_funded_debt: usd_nn("10000"),
        horizons: vec![MaturityHorizonSpec {
            scheduled_principal_maturing: usd_nn("3500"),
            sinking_fund_payment: usd_nn("0"),
            projected_operating_cash_after_capex: usd("2000"),
            scheduled_dividends: usd_nn("1200"),
        }],
    })
    .unwrap();
    assert!(!bmt.refinancing_required());
    assert!(bmt.dividend_suspension_required());
    assert!(bmt.dividend_suspension_cures_shortfall());
    assert_eq!(bmt.peak_refinancing_shortfall(), usd_nn("0"));
    assert_eq!(bmt.ending_cash_before_dividends(), usd("500"));
    assert_eq!(bmt.ending_cash_after_dividends(), usd("-700"));
}

#[test]
fn batch7_debt_maturity_extreme_scale_bigint_fallback() {
    use super::debt_maturity::{
        evaluate_debt_maturity_fallback_for_test, try_debt_maturity_via_kernel_for_test,
    };
    use crate::{DebtMaturityWallAudit, DebtMaturityWallInput, MaturityHorizonSpec};

    // Extreme scale mix forces BigInt fallback transparently.
    let tiny = "0.0000000000000000000000000001";
    let huge_in = DebtMaturityWallInput {
        opening_unrestricted_cash: usd_nn("1000000000000000000000000"),
        other_quick_current_assets: usd_nn("0"),
        inventory: usd_nn("0"),
        other_current_assets: usd_nn("0"),
        trade_current_liabilities: usd_nn(tiny),
        short_term_bank_debt: usd_nn("0"),
        intercompany_current_debt: usd_nn("0"),
        beyond_horizon_funded_debt: usd_nn("0"),
        horizons: vec![MaturityHorizonSpec {
            scheduled_principal_maturing: usd_nn("0"),
            sinking_fund_payment: usd_nn("0"),
            projected_operating_cash_after_capex: usd("0"),
            scheduled_dividends: usd_nn("0"),
        }],
    };
    assert_eq!(
        try_debt_maturity_via_kernel_for_test(&huge_in).unwrap(),
        None
    );
    let huge = DebtMaturityWallAudit::try_new(&huge_in).unwrap();
    assert_eq!(
        huge,
        evaluate_debt_maturity_fallback_for_test(&huge_in).unwrap()
    );
    assert!(!huge.refinancing_required());
}

#[test]
fn batch7_income_source_copper_companies_northern_pipe_and_fallback_parity() {
    use super::income_source::{
        evaluate_income_source_fallback_for_test, try_income_source_via_kernel_for_test,
    };
    use crate::{IncomeSourceAudit, IncomeSourceInput, ShareQuantity};

    let dec = |s: &str| Decimal::from_str(s).unwrap();

    // Copper Companies A (low-cost), B (high-cost), and C (low-cost + senior debt):
    // B and C have identical total hurdle burden, leverage, and counterfactual earnings.
    let comp_a = IncomeSourceAudit::try_new(&IncomeSourceInput {
        operating_revenue: usd_nn("1200000"),
        operating_costs: usd_nn("800000"),
        senior_fixed_charges: usd_nn("0"),
        passive_investment_income: usd("0"),
        operating_book_capital: usd_nn("4000000"),
        passive_investment_assets: usd_nn("0"),
        common_shares: ShareQuantity::new(dec("100000")).unwrap(),
        selling_price_shift: dec("0.25"),
    })
    .unwrap();
    let high_cost_in = IncomeSourceInput {
        operating_revenue: usd_nn("1200000"),
        operating_costs: usd_nn("1000000"),
        senior_fixed_charges: usd_nn("0"),
        passive_investment_income: usd("0"),
        operating_book_capital: usd_nn("4000000"),
        passive_investment_assets: usd_nn("0"),
        common_shares: ShareQuantity::new(dec("100000")).unwrap(),
        selling_price_shift: dec("0.25"),
    };
    let levered_in = IncomeSourceInput {
        operating_costs: usd_nn("800000"),
        senior_fixed_charges: usd_nn("200000"),
        ..high_cost_in
    };
    let comp_b = IncomeSourceAudit::try_new(&high_cost_in).unwrap();
    let comp_c = IncomeSourceAudit::try_new(&levered_in).unwrap();
    assert_eq!(
        comp_b,
        try_income_source_via_kernel_for_test(&high_cost_in)
            .unwrap()
            .unwrap()
    );
    assert_eq!(
        comp_b,
        evaluate_income_source_fallback_for_test(&high_cost_in).unwrap()
    );
    assert_eq!(
        comp_a.price_leverage_multiplier_ratio_string().as_deref(),
        Some("3")
    );
    assert_eq!(
        comp_b.price_leverage_multiplier_ratio_string().as_deref(),
        Some("6")
    );
    assert_eq!(
        comp_b.price_leverage_multiplier_ratio_string(),
        comp_c.price_leverage_multiplier_ratio_string()
    );
    assert_eq!(
        comp_b.shifted_common_operating_earnings_ratio_string(),
        comp_c.shifted_common_operating_earnings_ratio_string()
    );
    assert_eq!(
        comp_b.shifted_earnings_change_pct_ratio_string().as_deref(),
        Some("3/2")
    );
    assert_eq!(
        comp_a.shifted_earnings_change_pct_ratio_string().as_deref(),
        Some("3/4")
    );
}

#[test]
fn batch7_income_source_northern_pipe_line_decomposition() {
    use crate::{IncomeSourceAudit, IncomeSourceInput, ShareQuantity};

    let dec = |s: &str| Decimal::from_str(s).unwrap();
    // Northern Pipe Line 1923-1925: passive gilt-edged bond portfolio alongside core pipeline.
    let npl = IncomeSourceAudit::try_new(&IncomeSourceInput {
        operating_revenue: usd_nn("900000"),
        operating_costs: usd_nn("750000"),
        senior_fixed_charges: usd_nn("0"),
        passive_investment_income: usd("180000"),
        operating_book_capital: usd_nn("1500000"),
        passive_investment_assets: usd_nn("3600000"),
        common_shares: ShareQuantity::new(dec("40000")).unwrap(),
        selling_price_shift: dec("0"),
    })
    .unwrap();
    assert_eq!(
        npl.operating_earnings_share_ratio_string().as_deref(),
        Some("5/11")
    );
    assert_eq!(
        npl.passive_earnings_share_ratio_string().as_deref(),
        Some("6/11")
    );
    assert_eq!(
        npl.operating_return_on_operating_capital_ratio_string()
            .as_deref(),
        Some("1/10")
    );
    assert_eq!(
        npl.passive_investment_yield_ratio_string().as_deref(),
        Some("1/20")
    );
    assert_eq!(
        npl.blended_return_on_total_capital_ratio_string()
            .as_deref(),
        Some("11/170")
    );
    assert_eq!(npl.passive_assets_per_share_ratio_string(), "90");
    assert_eq!(npl.operating_eps_ratio_string(), "15/4");
    assert_eq!(npl.passive_eps_ratio_string(), "9/2");
    assert_eq!(npl.total_eps_ratio_string(), "33/4");
}

#[test]
fn batch7_serde_roundtrip_unknown_fields_and_bounded_sequences() {
    use crate::{
        DebtMaturityWallInput, DepletionPeriodSpec, IncomeSourceInput, MAX_DEPLETION_PERIODS,
        MAX_MATURITY_HORIZONS, MaturityHorizonSpec, ShareQuantity, WastingAssetDepletionInput,
    };

    let dec = |s: &str| Decimal::from_str(s).unwrap();

    let dep_period = DepletionPeriodSpec {
        units_extracted: dec("10"),
        reported_net_income: usd("100"),
        reported_depletion_in_income: usd_nn("10"),
        capitalized_development_costs: usd_nn("0"),
        amortized_development_in_income: usd_nn("0"),
        cash_dividends_paid: usd_nn("20"),
    };
    let dep_in = WastingAssetDepletionInput {
        opening_recoverable_units: dec("100"),
        depletable_cost_base: usd_nn("500"),
        periods: vec![dep_period],
    };
    let dep_json = serde_json::to_string(&dep_in).unwrap();
    assert_eq!(
        serde_json::from_str::<WastingAssetDepletionInput>(&dep_json).unwrap(),
        dep_in
    );
    let dep_extra = format!("{},\"extra\":1}}", &dep_json[..dep_json.len() - 1]);
    assert!(serde_json::from_str::<WastingAssetDepletionInput>(&dep_extra).is_err());
    let too_many_dep = WastingAssetDepletionInput {
        periods: vec![dep_period; MAX_DEPLETION_PERIODS + 1],
        ..dep_in
    };
    assert!(
        serde_json::from_str::<WastingAssetDepletionInput>(
            &serde_json::to_string(&too_many_dep).unwrap()
        )
        .is_err()
    );

    let mat_h = MaturityHorizonSpec {
        scheduled_principal_maturing: usd_nn("100"),
        sinking_fund_payment: usd_nn("10"),
        projected_operating_cash_after_capex: usd("50"),
        scheduled_dividends: usd_nn("5"),
    };
    let mat_in = DebtMaturityWallInput {
        opening_unrestricted_cash: usd_nn("200"),
        other_quick_current_assets: usd_nn("0"),
        inventory: usd_nn("0"),
        other_current_assets: usd_nn("0"),
        trade_current_liabilities: usd_nn("100"),
        short_term_bank_debt: usd_nn("50"),
        intercompany_current_debt: usd_nn("0"),
        beyond_horizon_funded_debt: usd_nn("500"),
        horizons: vec![mat_h],
    };
    let mat_json = serde_json::to_string(&mat_in).unwrap();
    assert_eq!(
        serde_json::from_str::<DebtMaturityWallInput>(&mat_json).unwrap(),
        mat_in
    );
    let mat_extra = format!("{},\"extra\":1}}", &mat_json[..mat_json.len() - 1]);
    assert!(serde_json::from_str::<DebtMaturityWallInput>(&mat_extra).is_err());
    let too_many_mat = DebtMaturityWallInput {
        horizons: vec![mat_h; MAX_MATURITY_HORIZONS + 1],
        ..mat_in
    };
    assert!(
        serde_json::from_str::<DebtMaturityWallInput>(
            &serde_json::to_string(&too_many_mat).unwrap()
        )
        .is_err()
    );

    let inc_in = IncomeSourceInput {
        operating_revenue: usd_nn("1000"),
        operating_costs: usd_nn("600"),
        senior_fixed_charges: usd_nn("100"),
        passive_investment_income: usd("50"),
        operating_book_capital: usd_nn("2000"),
        passive_investment_assets: usd_nn("1000"),
        common_shares: ShareQuantity::new(dec("100")).unwrap(),
        selling_price_shift: dec("0.1"),
    };
    let inc_json = serde_json::to_string(&inc_in).unwrap();
    assert_eq!(
        serde_json::from_str::<IncomeSourceInput>(&inc_json).unwrap(),
        inc_in
    );
    let inc_extra = format!("{},\"extra\":1}}", &inc_json[..inc_json.len() - 1]);
    assert!(serde_json::from_str::<IncomeSourceInput>(&inc_extra).is_err());
}

proptest::proptest! {
    #[test]
    fn proptest_batch7_kernel_vs_bigint_fallback_parity(
        opening_u in 100i64..=100_000,
        cost_c in 0i64..=5_000_000,
        ext1 in 0i64..=50,
        ext2 in 0i64..=50,
        rep_ni in -2_000_000i64..=2_000_000,
        rep_dep in 0i64..=500_000,
        cap_dev in 0i64..=500_000,
        amort_dev in 0i64..=500_000,
        div_c in 0i64..=500_000,
        cash0 in 0i64..=500_000,
        princ1 in 0i64..=400_000,
        sf1 in 0i64..=100_000,
        ocf1 in -300_000i64..=400_000,
        rev in 0i64..=2_000_000,
        costs in 0i64..=2_000_000,
        senior in 0i64..=500_000,
        passive_inc in -200_000i64..=500_000,
        shift_bp in -5000i64..=5000,
    ) {
        use super::debt_maturity::{
            evaluate_debt_maturity_fallback_for_test, try_debt_maturity_via_kernel_for_test,
        };
        use super::depletion::{
            evaluate_depletion_fallback_for_test, try_depletion_via_kernel_for_test,
        };
        use super::income_source::{
            evaluate_income_source_fallback_for_test, try_income_source_via_kernel_for_test,
        };
        use crate::{
            DebtMaturityWallInput, DepletionPeriodSpec, IncomeSourceInput, MaturityHorizonSpec,
            ShareQuantity, WastingAssetDepletionInput,
        };

        let usd_ccy = Currency::new("USD").unwrap();
        let m = |cents: i64| Money::new(Decimal::new(cents, 2), usd_ccy);
        let nn = |cents: i64| NonNegativeMoney::new(Decimal::new(cents, 2), usd_ccy).unwrap();

        let dep_in = WastingAssetDepletionInput {
            opening_recoverable_units: Decimal::new(opening_u, 1),
            depletable_cost_base: nn(cost_c),
            periods: vec![
                DepletionPeriodSpec {
                    units_extracted: Decimal::new(ext1, 1),
                    reported_net_income: m(rep_ni),
                    reported_depletion_in_income: nn(rep_dep),
                    capitalized_development_costs: nn(cap_dev),
                    amortized_development_in_income: nn(amort_dev),
                    cash_dividends_paid: nn(div_c),
                },
                DepletionPeriodSpec {
                    units_extracted: Decimal::new(ext2, 1),
                    reported_net_income: m(rep_ni / 2),
                    reported_depletion_in_income: nn(rep_dep / 2),
                    capitalized_development_costs: nn(cap_dev / 2),
                    amortized_development_in_income: nn(amort_dev / 2),
                    cash_dividends_paid: nn(div_c / 2),
                },
            ],
        };
        let dep_k = try_depletion_via_kernel_for_test(&dep_in).unwrap().unwrap();
        let dep_fb = evaluate_depletion_fallback_for_test(&dep_in).unwrap();
        proptest::prop_assert_eq!(dep_k, dep_fb);

        let mat_in = DebtMaturityWallInput {
            opening_unrestricted_cash: nn(cash0),
            other_quick_current_assets: nn(10_000),
            inventory: nn(20_000),
            other_current_assets: nn(5_000),
            trade_current_liabilities: nn(15_000),
            short_term_bank_debt: nn(25_000),
            intercompany_current_debt: nn(0),
            beyond_horizon_funded_debt: nn(300_000),
            horizons: vec![MaturityHorizonSpec {
                scheduled_principal_maturing: nn(princ1),
                sinking_fund_payment: nn(sf1),
                projected_operating_cash_after_capex: m(ocf1),
                scheduled_dividends: nn(div_c),
            }],
        };
        let mat_k = try_debt_maturity_via_kernel_for_test(&mat_in).unwrap().unwrap();
        let mat_fb = evaluate_debt_maturity_fallback_for_test(&mat_in).unwrap();
        proptest::prop_assert_eq!(mat_k, mat_fb);

        let inc_in = IncomeSourceInput {
            operating_revenue: nn(rev),
            operating_costs: nn(costs),
            senior_fixed_charges: nn(senior),
            passive_investment_income: m(passive_inc),
            operating_book_capital: nn(1_000_000),
            passive_investment_assets: nn(500_000),
            common_shares: ShareQuantity::new(Decimal::new(10_000, 1)).unwrap(),
            selling_price_shift: Decimal::new(shift_bp, 4),
        };
        let inc_k = try_income_source_via_kernel_for_test(&inc_in).unwrap().unwrap();
        let inc_fb = evaluate_income_source_fallback_for_test(&inc_in).unwrap();
        proptest::prop_assert_eq!(inc_k, inc_fb);
    }

    #[test]
    fn proptest_batch8_kernel_and_bigint_fallback_parity(
        rep1 in -500_000i64..=500_000,
        rep2 in -500_000i64..=500_000,
        tax1 in 0i64..=200_000,
        tax2 in 0i64..=200_000,
        rate1_bp in 100i64..=5000,
        rate2_bp in 100i64..=5000,
        pad1 in 0i64..=100_000,
        surp1 in 0i64..=100_000,
        e_vals in proptest::collection::vec(-500_000i64..=500_000, 1..=8),
        o_cash in 0i64..=200_000,
        o_rec in 0i64..=200_000,
        o_inv in 0i64..=200_000,
        o_fix in 0i64..=200_000,
        o_cl in 0i64..=200_000,
        o_lt in 0i64..=200_000,
        e_cash in 0i64..=200_000,
        e_rec in 0i64..=200_000,
        e_inv in 0i64..=200_000,
        e_fix in 0i64..=200_000,
        e_cl in 0i64..=200_000,
        e_lt in 0i64..=200_000,
        w_rec_pct in 0i64..=100,
        w_inv_pct in 0i64..=100,
        w_fix_pct in 0i64..=100,
    ) {
        use super::book_tax_divergence::{
            evaluate_book_tax_fallback_for_test, try_book_tax_via_kernel_for_test,
        };
        use super::earnings_record::{
            evaluate_earnings_record_fallback_for_test, try_earnings_record_via_kernel_for_test,
        };
        use super::wc_conversion::{
            evaluate_wc_conversion_fallback_for_test, try_wc_conversion_via_kernel_for_test,
        };
        use crate::{
            BalanceSheetConversionSnapshot, BookTaxDivergenceInput, BookTaxPeriodSpec,
            EarningsRecordInput, EarningsRecordPeriodSpec, RealizationFactor,
            WorkingCapitalConversionInput,
        };

        let usd_ccy = Currency::new("USD").unwrap();
        let m = |cents: i64| Money::new(Decimal::new(cents, 2), usd_ccy);
        let nn = |cents: i64| NonNegativeMoney::new(Decimal::new(cents, 2), usd_ccy).unwrap();

        let bt_in = BookTaxDivergenceInput {
            periods: vec![
                BookTaxPeriodSpec {
                    reported_pretax_income: m(rep1),
                    current_tax_accrued: nn(tax1),
                    statutory_tax_rate: Decimal::new(rate1_bp, 4),
                    intangible_writeup_padding: nn(pad1),
                    direct_surplus_charges: nn(surp1),
                },
                BookTaxPeriodSpec {
                    reported_pretax_income: m(rep2),
                    current_tax_accrued: nn(tax2),
                    statutory_tax_rate: Decimal::new(rate2_bp, 4),
                    intangible_writeup_padding: nn(0),
                    direct_surplus_charges: nn(0),
                },
            ],
        };
        let bt_k = try_book_tax_via_kernel_for_test(&bt_in).unwrap().unwrap();
        let bt_fb = evaluate_book_tax_fallback_for_test(&bt_in).unwrap();
        proptest::prop_assert_eq!(bt_k, bt_fb);

        let er_in = EarningsRecordInput {
            periods: e_vals
                .iter()
                .map(|&v| EarningsRecordPeriodSpec { earnings: m(v) })
                .collect(),
        };
        let er_k = try_earnings_record_via_kernel_for_test(&er_in).unwrap().unwrap();
        let er_fb = evaluate_earnings_record_fallback_for_test(&er_in).unwrap();
        proptest::prop_assert_eq!(er_k, er_fb);

        let wc_in = WorkingCapitalConversionInput {
            opening: BalanceSheetConversionSnapshot {
                cash_and_marketable: nn(o_cash),
                receivables: nn(o_rec),
                inventory: nn(o_inv),
                fixed_and_other_assets: nn(o_fix),
                current_liabilities: nn(o_cl),
                long_term_debt_and_prior_claims: nn(o_lt),
            },
            ending: BalanceSheetConversionSnapshot {
                cash_and_marketable: nn(e_cash),
                receivables: nn(e_rec),
                inventory: nn(e_inv),
                fixed_and_other_assets: nn(e_fix),
                current_liabilities: nn(e_cl),
                long_term_debt_and_prior_claims: nn(e_lt),
            },
            cumulative_reported_net_income: m(rep1),
            cash_dividends_paid: nn(pad1),
            net_equity_issuance: m(rep2 / 2),
            receivables_realization: RealizationFactor::try_new(Decimal::new(w_rec_pct, 2)).unwrap(),
            inventory_realization: RealizationFactor::try_new(Decimal::new(w_inv_pct, 2)).unwrap(),
            fixed_realization: RealizationFactor::try_new(Decimal::new(w_fix_pct, 2)).unwrap(),
        };
        let wc_k = try_wc_conversion_via_kernel_for_test(&wc_in).unwrap().unwrap();
        let wc_fb = evaluate_wc_conversion_fallback_for_test(&wc_in).unwrap();
        proptest::prop_assert_eq!(wc_k, wc_fb);
    }
}

#[test]
fn batch8_book_tax_earnings_record_and_wc_conversion_case_studies() {
    use crate::{
        BalanceSheetConversionSnapshot, BookTaxDivergenceAudit, BookTaxDivergenceInput,
        BookTaxPeriodSpec, EarningsRecordAudit, EarningsRecordInput, EarningsRecordPeriodSpec,
        RealizationFactor, WorkingCapitalConversionAudit, WorkingCapitalConversionInput,
    };

    // Park & Tilford 1929-1930 ($000, Ch. 33, pp. 436-438).
    let d = |s: &str| Decimal::from_str(s).unwrap();
    let pt = BookTaxDivergenceAudit::try_new(&BookTaxDivergenceInput {
        periods: vec![
            BookTaxPeriodSpec {
                reported_pretax_income: usd("1076"),
                current_tax_accrued: usd_nn("81.623"),
                statutory_tax_rate: d("0.11"),
                intangible_writeup_padding: usd_nn("600"),
                direct_surplus_charges: usd_nn("0"),
            },
            BookTaxPeriodSpec {
                reported_pretax_income: usd("125"),
                current_tax_accrued: usd_nn("0"),
                statutory_tax_rate: d("0.12"),
                intangible_writeup_padding: usd_nn("400"),
                direct_surplus_charges: usd_nn("229"),
            },
        ],
    })
    .unwrap();
    assert_eq!(pt.currency(), Currency::USD);
    assert_eq!(pt.period_count(), 2);
    assert_eq!(pt.total_reported_pretax_income(), usd("1201"));
    assert_eq!(pt.total_current_tax_accrued(), usd_nn("81.623"));
    assert_eq!(pt.total_intangible_padding(), usd_nn("1000"));
    assert_eq!(pt.total_direct_surplus_charges(), usd_nn("229"));
    assert_eq!(pt.adjusted_pretax_income(), usd("-28"));
    assert_eq!(pt.book_exceeds_tax_period_count(), 2);
    assert_eq!(pt.padded_period_count(), 2);
    assert!(pt.has_padding_or_surplus_artifice());
    assert!(pt.effective_tax_rate_ratio_string().is_some());
    assert!(pt.adjusted_effective_tax_rate_ratio_string().is_none());
    assert!(!pt.book_minus_tax_divergence_ratio_string().starts_with('-'));

    // S. H. Kress vs. Hudson Motors 1923-1932 EPS (Ch. 37, p. 473).
    let kress = EarningsRecordAudit::try_new(&EarningsRecordInput {
        periods: [
            "3.39", "3.06", "4.12", "4.65", "5.26", "5.76", "5.92", "4.49", "4.19", "2.80",
        ]
        .iter()
        .map(|s| EarningsRecordPeriodSpec { earnings: usd(s) })
        .collect(),
    })
    .unwrap();
    assert_eq!(kress.period_count(), 10);
    assert_eq!(kress.cumulative_earnings(), usd("43.64"));
    assert_eq!(kress.min_earnings(), usd("2.8"));
    assert_eq!(kress.max_earnings(), usd("5.92"));
    assert_eq!(kress.earnings_range(), usd_nn("3.12"));
    assert_eq!(kress.deficit_period_count(), 0);
    assert_eq!(kress.longest_positive_streak(), 10);
    assert!(kress.all_periods_positive());
    assert!(kress.first_half_average_ratio_string().is_some());
    assert!(kress.second_half_average_ratio_string().is_some());
    assert!(kress.range_to_average_ratio_string().is_some());
    assert!(kress.mad_to_average_ratio_string().is_some());

    // Manhattan Shirt 1929-1932 ($000, Ch. 45, pp. 602-604).
    let manhattan = WorkingCapitalConversionAudit::try_new(&WorkingCapitalConversionInput {
        opening: BalanceSheetConversionSnapshot {
            cash_and_marketable: usd_nn("885"),
            receivables: usd_nn("2621"),
            inventory: usd_nn("4330"),
            fixed_and_other_assets: usd_nn("2065"),
            current_liabilities: usd_nn("2574"),
            long_term_debt_and_prior_claims: usd_nn("299"),
        },
        ending: BalanceSheetConversionSnapshot {
            cash_and_marketable: usd_nn("1961"),
            receivables: usd_nn("771"),
            inventory: usd_nn("1289"),
            fixed_and_other_assets: usd_nn("1124"),
            current_liabilities: usd_nn("100"),
            long_term_debt_and_prior_claims: usd_nn("0"),
        },
        cumulative_reported_net_income: usd("-800"),
        cash_dividends_paid: usd_nn("700"),
        net_equity_issuance: usd("-500"),
        receivables_realization: RealizationFactor::try_new(d("0.80")).unwrap(),
        inventory_realization: RealizationFactor::try_new(d("0.67")).unwrap(),
        fixed_realization: RealizationFactor::try_new(d("0.25")).unwrap(),
    })
    .unwrap();
    assert_eq!(manhattan.opening_common_book_value(), usd("7028"));
    assert_eq!(manhattan.ending_common_book_value(), usd("5045"));
    assert_eq!(manhattan.delta_common_book_value(), usd("-1983"));
    assert!(manhattan.manhattan_shirt_paradox());
    assert!(!manhattan.us_rubber_liquidity_deterioration());
    assert!(!manhattan.us_rubber_liquidating_erosion());
    assert!(
        !manhattan
            .liquidation_conversion_advantage_ratio_string()
            .starts_with('-')
    );
}

#[test]
fn batch8_validation_and_bounded_serde() {
    use crate::{
        BookTaxDivergenceAudit, BookTaxDivergenceInput, BookTaxPeriodSpec, EarningsRecordInput,
        InvalidBookTaxDivergenceAudit, MAX_BOOK_TAX_PERIODS, MAX_EARNINGS_RECORD_PERIODS,
    };

    // Reject unknown fields and over-limit sequences during deserialization.
    let bad_bt_json = r#"{"periods":[],"extra":1}"#;
    assert!(serde_json::from_str::<BookTaxDivergenceInput>(bad_bt_json).is_err());
    let over_bt = format!(
        "{{\"periods\":[{}]}}",
        std::iter::repeat_n(
            r#"{"reported_pretax_income":{"amount":"10","currency":"USD"},"current_tax_accrued":{"amount":"1","currency":"USD"},"statutory_tax_rate":"0.1","intangible_writeup_padding":{"amount":"0","currency":"USD"},"direct_surplus_charges":{"amount":"0","currency":"USD"}}"#,
            MAX_BOOK_TAX_PERIODS + 1
        )
        .collect::<Vec<_>>()
        .join(",")
    );
    assert!(serde_json::from_str::<BookTaxDivergenceInput>(&over_bt).is_err());

    let over_er = format!(
        "{{\"periods\":[{}]}}",
        std::iter::repeat_n(
            r#"{"earnings":{"amount":"1","currency":"USD"}}"#,
            MAX_EARNINGS_RECORD_PERIODS + 1
        )
        .collect::<Vec<_>>()
        .join(",")
    );
    assert!(serde_json::from_str::<EarningsRecordInput>(&over_er).is_err());

    // Invalid statutory tax rates (0, negative, >1) rejected.
    let d = |s: &str| Decimal::from_str(s).unwrap();
    assert_eq!(
        BookTaxDivergenceAudit::try_new(&BookTaxDivergenceInput {
            periods: vec![BookTaxPeriodSpec {
                reported_pretax_income: usd("100"),
                current_tax_accrued: usd_nn("10"),
                statutory_tax_rate: d("0"),
                intangible_writeup_padding: usd_nn("0"),
                direct_surplus_charges: usd_nn("0"),
            }],
        }),
        Err(InvalidBookTaxDivergenceAudit::InvalidStatutoryTaxRate { period_index: 0 })
    );
    assert_eq!(
        BookTaxDivergenceAudit::try_new(&BookTaxDivergenceInput {
            periods: vec![BookTaxPeriodSpec {
                reported_pretax_income: usd("100"),
                current_tax_accrued: usd_nn("10"),
                statutory_tax_rate: d("1.01"),
                intangible_writeup_padding: usd_nn("0"),
                direct_surplus_charges: usd_nn("0"),
            }],
        }),
        Err(InvalidBookTaxDivergenceAudit::InvalidStatutoryTaxRate { period_index: 0 })
    );

    // WorkingCapitalConversionInput rejects overlong leading-zero-padded realization
    // weights (>64 bytes, otherwise representable as 0.5) and unknown fields.
    let overlong_weight = format!("{}.5", "0".repeat(70));
    let snap_json = r#"{"cash_and_marketable":{"amount":"1","currency":"USD"},"receivables":{"amount":"0","currency":"USD"},"inventory":{"amount":"0","currency":"USD"},"fixed_and_other_assets":{"amount":"0","currency":"USD"},"current_liabilities":{"amount":"0","currency":"USD"},"long_term_debt_and_prior_claims":{"amount":"0","currency":"USD"}}"#;
    let bad_wc_weight_json = format!(
        r#"{{"opening":{snap_json},"ending":{snap_json},"cumulative_reported_net_income":{{"amount":"0","currency":"USD"}},"cash_dividends_paid":{{"amount":"0","currency":"USD"}},"net_equity_issuance":{{"amount":"0","currency":"USD"}},"receivables_realization":"{overlong_weight}","inventory_realization":"0.5","fixed_realization":"0.2"}}"#
    );
    assert!(
        serde_json::from_str::<crate::WorkingCapitalConversionInput>(&bad_wc_weight_json).is_err()
    );
    let bad_wc_unknown_json = format!(
        r#"{{"opening":{snap_json},"ending":{snap_json},"cumulative_reported_net_income":{{"amount":"0","currency":"USD"}},"cash_dividends_paid":{{"amount":"0","currency":"USD"}},"net_equity_issuance":{{"amount":"0","currency":"USD"}},"receivables_realization":"0.8","inventory_realization":"0.5","fixed_realization":"0.2","extra":1}}"#
    );
    assert!(
        serde_json::from_str::<crate::WorkingCapitalConversionInput>(&bad_wc_unknown_json).is_err()
    );
}

#[test]
fn batch8_inexact_overflow_and_currency_errors() {
    use crate::{
        BalanceSheetConversionSnapshot, BookTaxDivergenceAudit, BookTaxDivergenceInput,
        BookTaxPeriodSpec, EarningsRecordAudit, EarningsRecordInput, EarningsRecordPeriodSpec,
        InvalidBookTaxDivergenceAudit, InvalidEarningsRecordAudit,
        InvalidWorkingCapitalConversionAudit, MoneyError, RealizationFactor,
        WorkingCapitalConversionAudit, WorkingCapitalConversionInput,
    };

    let d = |s: &str| Decimal::from_str(s).unwrap();
    // Exact Inexact vs. Overflow MoneyError classification via BigInt fallback.
    let tiny = "0.0000000000000000000000000001";
    let inexact = MoneyError::Inexact {
        currency: Currency::USD,
    };
    let overflow = MoneyError::Overflow {
        currency: Currency::USD,
    };
    assert_eq!(
        EarningsRecordAudit::try_new(&EarningsRecordInput {
            periods: vec![
                EarningsRecordPeriodSpec {
                    earnings: usd("10")
                },
                EarningsRecordPeriodSpec {
                    earnings: usd(tiny)
                },
            ],
        }),
        Err(InvalidEarningsRecordAudit::Monetary(inexact))
    );
    assert_eq!(
        EarningsRecordAudit::try_new(&EarningsRecordInput {
            periods: vec![
                EarningsRecordPeriodSpec {
                    earnings: Money::new(Decimal::MAX, Currency::USD)
                },
                EarningsRecordPeriodSpec { earnings: usd("1") },
            ],
        }),
        Err(InvalidEarningsRecordAudit::Monetary(overflow))
    );
    assert_eq!(
        BookTaxDivergenceAudit::try_new(&BookTaxDivergenceInput {
            periods: vec![
                BookTaxPeriodSpec {
                    reported_pretax_income: usd("10"),
                    current_tax_accrued: usd_nn("0"),
                    statutory_tax_rate: d("0.2"),
                    intangible_writeup_padding: usd_nn("0"),
                    direct_surplus_charges: usd_nn("0"),
                },
                BookTaxPeriodSpec {
                    reported_pretax_income: usd(tiny),
                    current_tax_accrued: usd_nn("0"),
                    statutory_tax_rate: d("0.2"),
                    intangible_writeup_padding: usd_nn("0"),
                    direct_surplus_charges: usd_nn("0"),
                },
            ],
        }),
        Err(InvalidBookTaxDivergenceAudit::Monetary(inexact))
    );

    // Currency mismatch fails closed on WorkingCapitalConversionAudit.
    let snap_usd = BalanceSheetConversionSnapshot {
        cash_and_marketable: usd_nn("10"),
        receivables: usd_nn("0"),
        inventory: usd_nn("0"),
        fixed_and_other_assets: usd_nn("0"),
        current_liabilities: usd_nn("0"),
        long_term_debt_and_prior_claims: usd_nn("0"),
    };
    let mut snap_eur = snap_usd;
    snap_eur.inventory = NonNegativeMoney::new(Decimal::ONE, Currency::EUR).unwrap();
    assert!(matches!(
        WorkingCapitalConversionAudit::try_new(&WorkingCapitalConversionInput {
            opening: snap_usd,
            ending: snap_eur,
            cumulative_reported_net_income: usd("0"),
            cash_dividends_paid: usd_nn("0"),
            net_equity_issuance: usd("0"),
            receivables_realization: RealizationFactor::ONE,
            inventory_realization: RealizationFactor::ONE,
            fixed_realization: RealizationFactor::ONE,
        }),
        Err(InvalidWorkingCapitalConversionAudit::Monetary(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
}

#[test]
fn batch9_effective_par_graham_dodd_cases_and_parity() {
    use super::effective_par::{
        evaluate_effective_par_fallback_for_test, try_effective_par_via_kernel_for_test,
    };
    use crate::{EffectiveParAudit, EffectiveParInput, PreferredTierSpec, ShareQuantity};

    let d = |s: &str| Decimal::from_str(s).unwrap();
    let sh = |s: &str| ShareQuantity::new(d(s)).unwrap();

    // Island Creek Coal (Ch. 42, p. 550): $6 preferred carried at $1 stated par
    // capitalized at 5% yields $120 effective par per share.
    let island_creek_in = EffectiveParInput {
        net_tangible_assets_before_preferred: usd("18000000"),
        common_shares: sh("594000"),
        dividend_capitalization_rate: d("0.05"),
        preferred_tiers: vec![PreferredTierSpec {
            shares: sh("25000"),
            stated_par_per_share: usd_nn("1"),
            annual_dividend_per_share: usd_nn("6"),
            call_price_per_share: None,
            cumulative_arrears_per_share: usd_nn("0"),
        }],
    };
    let ic = EffectiveParAudit::try_new(&island_creek_in).unwrap();
    let ic_k = try_effective_par_via_kernel_for_test(&island_creek_in)
        .unwrap()
        .expect("Island Creek should use kernel fast path");
    let ic_fb = evaluate_effective_par_fallback_for_test(&island_creek_in).unwrap();
    assert_eq!(ic, ic_k);
    assert_eq!(ic, ic_fb);
    assert_eq!(ic.tiers().len(), 1);
    assert_eq!(ic.tiers()[0].effective_par_per_share_ratio_string(), "120");
    assert!(!ic.tiers()[0].call_cap_binding());
    assert_eq!(ic.total_stated_par_claims(), usd_nn("25000"));
    assert_eq!(ic.total_effective_par_claims_ratio_string(), "3000000");
    assert_eq!(ic.common_equity_overstatement_ratio_string(), "2975000");
    assert!(!ic.nominal_equity_illusion());

    // Coca-Cola Class A (Ch. 42, p. 551): $3 dividend / 5% = $60 capped at $52.50 call price.
    let coca_cola_in = EffectiveParInput {
        net_tangible_assets_before_preferred: usd("90000000"),
        common_shares: sh("4000000"),
        dividend_capitalization_rate: d("0.05"),
        preferred_tiers: vec![PreferredTierSpec {
            shares: sh("600000"),
            stated_par_per_share: usd_nn("5"),
            annual_dividend_per_share: usd_nn("3"),
            call_price_per_share: Some(usd_nn("52.50")),
            cumulative_arrears_per_share: usd_nn("0"),
        }],
    };
    let cc = EffectiveParAudit::try_new(&coca_cola_in).unwrap();
    assert_eq!(
        cc,
        evaluate_effective_par_fallback_for_test(&coca_cola_in).unwrap()
    );
    assert!(cc.tiers()[0].call_cap_binding());
    assert_eq!(
        cc.tiers()[0].effective_par_per_share_ratio_string(),
        "105/2"
    );
    assert_eq!(cc.total_effective_par_claims_ratio_string(), "31500000");
}

#[test]
fn batch9_effective_par_tubize_chatillon_and_fallback() {
    use super::effective_par::{
        evaluate_effective_par_fallback_for_test, try_effective_par_via_kernel_for_test,
    };
    use crate::{EffectiveParAudit, EffectiveParInput, PreferredTierSpec, ShareQuantity};

    let d = |s: &str| Decimal::from_str(s).unwrap();
    let sh = |s: &str| ShareQuantity::new(d(s)).unwrap();

    // Tubize Chatillon (Ch. 42, p. 552): multi-tier preferred waterfall exposing
    // nominal equity illusion (positive stated common equity, negative effective common equity).
    let tubize_in = EffectiveParInput {
        net_tangible_assets_before_preferred: usd("11000000"),
        common_shares: sh("293000"),
        dividend_capitalization_rate: d("0.07"),
        preferred_tiers: vec![
            PreferredTierSpec {
                shares: sh("25000"),
                stated_par_per_share: usd_nn("100"),
                annual_dividend_per_share: usd_nn("7"),
                call_price_per_share: Some(usd_nn("110")),
                cumulative_arrears_per_share: usd_nn("7"),
            },
            PreferredTierSpec {
                shares: sh("135000"),
                stated_par_per_share: usd_nn("1"),
                annual_dividend_per_share: usd_nn("7"),
                call_price_per_share: None,
                cumulative_arrears_per_share: usd_nn("0"),
            },
        ],
    };
    let tub = EffectiveParAudit::try_new(&tubize_in).unwrap();
    assert_eq!(
        tub,
        try_effective_par_via_kernel_for_test(&tubize_in)
            .unwrap()
            .unwrap()
    );
    assert_eq!(
        tub,
        evaluate_effective_par_fallback_for_test(&tubize_in).unwrap()
    );
    assert_eq!(tub.stated_par_common_equity(), usd("8365000"));
    assert_eq!(tub.effective_par_common_equity_ratio_string(), "-5175000");
    assert!(tub.nominal_equity_illusion());
    assert_eq!(
        tub.tiers()[0].tier_residual_tangible_equity_ratio_string(),
        "11000000"
    );
    assert_eq!(
        tub.tiers()[1].tier_residual_tangible_equity_ratio_string(),
        "8325000"
    );

    // BigInt fallback trigger: high decimal scale overflows u128 scaling in kernel.
    let big_scale_in = EffectiveParInput {
        net_tangible_assets_before_preferred: usd("100000000000000000000"),
        common_shares: sh("1.00000000000000000001"),
        dividend_capitalization_rate: d("0.05"),
        preferred_tiers: vec![PreferredTierSpec {
            shares: sh("10000000000000000000"),
            stated_par_per_share: usd_nn("1"),
            annual_dividend_per_share: usd_nn("0.00000000000000000005"),
            call_price_per_share: None,
            cumulative_arrears_per_share: usd_nn("0"),
        }],
    };
    assert_eq!(
        try_effective_par_via_kernel_for_test(&big_scale_in).unwrap(),
        None
    );
    let fb_out = EffectiveParAudit::try_new(&big_scale_in).unwrap();
    assert_eq!(
        fb_out,
        evaluate_effective_par_fallback_for_test(&big_scale_in).unwrap()
    );
    assert_eq!(
        fb_out.tiers()[0].effective_par_per_share_ratio_string(),
        "1/1000000000000000000"
    );
}

#[test]
fn batch9_financing_cost_graham_dodd_cases_and_parity() {
    use super::financing_cost::{
        evaluate_financing_cost_fallback_for_test, try_financing_cost_via_kernel_for_test,
    };
    use crate::{FinancingCostAudit, FinancingCostInput, ShareQuantity};

    let d = |s: &str| Decimal::from_str(s).unwrap();
    let sh = |s: &str| ShareQuantity::new(d(s)).unwrap();

    // Aeronautical Corp. of America (Ch. 47, pp. 639-641) stylized numbers:
    // three-way dilution (cash commission + promoter book gain + underwriter bonus)
    // plus in-the-money warrant siphon at 2x tangible assets success value.
    let aeronca_in = FinancingCostInput {
        prior_net_tangible_assets: usd("300000"),
        promoter_shares: sh("60000"),
        public_shares: sh("60000"),
        offering_price_per_share: usd_nn("10"),
        cash_commission_total: usd_nn("120000"),
        underwriter_bonus_shares: sh("10000"),
        warrant_shares: sh("40000"),
        warrant_strike_per_share: usd_nn("10"),
        success_value_multiple: d("2"),
    };
    let aero = FinancingCostAudit::try_new(&aeronca_in).unwrap();
    let aero_k = try_financing_cost_via_kernel_for_test(&aeronca_in)
        .unwrap()
        .expect("Aeronca should use kernel fast path");
    let aero_fb = evaluate_financing_cost_fallback_for_test(&aeronca_in).unwrap();
    assert_eq!(aero, aero_k);
    assert_eq!(aero, aero_fb);
    assert_eq!(aero.gross_public_proceeds(), usd_nn("600000"));
    assert_eq!(aero.net_cash_proceeds(), usd_nn("480000"));
    assert_eq!(aero.cash_commission_rate_ratio_string(), "1/5");
    assert_eq!(aero.pre_offering_bvps_ratio_string().as_deref(), Some("5"));
    assert_eq!(aero.post_offering_basic_shares(), sh("130000"));
    assert_eq!(aero.post_offering_fully_diluted_shares(), sh("170000"));
    assert_eq!(aero.post_offering_tangible_assets(), usd("780000"));
    assert_eq!(aero.post_offering_bvps_ratio_string(), "6");
    assert_eq!(aero.public_immediate_dilution_per_share_ratio_string(), "4");
    // Conservation: 240,000 = 120,000 (cash comm) + 60,000 (promoter gain) + 60,000 (bonus shares).
    assert_eq!(aero.public_immediate_book_loss_ratio_string(), "240000");
    assert_eq!(aero.promoter_book_value_gain_ratio_string(), "60000");
    assert_eq!(aero.underwriter_bonus_book_value_ratio_string(), "60000");
    assert_eq!(aero.public_ownership_share_basic_ratio_string(), "6/13");
    assert_eq!(aero.public_ownership_share_diluted_ratio_string(), "6/17");
    assert_eq!(
        aero.pre_warrant_success_value_per_share_ratio_string()
            .as_deref(),
        Some("12")
    );
    assert_eq!(
        aero.post_warrant_success_value_per_share_ratio_string()
            .as_deref(),
        Some("196/17")
    );
    assert_eq!(
        aero.warrant_siphon_per_share_ratio_string().as_deref(),
        Some("8/17")
    );
    assert!(aero.warrants_dilutive_at_success_value());

    // Fair par offering identity: zero commission/bonus/warrants and prior BVPS == offering price.
    let fair_in = FinancingCostInput {
        prior_net_tangible_assets: usd("500000"),
        promoter_shares: sh("50000"),
        public_shares: sh("50000"),
        offering_price_per_share: usd_nn("10"),
        cash_commission_total: usd_nn("0"),
        underwriter_bonus_shares: sh("0"),
        warrant_shares: sh("0"),
        warrant_strike_per_share: usd_nn("10"),
        success_value_multiple: d("1.5"),
    };
    let fair = FinancingCostAudit::try_new(&fair_in).unwrap();
    assert_eq!(fair.public_immediate_dilution_per_share_ratio_string(), "0");
    assert_eq!(fair.public_immediate_book_loss_ratio_string(), "0");
    assert_eq!(fair.promoter_book_value_gain_ratio_string(), "0");
    assert_eq!(fair.underwriter_bonus_book_value_ratio_string(), "0");
    assert!(!fair.warrants_dilutive_at_success_value());

    // BigInt fallback trigger: coprime post_assets (~2e20) * mult (~1e28) exceeds i128::MAX.
    let big_scale_in = FinancingCostInput {
        prior_net_tangible_assets: usd("100000000000000000003"),
        promoter_shares: sh("10000000003"),
        public_shares: sh("10000000000"),
        offering_price_per_share: usd_nn("10000000000"),
        cash_commission_total: usd_nn("0"),
        underwriter_bonus_shares: sh("0"),
        warrant_shares: sh("0"),
        warrant_strike_per_share: usd_nn("10"),
        success_value_multiple: d("1.0000000000000000000000000003"),
    };
    assert_eq!(
        try_financing_cost_via_kernel_for_test(&big_scale_in).unwrap(),
        None
    );
    let fb_out = FinancingCostAudit::try_new(&big_scale_in).unwrap();
    assert_eq!(
        fb_out,
        evaluate_financing_cost_fallback_for_test(&big_scale_in).unwrap()
    );
}

#[test]
fn batch9_segment_durability_graham_dodd_cases_and_parity() {
    use super::segment_durability::{
        evaluate_segment_durability_fallback_for_test, try_segment_durability_via_kernel_for_test,
    };
    use crate::{
        OperatingSegmentSpec, SegmentDurabilityAudit, SegmentDurabilityInput,
        SegmentDurabilityKind, ShareQuantity,
    };

    let d = |s: &str| Decimal::from_str(s).unwrap();
    let sh = |s: &str| ShareQuantity::new(d(s)).unwrap();

    // Freeport Sulphur (Ch. 38, pp. 490-491) + Calumet & Hecla (p. 488) + Interborough (p. 493).
    let mixed_in = SegmentDurabilityInput {
        senior_fixed_charges: usd_nn("2500000"),
        common_shares: sh("1000000"),
        segments: vec![
            // Grande Ecaille permanent dome with 40% lessor profit-sharing royalty.
            OperatingSegmentSpec {
                current_operating_profit: usd("2000000"),
                durability: SegmentDurabilityKind::Permanent,
                royalty_share: d("0.40"),
                contractual_profit_cap: None,
            },
            // Interborough-style permanent transit line capped at $1,000,000.
            OperatingSegmentSpec {
                current_operating_profit: usd("1500000"),
                durability: SegmentDurabilityKind::Permanent,
                royalty_share: d("0"),
                contractual_profit_cap: Some(usd_nn("1000000")),
            },
            // Calumet & Hecla finite-life conglomerate lode with 3 years remaining.
            OperatingSegmentSpec {
                current_operating_profit: usd("800000"),
                durability: SegmentDurabilityKind::FiniteLife {
                    remaining_periods: 3,
                },
                royalty_share: d("0"),
                contractual_profit_cap: None,
            },
            // Nonrecurring war-time / asset-sale windfall.
            OperatingSegmentSpec {
                current_operating_profit: usd("400000"),
                durability: SegmentDurabilityKind::Nonrecurring,
                royalty_share: d("0"),
                contractual_profit_cap: None,
            },
        ],
    };
    let out = SegmentDurabilityAudit::try_new(&mixed_in).unwrap();
    let k = try_segment_durability_via_kernel_for_test(&mixed_in)
        .unwrap()
        .expect("Mixed durability audit should use kernel fast path");
    let fb = evaluate_segment_durability_fallback_for_test(&mixed_in).unwrap();
    assert_eq!(out, k);
    assert_eq!(out, fb);
    assert_eq!(out.segment_count(), 4);
    assert_eq!(out.permanent_segment_count(), 2);
    assert_eq!(out.expiring_or_nonrecurring_count(), 2);
    assert_eq!(out.total_reported_profit(), usd("4700000"));
    assert_eq!(out.permanent_pre_royalty_profit(), usd("3000000"));
    assert_eq!(out.expiring_and_capped_profit(), usd("1700000"));
    // Royalty drag = 40% of 2,000,000 = 800,000; permanent post-royalty = 2,200,000.
    assert_eq!(out.total_royalty_drag_ratio_string(), "800000");
    assert_eq!(out.permanent_post_royalty_profit_ratio_string(), "2200000");
    assert_eq!(out.total_finite_runoff_profit(), usd_nn("2400000"));
    assert_eq!(
        out.reported_senior_coverage_ratio_string().as_deref(),
        Some("47/25")
    );
    assert_eq!(
        out.permanent_senior_coverage_ratio_string().as_deref(),
        Some("22/25")
    );
    assert_eq!(out.reported_common_balance(), usd("2200000"));
    assert_eq!(out.permanent_common_balance_ratio_string(), "-300000");
    assert_eq!(out.reported_common_eps_ratio_string(), "11/5");
    assert_eq!(out.permanent_common_eps_ratio_string(), "-3/10");
    // Reported balance covers senior charges (+2.2M), but permanent balance is -0.3M.
    assert!(out.permanent_deficit_masked_by_expiring());

    // Scale invariance: 2000000.00 vs 2000000 and 0.4 vs 0.4000.
    let mut scaled_in = mixed_in.clone();
    scaled_in.segments[0].current_operating_profit = usd("2000000.00");
    scaled_in.segments[0].royalty_share = d("0.4000");
    scaled_in.common_shares = sh("1000000.000");
    assert_eq!(SegmentDurabilityAudit::try_new(&scaled_in).unwrap(), out);

    // BigInt fallback trigger: coprime profit (~1e20) * (1 - royalty) (~1e28) exceeds i128::MAX.
    let big_scale_in = SegmentDurabilityInput {
        senior_fixed_charges: usd_nn("0"),
        common_shares: sh("1"),
        segments: vec![OperatingSegmentSpec {
            current_operating_profit: usd("100000000000000000003"),
            durability: SegmentDurabilityKind::Permanent,
            royalty_share: d("0.0000000000000000000000000007"),
            contractual_profit_cap: None,
        }],
    };
    assert_eq!(
        try_segment_durability_via_kernel_for_test(&big_scale_in).unwrap(),
        None
    );
    let fb_out = SegmentDurabilityAudit::try_new(&big_scale_in).unwrap();
    assert_eq!(
        fb_out,
        evaluate_segment_durability_fallback_for_test(&big_scale_in).unwrap()
    );
}

#[test]
fn batch9_validation_bounded_serde_and_error_classification() {
    use crate::{
        EffectiveParAudit, EffectiveParInput, InvalidEffectiveParAudit, MAX_DURABILITY_SEGMENTS,
        MAX_PREFERRED_TIERS, PreferredTierSpec, SegmentDurabilityInput, ShareQuantity,
    };

    let d = |s: &str| Decimal::from_str(s).unwrap();
    let sh = |s: &str| ShareQuantity::new(d(s)).unwrap();

    // Bounded deserialization, deny_unknown_fields, and exact decimal enforcement.
    let over_tiers = format!(
        r#"{{"net_tangible_assets_before_preferred":{{"amount":"100","currency":"USD"}},"common_shares":"10","dividend_capitalization_rate":"0.05","preferred_tiers":[{}]}}"#,
        std::iter::repeat_n(
            r#"{"shares":"1","stated_par_per_share":{"amount":"1","currency":"USD"},"annual_dividend_per_share":{"amount":"1","currency":"USD"},"cumulative_arrears_per_share":{"amount":"0","currency":"USD"}}"#,
            MAX_PREFERRED_TIERS + 1
        )
        .collect::<Vec<_>>()
        .join(",")
    );
    assert!(serde_json::from_str::<EffectiveParInput>(&over_tiers).is_err());

    let over_segs = format!(
        r#"{{"senior_fixed_charges":{{"amount":"0","currency":"USD"}},"common_shares":"10","segments":[{}]}}"#,
        std::iter::repeat_n(
            r#"{"current_operating_profit":{"amount":"1","currency":"USD"},"durability":"Permanent","royalty_share":"0"}"#,
            MAX_DURABILITY_SEGMENTS + 1
        )
        .collect::<Vec<_>>()
        .join(",")
    );
    assert!(serde_json::from_str::<SegmentDurabilityInput>(&over_segs).is_err());

    // Overlong >64-byte leading-zero-padded decimal (otherwise representable as 0.5) rejected.
    let overlong_rate = format!("{}.5", "0".repeat(70));
    let bad_rate_json = format!(
        r#"{{"net_tangible_assets_before_preferred":{{"amount":"100","currency":"USD"}},"common_shares":"10","dividend_capitalization_rate":"{overlong_rate}","preferred_tiers":[]}}"#
    );
    assert!(serde_json::from_str::<EffectiveParInput>(&bad_rate_json).is_err());

    // SegmentDurabilityKind rejects unknown fields inside FiniteLife and round-trips valid JSON.
    let bad_finite_json = r#"{"senior_fixed_charges":{"amount":"0","currency":"USD"},"common_shares":"10","segments":[{"current_operating_profit":{"amount":"100","currency":"USD"},"durability":{"FiniteLife":{"remaining_periods":3,"extra":1}},"royalty_share":"0"}]}"#;
    assert!(serde_json::from_str::<SegmentDurabilityInput>(bad_finite_json).is_err());
    let valid_sd_json = r#"{"senior_fixed_charges":{"amount":"50","currency":"USD"},"common_shares":"10","segments":[{"current_operating_profit":{"amount":"100","currency":"USD"},"durability":{"FiniteLife":{"remaining_periods":3}},"royalty_share":"0.25","contractual_profit_cap":{"amount":"80","currency":"USD"}}]}"#;
    let parsed_sd: SegmentDurabilityInput = serde_json::from_str(valid_sd_json).unwrap();
    let reserialized_sd = serde_json::to_string(&parsed_sd).unwrap();
    assert_eq!(
        serde_json::from_str::<SegmentDurabilityInput>(&reserialized_sd).unwrap(),
        parsed_sd
    );

    // Validation errors across all three audits.
    let valid_tier = PreferredTierSpec {
        shares: sh("1"),
        stated_par_per_share: usd_nn("1"),
        annual_dividend_per_share: usd_nn("1"),
        call_price_per_share: None,
        cumulative_arrears_per_share: usd_nn("0"),
    };
    assert_eq!(
        EffectiveParAudit::try_new(&EffectiveParInput {
            net_tangible_assets_before_preferred: usd("100"),
            common_shares: sh("10"),
            dividend_capitalization_rate: d("0.05"),
            preferred_tiers: vec![],
        }),
        Err(InvalidEffectiveParAudit::EmptyTiers)
    );
    assert_eq!(
        EffectiveParAudit::try_new(&EffectiveParInput {
            net_tangible_assets_before_preferred: usd("100"),
            common_shares: sh("10"),
            dividend_capitalization_rate: d("0"),
            preferred_tiers: vec![valid_tier],
        }),
        Err(InvalidEffectiveParAudit::NonPositiveCapitalizationRate)
    );
    assert_eq!(
        EffectiveParAudit::try_new(&EffectiveParInput {
            net_tangible_assets_before_preferred: usd("100"),
            common_shares: sh("0"),
            dividend_capitalization_rate: d("0.05"),
            preferred_tiers: vec![valid_tier],
        }),
        Err(InvalidEffectiveParAudit::ZeroCommonShares)
    );
    assert_eq!(
        EffectiveParAudit::try_new(&EffectiveParInput {
            net_tangible_assets_before_preferred: usd("100"),
            common_shares: sh("10"),
            dividend_capitalization_rate: d("0.05"),
            preferred_tiers: vec![PreferredTierSpec {
                shares: sh("0"),
                ..valid_tier
            }],
        }),
        Err(InvalidEffectiveParAudit::ZeroTierShares { tier_index: 0 })
    );
}

#[test]
fn batch9_financing_and_durability_validation_and_error_classification() {
    use crate::{
        FinancingCostAudit, FinancingCostInput, InvalidFinancingCostAudit,
        InvalidSegmentDurabilityAudit, OperatingSegmentSpec, SegmentDurabilityAudit,
        SegmentDurabilityInput, SegmentDurabilityKind, ShareQuantity,
    };

    let d = |s: &str| Decimal::from_str(s).unwrap();
    let sh = |s: &str| ShareQuantity::new(d(s)).unwrap();

    let base_fc = FinancingCostInput {
        prior_net_tangible_assets: usd("100"),
        promoter_shares: sh("10"),
        public_shares: sh("10"),
        offering_price_per_share: usd_nn("10"),
        cash_commission_total: usd_nn("10"),
        underwriter_bonus_shares: sh("0"),
        warrant_shares: sh("0"),
        warrant_strike_per_share: usd_nn("10"),
        success_value_multiple: d("1"),
    };
    assert_eq!(
        FinancingCostAudit::try_new(&FinancingCostInput {
            public_shares: sh("0"),
            ..base_fc
        }),
        Err(InvalidFinancingCostAudit::ZeroPublicShares)
    );
    assert_eq!(
        FinancingCostAudit::try_new(&FinancingCostInput {
            offering_price_per_share: usd_nn("0"),
            ..base_fc
        }),
        Err(InvalidFinancingCostAudit::ZeroOfferingPrice)
    );
    assert_eq!(
        FinancingCostAudit::try_new(&FinancingCostInput {
            success_value_multiple: d("-1"),
            ..base_fc
        }),
        Err(InvalidFinancingCostAudit::NonPositiveSuccessMultiple)
    );
    assert_eq!(
        FinancingCostAudit::try_new(&FinancingCostInput {
            cash_commission_total: usd_nn("101"),
            ..base_fc
        }),
        Err(InvalidFinancingCostAudit::CommissionExceedsProceeds)
    );

    let valid_seg = OperatingSegmentSpec {
        current_operating_profit: usd("10"),
        durability: SegmentDurabilityKind::Permanent,
        royalty_share: d("0"),
        contractual_profit_cap: None,
    };
    assert_eq!(
        SegmentDurabilityAudit::try_new(&SegmentDurabilityInput {
            senior_fixed_charges: usd_nn("0"),
            common_shares: sh("10"),
            segments: vec![],
        }),
        Err(InvalidSegmentDurabilityAudit::EmptySegments)
    );
    assert_eq!(
        SegmentDurabilityAudit::try_new(&SegmentDurabilityInput {
            senior_fixed_charges: usd_nn("0"),
            common_shares: sh("10"),
            segments: vec![OperatingSegmentSpec {
                royalty_share: d("1.01"),
                ..valid_seg
            }],
        }),
        Err(InvalidSegmentDurabilityAudit::InvalidRoyaltyShare { segment_index: 0 })
    );
}

#[test]
fn batch9_monetary_and_share_error_classification() {
    use crate::{
        FinancingCostAudit, FinancingCostInput, InvalidFinancingCostAudit,
        InvalidSegmentDurabilityAudit, MoneyError, OperatingSegmentSpec, SegmentDurabilityAudit,
        SegmentDurabilityInput, SegmentDurabilityKind, ShareQuantity, ShareQuantityArithmeticError,
    };

    let d = |s: &str| Decimal::from_str(s).unwrap();
    let sh = |s: &str| ShareQuantity::new(d(s)).unwrap();
    let tiny = "0.0000000000000000000000000001";
    let inexact = MoneyError::Inexact {
        currency: Currency::USD,
    };
    let overflow = MoneyError::Overflow {
        currency: Currency::USD,
    };
    let valid_seg = OperatingSegmentSpec {
        current_operating_profit: usd("10"),
        durability: SegmentDurabilityKind::Permanent,
        royalty_share: d("0"),
        contractual_profit_cap: None,
    };
    let base_fc = FinancingCostInput {
        prior_net_tangible_assets: usd("100"),
        promoter_shares: sh("10"),
        public_shares: sh("10"),
        offering_price_per_share: usd_nn("10"),
        cash_commission_total: usd_nn("10"),
        underwriter_bonus_shares: sh("0"),
        warrant_shares: sh("0"),
        warrant_strike_per_share: usd_nn("10"),
        success_value_multiple: d("1"),
    };

    // Exact Inexact vs. Overflow vs. CurrencyMismatch error classification.
    assert_eq!(
        SegmentDurabilityAudit::try_new(&SegmentDurabilityInput {
            senior_fixed_charges: usd_nn("0"),
            common_shares: sh("1"),
            segments: vec![
                OperatingSegmentSpec {
                    current_operating_profit: usd("10"),
                    ..valid_seg
                },
                OperatingSegmentSpec {
                    current_operating_profit: usd(tiny),
                    ..valid_seg
                },
            ],
        }),
        Err(InvalidSegmentDurabilityAudit::Monetary(inexact))
    );
    assert_eq!(
        SegmentDurabilityAudit::try_new(&SegmentDurabilityInput {
            senior_fixed_charges: usd_nn("0"),
            common_shares: sh("1"),
            segments: vec![
                OperatingSegmentSpec {
                    current_operating_profit: Money::new(Decimal::MAX, Currency::USD),
                    ..valid_seg
                },
                OperatingSegmentSpec {
                    current_operating_profit: usd("1"),
                    ..valid_seg
                },
            ],
        }),
        Err(InvalidSegmentDurabilityAudit::Monetary(overflow))
    );
    assert!(matches!(
        FinancingCostAudit::try_new(&FinancingCostInput {
            offering_price_per_share: NonNegativeMoney::new(Decimal::ONE, Currency::EUR).unwrap(),
            ..base_fc
        }),
        Err(InvalidFinancingCostAudit::Monetary(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
    assert_eq!(
        FinancingCostAudit::try_new(&FinancingCostInput {
            prior_net_tangible_assets: usd("0"),
            promoter_shares: sh("10"),
            public_shares: sh(tiny),
            offering_price_per_share: usd_nn("1"),
            cash_commission_total: usd_nn("0"),
            ..base_fc
        }),
        Err(InvalidFinancingCostAudit::ShareArithmetic(
            ShareQuantityArithmeticError::Inexact
        ))
    );
    assert_eq!(
        FinancingCostAudit::try_new(&FinancingCostInput {
            promoter_shares: ShareQuantity::new(Decimal::MAX).unwrap(),
            public_shares: sh("1"),
            offering_price_per_share: usd_nn("1"),
            cash_commission_total: usd_nn("0"),
            ..base_fc
        }),
        Err(InvalidFinancingCostAudit::ShareArithmetic(
            ShareQuantityArithmeticError::Overflow
        ))
    );
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(64))]

    #[test]
    fn proptest_batch9_kernel_and_bigint_fallback_parity(
        nta in -1_000_000i64..=5_000_000i64,
        common_sh in 1u64..=100_000u64,
        cap_bps in 100u32..=2_000u32,
        tier_sh in 1u64..=50_000u64,
        stated_par in 0u64..=200u64,
        annual_div in 0u64..=20u64,
        call_opt in proptest::option::of(0u64..=300u64),
        arrears in 0u64..=50u64,
        prom_sh in 0u64..=50_000u64,
        pub_sh in 1u64..=50_000u64,
        off_price in 1u64..=100u64,
        comm_pct in 0u64..=100u64,
        bonus_sh in 0u64..=10_000u64,
        war_sh in 0u64..=20_000u64,
        war_strike in 0u64..=200u64,
        mult_tenths in 1u32..=50u32,
        seg_prof in -500_000i64..=1_000_000i64,
        seg_kind in 0u8..=2u8,
        seg_rem in 0u64..=20u64,
        roy_bps in 0u32..=10_000u32,
        cap_seg in proptest::option::of(0u64..=1_000_000u64),
        senior_ch in 0u64..=500_000u64,
    ) {
        use super::effective_par::{
            evaluate_effective_par_fallback_for_test, try_effective_par_via_kernel_for_test,
        };
        use super::financing_cost::{
            evaluate_financing_cost_fallback_for_test, try_financing_cost_via_kernel_for_test,
        };
        use super::segment_durability::{
            evaluate_segment_durability_fallback_for_test, try_segment_durability_via_kernel_for_test,
        };
        use crate::{
            EffectiveParAudit, EffectiveParInput, FinancingCostAudit, FinancingCostInput,
            OperatingSegmentSpec, PreferredTierSpec, SegmentDurabilityAudit,
            SegmentDurabilityInput, SegmentDurabilityKind, ShareQuantity,
        };

        let ep_in = EffectiveParInput {
            net_tangible_assets_before_preferred: Money::new(Decimal::new(nta, 2), Currency::USD),
            common_shares: ShareQuantity::new(Decimal::new(i64::try_from(common_sh).unwrap(), 2))
                .unwrap(),
            dividend_capitalization_rate: Decimal::new(i64::from(cap_bps), 4),
            preferred_tiers: vec![PreferredTierSpec {
                shares: ShareQuantity::new(Decimal::new(i64::try_from(tier_sh).unwrap(), 2))
                    .unwrap(),
                stated_par_per_share: NonNegativeMoney::new(
                    Decimal::new(i64::try_from(stated_par).unwrap(), 2),
                    Currency::USD,
                )
                .unwrap(),
                annual_dividend_per_share: NonNegativeMoney::new(
                    Decimal::new(i64::try_from(annual_div).unwrap(), 2),
                    Currency::USD,
                )
                .unwrap(),
                call_price_per_share: call_opt.map(|c| {
                    NonNegativeMoney::new(Decimal::new(i64::try_from(c).unwrap(), 2), Currency::USD)
                        .unwrap()
                }),
                cumulative_arrears_per_share: NonNegativeMoney::new(
                    Decimal::new(i64::try_from(arrears).unwrap(), 2),
                    Currency::USD,
                )
                .unwrap(),
            }],
        };
        let ep_pub = EffectiveParAudit::try_new(&ep_in).unwrap();
        let ep_fb = evaluate_effective_par_fallback_for_test(&ep_in).unwrap();
        proptest::prop_assert_eq!(&ep_pub, &ep_fb);
        if let Some(ep_k) = try_effective_par_via_kernel_for_test(&ep_in).unwrap() {
            proptest::prop_assert_eq!(&ep_k, &ep_fb);
        }

        let gross = u128::from(pub_sh) * u128::from(off_price);
        let comm = (gross * u128::from(comm_pct)) / 100;
        let fc_in = FinancingCostInput {
            prior_net_tangible_assets: Money::new(Decimal::new(nta, 3), Currency::USD),
            promoter_shares: ShareQuantity::new(Decimal::new(i64::try_from(prom_sh).unwrap(), 2))
                .unwrap(),
            public_shares: ShareQuantity::new(Decimal::new(i64::try_from(pub_sh).unwrap(), 2))
                .unwrap(),
            offering_price_per_share: NonNegativeMoney::new(
                Decimal::new(i64::try_from(off_price).unwrap(), 2),
                Currency::USD,
            )
            .unwrap(),
            cash_commission_total: NonNegativeMoney::new(
                Decimal::from_i128_with_scale(i128::try_from(comm).unwrap(), 4),
                Currency::USD,
            )
            .unwrap(),
            underwriter_bonus_shares: ShareQuantity::new(Decimal::new(
                i64::try_from(bonus_sh).unwrap(),
                2,
            ))
            .unwrap(),
            warrant_shares: ShareQuantity::new(Decimal::new(i64::try_from(war_sh).unwrap(), 2))
                .unwrap(),
            warrant_strike_per_share: NonNegativeMoney::new(
                Decimal::new(i64::try_from(war_strike).unwrap(), 2),
                Currency::USD,
            )
            .unwrap(),
            success_value_multiple: Decimal::new(i64::from(mult_tenths), 1),
        };
        let fc_pub = FinancingCostAudit::try_new(&fc_in).unwrap();
        let fc_fb = evaluate_financing_cost_fallback_for_test(&fc_in).unwrap();
        proptest::prop_assert_eq!(&fc_pub, &fc_fb);
        if let Some(fc_k) = try_financing_cost_via_kernel_for_test(&fc_in).unwrap() {
            proptest::prop_assert_eq!(&fc_k, &fc_fb);
        }

        let dur = match seg_kind {
            0 => SegmentDurabilityKind::Permanent,
            1 => SegmentDurabilityKind::FiniteLife { remaining_periods: seg_rem },
            _ => SegmentDurabilityKind::Nonrecurring,
        };
        let sd_in = SegmentDurabilityInput {
            senior_fixed_charges: NonNegativeMoney::new(
                Decimal::new(i64::try_from(senior_ch).unwrap(), 2),
                Currency::USD,
            )
            .unwrap(),
            common_shares: ShareQuantity::new(Decimal::new(i64::try_from(common_sh).unwrap(), 2))
                .unwrap(),
            segments: vec![OperatingSegmentSpec {
                current_operating_profit: Money::new(Decimal::new(seg_prof, 3), Currency::USD),
                durability: dur,
                royalty_share: Decimal::new(i64::from(roy_bps), 4),
                contractual_profit_cap: cap_seg.map(|c| {
                    NonNegativeMoney::new(Decimal::new(i64::try_from(c).unwrap(), 2), Currency::USD)
                        .unwrap()
                }),
            }],
        };
        let sd_pub = SegmentDurabilityAudit::try_new(&sd_in).unwrap();
        let sd_fb = evaluate_segment_durability_fallback_for_test(&sd_in).unwrap();
        proptest::prop_assert_eq!(&sd_pub, &sd_fb);
        if let Some(sd_k) = try_segment_durability_via_kernel_for_test(&sd_in).unwrap() {
            proptest::prop_assert_eq!(&sd_k, &sd_fb);
        }
    }
}
