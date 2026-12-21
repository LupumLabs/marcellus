use alloc::vec;
use alloc::vec::Vec;

use proptest::prelude::*;

use crate::antidilution::{
    AntiDilutionClause, AntiDilutionKernelError, RationalU128, adjust_conversion_price,
    stock_split_adjust,
};
use crate::asset_floors::{
    AssetFloorsKernelError, KernelAssetFloorsInput, KernelRealizationWeights, compute_asset_floors,
    compute_scaled_liquidating_value,
};
use crate::bond_coverage::{
    BondCoverageKernelError, KernelCoveragePeriod, KernelMarginOfSafety, MAX_COVERAGE_PERIODS,
    compute_margin_of_safety, coverage_outcome_lt, evaluate_multi_year_coverage,
};
use crate::clean_surplus::{
    CleanSurplusKernelError, KernelCleanSurplusPeriod, MAX_CLEAN_SURPLUS_PERIODS,
    evaluate_clean_surplus,
};
use crate::covenants::{
    CovenantKernelError, KernelCovenantBalanceSheet, KernelCovenantClause, KernelCovenantKind,
    KernelCovenantRemedy, MAX_COVENANT_CLAUSES, evaluate_indenture_covenants,
    max_slack_preserving_ratio,
};
use crate::dilution::{
    DilutionKernelError, KernelConvertibleClaim, MAX_CONVERTIBLE_CLAIMS,
    evaluate_diluted_earning_power,
};
use crate::income_bond::{
    IncomeBondKernelError, KernelIncomeBondPeriod, MAX_INCOME_BOND_PERIODS,
    evaluate_income_bond_schedule,
};
use crate::participating::{
    KernelParticipatingTerms, ParticipatingKernelError, add_u128_and_rational,
    div_rational_by_u128, evaluate_participating_allocation,
};
use crate::pyramid::{
    KernelPyramidTierInput, MAX_PYRAMID_TIERS, PyramidKernelError, evaluate_corporate_pyramid,
};
use crate::subsidiary_earnings::{
    KernelSubsidiaryHolding, MAX_UNCONSOLIDATED_SUBSIDIARIES, RationalI128, SubsidiaryKernelError,
    add_rational_i128, evaluate_unconsolidated_subsidiaries, reduce_rational_i128,
};
use crate::waterfall::{
    KernelCoverageOutcome, MAX_SENIOR_CLAIM_TIERS, WaterfallKernelError, classify_coverage,
    evaluate_waterfall,
};
use crate::wide::{
    I128_MIN_ABS_U128, RatioOrdering, abs_i128_to_u128, checked_sub_i128_u128,
    checked_sub_u128_to_i128, cmp_u128_ratio, mul_u128_wide,
};

#[test]
fn wide_multiplication_handles_extremes_exactly() {
    let max_prod = mul_u128_wide(u128::MAX, u128::MAX);
    // (2^128 - 1)^2 = (2^128 - 2) * 2^128 + 1
    assert_eq!(max_prod.hi, u128::MAX - 1);
    assert_eq!(max_prod.lo, 1);

    assert_eq!(
        cmp_u128_ratio(u128::MAX, u128::MAX, 1, 1),
        RatioOrdering::Equal
    );
    assert_eq!(
        cmp_u128_ratio(u128::MAX - 1, u128::MAX, 1, 1),
        RatioOrdering::Less
    );
}

#[test]
fn waterfall_enforces_overall_monotonicity_and_qualitative_deficit() {
    let wf = evaluate_waterfall(1_000, &[200, 100, 300]).unwrap();
    assert_eq!(wf.tiers.len(), 3);
    assert_eq!(wf.total_prior_charges, 600);
    assert_eq!(wf.balance_for_common, 400);

    // Coverage multiples are 1000/200 = 5x, 1000/300 = 3.33x, 1000/600 = 1.67x.
    for window in wf.tiers.windows(2) {
        let KernelCoverageOutcome::NonNegativeEarnings {
            earnings: e0,
            cumulative_charges: c0,
        } = window[0].coverage
        else {
            panic!("expected non-negative coverage");
        };
        let KernelCoverageOutcome::NonNegativeEarnings {
            earnings: e1,
            cumulative_charges: c1,
        } = window[1].coverage
        else {
            panic!("expected non-negative coverage");
        };
        assert_ne!(cmp_u128_ratio(e1, c1, e0, c0), RatioOrdering::Greater);
    }

    let deficit = evaluate_waterfall(-250, &[100, 50]).unwrap();
    assert_eq!(
        deficit.overall_coverage,
        KernelCoverageOutcome::OperatingDeficit {
            earnings: -250,
            cumulative_charges: 150,
            shortfall: 400,
        }
    );

    let too_many = vec![1_u128; MAX_SENIOR_CLAIM_TIERS + 1];
    assert_eq!(
        evaluate_waterfall(100, &too_many),
        Err(WaterfallKernelError::TooManyTiers)
    );
}

#[test]
fn asset_floors_and_scaled_liquidation_bounds() {
    let input = KernelAssetFloorsInput {
        cash_assets: 100,
        receivables: 80,
        inventories: 60,
        other_current_assets: 10,
        net_fixed_and_misc_tangible_assets: 200,
        intangible_assets: 50,
        trade_and_accrued_current_liabilities: 90,
        short_term_debt: 30,
        non_current_liabilities: 100,
        prior_equity_claims: 20,
    };
    let floors = compute_asset_floors(&input).unwrap();
    assert!(floors.cash_asset_value <= floors.net_current_asset_value);
    assert!(floors.net_current_asset_value <= floors.net_tangible_asset_value);
    assert!(floors.net_tangible_asset_value <= floors.common_book_equity);
    assert!(floors.quick_working_capital <= floors.net_working_capital);

    // Graham and Dodd illustrative 1940 weights (scaled by 1000):
    // cash 100%, receivables 80%, inventories 66.7%, other 0%, fixed 15%, intangibles 0%.
    let weights = KernelRealizationWeights {
        scale: 1_000,
        cash_assets: 1_000,
        receivables: 800,
        inventories: 667,
        other_current_assets: 0,
        net_fixed_and_misc_tangible_assets: 150,
        intangible_assets: 0,
    };
    let scaled_lv = compute_scaled_liquidating_value(&floors, &weights).unwrap();
    assert!(floors.cash_asset_value * 1_000 <= scaled_lv);
    assert!(scaled_lv <= floors.net_tangible_asset_value * 1_000);

    let bad_weights = KernelRealizationWeights {
        cash_assets: 1_001,
        ..weights
    };
    assert_eq!(
        compute_scaled_liquidating_value(&floors, &bad_weights),
        Err(AssetFloorsKernelError::InvalidRealizationWeights)
    );
}

#[test]
fn dilution_excludes_antidilutive_tranches_and_respects_deficit() {
    let claims = [
        KernelConvertibleClaim {
            avoided_charge: 10,
            incremental_shares: 10,
        },
        KernelConvertibleClaim {
            avoided_charge: 18,
            incremental_shares: 20,
        },
        KernelConvertibleClaim {
            avoided_charge: 10,
            incremental_shares: 20,
        },
    ];
    let res = evaluate_diluted_earning_power(100, 100, &claims).unwrap();
    assert!(!res.is_deficit);
    assert_eq!(res.applied_count, 2);
    assert_eq!(res.diluted_earnings, 128);
    assert_eq!(res.diluted_shares, 140);

    let deficit = evaluate_diluted_earning_power(-50, 100, &claims).unwrap();
    assert!(deficit.is_deficit);
    assert_eq!(deficit.applied_count, 0);
    assert_eq!(deficit.diluted_earnings, -50);
    assert_eq!(deficit.diluted_shares, 100);

    assert_eq!(
        evaluate_diluted_earning_power(100, 0, &claims),
        Err(DilutionKernelError::ZeroBasicShares)
    );
    let too_many = vec![
        KernelConvertibleClaim {
            avoided_charge: 1,
            incremental_shares: 1,
        };
        MAX_CONVERTIBLE_CLAIMS + 1
    ];
    assert_eq!(
        evaluate_diluted_earning_power(100, 10, &too_many),
        Err(DilutionKernelError::TooManyClaims)
    );
}

#[test]
fn antidilution_central_states_electric_and_ratchet_dominance() {
    // Graham and Dodd Ch. 24, p. 314: Central States Electric 6% Conv. Pfd.
    // Conversion price $118 followed by 100% stock dividend (O -> 2*O) and
    // 200% stock dividend (2*O -> 6*O) reduces C to 118/6 = 19.666...
    let c0 = RationalU128 { num: 118, den: 1 };
    let c1 = stock_split_adjust(c0, 100, 100).unwrap();
    assert_eq!(cmp_u128_ratio(c1.num, c1.den, 59, 1), RatioOrdering::Equal);
    let c2 = stock_split_adjust(c1, 200, 400).unwrap();
    assert_eq!(cmp_u128_ratio(c2.num, c2.den, 118, 6), RatioOrdering::Equal);

    let c_direct = stock_split_adjust(c0, 100, 500).unwrap();
    assert_eq!(
        cmp_u128_ratio(c2.num, c2.den, c_direct.num, c_direct.den),
        RatioOrdering::Equal
    );

    let c = RationalU128 { num: 100, den: 1 };
    let p = RationalU128 { num: 40, den: 1 };
    let wa =
        adjust_conversion_price(AntiDilutionClause::WeightedAverage, c, 1_000, 500, p).unwrap();
    let fr = adjust_conversion_price(AntiDilutionClause::FullRatchet, c, 1_000, 500, p).unwrap();
    assert_eq!(cmp_u128_ratio(wa.num, wa.den, 80, 1), RatioOrdering::Equal);
    assert_eq!(cmp_u128_ratio(fr.num, fr.den, 40, 1), RatioOrdering::Equal);
    assert_eq!(
        cmp_u128_ratio(fr.num, fr.den, wa.num, wa.den),
        RatioOrdering::Less
    );

    let high_p = RationalU128 { num: 150, den: 1 };
    assert_eq!(
        adjust_conversion_price(AntiDilutionClause::WeightedAverage, c, 1_000, 500, high_p),
        Ok(c)
    );
    assert_eq!(
        stock_split_adjust(RationalU128 { num: 100, den: 0 }, 100, 50),
        Err(AntiDilutionKernelError::ZeroDenominator)
    );
}

#[test]
fn corporate_pyramid_exhibits_coverage_collapse_and_subordination_wipeout() {
    let tiers = [
        KernelPyramidTierInput {
            ownership_num: 1,
            ownership_den: 1,
            fixed_charges: 40,
        },
        KernelPyramidTierInput {
            ownership_num: 1,
            ownership_den: 2,
            fixed_charges: 20,
        },
        KernelPyramidTierInput {
            ownership_num: 1,
            ownership_den: 2,
            fixed_charges: 10,
        },
    ];
    let p = evaluate_corporate_pyramid(100, &tiers).unwrap();
    assert_eq!(p.tiers.len(), 3);
    assert_eq!(
        (
            p.tiers[2].cumulative_equity_num,
            p.tiers[2].cumulative_equity_den
        ),
        (1, 4)
    );
    assert_eq!(p.tiers[0].residual_num, 60);
    assert_eq!(p.tiers[1].residual_num, 20);
    assert_eq!(p.tiers[1].residual_den, 2);
    assert!(p.tiers[2].residual_num < 0);

    assert_eq!(
        cmp_u128_ratio(
            p.tiers[1].overall_earnings_num.unsigned_abs(),
            p.tiers[1].overall_charges_num,
            p.tiers[0].overall_earnings_num.unsigned_abs(),
            p.tiers[0].overall_charges_num,
        ),
        RatioOrdering::Less
    );
    assert_eq!(
        cmp_u128_ratio(
            p.tiers[2].overall_earnings_num.unsigned_abs(),
            p.tiers[2].overall_charges_num,
            p.tiers[1].overall_earnings_num.unsigned_abs(),
            p.tiers[1].overall_charges_num,
        ),
        RatioOrdering::Less
    );

    let stress = evaluate_corporate_pyramid(30, &tiers).unwrap();
    assert_eq!(stress.tiers[1].upstream_income_num, 0);
    assert_eq!(stress.tiers[1].upstream_income_den, 1);
    assert_eq!(stress.tiers[2].upstream_income_num, 0);
    assert_eq!(stress.tiers[2].upstream_income_den, 1);

    let too_many = vec![tiers[0]; MAX_PYRAMID_TIERS + 1];
    assert_eq!(
        evaluate_corporate_pyramid(100, &too_many),
        Err(PyramidKernelError::TooManyTiers)
    );
}

#[test]
fn chained_two_for_one_splits_cancel_common_factors_without_overflow() {
    let mut price = RationalU128 { num: 100, den: 1 };
    let mut shares: u128 = 1_000_000_000;
    for _ in 0..4 {
        price = stock_split_adjust(price, shares, shares).unwrap();
        shares *= 2;
    }
    let direct = stock_split_adjust(
        RationalU128 { num: 100, den: 1 },
        1_000_000_000,
        15_000_000_000,
    )
    .unwrap();
    assert_eq!(price, RationalU128 { num: 25, den: 4 });
    assert_eq!(price, direct);
}

#[test]
fn i128_min_and_large_cancellation_boundaries_are_exact() {
    // classify_coverage(i128::MIN, 1) -> exact shortfall 2^127 + 1.
    assert_eq!(
        classify_coverage(i128::MIN, 1),
        Ok(KernelCoverageOutcome::OperatingDeficit {
            earnings: i128::MIN,
            cumulative_charges: 1,
            shortfall: I128_MIN_ABS_U128 + 1,
        })
    );
    // Genuine u128 shortfall overflow: 2^127 + 2^127 = 2^128 > u128::MAX.
    assert_eq!(
        classify_coverage(i128::MIN, I128_MIN_ABS_U128),
        Err(WaterfallKernelError::Overflow)
    );

    // Equal 2^127 cash and current liabilities cancel cleanly to 0.
    let cancel_input = KernelAssetFloorsInput {
        cash_assets: I128_MIN_ABS_U128,
        receivables: 0,
        inventories: 0,
        other_current_assets: 0,
        net_fixed_and_misc_tangible_assets: 0,
        intangible_assets: 0,
        trade_and_accrued_current_liabilities: I128_MIN_ABS_U128,
        short_term_debt: 0,
        non_current_liabilities: 0,
        prior_equity_claims: 0,
    };
    let floors = compute_asset_floors(&cancel_input).unwrap();
    assert_eq!(floors.net_working_capital, 0);
    assert_eq!(floors.quick_working_capital, 0);
    assert_eq!(floors.cash_asset_value, 0);
    assert_eq!(floors.net_current_asset_value, 0);
    assert_eq!(floors.net_tangible_asset_value, 0);
    assert_eq!(floors.common_book_equity, 0);

    // Zero earnings minus 2^127 charge equals exact i128::MIN in both waterfall
    // and pyramid kernels.
    let wf_min = evaluate_waterfall(0, &[I128_MIN_ABS_U128]).unwrap();
    assert_eq!(wf_min.balance_for_common, i128::MIN);
    assert_eq!(wf_min.tiers[0].residual_after_tier, i128::MIN);

    let pyr_min = evaluate_corporate_pyramid(
        0,
        &[KernelPyramidTierInput {
            ownership_num: 1,
            ownership_den: 1,
            fixed_charges: I128_MIN_ABS_U128,
        }],
    )
    .unwrap();
    assert_eq!(pyr_min.tiers[0].residual_num, i128::MIN);

    // Genuine signed-difference overflow: -1 - 2^127 < i128::MIN.
    assert_eq!(
        evaluate_waterfall(-1, &[I128_MIN_ABS_U128]),
        Err(WaterfallKernelError::Overflow)
    );
    assert_eq!(
        checked_sub_u128_to_i128(0, I128_MIN_ABS_U128),
        Some(i128::MIN)
    );
    assert_eq!(checked_sub_u128_to_i128(0, I128_MIN_ABS_U128 + 1), None);
    assert_eq!(checked_sub_i128_u128(-1, I128_MIN_ABS_U128), None);
    assert_eq!(abs_i128_to_u128(0), 0);
    assert_eq!(abs_i128_to_u128(i128::MAX), i128::MAX.unsigned_abs());
    assert_eq!(abs_i128_to_u128(i128::MIN), I128_MIN_ABS_U128);
}

#[test]
fn clean_surplus_telescopes_and_exposes_direct_to_surplus_charges() {
    // Modeled on Park & Tilford / U.S. Industrial Alcohol direct-to-surplus
    // charges (Ch. 32-33, Ch. 45): positive reported net income paired with
    // negative direct surplus corrections produces exact negative bypass.
    let periods = [
        KernelCleanSurplusPeriod {
            beginning_equity: 4_984,
            ending_equity: 4_898,
            net_income: 72,
            owner_transactions: -158,
            other_comprehensive_income: 0,
            reclassifications: 0,
            corrections: 0,
        },
        KernelCleanSurplusPeriod {
            beginning_equity: 4_898,
            ending_equity: 4_341,
            net_income: 125,
            owner_transactions: -453,
            other_comprehensive_income: 0,
            reclassifications: 0,
            corrections: -229,
        },
    ];
    let summary = evaluate_clean_surplus(&periods).unwrap();
    assert_eq!(summary.period_count, 2);
    assert_eq!(summary.actual_equity_change, 4_341 - 4_984);
    assert_eq!(summary.cumulative_reported_net_income, 197);
    assert_eq!(summary.cumulative_owner_transactions, -611);
    assert_eq!(summary.bypass_surplus_discrepancy, -229);
    assert_eq!(summary.balance_sheet_adjusted_earnings, -32);
    assert_eq!(summary.max_abs_period_bypass, 229);
    assert!(!summary.all_periods_clean);

    assert_eq!(
        evaluate_clean_surplus(&[]),
        Err(CleanSurplusKernelError::Empty)
    );
    let unbalanced = [KernelCleanSurplusPeriod {
        beginning_equity: 100,
        ending_equity: 150,
        net_income: 10,
        owner_transactions: 0,
        other_comprehensive_income: 0,
        reclassifications: 0,
        corrections: 0,
    }];
    assert_eq!(
        evaluate_clean_surplus(&unbalanced),
        Err(CleanSurplusKernelError::UnbalancedPeriod(0))
    );
    let discont = [
        periods[0],
        KernelCleanSurplusPeriod {
            beginning_equity: 4_900,
            ending_equity: 4_900,
            net_income: 0,
            owner_transactions: 0,
            other_comprehensive_income: 0,
            reclassifications: 0,
            corrections: 0,
        },
    ];
    assert_eq!(
        evaluate_clean_surplus(&discont),
        Err(CleanSurplusKernelError::DiscontinuousEquity(1))
    );
    let too_many = vec![
        KernelCleanSurplusPeriod {
            beginning_equity: 100,
            ending_equity: 100,
            net_income: 0,
            owner_transactions: 0,
            other_comprehensive_income: 0,
            reclassifications: 0,
            corrections: 0,
        };
        MAX_CLEAN_SURPLUS_PERIODS + 1
    ];
    assert_eq!(
        evaluate_clean_surplus(&too_many),
        Err(CleanSurplusKernelError::TooManyPeriods)
    );
}

#[test]
fn clean_surplus_cancellation_and_overflow_boundaries() {
    // Offsetting extreme bypass movements (i128::MAX + 1 - 1 == i128::MAX)
    // must cancel cleanly without spurious intermediate overflow.
    let cancelling = [KernelCleanSurplusPeriod {
        beginning_equity: 0,
        ending_equity: i128::MAX,
        net_income: 0,
        owner_transactions: 0,
        other_comprehensive_income: i128::MAX,
        reclassifications: 1,
        corrections: -1,
    }];
    let cancel_summary = evaluate_clean_surplus(&cancelling).unwrap();
    assert_eq!(cancel_summary.actual_equity_change, i128::MAX);
    assert_eq!(cancel_summary.bypass_surplus_discrepancy, i128::MAX);
    assert_eq!(
        cancel_summary.max_abs_period_bypass,
        i128::MAX.unsigned_abs()
    );

    // Two-period cancellation where period 0 bypass is +2^127 (exceeds i128::MAX
    // but fits u128) and period 1 bypass is -2^127 (i128::MIN), cancelling to 0.
    let two_period_cancel = [
        KernelCleanSurplusPeriod {
            beginning_equity: -1,
            ending_equity: i128::MAX,
            net_income: 0,
            owner_transactions: 0,
            other_comprehensive_income: i128::MAX,
            reclassifications: 1,
            corrections: 0,
        },
        KernelCleanSurplusPeriod {
            beginning_equity: i128::MAX,
            ending_equity: -1,
            net_income: 0,
            owner_transactions: 0,
            other_comprehensive_income: i128::MIN,
            reclassifications: 0,
            corrections: 0,
        },
    ];
    let two_cancel = evaluate_clean_surplus(&two_period_cancel).unwrap();
    assert_eq!(two_cancel.actual_equity_change, 0);
    assert_eq!(two_cancel.bypass_surplus_discrepancy, 0);
    assert_eq!(two_cancel.max_abs_period_bypass, I128_MIN_ABS_U128);
    assert!(!two_cancel.all_periods_clean);

    // Genuine output overflow when actual equity change exceeds i128::MAX.
    let overflow_periods = [KernelCleanSurplusPeriod {
        beginning_equity: -1,
        ending_equity: i128::MAX,
        net_income: i128::MAX,
        owner_transactions: 1,
        other_comprehensive_income: 0,
        reclassifications: 0,
        corrections: 0,
    }];
    assert_eq!(
        evaluate_clean_surplus(&overflow_periods),
        Err(CleanSurplusKernelError::Overflow)
    );
}

#[test]
fn unconsolidated_subsidiaries_expose_western_pacific_drain_and_loss_bracket() {
    // Western Pacific 1925 (Ch. 33, p. 448): parent booked $4,450k dividend
    // from wholly owned railroad earning only $2,450k -> -$2,000k distortion.
    let wp = evaluate_unconsolidated_subsidiaries(
        4_450,
        &[KernelSubsidiaryHolding {
            ownership_num: 1,
            ownership_den: 1,
            subsidiary_earnings: 2_450,
            dividends_received_by_parent: 4_450,
        }],
    )
    .unwrap();
    assert_eq!(
        wp.total_full_distortion,
        RationalI128 {
            num: -2_000,
            den: 1
        }
    );
    assert_eq!(
        wp.full_consolidated_earnings,
        RationalI128 { num: 2_450, den: 1 }
    );
    assert_eq!(
        wp.abandonable_loss_capped_earnings,
        wp.full_consolidated_earnings
    );

    // Mixed profitable + loss-making unconsolidated subsidiaries (Ch. 33, p. 449):
    // 50% of -$600 loss + 80% of +$500 profit with $100 dividend booked.
    let mixed = evaluate_unconsolidated_subsidiaries(
        1_000,
        &[
            KernelSubsidiaryHolding {
                ownership_num: 1,
                ownership_den: 2,
                subsidiary_earnings: -600,
                dividends_received_by_parent: 0,
            },
            KernelSubsidiaryHolding {
                ownership_num: 4,
                ownership_den: 5,
                subsidiary_earnings: 500,
                dividends_received_by_parent: 100,
            },
        ],
    )
    .unwrap();
    assert_eq!(
        mixed.full_consolidated_earnings,
        RationalI128 { num: 1_000, den: 1 }
    );
    assert_eq!(
        mixed.abandonable_loss_capped_earnings,
        RationalI128 { num: 1_300, den: 1 }
    );

    assert_eq!(
        reduce_rational_i128(1, 0),
        Err(SubsidiaryKernelError::ZeroDenominator)
    );
    assert_eq!(
        add_rational_i128(
            RationalI128 { num: 1, den: 6 },
            RationalI128 { num: 1, den: 3 }
        ),
        Ok(RationalI128 { num: 1, den: 2 })
    );
    let too_many = vec![
        KernelSubsidiaryHolding {
            ownership_num: 1,
            ownership_den: 1,
            subsidiary_earnings: 10,
            dividends_received_by_parent: 0,
        };
        MAX_UNCONSOLIDATED_SUBSIDIARIES + 1
    ];
    assert_eq!(
        evaluate_unconsolidated_subsidiaries(0, &too_many),
        Err(SubsidiaryKernelError::TooManyHoldings)
    );
}

#[test]
fn subsidiary_zero_identity_and_ownership_reduction_boundaries() {
    // Adding zero in either operand order preserves large denominators (2^127)
    // without overflowing i128 scale conversion.
    let large_den = RationalI128 {
        num: 1,
        den: I128_MIN_ABS_U128,
    };
    let zero = RationalI128 { num: 0, den: 1 };
    assert_eq!(add_rational_i128(zero, large_den), Ok(large_den));
    assert_eq!(add_rational_i128(large_den, zero), Ok(large_den));
    let tiny_stake = evaluate_unconsolidated_subsidiaries(
        0,
        &[KernelSubsidiaryHolding {
            ownership_num: 1,
            ownership_den: I128_MIN_ABS_U128,
            subsidiary_earnings: 1,
            dividends_received_by_parent: 0,
        }],
    )
    .unwrap();
    assert_eq!(tiny_stake.full_consolidated_earnings, large_den);

    // Equivalent ownership fractions (2/2 vs 1/1) produce identical results
    // even at i128::MAX earnings because ownership reduces before multiplying.
    let wholly_1_1 = evaluate_unconsolidated_subsidiaries(
        0,
        &[KernelSubsidiaryHolding {
            ownership_num: 1,
            ownership_den: 1,
            subsidiary_earnings: i128::MAX,
            dividends_received_by_parent: 0,
        }],
    )
    .unwrap();
    let wholly_2_2 = evaluate_unconsolidated_subsidiaries(
        0,
        &[KernelSubsidiaryHolding {
            ownership_num: 2,
            ownership_den: 2,
            subsidiary_earnings: i128::MAX,
            dividends_received_by_parent: 0,
        }],
    )
    .unwrap();
    assert_eq!(wholly_1_1, wholly_2_2);
    assert_eq!(
        wholly_2_2.full_consolidated_earnings,
        RationalI128 {
            num: i128::MAX,
            den: 1
        }
    );

    // Genuine overflow when reduced numerator exceeds i128::MAX.
    assert_eq!(
        evaluate_unconsolidated_subsidiaries(
            i128::MAX,
            &[KernelSubsidiaryHolding {
                ownership_num: 1,
                ownership_den: 1,
                subsidiary_earnings: 1,
                dividends_received_by_parent: 0,
            }]
        ),
        Err(SubsidiaryKernelError::Overflow)
    );
}

#[test]
fn income_bond_ledger_enforces_mkt_overall_coverage_and_cumulative_arrears() {
    // M-K-T 1930 (Ch. 16, p. 206, $ thousands): gross income 12_009, fixed
    // charges 4_230, adjustment interest 696 -> overall charges 4_926.
    let periods = [
        KernelIncomeBondPeriod {
            earnings_before_charges: 12_009,
            prior_fixed_charges: 4_230,
            discretionary_withholding: 0,
            scheduled_coupon: 696,
        },
        KernelIncomeBondPeriod {
            earnings_before_charges: 4_600,
            prior_fixed_charges: 4_230,
            discretionary_withholding: 200,
            scheduled_coupon: 696,
        },
        KernelIncomeBondPeriod {
            earnings_before_charges: 6_000,
            prior_fixed_charges: 4_230,
            discretionary_withholding: 0,
            scheduled_coupon: 696,
        },
    ];
    let sched = evaluate_income_bond_schedule(&periods, 0, true).unwrap();
    assert_eq!(sched.periods[0].interest_paid, 696);
    assert_eq!(sched.periods[0].ending_arrears, 0);
    assert!(!sched.periods[0].dividend_stopper_active);
    assert_eq!(
        sched.periods[0].senior_fixed_coverage,
        KernelCoverageOutcome::NonNegativeEarnings {
            earnings: 12_009,
            cumulative_charges: 4_230,
        }
    );
    assert_eq!(
        sched.periods[0].overall_coverage,
        KernelCoverageOutcome::NonNegativeEarnings {
            earnings: 12_009,
            cumulative_charges: 4_926,
        }
    );

    assert_eq!(sched.periods[1].distributable_income, 170);
    assert_eq!(sched.periods[1].interest_paid, 170);
    assert_eq!(sched.periods[1].ending_arrears, 526);
    assert!(sched.periods[1].dividend_stopper_active);

    assert_eq!(sched.periods[2].total_obligation, 1_222);
    assert_eq!(sched.periods[2].interest_paid, 1_222);
    assert_eq!(sched.periods[2].ending_arrears, 0);
    assert!(!sched.periods[2].dividend_stopper_active);

    assert_eq!(
        sched.initial_arrears + sched.total_scheduled_coupons,
        sched.total_interest_paid + sched.final_arrears
    );

    assert_eq!(
        evaluate_income_bond_schedule(&periods, 10, false),
        Err(IncomeBondKernelError::NonZeroInitialArrearsForNonCumulative)
    );
    let non_cum = evaluate_income_bond_schedule(&periods, 0, false).unwrap();
    assert_eq!(non_cum.final_arrears, 0);
    assert!(
        non_cum
            .periods
            .iter()
            .all(|p| p.ending_arrears == 0 && !p.dividend_stopper_active)
    );
    // Non-cumulative period 2 pays only its own scheduled coupon (696),
    // excluding period 1's missed 526 shortfall.
    assert_eq!(non_cum.periods[1].interest_paid, 170);
    assert_eq!(non_cum.periods[2].total_obligation, 696);
    assert_eq!(non_cum.periods[2].interest_paid, 696);
    assert_eq!(non_cum.total_interest_paid, 696 + 170 + 696);

    let too_many = vec![periods[0]; MAX_INCOME_BOND_PERIODS + 1];
    assert_eq!(
        evaluate_income_bond_schedule(&too_many, 0, true),
        Err(IncomeBondKernelError::TooManyPeriods)
    );
}

#[test]
fn income_bond_min_earnings_and_withholding_boundaries() {
    // i128::MIN earnings with non-zero withholding and oversized u128::MAX
    // withholding floor distributable income cleanly at zero without overflow.
    let extreme_withholding = [
        KernelIncomeBondPeriod {
            earnings_before_charges: i128::MIN,
            prior_fixed_charges: 0,
            discretionary_withholding: 1,
            scheduled_coupon: 1,
        },
        KernelIncomeBondPeriod {
            earnings_before_charges: 100,
            prior_fixed_charges: 20,
            discretionary_withholding: u128::MAX,
            scheduled_coupon: 10,
        },
    ];
    let extreme_sched = evaluate_income_bond_schedule(&extreme_withholding, 0, true).unwrap();
    assert_eq!(extreme_sched.periods[0].available_after_fixed, i128::MIN);
    assert_eq!(extreme_sched.periods[0].distributable_income, 0);
    assert_eq!(extreme_sched.periods[0].interest_paid, 0);
    assert_eq!(extreme_sched.periods[0].ending_arrears, 1);
    assert_eq!(extreme_sched.periods[1].distributable_income, 0);
    assert_eq!(extreme_sched.periods[1].ending_arrears, 11);

    // Genuine overflow when prior_fixed_charges + scheduled_coupon overflows u128.
    assert_eq!(
        evaluate_income_bond_schedule(
            &[KernelIncomeBondPeriod {
                earnings_before_charges: 100,
                prior_fixed_charges: u128::MAX,
                discretionary_withholding: 0,
                scheduled_coupon: 1,
            }],
            0,
            true
        ),
        Err(IncomeBondKernelError::Overflow)
    );
}

proptest! {
    #[test]
    fn greedy_dilution_matches_bruteforce_2n_global_minimum(
        basic_earnings in 0_i128..1_000_000_i128,
        basic_shares in 1_u128..1_000_000_u128,
        claims in proptest::collection::vec(
            (0_u128..100_000_u128, 1_u128..100_000_u128),
            0..=7
        )
    ) {
        let kernel_claims: Vec<KernelConvertibleClaim> = claims
            .iter()
            .map(|&(avoided_charge, incremental_shares)| KernelConvertibleClaim {
                avoided_charge,
                incremental_shares,
            })
            .collect();
        let greedy = evaluate_diluted_earning_power(basic_earnings, basic_shares, &kernel_claims)
            .unwrap();
        let greedy_e = greedy.diluted_earnings.unsigned_abs();
        let greedy_s = greedy.diluted_shares;

        let subset_count = 1_usize << kernel_claims.len();
        for mask in 0..subset_count {
            let mut sub_e = basic_earnings.unsigned_abs();
            let mut sub_s = basic_shares;
            for (bit, claim) in kernel_claims.iter().enumerate() {
                if (mask & (1 << bit)) != 0 {
                    sub_e += claim.avoided_charge;
                    sub_s += claim.incremental_shares;
                }
            }
            prop_assert_ne!(
                cmp_u128_ratio(greedy_e, greedy_s, sub_e, sub_s),
                RatioOrdering::Greater
            );
        }
    }

    #[test]
    fn waterfall_overall_coverage_is_monotone_for_all_non_negative_earnings(
        earnings in 0_i128..1_000_000_000_i128,
        charges in proptest::collection::vec(1_u128..1_000_000_u128, 1..=8),
    ) {
        let wf = evaluate_waterfall(earnings, &charges).unwrap();
        for pair in wf.tiers.windows(2) {
            let KernelCoverageOutcome::NonNegativeEarnings {
                earnings: e0,
                cumulative_charges: c0,
            } = pair[0].coverage
            else {
                prop_assert!(false, "expected NonNegativeEarnings");
                unreachable!();
            };
            let KernelCoverageOutcome::NonNegativeEarnings {
                earnings: e1,
                cumulative_charges: c1,
            } = pair[1].coverage
            else {
                prop_assert!(false, "expected NonNegativeEarnings");
                unreachable!();
            };
            prop_assert_ne!(cmp_u128_ratio(e1, c1, e0, c0), RatioOrdering::Greater);
        }
    }

    #[test]
    fn antidilution_ratchet_always_dominates_weighted_average(
        c_num in 1_u128..10_000_u128,
        c_den in 1_u128..1_000_u128,
        p_num in 0_u128..10_000_u128,
        p_den in 1_u128..1_000_u128,
        existing_shares in 1_u128..100_000_u128,
        new_shares in 0_u128..100_000_u128,
    ) {
        let c = RationalU128 { num: c_num, den: c_den };
        let p = RationalU128 { num: p_num, den: p_den };
        let wa = adjust_conversion_price(
            AntiDilutionClause::WeightedAverage,
            c,
            existing_shares,
            new_shares,
            p,
        ).unwrap();
        let fr = adjust_conversion_price(
            AntiDilutionClause::FullRatchet,
            c,
            existing_shares,
            new_shares,
            p,
        ).unwrap();
        prop_assert_ne!(cmp_u128_ratio(fr.num, fr.den, wa.num, wa.den), RatioOrdering::Greater);
        prop_assert_ne!(cmp_u128_ratio(wa.num, wa.den, c.num, c.den), RatioOrdering::Greater);
    }

    #[test]
    fn pyramid_coverage_never_improves_up_the_chain(
        op_income in 0_i128..1_000_000_i128,
        op_charge in 1_u128..100_000_u128,
        holdings in proptest::collection::vec((1_u128..=10_u128, 0_u128..10_000_u128), 1..=4),
    ) {
        let mut tiers = vec![KernelPyramidTierInput {
            ownership_num: 1,
            ownership_den: 1,
            fixed_charges: op_charge,
        }];
        for (own_num, charge) in holdings {
            tiers.push(KernelPyramidTierInput {
                ownership_num: own_num,
                ownership_den: 10,
                fixed_charges: charge,
            });
        }
        let pyramid = evaluate_corporate_pyramid(op_income, &tiers).unwrap();
        for pair in pyramid.tiers.windows(2) {
            prop_assert_ne!(
                cmp_u128_ratio(
                    pair[1].overall_earnings_num.unsigned_abs(),
                    pair[1].overall_charges_num,
                    pair[0].overall_earnings_num.unsigned_abs(),
                    pair[0].overall_charges_num,
                ),
                RatioOrdering::Greater
            );
            prop_assert_ne!(
                cmp_u128_ratio(
                    pair[1].cumulative_equity_num,
                    pair[1].cumulative_equity_den,
                    pair[0].cumulative_equity_num,
                    pair[0].cumulative_equity_den,
                ),
                RatioOrdering::Greater
            );
        }
    }

    #[test]
    fn clean_surplus_telescoping_and_l1_linf_bound(
        start_eq in -1_000_000_i128..1_000_000_i128,
        steps in proptest::collection::vec(
            (-100_000_i128..100_000_i128, -50_000_i128..50_000_i128, -20_000_i128..20_000_i128, -10_000_i128..10_000_i128, -10_000_i128..10_000_i128),
            1..=12
        ),
    ) {
        let mut eq = start_eq;
        let mut periods = Vec::with_capacity(steps.len());
        for (ni, owner, oci, reclass, corr) in steps {
            let end_eq = eq + ni + owner + oci + reclass + corr;
            periods.push(KernelCleanSurplusPeriod {
                beginning_equity: eq,
                ending_equity: end_eq,
                net_income: ni,
                owner_transactions: owner,
                other_comprehensive_income: oci,
                reclassifications: reclass,
                corrections: corr,
            });
            eq = end_eq;
        }
        let s = evaluate_clean_surplus(&periods).unwrap();
        prop_assert_eq!(s.actual_equity_change, eq - start_eq);
        prop_assert_eq!(
            s.bypass_surplus_discrepancy,
            s.cumulative_other_comprehensive_income
                + s.cumulative_reclassifications
                + s.cumulative_corrections
        );
        prop_assert_eq!(
            s.balance_sheet_adjusted_earnings,
            s.cumulative_reported_net_income + s.bypass_surplus_discrepancy
        );
        prop_assert!(
            s.bypass_surplus_discrepancy.unsigned_abs()
                <= (periods.len() as u128) * s.max_abs_period_bypass
        );
    }

    #[test]
    fn subsidiary_abandonable_cap_brackets_full_consolidation(
        parent in -100_000_i128..100_000_i128,
        raw in proptest::collection::vec(
            (1_u128..=10_u128, 1_u128..=10_u128, -50_000_i128..50_000_i128, 0_u128..20_000_u128),
            0..=6
        ),
    ) {
        let holdings: Vec<KernelSubsidiaryHolding> = raw
            .into_iter()
            .map(|(a, b, earn, div)| {
                let (num, den) = if a <= b { (a, b) } else { (b, a) };
                KernelSubsidiaryHolding {
                    ownership_num: num,
                    ownership_den: den,
                    subsidiary_earnings: earn,
                    dividends_received_by_parent: div,
                }
            })
            .collect();
        let rec = evaluate_unconsolidated_subsidiaries(parent, &holdings).unwrap();
        let lhs = rec.full_consolidated_earnings.num
            * i128::try_from(rec.abandonable_loss_capped_earnings.den).unwrap();
        let rhs = rec.abandonable_loss_capped_earnings.num
            * i128::try_from(rec.full_consolidated_earnings.den).unwrap();
        prop_assert!(lhs <= rhs);
        if holdings.iter().all(|h| h.subsidiary_earnings >= 0) {
            prop_assert_eq!(lhs, rhs);
        }
    }

    #[test]
    fn income_bond_cumulative_arrearage_conserves_every_cent(
        initial_arrears in 0_u128..10_000_u128,
        raw in proptest::collection::vec(
            (-50_000_i128..100_000_i128, 1_u128..20_000_u128, 0_u128..5_000_u128, 1_u128..10_000_u128),
            1..=10
        ),
    ) {
        let periods: Vec<KernelIncomeBondPeriod> = raw
            .into_iter()
            .map(|(ebit, fixed, hold, coupon)| KernelIncomeBondPeriod {
                earnings_before_charges: ebit,
                prior_fixed_charges: fixed,
                discretionary_withholding: hold,
                scheduled_coupon: coupon,
            })
            .collect();
        let sched = evaluate_income_bond_schedule(&periods, initial_arrears, true).unwrap();
        prop_assert_eq!(
            sched.initial_arrears + sched.total_scheduled_coupons,
            sched.total_interest_paid + sched.final_arrears
        );
        for eval in &sched.periods {
            prop_assert_eq!(eval.dividend_stopper_active, eval.ending_arrears > 0);
            if let (
                KernelCoverageOutcome::NonNegativeEarnings {
                    earnings: es,
                    cumulative_charges: cs,
                },
                KernelCoverageOutcome::NonNegativeEarnings {
                    earnings: eo,
                    cumulative_charges: co,
                },
            ) = (eval.senior_fixed_coverage, eval.overall_coverage)
            {
                prop_assert_ne!(cmp_u128_ratio(eo, co, es, cs), RatioOrdering::Greater);
            }
        }
    }

    #[test]
    fn participating_westinghouse_dominance_and_conservation(
        pref_shares in 1_u128..500_u128,
        comm_shares in 1_u128..500_u128,
        catchup in 0_u128..500_u128,
        extra_prior in 0_u128..500_u128,
        ratio_den in 1_u128..10_u128,
        extra_num in 0_u128..10_u128,
        pool in 0_u128..500_000_u128,
    ) {
        let terms = KernelParticipatingTerms {
            preferred_shares: pref_shares,
            common_shares: comm_shares,
            prior_dividend_per_preferred: catchup + extra_prior,
            common_catchup_per_share: catchup,
            participation_ratio_num: ratio_den + extra_num,
            participation_ratio_den: ratio_den,
            extra_cap_per_preferred: None,
        };
        let alloc = evaluate_participating_allocation(terms, pool).unwrap();
        // Exact rational conservation: total_pref + total_comm == pool.
        let lhs = alloc.total_preferred_payout.num * alloc.total_common_payout.den
            + alloc.total_common_payout.num * alloc.total_preferred_payout.den;
        let rhs = pool * alloc.total_preferred_payout.den * alloc.total_common_payout.den;
        prop_assert_eq!(lhs, rhs);
        // Westinghouse dominance: preferred_per_share >= common_per_share.
        prop_assert_ne!(
            cmp_u128_ratio(
                alloc.preferred_per_share.num,
                alloc.preferred_per_share.den,
                alloc.common_per_share.num,
                alloc.common_per_share.den,
            ),
            RatioOrdering::Less,
        );
    }

    #[test]
    fn participating_cap_and_pool_monotonicity(
        pref_shares in 1_u128..200_u128,
        comm_shares in 1_u128..200_u128,
        prior in 0_u128..300_u128,
        catchup in 0_u128..300_u128,
        ratio_num in 1_u128..6_u128,
        ratio_den in 1_u128..6_u128,
        cap1 in 0_u128..300_u128,
        cap_delta in 0_u128..300_u128,
        pool1 in 0_u128..200_000_u128,
        pool_delta in 0_u128..200_000_u128,
    ) {
        let base = KernelParticipatingTerms {
            preferred_shares: pref_shares,
            common_shares: comm_shares,
            prior_dividend_per_preferred: prior,
            common_catchup_per_share: catchup,
            participation_ratio_num: ratio_num,
            participation_ratio_den: ratio_den,
            extra_cap_per_preferred: Some(cap1),
        };
        let t_cap2 = KernelParticipatingTerms {
            extra_cap_per_preferred: Some(cap1 + cap_delta),
            ..base
        };
        let t_unlim = KernelParticipatingTerms {
            extra_cap_per_preferred: None,
            ..base
        };
        let a1 = evaluate_participating_allocation(base, pool1).unwrap();
        let a2 = evaluate_participating_allocation(t_cap2, pool1).unwrap();
        let au = evaluate_participating_allocation(t_unlim, pool1).unwrap();
        prop_assert_ne!(
            cmp_u128_ratio(
                a2.total_preferred_payout.num,
                a2.total_preferred_payout.den,
                a1.total_preferred_payout.num,
                a1.total_preferred_payout.den,
            ),
            RatioOrdering::Less,
        );
        prop_assert_ne!(
            cmp_u128_ratio(
                au.total_preferred_payout.num,
                au.total_preferred_payout.den,
                a2.total_preferred_payout.num,
                a2.total_preferred_payout.den,
            ),
            RatioOrdering::Less,
        );
        // Pool monotonicity for both classes.
        let b2 = evaluate_participating_allocation(base, pool1 + pool_delta).unwrap();
        prop_assert_ne!(
            cmp_u128_ratio(
                b2.total_preferred_payout.num,
                b2.total_preferred_payout.den,
                a1.total_preferred_payout.num,
                a1.total_preferred_payout.den,
            ),
            RatioOrdering::Less,
        );
        prop_assert_ne!(
            cmp_u128_ratio(
                b2.total_common_payout.num,
                b2.total_common_payout.den,
                a1.total_common_payout.num,
                a1.total_common_payout.den,
            ),
            RatioOrdering::Less,
        );
    }

    #[test]
    fn covenant_dividend_ceiling_is_sound_and_one_unit_sharp(
        cash in 0_u128..50_000_u128,
        extra_ca in 0_u128..50_000_u128,
        cl in 0_u128..40_000_u128,
        extra_tl in 0_u128..60_000_u128,
        fd in 0_u128..60_000_u128,
        ebit in -10_000_i128..50_000_i128,
        interest in 0_u128..10_000_u128,
        cr_num in 1_u128..400_u128,
        nca_num in 1_u128..300_u128,
        catl_num in 1_u128..200_u128,
    ) {
        let bs = KernelCovenantBalanceSheet {
            cash_assets: cash,
            current_assets: cash + extra_ca,
            current_liabilities: cl,
            total_liabilities: cl + extra_tl,
            funded_debt: fd,
            earnings_before_charges: ebit,
            total_interest_charges: interest,
        };
        let clauses = [
            KernelCovenantClause {
                kind: KernelCovenantKind::CurrentRatioMinimum,
                remedy: KernelCovenantRemedy::DividendStopper,
                min_num: cr_num,
                min_den: 100,
            },
            KernelCovenantClause {
                kind: KernelCovenantKind::NetCurrentAssetsToFundedDebt,
                remedy: KernelCovenantRemedy::EventOfDefault,
                min_num: nca_num,
                min_den: 100,
            },
            KernelCovenantClause {
                kind: KernelCovenantKind::CurrentAssetsToTotalLiabilities,
                remedy: KernelCovenantRemedy::DividendStopper,
                min_num: catl_num,
                min_den: 100,
            },
        ];
        let audit = evaluate_indenture_covenants(bs, &clauses).unwrap();
        prop_assert!(audit.max_compliant_dividend <= bs.cash_assets);
        if audit.dividend_blocked {
            prop_assert_eq!(audit.max_compliant_dividend, 0);
        } else {
            // Paying max_compliant_dividend preserves compliance with every dividend-gating clause.
            let d = audit.max_compliant_dividend;
            let after_d = KernelCovenantBalanceSheet {
                cash_assets: bs.cash_assets - d,
                current_assets: bs.current_assets - d,
                ..bs
            };
            let post_d = evaluate_indenture_covenants(after_d, &clauses).unwrap();
            prop_assert!(!post_d.dividend_blocked);
            // Sharpness: if d < cash_assets, paying d + 1 strictly breaches at least one clause.
            if d < bs.cash_assets {
                let after_d1 = KernelCovenantBalanceSheet {
                    cash_assets: bs.cash_assets - (d + 1),
                    current_assets: bs.current_assets - (d + 1),
                    ..bs
                };
                let post_d1 = evaluate_indenture_covenants(after_d1, &clauses).unwrap();
                prop_assert!(post_d1.dividend_blocked);
            }
        }
    }

    #[test]
    fn multi_year_coverage_mediant_pro_forma_and_mos_identities(
        raw in proptest::collection::vec((0_i128..100_000_i128, 1_u128..20_000_u128), 1..=10),
        extra_current in 0_u128..20_000_u128,
    ) {
        let periods: Vec<KernelCoveragePeriod> = raw
            .into_iter()
            .map(|(e, c)| KernelCoveragePeriod {
                earnings_before_charges: e,
                fixed_charges: c,
            })
            .collect();
        let max_hist_charge = periods.iter().map(|p| p.fixed_charges).max().unwrap();
        let current_charges = max_hist_charge + extra_current;
        let audit = evaluate_multi_year_coverage(&periods, current_charges).unwrap();

        prop_assert_eq!(audit.deficit_period_count, 0);
        if let (
            KernelCoverageOutcome::NonNegativeEarnings { earnings: e_min, cumulative_charges: c_min },
            KernelCoverageOutcome::NonNegativeEarnings { earnings: e_avg, cumulative_charges: c_avg },
            KernelCoverageOutcome::NonNegativeEarnings { earnings: e_max, cumulative_charges: c_max },
            KernelCoverageOutcome::NonNegativeEarnings { earnings: e_pf_avg, cumulative_charges: c_pf_avg },
            KernelCoverageOutcome::NonNegativeEarnings { earnings: e_pf_min, cumulative_charges: c_pf_min },
        ) = (
            audit.historical_min_year_coverage,
            audit.historical_average_coverage,
            audit.historical_max_year_coverage,
            audit.pro_forma_average_coverage,
            audit.pro_forma_min_year_coverage,
        ) {
            // min <= avg <= max
            prop_assert_ne!(cmp_u128_ratio(e_avg, c_avg, e_min, c_min), RatioOrdering::Less);
            prop_assert_ne!(cmp_u128_ratio(e_max, c_max, e_avg, c_avg), RatioOrdering::Less);
            // pro_forma <= historical under debt growth
            prop_assert_ne!(cmp_u128_ratio(e_avg, c_avg, e_pf_avg, c_pf_avg), RatioOrdering::Less);
            prop_assert_ne!(cmp_u128_ratio(e_min, c_min, e_pf_min, c_pf_min), RatioOrdering::Less);
            // Margin of safety identity: MoS + C / E == 1 when E > 0
            if e_avg > 0 {
                if let KernelMarginOfSafety::PositiveEarnings(mos) = audit.historical_margin_of_safety {
                    let e_i = i128::try_from(e_avg).unwrap();
                    let c_i = i128::try_from(c_avg).unwrap();
                    let den_i = i128::try_from(mos.den).unwrap();
                    prop_assert_eq!(mos.num * e_i + c_i * den_i, e_i * den_i);
                } else {
                    prop_assert!(false, "expected PositiveEarnings MoS");
                }
            }
        } else {
            prop_assert!(false, "expected NonNegativeEarnings outcomes");
        }
    }
}

#[test]
fn participating_westinghouse_white_rock_and_bayuk_cigars() {
    // Westinghouse Electric (Ch. 23, p. 304): $3.50 prior, $3.50 catchup, 1:1 unlimited.
    let westinghouse = KernelParticipatingTerms {
        preferred_shares: 100,
        common_shares: 300,
        prior_dividend_per_preferred: 350,
        common_catchup_per_share: 350,
        participation_ratio_num: 1,
        participation_ratio_den: 1,
        extra_cap_per_preferred: None,
    };
    // Lean year: pool = 30_000 (< 35_000 prior) -> preferred gets $3.00, common gets $0.
    let lean = evaluate_participating_allocation(westinghouse, 30_000).unwrap();
    assert_eq!(lean.preferred_per_share, RationalU128 { num: 300, den: 1 });
    assert_eq!(lean.common_per_share, RationalU128 { num: 0, den: 1 });
    assert!(!lean.cap_binding);

    // Boom year: pool = 200_000 -> 35_000 prior + 105_000 catchup + 60_000 split 1:3 -> both $5.00.
    let boom = evaluate_participating_allocation(westinghouse, 200_000).unwrap();
    assert_eq!(boom.preferred_per_share, RationalU128 { num: 500, den: 1 });
    assert_eq!(boom.common_per_share, RationalU128 { num: 500, den: 1 });

    // Bayuk Cigars (Ch. 23, p. 303): $7 prior, $0 catchup, +$1 max cap.
    let bayuk = KernelParticipatingTerms {
        preferred_shares: 100,
        common_shares: 100,
        prior_dividend_per_preferred: 700,
        common_catchup_per_share: 0,
        participation_ratio_num: 1,
        participation_ratio_den: 1,
        extra_cap_per_preferred: Some(100),
    };
    let capped = evaluate_participating_allocation(bayuk, 110_000).unwrap();
    assert!(capped.cap_binding);
    assert_eq!(
        capped.preferred_per_share,
        RationalU128 { num: 800, den: 1 }
    );
    assert_eq!(capped.common_per_share, RationalU128 { num: 300, den: 1 });

    assert_eq!(
        evaluate_participating_allocation(
            KernelParticipatingTerms {
                preferred_shares: 0,
                ..westinghouse
            },
            100,
        ),
        Err(ParticipatingKernelError::ZeroPreferredShares)
    );
    assert_eq!(
        evaluate_participating_allocation(
            KernelParticipatingTerms {
                common_shares: 0,
                ..westinghouse
            },
            100,
        ),
        Err(ParticipatingKernelError::ZeroCommonShares)
    );
    assert_eq!(
        evaluate_participating_allocation(
            KernelParticipatingTerms {
                participation_ratio_den: 0,
                ..westinghouse
            },
            100,
        ),
        Err(ParticipatingKernelError::ZeroParticipationWeight)
    );
}

#[test]
fn covenants_us_radiator_and_fairbanks_morse_cases() {
    // U.S. Radiator 5s (Ch. 19, p. 246): NCA $2,735,000 vs 150% of $2,518,000 bonds -> default.
    let us_rad = KernelCovenantBalanceSheet {
        cash_assets: 500_000,
        current_assets: 3_000_000,
        current_liabilities: 265_000,
        total_liabilities: 2_783_000,
        funded_debt: 2_518_000,
        earnings_before_charges: 100_000,
        total_interest_charges: 125_900,
    };
    let rad_clauses = [KernelCovenantClause {
        kind: KernelCovenantKind::NetCurrentAssetsToFundedDebt,
        remedy: KernelCovenantRemedy::EventOfDefault,
        min_num: 3,
        min_den: 2,
    }];
    let rad_audit = evaluate_indenture_covenants(us_rad, &rad_clauses).unwrap();
    assert_eq!(rad_audit.breached_clause_count, 1);
    assert!(rad_audit.event_of_default);
    assert!(rad_audit.dividend_blocked);
    assert_eq!(rad_audit.max_compliant_dividend, 0);

    // Fairbanks Morse Debenture 4s (Ch. 19, p. 245): CA >= 110% TL and CA >= 200% CL;
    // plus New York Edison 1.75x earnings test for new debt issuance.
    let fm = KernelCovenantBalanceSheet {
        cash_assets: 4_000_000,
        current_assets: 12_000_000,
        current_liabilities: 5_000_000,
        total_liabilities: 10_000_000,
        funded_debt: 5_000_000,
        earnings_before_charges: 300_000,
        total_interest_charges: 200_000,
    };
    let fm_clauses = [
        KernelCovenantClause {
            kind: KernelCovenantKind::CurrentAssetsToTotalLiabilities,
            remedy: KernelCovenantRemedy::DividendStopper,
            min_num: 11,
            min_den: 10,
        },
        KernelCovenantClause {
            kind: KernelCovenantKind::CurrentRatioMinimum,
            remedy: KernelCovenantRemedy::DividendStopper,
            min_num: 2,
            min_den: 1,
        },
        KernelCovenantClause {
            kind: KernelCovenantKind::EarningsCoverageMinimum,
            remedy: KernelCovenantRemedy::NewDebtIssuanceBar,
            min_num: 7,
            min_den: 4,
        },
    ];
    let fm_audit = evaluate_indenture_covenants(fm, &fm_clauses).unwrap();
    assert_eq!(fm_audit.breached_clause_count, 1);
    assert!(!fm_audit.dividend_blocked);
    assert!(!fm_audit.event_of_default);
    assert!(fm_audit.new_debt_barred);
    // CA = 12M, 110% of TL(10M) = 11M -> slack 1M; 200% of CL(5M) = 10M -> slack 2M; min = 1M.
    assert_eq!(fm_audit.max_compliant_dividend, 1_000_000);
    assert_eq!(
        max_slack_preserving_ratio(12_000_000, 10_000_000, 11, 10),
        1_000_000
    );

    // Rejections
    assert_eq!(
        evaluate_indenture_covenants(fm, &[]),
        Err(CovenantKernelError::EmptyClauses)
    );
    assert_eq!(
        evaluate_indenture_covenants(fm, &[fm_clauses[0]; MAX_COVENANT_CLAUSES + 1]),
        Err(CovenantKernelError::TooManyClauses)
    );
    assert_eq!(
        evaluate_indenture_covenants(
            KernelCovenantBalanceSheet {
                cash_assets: 13_000_000,
                ..fm
            },
            &fm_clauses,
        ),
        Err(CovenantKernelError::CashExceedsCurrentAssets)
    );
    assert_eq!(
        evaluate_indenture_covenants(
            KernelCovenantBalanceSheet {
                current_liabilities: 11_000_000,
                ..fm
            },
            &fm_clauses,
        ),
        Err(CovenantKernelError::CurrentLiabilitiesExceedTotal)
    );
    assert_eq!(
        evaluate_indenture_covenants(
            fm,
            &[KernelCovenantClause {
                min_den: 0,
                ..fm_clauses[0]
            }],
        ),
        Err(CovenantKernelError::ZeroDenominator(0))
    );
}

#[test]
fn bond_coverage_pro_forma_and_deficit_edge_cases() {
    let periods = [
        KernelCoveragePeriod {
            earnings_before_charges: 400,
            fixed_charges: 100,
        },
        KernelCoveragePeriod {
            earnings_before_charges: 300,
            fixed_charges: 100,
        },
        KernelCoveragePeriod {
            earnings_before_charges: -50,
            fixed_charges: 150,
        },
    ];
    let audit = evaluate_multi_year_coverage(&periods, 200).unwrap();
    assert_eq!(audit.period_count, 3);
    assert_eq!(audit.total_earnings, 650);
    assert_eq!(audit.total_historical_charges, 350);
    assert_eq!(audit.total_pro_forma_charges, 600);
    assert_eq!(audit.deficit_period_count, 1);
    assert_eq!(audit.min_earnings, -50);
    assert_eq!(audit.min_earnings_period_index, 2);
    assert_eq!(audit.historical_min_year_index, 2);
    assert_eq!(audit.historical_max_year_index, 0);
    assert!(matches!(
        audit.historical_min_year_coverage,
        KernelCoverageOutcome::OperatingDeficit { shortfall: 200, .. }
    ));
    assert_eq!(
        audit.historical_margin_of_safety,
        KernelMarginOfSafety::PositiveEarnings(RationalI128 { num: 6, den: 13 })
    );
    assert_eq!(
        audit.pro_forma_margin_of_safety,
        KernelMarginOfSafety::PositiveEarnings(RationalI128 { num: 1, den: 13 })
    );
    assert_eq!(
        compute_margin_of_safety(0, 100).unwrap(),
        KernelMarginOfSafety::NonPositiveEarnings {
            earnings: 0,
            charges: 100
        }
    );
    assert!(coverage_outcome_lt(
        KernelCoverageOutcome::OperatingDeficit {
            earnings: -50,
            cumulative_charges: 100,
            shortfall: 150,
        },
        KernelCoverageOutcome::NonNegativeEarnings {
            earnings: 0,
            cumulative_charges: 100,
        }
    ));
    assert_eq!(
        evaluate_multi_year_coverage(&[], 100),
        Err(BondCoverageKernelError::EmptyPeriods)
    );
    assert_eq!(
        evaluate_multi_year_coverage(&[periods[0]; MAX_COVERAGE_PERIODS + 1], 100),
        Err(BondCoverageKernelError::TooManyPeriods)
    );
}

#[test]
fn participating_boundary_cancellation_and_binding_cap_without_overflow() {
    // Equivalent unreduced u128::MAX / u128::MAX ratio equals 1/1.
    let unreduced = KernelParticipatingTerms {
        preferred_shares: 1,
        common_shares: 1,
        prior_dividend_per_preferred: 0,
        common_catchup_per_share: 0,
        participation_ratio_num: u128::MAX,
        participation_ratio_den: u128::MAX,
        extra_cap_per_preferred: None,
    };
    let reduced = KernelParticipatingTerms {
        participation_ratio_num: 1,
        participation_ratio_den: 1,
        ..unreduced
    };
    let a_unred = evaluate_participating_allocation(unreduced, 2).unwrap();
    let a_red = evaluate_participating_allocation(reduced, 2).unwrap();
    assert_eq!(a_unred, a_red);
    assert_eq!(
        a_unred.total_preferred_payout,
        RationalU128 { num: 1, den: 1 }
    );
    assert_eq!(a_unred.total_common_payout, RationalU128 { num: 1, den: 1 });

    // Zero surplus skips weight arithmetic even with extreme coprime weights.
    let zero_surplus = KernelParticipatingTerms {
        preferred_shares: 1_u128 << 100,
        common_shares: (1_u128 << 100) + 1,
        prior_dividend_per_preferred: 1,
        common_catchup_per_share: 1,
        participation_ratio_num: u128::MAX,
        participation_ratio_den: u128::MAX - 1,
        extra_cap_per_preferred: None,
    };
    let no_surp = evaluate_participating_allocation(zero_surplus, 1_u128 << 100).unwrap();
    assert_eq!(no_surp.surplus_pool, 0);
    assert_eq!(
        no_surp.total_preferred_payout,
        RationalU128 {
            num: 1_u128 << 100,
            den: 1
        }
    );
    assert_eq!(no_surp.total_common_payout, RationalU128 { num: 0, den: 1 });

    // Binding cap succeeds via 256-bit comparison even when uncapped numerator = 2^128.
    let capped_large = KernelParticipatingTerms {
        preferred_shares: 1,
        common_shares: 1,
        prior_dividend_per_preferred: 0,
        common_catchup_per_share: 0,
        participation_ratio_num: 2,
        participation_ratio_den: 1,
        extra_cap_per_preferred: Some(1),
    };
    let capped = evaluate_participating_allocation(capped_large, 1_u128 << 127).unwrap();
    assert!(capped.cap_binding);
    assert_eq!(
        capped.total_preferred_payout,
        RationalU128 { num: 1, den: 1 }
    );
    assert_eq!(
        capped.total_common_payout,
        RationalU128 {
            num: (1_u128 << 127) - 1,
            den: 1
        }
    );

    // Public rational helpers reduce incoming unreduced fractions before multiplying.
    let three_thirds = RationalU128 { num: 3, den: 3 };
    let one_one = RationalU128 { num: 1, den: 1 };
    assert_eq!(
        add_u128_and_rational(1_u128 << 127, three_thirds).unwrap(),
        add_u128_and_rational(1_u128 << 127, one_one).unwrap()
    );
    assert_eq!(
        div_rational_by_u128(three_thirds, 1_u128 << 127).unwrap(),
        div_rational_by_u128(one_one, 1_u128 << 127).unwrap()
    );
}

#[test]
fn margin_of_safety_reduces_before_subtraction_and_detects_true_overflow() {
    // earnings = 2^125, charges = 6 * 2^125 -> reduced margin = -5/1.
    let e = 1_i128 << 125;
    let c = 6_u128 * (1_u128 << 125);
    assert_eq!(
        compute_margin_of_safety(e, c).unwrap(),
        KernelMarginOfSafety::PositiveEarnings(RationalI128 { num: -5, den: 1 })
    );
    let audit = evaluate_multi_year_coverage(
        &[KernelCoveragePeriod {
            earnings_before_charges: e,
            fixed_charges: c,
        }],
        c,
    )
    .unwrap();
    assert_eq!(
        audit.historical_margin_of_safety,
        KernelMarginOfSafety::PositiveEarnings(RationalI128 { num: -5, den: 1 })
    );

    // Genuinely unrepresentable exact reduced numerator: -(u128::MAX - 1) < i128::MIN.
    assert_eq!(
        compute_margin_of_safety(1, u128::MAX),
        Err(BondCoverageKernelError::Overflow)
    );
}

#[test]
fn covenants_zero_bases_and_exact_threshold_equality() {
    // Zero liability and interest bases with non-negative earnings satisfy every clause.
    let debt_free = KernelCovenantBalanceSheet {
        cash_assets: 1_000,
        current_assets: 2_000,
        current_liabilities: 0,
        total_liabilities: 0,
        funded_debt: 0,
        earnings_before_charges: 0,
        total_interest_charges: 0,
    };
    let all_kinds = [
        KernelCovenantClause {
            kind: KernelCovenantKind::CurrentRatioMinimum,
            remedy: KernelCovenantRemedy::DividendStopper,
            min_num: 2,
            min_den: 1,
        },
        KernelCovenantClause {
            kind: KernelCovenantKind::NetCurrentAssetsToFundedDebt,
            remedy: KernelCovenantRemedy::EventOfDefault,
            min_num: 3,
            min_den: 2,
        },
        KernelCovenantClause {
            kind: KernelCovenantKind::CurrentAssetsToTotalLiabilities,
            remedy: KernelCovenantRemedy::DividendStopper,
            min_num: 11,
            min_den: 10,
        },
        KernelCovenantClause {
            kind: KernelCovenantKind::EarningsCoverageMinimum,
            remedy: KernelCovenantRemedy::NewDebtIssuanceBar,
            min_num: 2,
            min_den: 1,
        },
    ];
    let ok = evaluate_indenture_covenants(debt_free, &all_kinds).unwrap();
    assert_eq!(ok.breached_clause_count, 0);
    assert!(!ok.dividend_blocked);
    assert!(!ok.event_of_default);
    assert!(!ok.new_debt_barred);
    assert_eq!(ok.max_compliant_dividend, 1_000);

    // Negative earnings still breach EarningsCoverageMinimum even with zero interest.
    let neg_earn = KernelCovenantBalanceSheet {
        earnings_before_charges: -1,
        ..debt_free
    };
    let neg_audit = evaluate_indenture_covenants(neg_earn, &all_kinds).unwrap();
    assert_eq!(neg_audit.breached_clause_count, 1);
    assert!(neg_audit.new_debt_barred);
    assert!(!neg_audit.dividend_blocked);

    // Exact threshold equality: CA = 2 * CL -> satisfied, but zero dividend headroom.
    let exact_edge = KernelCovenantBalanceSheet {
        cash_assets: 500,
        current_assets: 1_000,
        current_liabilities: 500,
        total_liabilities: 500,
        funded_debt: 0,
        earnings_before_charges: 200,
        total_interest_charges: 100,
    };
    let edge_audit = evaluate_indenture_covenants(exact_edge, &all_kinds).unwrap();
    assert_eq!(edge_audit.breached_clause_count, 0);
    assert!(!edge_audit.dividend_blocked);
    assert_eq!(edge_audit.max_compliant_dividend, 0);
}

#[test]
fn reserve_smoothing_wilson_and_swift_examples() {
    use crate::reserve_smoothing::{KernelReservePeriod, evaluate_reserve_smoothing};

    // Wilson & Co. (Ch. 32, p. 428): $750k reserve appropriated from surplus,
    // then released into income, permanently overstating cumulative reported
    // earnings by $750k while ending_reserve == opening_reserve.
    let wilson = [
        KernelReservePeriod {
            reported_earnings: 1_000_000,
            income_provision: 0,
            surplus_appropriation: 750_000,
            loss_charged_to_reserve: 0,
            income_release: 0,
            surplus_release: 0,
        },
        KernelReservePeriod {
            reported_earnings: 1_750_000,
            income_provision: 0,
            surplus_appropriation: 0,
            loss_charged_to_reserve: 0,
            income_release: 750_000,
            surplus_release: 0,
        },
    ];
    let w_audit = evaluate_reserve_smoothing(0, &wilson).unwrap();
    assert_eq!(w_audit.opening_reserve, 0);
    assert_eq!(w_audit.ending_reserve, 0);
    assert_eq!(w_audit.net_reserve_change, 0);
    assert_eq!(w_audit.net_surplus_pipeline, 750_000);
    assert_eq!(w_audit.cumulative_earnings_distortion, 750_000);
    assert_eq!(w_audit.total_reported_earnings, 2_750_000);
    assert_eq!(w_audit.total_true_economic_earnings, 2_000_000);
    assert_eq!(w_audit.max_abs_period_distortion, 750_000);
    assert_eq!(w_audit.max_abs_period_distortion_index, 1);

    // Swift & Co. (Ch. 32, p. 428): $16.767M provisioned from income in
    // 1933-1935, then $11M released directly to surplus in 1938 and $5.767M
    // released to surplus, permanently understating cumulative reported
    // earnings by the full surplus release.
    let swift = [
        KernelReservePeriod {
            reported_earnings: 20_000_000,
            income_provision: 16_767_000,
            surplus_appropriation: 0,
            loss_charged_to_reserve: 0,
            income_release: 0,
            surplus_release: 0,
        },
        KernelReservePeriod {
            reported_earnings: 5_000_000,
            income_provision: 0,
            surplus_appropriation: 0,
            loss_charged_to_reserve: 0,
            income_release: 0,
            surplus_release: 11_000_000,
        },
    ];
    let s_audit = evaluate_reserve_smoothing(0, &swift).unwrap();
    assert_eq!(s_audit.ending_reserve, 5_767_000);
    assert_eq!(s_audit.net_surplus_pipeline, -11_000_000);
    assert_eq!(s_audit.cumulative_earnings_distortion, -16_767_000);
    assert_eq!(
        s_audit.cumulative_earnings_distortion,
        s_audit.net_surplus_pipeline - s_audit.net_reserve_change
    );
}

#[test]
fn reserve_smoothing_pure_cycle_and_overflow_boundaries() {
    use crate::reserve_smoothing::{
        KernelReservePeriod, ReserveSmoothingKernelError, evaluate_reserve_smoothing,
    };

    // Pure income-account smoothing cycle returning to opening reserve has
    // identically zero cumulative distortion.
    let pure_cycle = [
        KernelReservePeriod {
            reported_earnings: 500,
            income_provision: 200,
            surplus_appropriation: 0,
            loss_charged_to_reserve: 0,
            income_release: 0,
            surplus_release: 0,
        },
        KernelReservePeriod {
            reported_earnings: 450,
            income_provision: 0,
            surplus_appropriation: 0,
            loss_charged_to_reserve: 150,
            income_release: 50,
            surplus_release: 0,
        },
    ];
    let p_audit = evaluate_reserve_smoothing(100, &pure_cycle).unwrap();
    assert_eq!(p_audit.ending_reserve, 100);
    assert_eq!(p_audit.cumulative_earnings_distortion, 0);
    assert_eq!(
        p_audit.total_reported_earnings,
        p_audit.total_true_economic_earnings
    );

    // Overdrawing reserve fails closed with exact period index.
    let bad = [KernelReservePeriod {
        reported_earnings: 0,
        income_provision: 10,
        surplus_appropriation: 0,
        loss_charged_to_reserve: 50,
        income_release: 0,
        surplus_release: 0,
    }];
    assert_eq!(
        evaluate_reserve_smoothing(20, &bad),
        Err(ReserveSmoothingKernelError::NegativeReserveBalance(0))
    );

    // Large offsetting inflows/outflows near u128::MAX avoid false intermediate overflow.
    let big = [KernelReservePeriod {
        reported_earnings: 10,
        income_provision: u128::MAX - 5,
        surplus_appropriation: 0,
        loss_charged_to_reserve: u128::MAX - 5,
        income_release: 0,
        surplus_release: 0,
    }];
    let b_audit = evaluate_reserve_smoothing(100, &big).unwrap();
    assert_eq!(b_audit.ending_reserve, 100);
    assert_eq!(b_audit.cumulative_earnings_distortion, 0);
}

#[test]
fn depreciation_american_locomotive_and_hall_printing() {
    use crate::depreciation::{
        DepreciationKernelError, KernelDepreciationPeriod, evaluate_depreciation_normalization,
    };

    // American Locomotive style write-down artifice (Ch. 34, p. 455):
    // original cost $100M, $60M written down via surplus leaving $40M carrying
    // base; company charges 5% on carrying base ($2M), avoiding $3M/yr.
    let loco = [KernelDepreciationPeriod {
        reported_earnings: 4_000_000,
        gross_plant_original_cost: 100_000_000,
        surplus_plant_writedown: 60_000_000,
        reported_income_depreciation: 2_000_000,
        surplus_charged_depreciation: 0,
    }];
    let l_audit = evaluate_depreciation_normalization(&loco, 5, 100).unwrap();
    assert_eq!(l_audit.total_normalized_depreciation.num, 5_000_000);
    assert_eq!(l_audit.total_normalized_depreciation.den, 1);
    assert_eq!(l_audit.total_writedown_relief.num, 3_000_000);
    assert_eq!(l_audit.total_writedown_relief.den, 1);
    assert_eq!(l_audit.total_residual_rate_deficiency.num, 0);
    assert_eq!(l_audit.total_earnings_overstatement.num, 3_000_000);
    assert_eq!(l_audit.total_normalized_earnings.num, 1_000_000);
    assert!(l_audit.any_writedown_artifice);
    assert!(!l_audit.any_surplus_depreciation_bypass);

    // Hall Printing style surplus-charged depreciation (Ch. 34, p. 456):
    // $864k charged to income and $406k charged directly to capital surplus
    // (= $1,270k total = exact 10% on $12,700k plant).
    let hall = [KernelDepreciationPeriod {
        reported_earnings: 1_500_000,
        gross_plant_original_cost: 12_700_000,
        surplus_plant_writedown: 0,
        reported_income_depreciation: 864_000,
        surplus_charged_depreciation: 406_000,
    }];
    let h_audit = evaluate_depreciation_normalization(&hall, 1, 10).unwrap();
    assert_eq!(h_audit.total_writedown_relief.num, 0);
    assert_eq!(h_audit.total_residual_rate_deficiency.num, 0);
    assert_eq!(h_audit.total_earnings_overstatement.num, 406_000);
    assert_eq!(h_audit.total_normalized_earnings.num, 1_094_000);
    assert!(!h_audit.any_writedown_artifice);
    assert!(h_audit.any_surplus_depreciation_bypass);

    // Write-down exceeding original cost is rejected with exact period index.
    let bad = [KernelDepreciationPeriod {
        reported_earnings: 0,
        gross_plant_original_cost: 100,
        surplus_plant_writedown: 101,
        reported_income_depreciation: 0,
        surplus_charged_depreciation: 0,
    }];
    assert_eq!(
        evaluate_depreciation_normalization(&bad, 1, 10),
        Err(DepreciationKernelError::WritedownExceedsOriginalCost(0))
    );

    // Extreme cancellation regressions:
    // (1) reported_earnings = 1, reported_dep = gross_plant = u128::MAX, rate 1/1:
    //     reported_earnings + reported_dep = 2^128, but exact normalized earnings = 1/1.
    let cancel_pre_dep = [KernelDepreciationPeriod {
        reported_earnings: 1,
        gross_plant_original_cost: u128::MAX,
        surplus_plant_writedown: 0,
        reported_income_depreciation: u128::MAX,
        surplus_charged_depreciation: 0,
    }];
    let c1 = evaluate_depreciation_normalization(&cancel_pre_dep, 1, 1).unwrap();
    assert_eq!(c1.total_earnings_overstatement.num, 0);
    assert_eq!(c1.total_earnings_overstatement.den, 1);
    assert_eq!(c1.total_normalized_earnings.num, 1);
    assert_eq!(c1.total_normalized_earnings.den, 1);

    // (2) gross_plant = reported_dep = u128::MAX, surplus_dep = 1, rate 1/1:
    //     reported_dep + surplus_dep = 2^128, but exact residual deficiency = -1/1.
    let cancel_combined_dep = [KernelDepreciationPeriod {
        reported_earnings: 0,
        gross_plant_original_cost: u128::MAX,
        surplus_plant_writedown: 0,
        reported_income_depreciation: u128::MAX,
        surplus_charged_depreciation: 1,
    }];
    let c2 = evaluate_depreciation_normalization(&cancel_combined_dep, 1, 1).unwrap();
    assert_eq!(c2.total_residual_rate_deficiency.num, -1);
    assert_eq!(c2.total_residual_rate_deficiency.den, 1);
    assert_eq!(c2.total_earnings_overstatement.num, 0);
    assert_eq!(c2.total_normalized_earnings.num, 0);
}

#[test]
fn capitalization_graham_dodd_company_a_b_c_and_sensitivity() {
    use crate::capitalization::{
        CapitalizationKernelError, KernelCapitalizationInput, evaluate_capitalization_leverage,
        evaluate_leverage_sensitivity,
    };

    // Ch. 40, pp. 507-508: Company A (unlevered, $12M equity) vs Company B
    // ($6M of 4% bonds -> $240k interest, $6M equity) at $1,000,000 EBIT.
    let co_a = evaluate_capitalization_leverage(KernelCapitalizationInput {
        senior_capital: 0,
        common_capital: 12_000_000,
        senior_charges: 0,
        operating_earnings: 1_000_000,
    })
    .unwrap();
    assert_eq!(co_a.roic, co_a.roe_common);
    assert_eq!(co_a.senior_cost_rate, None);
    assert_eq!(co_a.earnings_amplification_factor.unwrap().num, 1);
    assert_eq!(co_a.earnings_amplification_factor.unwrap().den, 1);

    let co_b = evaluate_capitalization_leverage(KernelCapitalizationInput {
        senior_capital: 6_000_000,
        common_capital: 6_000_000,
        senior_charges: 240_000,
        operating_earnings: 1_000_000,
    })
    .unwrap();
    // ROIC = 1/12 > senior_cost = 1/25 (4%) -> ROE = 760k/6M = 19/150 > 1/12.
    assert_eq!(co_b.roic.num, 1);
    assert_eq!(co_b.roic.den, 12);
    assert_eq!(co_b.roe_common.num, 19);
    assert_eq!(co_b.roe_common.den, 150);
    assert_eq!(co_b.senior_cost_rate.unwrap().num, 1);
    assert_eq!(co_b.senior_cost_rate.unwrap().den, 25);
    assert_eq!(co_b.earnings_amplification_factor.unwrap().num, 25);
    assert_eq!(co_b.earnings_amplification_factor.unwrap().den, 19);

    // Ch. 40, p. 508 sensitivity table: EBIT drops 25% ($1M -> $750k) or rises
    // 25% ($1M -> $1.25M). Company B's common earnings change by +/- 25/76 (~32.89%).
    let down = evaluate_leverage_sensitivity(1_000_000, 750_000, 240_000).unwrap();
    assert_eq!(down.operating_change_pct.num, -1);
    assert_eq!(down.operating_change_pct.den, 4);
    assert_eq!(down.common_change_pct.num, -25);
    assert_eq!(down.common_change_pct.den, 76);

    let up = evaluate_leverage_sensitivity(1_000_000, 1_250_000, 240_000).unwrap();
    assert_eq!(up.operating_change_pct.num, 1);
    assert_eq!(up.operating_change_pct.den, 4);
    assert_eq!(up.common_change_pct.num, 25);
    assert_eq!(up.common_change_pct.den, 76);

    // Senior charges without senior capital rejected.
    assert_eq!(
        evaluate_capitalization_leverage(KernelCapitalizationInput {
            senior_capital: 0,
            common_capital: 100,
            senior_charges: 1,
            operating_earnings: 50,
        }),
        Err(CapitalizationKernelError::SeniorChargesWithoutSeniorCapital)
    );
}

proptest! {
    #[test]
    fn proptest_reserve_smoothing_master_identity(
        opening in 0u128..1_000_000,
        periods in prop::collection::vec(
            (
                -1_000_000i128..1_000_000,
                0u128..500_000,
                0u128..500_000,
                0u128..200_000,
                0u128..200_000,
                0u128..200_000,
            ),
            1..16
        )
    ) {
        use crate::reserve_smoothing::{
            KernelReservePeriod, ReserveSmoothingKernelError, evaluate_reserve_smoothing,
        };

        let input: Vec<KernelReservePeriod> = periods
            .into_iter()
            .map(|(re, ip, sa, lc, ir, sr)| KernelReservePeriod {
                reported_earnings: re,
                income_provision: ip,
                surplus_appropriation: sa,
                loss_charged_to_reserve: lc,
                income_release: ir,
                surplus_release: sr,
            })
            .collect();

        // Independently simulate reserve balance to distinguish valid sequences
        // from overdrafts and assert exact behavior on both branches.
        let mut expected_reserve = i128::try_from(opening).unwrap();
        let mut first_overdraft: Option<usize> = None;
        for (idx, p) in input.iter().enumerate() {
            expected_reserve += i128::try_from(p.income_provision).unwrap()
                + i128::try_from(p.surplus_appropriation).unwrap()
                - i128::try_from(p.loss_charged_to_reserve).unwrap()
                - i128::try_from(p.income_release).unwrap()
                - i128::try_from(p.surplus_release).unwrap();
            if expected_reserve < 0 {
                first_overdraft = Some(idx);
                break;
            }
        }

        if let Some(bad_idx) = first_overdraft {
            prop_assert_eq!(
                evaluate_reserve_smoothing(opening, &input),
                Err(ReserveSmoothingKernelError::NegativeReserveBalance(bad_idx))
            );
        } else {
            let audit = evaluate_reserve_smoothing(opening, &input).unwrap();
            prop_assert_eq!(
                audit.total_reported_earnings - audit.total_true_economic_earnings,
                audit.cumulative_earnings_distortion
            );
            prop_assert_eq!(
                audit.cumulative_earnings_distortion,
                audit.net_surplus_pipeline - audit.net_reserve_change
            );
            prop_assert!(
                audit.cumulative_earnings_distortion.unsigned_abs()
                    <= (audit.period_count as u128) * audit.max_abs_period_distortion
            );
            prop_assert_eq!(
                audit.periods[audit.max_abs_period_distortion_index]
                    .earnings_distortion
                    .unsigned_abs(),
                audit.max_abs_period_distortion
            );
        }
    }

    #[test]
    fn proptest_depreciation_three_way_decomposition_and_monotonicity(
        periods in prop::collection::vec(
            (
                -1_000_000i128..1_000_000,
                0u128..1_000_000,
                0u128..1_000_000,
                0u128..500_000,
                0u128..500_000,
            ),
            1..12
        ),
        r1_num in 1u128..50,
        r2_delta in 0u128..50,
        r_den in 100u128..200,
    ) {
        use crate::depreciation::{KernelDepreciationPeriod, evaluate_depreciation_normalization};

        let input: Vec<KernelDepreciationPeriod> = periods
            .into_iter()
            .map(|(re, gp, wd_raw, rd, sd)| KernelDepreciationPeriod {
                reported_earnings: re,
                gross_plant_original_cost: gp,
                surplus_plant_writedown: wd_raw.min(gp),
                reported_income_depreciation: rd,
                surplus_charged_depreciation: sd,
            })
            .collect();
        let a1 = evaluate_depreciation_normalization(&input, r1_num, r_den).unwrap();
        let a2 = evaluate_depreciation_normalization(&input, r1_num + r2_delta, r_den).unwrap();

        // Three-way decomposition in exact cross-multiplied integer arithmetic:
        // overstatement == writedown_relief + surplus_dep + residual_deficiency.
        let wr = a1.total_writedown_relief;
        let res = a1.total_residual_rate_deficiency;
        let ov = a1.total_earnings_overstatement;
        let sd = i128::try_from(a1.total_surplus_charged_depreciation).unwrap();
        let wr_num = i128::try_from(wr.num).unwrap();
        let wr_den = i128::try_from(wr.den).unwrap();
        let res_den = i128::try_from(res.den).unwrap();
        let ov_den = i128::try_from(ov.den).unwrap();
        let lhs = ov.num * wr_den * res_den;
        let rhs = (wr_num * res_den + sd * wr_den * res_den + res.num * wr_den) * ov_den;
        prop_assert_eq!(lhs, rhs);

        // Rate monotonicity: r1 <= r2 => norm_dep(r1) <= norm_dep(r2) and norm_earn(r2) <= norm_earn(r1).
        prop_assert!(
            a1.total_normalized_depreciation.num * a2.total_normalized_depreciation.den
                <= a2.total_normalized_depreciation.num * a1.total_normalized_depreciation.den
        );
        prop_assert!(
            a2.total_normalized_earnings.num
                * i128::try_from(a1.total_normalized_earnings.den).unwrap()
                <= a1.total_normalized_earnings.num
                    * i128::try_from(a2.total_normalized_earnings.den).unwrap()
        );
    }

    #[test]
    fn proptest_capitalization_dupont_and_amplification(
        senior_cap in 1u128..1_000_000,
        common_cap in 1u128..1_000_000,
        senior_charges in 0u128..500_000,
        base_op in 1i128..2_000_000,
        shifted_op in -1_000_000i128..2_000_000,
    ) {
        use crate::capitalization::{
            KernelCapitalizationInput, evaluate_capitalization_leverage,
            evaluate_leverage_sensitivity,
        };

        let a = evaluate_capitalization_leverage(KernelCapitalizationInput {
            senior_capital: senior_cap,
            common_capital: common_cap,
            senior_charges,
            operating_earnings: base_op,
        })
        .unwrap();

        // DuPont identity: roe == roic + lev * (roic - r_s).
        let r_s = a.senior_cost_rate.unwrap();
        let roic = a.roic;
        let roe = a.roe_common;
        let lev = a.leverage_ratio;
        let rs_num = i128::try_from(r_s.num).unwrap();
        let rs_den = i128::try_from(r_s.den).unwrap();
        let roic_den = i128::try_from(roic.den).unwrap();
        let roe_den = i128::try_from(roe.den).unwrap();
        let lev_num = i128::try_from(lev.num).unwrap();
        let lev_den = i128::try_from(lev.den).unwrap();
        let spread_num = roic.num * rs_den - rs_num * roic_den;
        let spread_den = roic_den * rs_den;
        let rhs_num = roic.num * lev_den * spread_den + lev_num * spread_num * roic_den;
        let rhs_den = roic_den * lev_den * spread_den;
        prop_assert_eq!(roe.num * rhs_den, rhs_num * roe_den);

        // Crossover law: roic > r_s <=> roe > roic.
        let roic_gt_rs = spread_num > 0;
        let roe_gt_roic = roe.num * roic_den > roic.num * roe_den;
        prop_assert_eq!(roic_gt_rs, roe_gt_roic);

        if base_op > i128::try_from(senior_charges).unwrap() {
            let s = evaluate_leverage_sensitivity(base_op, shifted_op, senior_charges).unwrap();
            // common_change_pct == amplification_factor * operating_change_pct.
            prop_assert_eq!(
                s.common_change_pct.num
                    * i128::try_from(s.amplification_factor.den).unwrap()
                    * i128::try_from(s.operating_change_pct.den).unwrap(),
                i128::try_from(s.amplification_factor.num).unwrap()
                    * s.operating_change_pct.num
                    * i128::try_from(s.common_change_pct.den).unwrap()
            );
        }
    }

    #[test]
    fn proptest_lease_coverage_compression_and_leverage_dominance(
        ebit in 0i128..1_000_000,
        charges in 1u128..500_000,
        rentals in 1u128..500_000,
        inc_num in 1u128..=10,
        debt in 0u128..1_000_000,
        equity in 1u128..1_000_000,
        cap_num in 1u128..=20,
    ) {
        use crate::lease_coverage::{KernelLeaseCoverageInput, evaluate_lease_coverage};

        let out = evaluate_lease_coverage(KernelLeaseCoverageInput {
            earnings_after_rentals_before_charges: ebit,
            direct_fixed_charges: charges,
            annual_rentals: rentals,
            rental_inclusion_num: inc_num,
            rental_inclusion_den: 10,
            reported_funded_debt: debt,
            common_book_equity: equity,
            rental_cap_rate_num: cap_num,
            rental_cap_rate_den: 100,
        })
        .unwrap();

        let adj_cov = out.lease_adjusted_coverage_ratio.unwrap();
        let ebit_u = u128::try_from(ebit).unwrap();
        // Leasehold Coverage Illusion Law:
        // If ebit > charges, 1 < adj_cov < ebit / charges.
        // If ebit == charges, adj_cov == 1.
        // If ebit < charges, ebit / charges < adj_cov < 1.
        let cmp_adj_unadj = cmp_u128_ratio(adj_cov.num, adj_cov.den, ebit_u, charges);
        match ebit_u.cmp(&charges) {
            core::cmp::Ordering::Greater => {
                prop_assert!(adj_cov.num > adj_cov.den);
                prop_assert_eq!(cmp_adj_unadj, RatioOrdering::Less);
            }
            core::cmp::Ordering::Equal => {
                prop_assert_eq!(adj_cov.num, adj_cov.den);
            }
            core::cmp::Ordering::Less => {
                prop_assert!(adj_cov.num < adj_cov.den);
                prop_assert_eq!(cmp_adj_unadj, RatioOrdering::Greater);
            }
        }
        // Effective leverage strictly exceeds reported leverage when rentals > 0.
        prop_assert_eq!(
            cmp_u128_ratio(
                out.reported_debt_to_equity.num,
                out.reported_debt_to_equity.den,
                out.effective_debt_to_equity.num,
                out.effective_debt_to_equity.den,
            ),
            RatioOrdering::Less
        );
    }

    #[test]
    fn proptest_nonrecurrent_reclassification_invariance(
        reported in -1_000_000i128..1_000_000,
        special_amt in -500_000i128..500_000,
        other_amt in -500_000i128..500_000,
    ) {
        use crate::nonrecurrent::{
            KernelItemBooking, KernelItemNature, KernelSpecialItem, evaluate_nonrecurrent_audit,
        };

        // Scenario 1: nonrecurrent item booked in income.
        let items_in_income = [
            KernelSpecialItem {
                amount: special_amt,
                booking: KernelItemBooking::IncludedInIncome,
                nature: KernelItemNature::Nonrecurrent,
            },
            KernelSpecialItem {
                amount: other_amt,
                booking: KernelItemBooking::DirectToSurplus,
                nature: KernelItemNature::OperatingRecurring,
            },
        ];
        // Scenario 2: same nonrecurrent item routed to surplus instead (reported decreases by special_amt).
        let items_in_surplus = [
            KernelSpecialItem {
                amount: special_amt,
                booking: KernelItemBooking::DirectToSurplus,
                nature: KernelItemNature::Nonrecurrent,
            },
            KernelSpecialItem {
                amount: other_amt,
                booking: KernelItemBooking::DirectToSurplus,
                nature: KernelItemNature::OperatingRecurring,
            },
        ];
        let a1 = evaluate_nonrecurrent_audit(reported, &items_in_income).unwrap();
        let a2 = evaluate_nonrecurrent_audit(reported - special_amt, &items_in_surplus).unwrap();

        prop_assert_eq!(a1.recurring_operating_earnings, a2.recurring_operating_earnings);
        prop_assert_eq!(a1.all_inclusive_earnings, a2.all_inclusive_earnings);
        prop_assert_eq!(a1.total_special_items_net, a2.total_special_items_net);
        prop_assert_eq!(
            a1.all_inclusive_earnings - a1.recurring_operating_earnings,
            a1.total_special_items_net
        );
        prop_assert!(
            a1.headline_overstatement.unsigned_abs()
                <= u128::try_from(a1.distorting_item_count).unwrap() * a1.max_abs_distortion_item
        );
    }

    #[test]
    fn proptest_working_capital_ladder_acid_test_and_window_dressing(
        cash in 1u128..500_000,
        recv in 0u128..500_000,
        inv in 0u128..500_000,
        cl in 2u128..500_000,
        paydown_frac in 1u128..=100,
        equity in -500_000i128..1_000_000,
        reserves in 0u128..500_000,
        intangibles in 0u128..500_000,
        shares in 1u128..100_000,
    ) {
        use crate::working_capital::{KernelWorkingCapitalInput, evaluate_working_capital};

        let base_in = KernelWorkingCapitalInput {
            cash_and_marketable: cash,
            receivables: recv,
            inventory: inv,
            other_current_assets: 0,
            current_liabilities: cl,
            common_capital_and_surplus: equity,
            voluntary_reserves: reserves,
            intangibles,
            common_shares: shares,
        };
        let a = evaluate_working_capital(base_in).unwrap();
        let cr = a.cash_ratio.unwrap();
        let qr = a.quick_ratio.unwrap();
        let cur = a.current_ratio.unwrap();
        // Liquidity ladder: cash <= quick <= current.
        prop_assert_ne!(cmp_u128_ratio(cr.num, cr.den, qr.num, qr.den), RatioOrdering::Greater);
        prop_assert_ne!(cmp_u128_ratio(qr.num, qr.den, cur.num, cur.den), RatioOrdering::Greater);

        // Acid-test / inventory-to-working-capital equivalence (other_current_assets == 0):
        // When NWC > 0, quick_ratio >= 1 <=> inventory <= NWC.
        if a.net_working_capital > 0 {
            let iwc = a.inventory_to_working_capital.unwrap();
            prop_assert_eq!(qr.num >= qr.den, iwc.num <= iwc.den);
        }

        // Window-dressing law: paying down k of CL using k of cash leaves NWC invariant
        // while strictly inflating current_ratio iff CA > CL.
        let max_k = cash.min(cl - 1);
        let k = (max_k * paydown_frac / 100).max(1).min(max_k);
        if k > 0 && k < cl && k <= cash {
            let after_in = KernelWorkingCapitalInput {
                cash_and_marketable: cash - k,
                current_liabilities: cl - k,
                ..base_in
            };
            let b = evaluate_working_capital(after_in).unwrap();
            prop_assert_eq!(a.net_working_capital, b.net_working_capital);
            let cur_after = b.current_ratio.unwrap();
            let cmp_cur = cmp_u128_ratio(cur.num, cur.den, cur_after.num, cur_after.den);
            match a.total_current_assets.cmp(&cl) {
                core::cmp::Ordering::Greater => prop_assert_eq!(cmp_cur, RatioOrdering::Less),
                core::cmp::Ordering::Equal => prop_assert_eq!(cmp_cur, RatioOrdering::Equal),
                core::cmp::Ordering::Less => prop_assert_eq!(cmp_cur, RatioOrdering::Greater),
            }
        }
    }
}

#[test]
fn lease_coverage_swift_and_loews() {
    use crate::lease_coverage::{KernelLeaseCoverageInput, evaluate_lease_coverage};

    // Swift & Co. (Ch. 17, p. 224): balance $8,630k, interest $2,107k, rentals $996k.
    // EBIT = 10,737,000 -> interest coverage = 10737/2107 (~5.10x),
    // full-rental coverage = 11733/3103 (~3.78x).
    let swift = evaluate_lease_coverage(KernelLeaseCoverageInput {
        earnings_after_rentals_before_charges: 10_737_000,
        direct_fixed_charges: 2_107_000,
        annual_rentals: 996_000,
        rental_inclusion_num: 1,
        rental_inclusion_den: 1,
        reported_funded_debt: 37_000_000,
        common_book_equity: 220_000_000,
        rental_cap_rate_num: 5,
        rental_cap_rate_den: 100,
    })
    .unwrap();
    assert_eq!(
        swift.included_rental_charge,
        RationalU128 {
            num: 996_000,
            den: 1
        }
    );
    let swift_cov = swift.lease_adjusted_coverage_ratio.unwrap();
    assert_eq!(swift_cov.num * 3_103_000, 11_733_000 * swift_cov.den);
    assert_eq!(
        swift.capitalized_lease_liability,
        RationalU128 {
            num: 19_920_000,
            den: 1
        }
    );

    // Loew's Inc. (Ch. 17, p. 224): balance $10,097k, interest $2,614k, 1/3 rentals $1,107k.
    let loews = evaluate_lease_coverage(KernelLeaseCoverageInput {
        earnings_after_rentals_before_charges: 12_711_000,
        direct_fixed_charges: 2_614_000,
        annual_rentals: 3_321_000,
        rental_inclusion_num: 1,
        rental_inclusion_den: 3,
        reported_funded_debt: 30_000_000,
        common_book_equity: 90_000_000,
        rental_cap_rate_num: 1,
        rental_cap_rate_den: 15,
    })
    .unwrap();
    let loews_cov = loews.lease_adjusted_coverage_ratio.unwrap();
    assert_eq!(loews_cov.num * 3_721_000, 13_818_000 * loews_cov.den);
}

#[test]
fn lease_coverage_validation_and_boundary_cases() {
    use crate::lease_coverage::{
        KernelLeaseCoverageInput, LeaseCoverageKernelError, evaluate_lease_coverage,
    };

    // Validation errors fail closed.
    assert_eq!(
        evaluate_lease_coverage(KernelLeaseCoverageInput {
            earnings_after_rentals_before_charges: 100,
            direct_fixed_charges: 10,
            annual_rentals: 10,
            rental_inclusion_num: 2,
            rental_inclusion_den: 1,
            reported_funded_debt: 0,
            common_book_equity: 100,
            rental_cap_rate_num: 1,
            rental_cap_rate_den: 10,
        }),
        Err(LeaseCoverageKernelError::InvalidRentalInclusionFraction)
    );
    assert_eq!(
        evaluate_lease_coverage(KernelLeaseCoverageInput {
            earnings_after_rentals_before_charges: 100,
            direct_fixed_charges: 10,
            annual_rentals: 10,
            rental_inclusion_num: 1,
            rental_inclusion_den: 1,
            reported_funded_debt: 0,
            common_book_equity: 0,
            rental_cap_rate_num: 1,
            rental_cap_rate_den: 10,
        }),
        Err(LeaseCoverageKernelError::ZeroCommonEquity)
    );
    assert_eq!(
        evaluate_lease_coverage(KernelLeaseCoverageInput {
            earnings_after_rentals_before_charges: 100,
            direct_fixed_charges: 10,
            annual_rentals: 10,
            rental_inclusion_num: 1,
            rental_inclusion_den: 1,
            reported_funded_debt: 0,
            common_book_equity: 100,
            rental_cap_rate_num: 0,
            rental_cap_rate_den: 10,
        }),
        Err(LeaseCoverageKernelError::InvalidCapitalizationRate)
    );
    assert_eq!(
        evaluate_lease_coverage(KernelLeaseCoverageInput {
            earnings_after_rentals_before_charges: 100,
            direct_fixed_charges: 10,
            annual_rentals: 10,
            rental_inclusion_num: 1,
            rental_inclusion_den: 1,
            reported_funded_debt: 0,
            common_book_equity: 100,
            rental_cap_rate_num: 5,
            rental_cap_rate_den: 0,
        }),
        Err(LeaseCoverageKernelError::InvalidCapitalizationRate)
    );

    // Adjusted operating deficit stays qualitative (coverage_ratio == None).
    let deficit = evaluate_lease_coverage(KernelLeaseCoverageInput {
        earnings_after_rentals_before_charges: -500,
        direct_fixed_charges: 100,
        annual_rentals: 300,
        rental_inclusion_num: 1,
        rental_inclusion_den: 3,
        reported_funded_debt: 0,
        common_book_equity: 1_000,
        rental_cap_rate_num: 1,
        rental_cap_rate_den: 10,
    })
    .unwrap();
    assert!(deficit.lease_adjusted_deficit);
    assert_eq!(deficit.lease_adjusted_coverage_ratio, None);
    assert_eq!(
        deficit.lease_adjusted_available,
        RationalI128 { num: -400, den: 1 }
    );

    // Zero adjusted charges yields coverage_ratio == None and zero lease debt.
    let zero_chg = evaluate_lease_coverage(KernelLeaseCoverageInput {
        earnings_after_rentals_before_charges: 500,
        direct_fixed_charges: 0,
        annual_rentals: 0,
        rental_inclusion_num: 1,
        rental_inclusion_den: 3,
        reported_funded_debt: 0,
        common_book_equity: 1_000,
        rental_cap_rate_num: 1,
        rental_cap_rate_den: 10,
    })
    .unwrap();
    assert!(!zero_chg.lease_adjusted_deficit);
    assert_eq!(zero_chg.lease_adjusted_coverage_ratio, None);
    assert_eq!(
        zero_chg.capitalized_lease_liability,
        RationalU128 { num: 0, den: 1 }
    );
}

#[test]
fn lease_helpers_reduce_unreduced_u128_max_rationals_without_overflow() {
    use crate::lease_coverage::{add_i128_and_rational_u128, div_rational_u128};

    let unreduced_one = RationalU128 {
        num: u128::MAX,
        den: u128::MAX,
    };
    let reduced_one = RationalU128 { num: 1, den: 1 };
    let half = RationalU128 { num: 1, den: 2 };

    // (M/M) / (1/2) == 2/1, matching (1/1) / (1/2).
    assert_eq!(
        div_rational_u128(unreduced_one, half),
        div_rational_u128(reduced_one, half)
    );
    assert_eq!(
        div_rational_u128(unreduced_one, half).unwrap(),
        RationalU128 { num: 2, den: 1 }
    );
    assert_eq!(
        div_rational_u128(half, unreduced_one),
        div_rational_u128(half, reduced_one)
    );

    // Positive, zero-canceling, and negative signed additions with unreduced M/M.
    assert_eq!(
        add_i128_and_rational_u128(1, unreduced_one),
        add_i128_and_rational_u128(1, reduced_one)
    );
    assert_eq!(
        add_i128_and_rational_u128(1, unreduced_one).unwrap(),
        RationalI128 { num: 2, den: 1 }
    );
    assert_eq!(
        add_i128_and_rational_u128(-1, unreduced_one),
        add_i128_and_rational_u128(-1, reduced_one)
    );
    assert_eq!(
        add_i128_and_rational_u128(-1, unreduced_one).unwrap(),
        RationalI128 { num: 0, den: 1 }
    );
    assert_eq!(
        add_i128_and_rational_u128(-3, unreduced_one),
        add_i128_and_rational_u128(-3, reduced_one)
    );
    assert_eq!(
        add_i128_and_rational_u128(-3, unreduced_one).unwrap(),
        RationalI128 { num: -2, den: 1 }
    );
}

#[test]
fn nonrecurrent_manhattan_gulf_oil_and_i128_min() {
    use crate::nonrecurrent::{
        KernelItemBooking, KernelItemNature, KernelSpecialItem, MAX_NONRECURRENT_ITEMS,
        NonrecurrentKernelError, evaluate_nonrecurrent_audit,
    };

    // Manhattan Electrical Supply (Ch. 31, p. 415):
    // Reported $882,000 included $586,700 capital-asset sale profit while
    // $544,000 extraordinary loss was charged directly to surplus.
    let manhattan = evaluate_nonrecurrent_audit(
        882_000,
        &[
            KernelSpecialItem {
                amount: 586_700,
                booking: KernelItemBooking::IncludedInIncome,
                nature: KernelItemNature::Nonrecurrent,
            },
            KernelSpecialItem {
                amount: -544_000,
                booking: KernelItemBooking::DirectToSurplus,
                nature: KernelItemNature::Nonrecurrent,
            },
        ],
    )
    .unwrap();
    assert_eq!(manhattan.recurring_operating_earnings, 295_300);
    assert_eq!(manhattan.all_inclusive_earnings, 338_000);
    assert_eq!(manhattan.headline_overstatement, 586_700);
    assert!(manhattan.asymmetric_cherry_picking);
    assert!(!manhattan.profit_sign_reversal);
    assert_eq!(manhattan.max_abs_distortion_index, Some(0));

    // Gulf Oil 1932 (Ch. 31, p. 423): $5,512,000 litigation gain flipped a
    // $2,768,000 loss into a $2,744,000 reported profit.
    let gulf = evaluate_nonrecurrent_audit(
        2_744_000,
        &[KernelSpecialItem {
            amount: 5_512_000,
            booking: KernelItemBooking::IncludedInIncome,
            nature: KernelItemNature::Nonrecurrent,
        }],
    )
    .unwrap();
    assert_eq!(gulf.recurring_operating_earnings, -2_768_000);
    assert!(gulf.profit_sign_reversal);

    // Exact i128::MIN cancellation in 256-bit accumulator succeeds without overflow.
    let min_cancel = evaluate_nonrecurrent_audit(
        i128::MIN,
        &[KernelSpecialItem {
            amount: i128::MIN,
            booking: KernelItemBooking::IncludedInIncome,
            nature: KernelItemNature::Nonrecurrent,
        }],
    )
    .unwrap();
    assert_eq!(min_cancel.recurring_operating_earnings, 0);

    // > MAX_NONRECURRENT_ITEMS rejected.
    let too_many = vec![
        KernelSpecialItem {
            amount: 1,
            booking: KernelItemBooking::IncludedInIncome,
            nature: KernelItemNature::OperatingRecurring,
        };
        MAX_NONRECURRENT_ITEMS + 1
    ];
    assert_eq!(
        evaluate_nonrecurrent_audit(0, &too_many),
        Err(NonrecurrentKernelError::TooManyItems)
    );
}

#[test]
fn working_capital_acid_test_voluntary_reserves_and_cancellation() {
    use crate::working_capital::{
        KernelWorkingCapitalInput, WorkingCapitalKernelError, evaluate_working_capital,
    };

    // Ch. 42-43 balance sheet with voluntary reserves and intangibles.
    let out = evaluate_working_capital(KernelWorkingCapitalInput {
        cash_and_marketable: 400,
        receivables: 600,
        inventory: 1_000,
        other_current_assets: 0,
        current_liabilities: 1_000,
        common_capital_and_surplus: 5_000,
        voluntary_reserves: 1_500,
        intangibles: 500,
        common_shares: 100,
    })
    .unwrap();
    assert_eq!(out.total_current_assets, 2_000);
    assert_eq!(out.quick_assets, 1_000);
    assert_eq!(out.net_working_capital, 1_000);
    assert_eq!(out.cash_ratio, Some(RationalU128 { num: 2, den: 5 }));
    assert_eq!(out.quick_ratio, Some(RationalU128 { num: 1, den: 1 }));
    assert_eq!(out.current_ratio, Some(RationalU128 { num: 2, den: 1 }));
    assert_eq!(
        out.inventory_share_of_current_assets,
        Some(RationalU128 { num: 1, den: 2 })
    );
    assert_eq!(
        out.inventory_to_working_capital,
        Some(RationalU128 { num: 1, den: 1 })
    );
    assert_eq!(out.graham_dodd_tangible_book_equity, 6_000);
    assert_eq!(
        out.tangible_book_value_per_share,
        RationalI128 { num: 60, den: 1 }
    );

    // Canceling large reserves and intangibles succeed via SignedAcc256.
    let cancel = evaluate_working_capital(KernelWorkingCapitalInput {
        cash_and_marketable: 0,
        receivables: 0,
        inventory: 0,
        other_current_assets: 0,
        current_liabilities: 0,
        common_capital_and_surplus: i128::MAX,
        voluntary_reserves: u128::MAX,
        intangibles: u128::MAX,
        common_shares: 1,
    })
    .unwrap();
    assert_eq!(cancel.graham_dodd_tangible_book_equity, i128::MAX);
    assert_eq!(cancel.cash_ratio, None);
    assert_eq!(cancel.inventory_share_of_current_assets, None);
    assert_eq!(cancel.inventory_to_working_capital, None);

    // Zero common shares rejected.
    assert_eq!(
        evaluate_working_capital(KernelWorkingCapitalInput {
            cash_and_marketable: 0,
            receivables: 0,
            inventory: 0,
            other_current_assets: 0,
            current_liabilities: 0,
            common_capital_and_surplus: 0,
            voluntary_reserves: 0,
            intangibles: 0,
            common_shares: 0,
        }),
        Err(WorkingCapitalKernelError::ZeroCommonShares)
    );
}

#[test]
fn debt_discount_associated_gas() {
    use crate::debt_discount::{KernelDebtDiscountTranche, evaluate_debt_discount};

    // Associated Gas & Electric 1932 style (Ch. 32, pp. 433-434): $5,892,000
    // unamortized debt discount written off directly to surplus over a 20-year
    // issue (face $60,000,000, proceeds $54,108,000, 5% coupon = $3,000,000).
    let age = evaluate_debt_discount(
        6_000_000,
        2_000_000,
        &[KernelDebtDiscountTranche {
            face_value: 60_000_000,
            net_proceeds: 54_108_000,
            term_periods: 20,
            annual_nominal_coupon: 3_000_000,
            reported_amortization_in_income: 0,
            discount_written_off_to_surplus: 5_892_000,
        }],
    )
    .unwrap();
    assert_eq!(age.net_issuance_discount, 5_892_000);
    assert_eq!(
        age.total_true_annual_amortization,
        RationalI128 {
            num: 294_600,
            den: 1
        }
    );
    assert_eq!(
        age.total_effective_interest_cost,
        RationalI128 {
            num: 3_294_600,
            den: 1
        }
    );
    assert_eq!(
        age.annual_interest_understatement,
        RationalI128 {
            num: 294_600,
            den: 1
        }
    );
    assert_eq!(
        age.restated_net_income,
        RationalI128 {
            num: 1_705_400,
            den: 1
        }
    );
    assert!(age.surplus_writeoff_artifice);
    // Reported coverage = 6,000,000 / 3,000,000 = 2x; effective = 6,000,000 / 3,294,600 = 10000/5491 < 2x.
    assert_eq!(
        age.reported_coverage_ratio,
        Some(RationalU128 { num: 2, den: 1 })
    );
    assert_eq!(
        age.effective_coverage_ratio,
        Some(RationalU128 {
            num: 10_000,
            den: 5_491
        })
    );
}

#[test]
fn debt_discount_premium_and_validation() {
    use crate::debt_discount::{
        DebtDiscountKernelError, KernelDebtDiscountTranche, MAX_DEBT_DISCOUNT_TRANCHES,
        evaluate_debt_discount,
    };

    // Premium issuance reduces effective interest below nominal coupon.
    let prem = evaluate_debt_discount(
        1_000,
        500,
        &[KernelDebtDiscountTranche {
            face_value: 10_000,
            net_proceeds: 10_500,
            term_periods: 10,
            annual_nominal_coupon: 500,
            reported_amortization_in_income: -50,
            discount_written_off_to_surplus: 0,
        }],
    )
    .unwrap();
    assert_eq!(prem.net_issuance_discount, -500);
    assert_eq!(
        prem.total_effective_interest_cost,
        RationalI128 { num: 450, den: 1 }
    );
    assert_eq!(
        prem.annual_interest_understatement,
        RationalI128 { num: 0, den: 1 }
    );
    assert!(!prem.surplus_writeoff_artifice);

    // Zero term periods and > MAX_DEBT_DISCOUNT_TRANCHES rejected.
    let zero_term = KernelDebtDiscountTranche {
        face_value: 100,
        net_proceeds: 90,
        term_periods: 0,
        annual_nominal_coupon: 5,
        reported_amortization_in_income: 0,
        discount_written_off_to_surplus: 0,
    };
    assert_eq!(
        evaluate_debt_discount(100, 50, &[zero_term]),
        Err(DebtDiscountKernelError::ZeroTermPeriods(0))
    );
    let ok_tranche = KernelDebtDiscountTranche {
        term_periods: 5,
        ..zero_term
    };
    assert_eq!(
        evaluate_debt_discount(100, 50, &[ok_tranche; MAX_DEBT_DISCOUNT_TRANCHES + 1]),
        Err(DebtDiscountKernelError::TooManyTranches)
    );
}

#[test]
fn debt_discount_order_invariance_and_wide_cancellation_boundaries() {
    use crate::debt_discount::{KernelDebtDiscountTranche, evaluate_debt_discount};
    use crate::wide::I128_MAX_U128;

    // 1. Permutation invariance on unit terms with offsetting [i128::MAX, +1, -1].
    let t_max = KernelDebtDiscountTranche {
        face_value: I128_MAX_U128,
        net_proceeds: 0,
        term_periods: 1,
        annual_nominal_coupon: 0,
        reported_amortization_in_income: 0,
        discount_written_off_to_surplus: 0,
    };
    let t_plus = KernelDebtDiscountTranche {
        face_value: 1,
        net_proceeds: 0,
        term_periods: 1,
        annual_nominal_coupon: 0,
        reported_amortization_in_income: 0,
        discount_written_off_to_surplus: 0,
    };
    let t_minus = KernelDebtDiscountTranche {
        face_value: 0,
        net_proceeds: 1,
        term_periods: 1,
        annual_nominal_coupon: 0,
        reported_amortization_in_income: 0,
        discount_written_off_to_surplus: 0,
    };
    let ord_a = evaluate_debt_discount(0, 0, &[t_max, t_plus, t_minus]).unwrap();
    let ord_b = evaluate_debt_discount(0, 0, &[t_max, t_minus, t_plus]).unwrap();
    assert_eq!(ord_a, ord_b);
    assert_eq!(
        ord_a.total_true_annual_amortization,
        RationalI128 {
            num: i128::MAX,
            den: 1
        }
    );

    // 2. 16 pairs of distinct large coprime terms with offsetting discounts and
    // premiums whose naive combined LCM exceeds u128::MAX cancel to zero.
    let primes: [u128; 16] = [
        1_000_000_007,
        1_000_000_009,
        1_000_000_021,
        1_000_000_033,
        1_000_000_087,
        1_000_000_093,
        1_000_000_097,
        1_000_000_103,
        1_000_000_123,
        1_000_000_181,
        1_000_000_207,
        1_000_000_223,
        1_000_000_241,
        1_000_000_271,
        1_000_000_289,
        1_000_000_297,
    ];
    let mut coprime_pairs = Vec::new();
    for p in primes {
        coprime_pairs.push(KernelDebtDiscountTranche {
            face_value: 2,
            net_proceeds: 1,
            term_periods: p,
            annual_nominal_coupon: 0,
            reported_amortization_in_income: 0,
            discount_written_off_to_surplus: 0,
        });
        coprime_pairs.push(KernelDebtDiscountTranche {
            face_value: 1,
            net_proceeds: 2,
            term_periods: p,
            annual_nominal_coupon: 0,
            reported_amortization_in_income: 0,
            discount_written_off_to_surplus: 0,
        });
    }
    let coprime_out = evaluate_debt_discount(0, 0, &coprime_pairs).unwrap();
    assert_eq!(
        coprime_out.total_true_annual_amortization,
        RationalI128 { num: 0, den: 1 }
    );
}

#[test]
fn debt_discount_wide_coupon_and_min_cancellation() {
    use crate::debt_discount::{KernelDebtDiscountTranche, evaluate_debt_discount};

    // Coupon of 2^127 with a one-period premium of 1 yields i128::MAX effective interest.
    let big_coupon = evaluate_debt_discount(
        0,
        0,
        &[KernelDebtDiscountTranche {
            face_value: 0,
            net_proceeds: 1,
            term_periods: 1,
            annual_nominal_coupon: 1_u128 << 127,
            reported_amortization_in_income: -1,
            discount_written_off_to_surplus: 0,
        }],
    )
    .unwrap();
    assert_eq!(big_coupon.total_reported_interest_expense, i128::MAX);
    assert_eq!(
        big_coupon.total_effective_interest_cost,
        RationalI128 {
            num: i128::MAX,
            den: 1
        }
    );

    // 4. Matching true and reported amortization of i128::MIN yields zero understatement.
    let min_cancel = evaluate_debt_discount(
        0,
        0,
        &[KernelDebtDiscountTranche {
            face_value: 0,
            net_proceeds: 1_u128 << 127,
            term_periods: 1,
            annual_nominal_coupon: 0,
            reported_amortization_in_income: i128::MIN,
            discount_written_off_to_surplus: 0,
        }],
    )
    .unwrap();
    assert_eq!(
        min_cancel.total_true_annual_amortization,
        RationalI128 {
            num: i128::MIN,
            den: 1
        }
    );
    assert_eq!(
        min_cancel.annual_interest_understatement,
        RationalI128 { num: 0, den: 1 }
    );
}

#[test]
fn debt_discount_mixed_term_cross_denominator_cancellations() {
    use crate::debt_discount::{KernelDebtDiscountTranche, evaluate_debt_discount};
    use crate::wide::I128_MAX_U128;

    let tranche =
        |face_value: u128, net_proceeds: u128, term_periods: u128| KernelDebtDiscountTranche {
            face_value,
            net_proceeds,
            term_periods,
            annual_nominal_coupon: 0,
            reported_amortization_in_income: 0,
            discount_written_off_to_surplus: 0,
        };

    // 1. Mixed-term [(i128::MAX, 1), (-2, 2), (1, 1)] -> annual amortization i128::MAX.
    let mixed = evaluate_debt_discount(
        0,
        0,
        &[
            tranche(I128_MAX_U128, 0, 1),
            tranche(0, 2, 2),
            tranche(1, 0, 1),
        ],
    )
    .unwrap();
    assert_eq!(mixed.net_issuance_discount, i128::MAX - 1);
    assert_eq!(
        mixed.total_true_annual_amortization,
        RationalI128 {
            num: i128::MAX,
            den: 1
        }
    );

    // 2. Cross-denominator cancellation [1/2, -1/3, -1/6, 1/(2^127)] in any order.
    let big_den_a = evaluate_debt_discount(
        0,
        0,
        &[
            tranche(1, 0, 1_u128 << 127),
            tranche(1, 0, 2),
            tranche(0, 1, 3),
            tranche(0, 1, 6),
        ],
    )
    .unwrap();
    assert_eq!(
        big_den_a.total_true_annual_amortization,
        RationalI128 {
            num: 1,
            den: 1_u128 << 127
        }
    );

    // 3. Large integer + canceling proper fractions [1/2, -1/3, -1/6, i128::MAX/1].
    let big_int = evaluate_debt_discount(
        0,
        0,
        &[
            tranche(1, 0, 2),
            tranche(0, 1, 3),
            tranche(0, 1, 6),
            tranche(I128_MAX_U128, 0, 1),
        ],
    )
    .unwrap();
    assert_eq!(
        big_int.total_true_annual_amortization,
        RationalI128 {
            num: i128::MAX,
            den: 1
        }
    );
}

#[test]
fn warrant_dilution_petroleum_corp_subset_floor_and_negative_equity() {
    use crate::warrant_dilution::{
        KernelWarrantDilutionInput, KernelWarrantTranche, MAX_WARRANT_TRANCHES,
        WarrantDilutionKernelError, evaluate_warrant_dilution,
    };

    // Petroleum Corp. style overhang (Ch. 46-47): 3,250,000 basic shares,
    // book equity $130,000,000 ($40/sh), NI $13,000,000 ($4/sh); two warrant
    // tranches: 1,625,000 at $34 ($55,250,000 proceeds, dilutive to $40 BVPS)
    // and 500,000 at $50 ($25,000,000 proceeds, anti-dilutive to BVPS).
    let input = KernelWarrantDilutionInput {
        common_book_equity: 130_000_000,
        net_income_to_common: 13_000_000,
        basic_shares: 3_250_000,
        proceeds_return_num: 5,
        proceeds_return_den: 100,
    };
    let tranches = [
        KernelWarrantTranche {
            warrant_shares: 500_000,
            exercise_proceeds: 25_000_000,
        },
        KernelWarrantTranche {
            warrant_shares: 1_625_000,
            exercise_proceeds: 55_250_000,
        },
    ];
    let audit = evaluate_warrant_dilution(input, &tranches).unwrap();
    assert_eq!(audit.basic_bvps, RationalI128 { num: 40, den: 1 });
    assert_eq!(audit.basic_eps, RationalI128 { num: 4, den: 1 });
    // Only the $34 tranche dilutes BVPS: (130M + 55.25M) / (3.25M + 1.625M) = $38/sh.
    assert_eq!(audit.dilutive_tranche_count, 1);
    assert_eq!(audit.dilutive_warrant_shares, 1_625_000);
    assert_eq!(
        audit.min_post_exercise_bvps,
        RationalI128 { num: 38, den: 1 }
    );
    // Full exercise BVPS = (130M + 80.25M) / 5.375M = 841/21.5 = 1682/43 > 38.
    assert_eq!(
        audit.full_exercise_bvps,
        RationalI128 {
            num: 1_682,
            den: 43
        }
    );
    // 5% return on $80.25M proceeds = $4,012,500 -> total NI $17,012,500 / 5,375,000.
    assert_eq!(
        audit.incremental_proceeds_earnings,
        RationalU128 {
            num: 4_012_500,
            den: 1
        }
    );
    assert_eq!(
        audit.full_exercise_eps_at_proceeds_rate,
        RationalI128 {
            num: 1_361,
            den: 430
        }
    );

    // Negative book equity: every non-negative strike is anti-dilutive for BVPS.
    let neg_eq = evaluate_warrant_dilution(
        KernelWarrantDilutionInput {
            common_book_equity: -100,
            ..input
        },
        &tranches,
    )
    .unwrap();
    assert_eq!(neg_eq.dilutive_tranche_count, 0);
    assert_eq!(neg_eq.min_post_exercise_bvps, neg_eq.basic_bvps);

    // Rejections.
    assert_eq!(
        evaluate_warrant_dilution(
            KernelWarrantDilutionInput {
                basic_shares: 0,
                ..input
            },
            &[]
        ),
        Err(WarrantDilutionKernelError::ZeroBasicShares)
    );
    assert_eq!(
        evaluate_warrant_dilution(
            KernelWarrantDilutionInput {
                proceeds_return_den: 0,
                ..input
            },
            &[]
        ),
        Err(WarrantDilutionKernelError::ZeroProceedsReturnDenominator)
    );
    assert_eq!(
        evaluate_warrant_dilution(
            input,
            &[KernelWarrantTranche {
                warrant_shares: 0,
                exercise_proceeds: 10
            }]
        ),
        Err(WarrantDilutionKernelError::ZeroWarrantShares(0))
    );
    assert_eq!(
        evaluate_warrant_dilution(input, &[tranches[0]; MAX_WARRANT_TRANCHES + 1]),
        Err(WarrantDilutionKernelError::TooManyTranches)
    );
}

#[test]
fn dividend_policy_atchison_union_pacific_and_stock_dividend_conservation() {
    use crate::dividend_policy::{KernelDividendPolicyInput, evaluate_dividend_policy};

    // High-retention railroad (Atchison style, Ch. 29, p. 388): opening equity
    // $200M, earned surplus $50M, 1M shares, NI $20M (10% ROE), cash div $6M
    // (30% payout, 70% retention -> 7% sustainable book growth), plus a 10%
    // stock dividend capitalizing $100 par/share ($10M surplus transfer).
    let out = evaluate_dividend_policy(KernelDividendPolicyInput {
        opening_common_book_equity: 200_000_000,
        opening_earned_surplus: 50_000_000,
        opening_common_shares: 1_000_000,
        net_income_to_common: 20_000_000,
        cash_dividends: 6_000_000,
        stock_dividend_num: 10,
        stock_dividend_den: 100,
        capitalized_surplus_per_new_share: 100,
        sample_holder_shares: 25_000,
    })
    .unwrap();
    assert_eq!(out.retained_earnings, 14_000_000);
    assert_eq!(out.ending_common_book_equity, 214_000_000);
    assert_eq!(
        out.new_stock_dividend_shares,
        RationalU128 {
            num: 100_000,
            den: 1
        }
    );
    assert_eq!(
        out.ending_common_shares,
        RationalU128 {
            num: 1_100_000,
            den: 1
        }
    );
    assert_eq!(
        out.stock_dividend_surplus_transfer,
        RationalU128 {
            num: 10_000_000,
            den: 1
        }
    );
    assert_eq!(
        out.ending_earned_surplus,
        RationalI128 {
            num: 54_000_000,
            den: 1
        }
    );
    assert!(!out.earned_surplus_depleted);
    assert_eq!(out.roe, RationalI128 { num: 1, den: 10 });
    assert_eq!(out.payout_ratio, Some(RationalU128 { num: 3, den: 10 }));
    assert_eq!(out.retention_ratio, Some(RationalI128 { num: 7, den: 10 }));
    assert_eq!(
        out.dividend_coverage,
        Some(RationalU128 { num: 10, den: 3 })
    );
    assert_eq!(
        out.sustainable_book_growth_rate,
        RationalI128 { num: 7, den: 100 }
    );
    // Stock dividend preserves holder ownership exactly (25,000/1M == 27,500/1.1M == 1/40).
    assert_eq!(
        out.holder_ownership_before,
        RationalU128 { num: 1, den: 40 }
    );
    assert_eq!(out.holder_ownership_after, out.holder_ownership_before);

    // Excessive stock dividend depletes earned surplus without changing total book equity.
    let depleted = evaluate_dividend_policy(KernelDividendPolicyInput {
        opening_common_book_equity: 200_000_000,
        opening_earned_surplus: 50_000_000,
        opening_common_shares: 1_000_000,
        net_income_to_common: 20_000_000,
        cash_dividends: 6_000_000,
        stock_dividend_num: 20,
        stock_dividend_den: 100,
        capitalized_surplus_per_new_share: 100,
        sample_holder_shares: 25_000,
    })
    .unwrap();
    assert_eq!(depleted.ending_common_book_equity, 214_000_000);
    assert!(depleted.earned_surplus_depleted);
    assert_eq!(
        depleted.ending_earned_surplus,
        RationalI128 {
            num: 44_000_000,
            den: 1
        }
    );
}

#[test]
fn dividend_policy_validation_and_zero_stock_dividend() {
    use crate::dividend_policy::{
        DividendPolicyKernelError, KernelDividendPolicyInput, evaluate_dividend_policy,
    };

    let base = KernelDividendPolicyInput {
        opening_common_book_equity: 100,
        opening_earned_surplus: 20,
        opening_common_shares: 10,
        net_income_to_common: 10,
        cash_dividends: 4,
        stock_dividend_num: 0,
        stock_dividend_den: 1,
        capitalized_surplus_per_new_share: 10,
        sample_holder_shares: 5,
    };
    let zero_sd = evaluate_dividend_policy(base).unwrap();
    assert_eq!(
        zero_sd.new_stock_dividend_shares,
        RationalU128 { num: 0, den: 1 }
    );
    assert_eq!(
        zero_sd.stock_dividend_surplus_transfer,
        RationalU128 { num: 0, den: 1 }
    );
    assert_eq!(zero_sd.post_stock_dividend_eps, zero_sd.pre_split_eps);
    assert_eq!(
        zero_sd.post_stock_dividend_ending_bvps,
        zero_sd.pre_split_ending_bvps
    );

    assert_eq!(
        evaluate_dividend_policy(KernelDividendPolicyInput {
            opening_common_book_equity: 0,
            ..base
        }),
        Err(DividendPolicyKernelError::ZeroOpeningBookEquity)
    );
    assert_eq!(
        evaluate_dividend_policy(KernelDividendPolicyInput {
            opening_common_shares: 0,
            ..base
        }),
        Err(DividendPolicyKernelError::ZeroOpeningShares)
    );
    assert_eq!(
        evaluate_dividend_policy(KernelDividendPolicyInput {
            stock_dividend_den: 0,
            ..base
        }),
        Err(DividendPolicyKernelError::ZeroStockDividendDenominator)
    );
    assert_eq!(
        evaluate_dividend_policy(KernelDividendPolicyInput {
            sample_holder_shares: 11,
            ..base
        }),
        Err(DividendPolicyKernelError::SampleHolderExceedsTotalShares)
    );

    // Wide cancellation boundary: retained = 1, transfer = 2^127 + 1 => i128::MIN.
    let wide_cancel = evaluate_dividend_policy(KernelDividendPolicyInput {
        opening_common_book_equity: 1,
        opening_earned_surplus: 0,
        opening_common_shares: 1,
        net_income_to_common: 1,
        cash_dividends: 0,
        stock_dividend_num: 1,
        stock_dividend_den: 1,
        capitalized_surplus_per_new_share: (1_u128 << 127) + 1,
        sample_holder_shares: 1,
    })
    .unwrap();
    assert_eq!(
        wide_cancel.net_earned_surplus_change,
        RationalI128 {
            num: i128::MIN,
            den: 1
        }
    );
    assert_eq!(
        wide_cancel.ending_earned_surplus,
        RationalI128 {
            num: i128::MIN,
            den: 1
        }
    );
    assert!(wide_cancel.earned_surplus_depleted);
}

proptest! {
    #[test]
    fn proptest_warrant_min_bvps_matches_bruteforce_all_subsets(
        book_equity in -10_000_i128..=20_000_i128,
        basic_shares in 1_u128..=5_000_u128,
        raw_tranches in prop::collection::vec((1_u128..=2_000_u128, 0_u128..=10_000_u128), 0..=6),
    ) {
        use crate::warrant_dilution::{
            KernelWarrantDilutionInput, KernelWarrantTranche, evaluate_warrant_dilution,
        };

        let tranches: Vec<KernelWarrantTranche> = raw_tranches
            .into_iter()
            .map(|(warrant_shares, exercise_proceeds)| KernelWarrantTranche {
                warrant_shares,
                exercise_proceeds,
            })
            .collect();
        let audit = evaluate_warrant_dilution(
            KernelWarrantDilutionInput {
                common_book_equity: book_equity,
                net_income_to_common: 1_000,
                basic_shares,
                proceeds_return_num: 1,
                proceeds_return_den: 20,
            },
            &tranches,
        )
        .unwrap();

        let min_num = audit.min_post_exercise_bvps.num;
        let min_den = i128::try_from(audit.min_post_exercise_bvps.den).unwrap();
        let mut attained = false;

        for mask in 0_usize..(1_usize << tranches.len()) {
            let mut sub_eq = book_equity;
            let mut sub_sh = i128::try_from(basic_shares).unwrap();
            for (idx, t) in tranches.iter().enumerate() {
                if (mask & (1 << idx)) != 0 {
                    sub_eq += i128::try_from(t.exercise_proceeds).unwrap();
                    sub_sh += i128::try_from(t.warrant_shares).unwrap();
                }
            }
            // min_num / min_den <= sub_eq / sub_sh
            prop_assert!(min_num * sub_sh <= sub_eq * min_den);
            if min_num * sub_sh == sub_eq * min_den {
                attained = true;
            }
        }
        prop_assert!(attained);
    }

    #[test]
    fn proptest_debt_discount_conservation_and_coverage_illusion(
        ebit in 1_i128..=50_000_i128,
        reported_ni in -20_000_i128..=50_000_i128,
        raw_tranches in prop::collection::vec(
            (100_u128..=10_000_u128, 50_u128..=12_000_u128, 1_u128..=30_u128, 1_u128..=1_000_u128, -200_i128..=200_i128, 0_u128..=5_000_u128),
            1..=5,
        ),
    ) {
        use crate::debt_discount::{KernelDebtDiscountTranche, evaluate_debt_discount};

        let tranches: Vec<KernelDebtDiscountTranche> = raw_tranches
            .into_iter()
            .map(|(face_value, net_proceeds, term_periods, annual_nominal_coupon, reported_amortization_in_income, discount_written_off_to_surplus)| {
                KernelDebtDiscountTranche {
                    face_value,
                    net_proceeds,
                    term_periods,
                    annual_nominal_coupon,
                    reported_amortization_in_income,
                    discount_written_off_to_surplus,
                }
            })
            .collect();
        let audit = evaluate_debt_discount(ebit, reported_ni, &tranches).unwrap();

        // Earnings + interest conservation: restated_ni + effective_interest == reported_ni + reported_interest.
        let eff_den = i128::try_from(audit.total_effective_interest_cost.den).unwrap();
        let ni_den = i128::try_from(audit.restated_net_income.den).unwrap();
        let lhs_num = audit.restated_net_income.num * eff_den
            + audit.total_effective_interest_cost.num * ni_den;
        let lhs_den = ni_den * eff_den;
        let rhs = reported_ni + audit.total_reported_interest_expense;
        prop_assert_eq!(lhs_num, rhs * lhs_den);

        // Coverage illusion: if 0 < reported_interest < effective_interest, effective_cov < reported_cov.
        if audit.total_reported_interest_expense > 0
            && audit.total_effective_interest_cost.num
                > audit.total_reported_interest_expense * eff_den
        {
            let rep_c = audit.reported_coverage_ratio.unwrap();
            let eff_c = audit.effective_coverage_ratio.unwrap();
            prop_assert!(eff_c.num * rep_c.den < rep_c.num * eff_c.den);
        }
    }

    #[test]
    fn proptest_dividend_policy_sustainable_growth_and_ownership_invariance(
        opening_eq in 100_u128..=50_000_u128,
        opening_surplus in -5_000_i128..=20_000_i128,
        opening_shares in 10_u128..=10_000_u128,
        ni in 1_i128..=10_000_i128,
        cash_div in 0_u128..=12_000_u128,
        sd_num in 0_u128..=50_u128,
        sd_den in 1_u128..=100_u128,
        cap_per_share in 0_u128..=100_u128,
        holder_frac in 0_u128..=100_u128,
    ) {
        use crate::dividend_policy::{KernelDividendPolicyInput, evaluate_dividend_policy};

        let sample_holder_shares = (opening_shares * holder_frac) / 100;
        let out = evaluate_dividend_policy(KernelDividendPolicyInput {
            opening_common_book_equity: opening_eq,
            opening_earned_surplus: opening_surplus,
            opening_common_shares: opening_shares,
            net_income_to_common: ni,
            cash_dividends: cash_div,
            stock_dividend_num: sd_num,
            stock_dividend_den: sd_den,
            capitalized_surplus_per_new_share: cap_per_share,
            sample_holder_shares,
        })
        .unwrap();

        // Ownership invariance across arbitrary stock dividends.
        prop_assert_eq!(out.holder_ownership_after, out.holder_ownership_before);
        // Payout + retention == 1 and g == retention * ROE.
        let p = out.payout_ratio.unwrap();
        let b = out.retention_ratio.unwrap();
        let p_num = i128::try_from(p.num).unwrap();
        let p_den = i128::try_from(p.den).unwrap();
        let b_den = i128::try_from(b.den).unwrap();
        let roe_den = i128::try_from(out.roe.den).unwrap();
        let g_den = i128::try_from(out.sustainable_book_growth_rate.den).unwrap();
        prop_assert_eq!(p_num * b_den + b.num * p_den, p_den * b_den);
        prop_assert_eq!(
            out.sustainable_book_growth_rate.num * b_den * roe_den,
            b.num * out.roe.num * g_den
        );
    }

    #[test]
    fn proptest_depletion_conservation_and_dividend_return_of_capital(
        opening_units in 100_u128..=50_000_u128,
        cost_base in 0_u128..=100_000_u128,
        raw_periods in proptest::collection::vec(
            (0_u128..=5_000_u128, -5_000_i128..=20_000_i128, 0_u128..=5_000_u128, 0_u128..=5_000_u128, 0_u128..=5_000_u128, 0_u128..=10_000_u128),
            1..=6,
        ),
    ) {
        use crate::depletion::{
            KernelDepletionInput, KernelDepletionPeriod, evaluate_wasting_asset_depletion,
        };

        let mut remaining = opening_units;
        let mut periods = Vec::with_capacity(raw_periods.len());
        for (ext, rep_ni, rep_dep, cap_dev, amort_dev, cash_div) in raw_periods {
            let units_extracted = ext.min(remaining);
            remaining -= units_extracted;
            periods.push(KernelDepletionPeriod {
                units_extracted,
                reported_net_income: rep_ni,
                reported_depletion_in_income: rep_dep,
                capitalized_development_costs: cap_dev,
                amortized_development_in_income: amort_dev,
                cash_dividends_paid: cash_div,
            });
        }
        let audit = evaluate_wasting_asset_depletion(
            KernelDepletionInput {
                opening_recoverable_units: opening_units,
                depletable_cost_base: cost_base,
            },
            &periods,
        )
        .unwrap();

        prop_assert_eq!(
            audit.remaining_recoverable_units + audit.total_units_extracted,
            opening_units
        );
        // Earnings + charges conservation.
        let rni_den = i128::try_from(audit.restated_net_income.den).unwrap();
        let td_num = i128::try_from(audit.total_true_depletion.num).unwrap();
        let td_den = i128::try_from(audit.total_true_depletion.den).unwrap();
        let lhs = audit.restated_net_income.num * td_den + td_num * rni_den;
        let rhs_int = audit.total_reported_net_income
            + i128::try_from(audit.total_reported_depletion).unwrap()
            + i128::try_from(audit.total_amortized_development).unwrap()
            - i128::try_from(audit.total_capitalized_development).unwrap();
        prop_assert_eq!(lhs, rhs_int * rni_den * td_den);

        // Dividend return-of-capital conservation.
        let f = audit.true_earnings_funded_dividends;
        let c = audit.capital_return_dividends;
        prop_assert_eq!(
            f.num * c.den + c.num * f.den,
            audit.total_cash_dividends * f.den * c.den
        );
        prop_assert_eq!(audit.dividend_contains_return_of_capital, c.num > 0);
    }

    #[test]
    fn proptest_debt_maturity_telescoping_and_peak_shortfall_sufficiency(
        opening_cash in 0_u128..=20_000_u128,
        other_quick in 0_u128..=20_000_u128,
        inventory in 0_u128..=20_000_u128,
        trade_cl in 1_u128..=20_000_u128,
        bank_debt in 0_u128..=20_000_u128,
        beyond_debt in 0_u128..=50_000_u128,
        raw_horizons in proptest::collection::vec(
            (0_u128..=15_000_u128, 0_u128..=5_000_u128, -10_000_i128..=20_000_i128, 0_u128..=8_000_u128),
            1..=8,
        ),
    ) {
        use crate::debt_maturity::{
            KernelDebtMaturityInput, KernelMaturityHorizon, evaluate_debt_maturity_wall,
        };

        let horizons: Vec<_> = raw_horizons
            .into_iter()
            .map(|(p, sf, ocf, div)| KernelMaturityHorizon {
                scheduled_principal_maturing: p,
                sinking_fund_payment: sf,
                projected_operating_cash_after_capex: ocf,
                scheduled_dividends: div,
            })
            .collect();
        let base_input = KernelDebtMaturityInput {
            opening_unrestricted_cash: opening_cash,
            other_quick_current_assets: other_quick,
            inventory,
            other_current_assets: 0,
            trade_current_liabilities: trade_cl,
            short_term_bank_debt: bank_debt,
            intercompany_current_debt: 0,
            beyond_horizon_funded_debt: beyond_debt,
        };
        let audit = evaluate_debt_maturity_wall(base_input, &horizons).unwrap();

        prop_assert!(audit.min_cash_after_dividends <= audit.min_cash_before_dividends);
        if audit.refinancing_required {
            prop_assert!(audit.dividend_suspension_required);
            prop_assert!(audit.first_refinancing_wall_horizon.is_some());
            prop_assert!(audit.peak_refinancing_shortfall > 0);
        } else {
            prop_assert_eq!(audit.first_refinancing_wall_horizon, None);
            prop_assert_eq!(audit.peak_refinancing_shortfall, 0);
        }

        // Adding exact peak_refinancing_shortfall to opening cash eliminates the refinancing wall.
        let cured = evaluate_debt_maturity_wall(
            KernelDebtMaturityInput {
                opening_unrestricted_cash: opening_cash + audit.peak_refinancing_shortfall,
                ..base_input
            },
            &horizons,
        )
        .unwrap();
        prop_assert!(!cured.refinancing_required);
        prop_assert!(cured.min_cash_before_dividends >= 0);
    }

    #[test]
    fn proptest_income_source_cost_interest_equivalence_and_blended_return(
        rev in 1_000_u128..=50_000_u128,
        burden in 0_u128..=40_000_u128,
        split_pct in 0_u128..=100_u128,
        passive_inc in -5_000_i128..=15_000_i128,
        op_cap in 100_u128..=50_000_u128,
        passive_assets in 100_u128..=50_000_u128,
        shares in 10_u128..=10_000_u128,
        shift_num in -50_i128..=50_i128,
        shift_den in 1_u128..=100_u128,
    ) {
        use crate::income_source::{KernelIncomeSourceInput, evaluate_income_source};

        let burden = burden.min(rev - 1);
        let cost_b = (burden * split_pct) / 100;
        let chg_b = burden - cost_b;
        let out_b = evaluate_income_source(KernelIncomeSourceInput {
            operating_revenue: rev,
            operating_costs: cost_b,
            senior_fixed_charges: chg_b,
            passive_investment_income: passive_inc,
            operating_book_capital: op_cap,
            passive_investment_assets: passive_assets,
            common_shares: shares,
            selling_price_shift_num: shift_num,
            selling_price_shift_den: shift_den,
        })
        .unwrap();
        let out_c = evaluate_income_source(KernelIncomeSourceInput {
            operating_revenue: rev,
            operating_costs: burden,
            senior_fixed_charges: 0,
            passive_investment_income: passive_inc,
            operating_book_capital: op_cap,
            passive_investment_assets: passive_assets,
            common_shares: shares,
            selling_price_shift_num: shift_num,
            selling_price_shift_den: shift_den,
        })
        .unwrap();

        // Ch. 41 p. 526 Company B == Company C cost-interest equivalence.
        prop_assert_eq!(out_b.common_operating_earnings, out_c.common_operating_earnings);
        prop_assert_eq!(out_b.net_operating_margin, out_c.net_operating_margin);
        prop_assert_eq!(out_b.price_leverage_multiplier, out_c.price_leverage_multiplier);
        prop_assert_eq!(
            out_b.shifted_common_operating_earnings,
            out_c.shifted_common_operating_earnings
        );
        prop_assert_eq!(out_b.shifted_earnings_change_pct, out_c.shifted_earnings_change_pct);

        // Blended return is exact capital-weighted average of operating return and passive yield.
        let r_op = out_b.operating_return_on_operating_capital.unwrap();
        let r_inv = out_b.passive_investment_yield.unwrap();
        let r_bl = out_b.blended_return_on_total_capital.unwrap();
        let op_d = i128::try_from(r_op.den).unwrap();
        let inv_d = i128::try_from(r_inv.den).unwrap();
        let bl_d = i128::try_from(r_bl.den).unwrap();
        let op_k = i128::try_from(op_cap).unwrap();
        let inv_k = i128::try_from(passive_assets).unwrap();
        let tot_k = i128::try_from(out_b.total_book_capital).unwrap();
        prop_assert_eq!(
            tot_k * r_bl.num * op_d * inv_d,
            (op_k * r_op.num * inv_d + inv_k * r_inv.num * op_d) * bl_d
        );
    }
}

#[test]
fn depletion_anaconda_marland_oil_and_return_of_capital() {
    use crate::depletion::{
        KernelDepletionInput, KernelDepletionPeriod, evaluate_wasting_asset_depletion,
    };

    // Mining company omitting depletion while paying out "covered" reported earnings.
    let anaconda = evaluate_wasting_asset_depletion(
        KernelDepletionInput {
            opening_recoverable_units: 1_000_000,
            depletable_cost_base: 10_000_000,
        },
        &[KernelDepletionPeriod {
            units_extracted: 100_000,
            reported_net_income: 1_200_000,
            reported_depletion_in_income: 0,
            capitalized_development_costs: 0,
            amortized_development_in_income: 0,
            cash_dividends_paid: 1_000_000,
        }],
    )
    .unwrap();
    assert_eq!(
        anaconda.unit_depletion_cost,
        RationalU128 { num: 10, den: 1 }
    );
    assert_eq!(
        anaconda.total_true_depletion,
        RationalU128 {
            num: 1_000_000,
            den: 1
        }
    );
    assert_eq!(
        anaconda.restated_net_income,
        RationalI128 {
            num: 200_000,
            den: 1
        }
    );
    assert_eq!(
        anaconda.true_earnings_funded_dividends,
        RationalU128 {
            num: 200_000,
            den: 1
        }
    );
    assert_eq!(
        anaconda.capital_return_dividends,
        RationalU128 {
            num: 800_000,
            den: 1
        }
    );
    assert!(anaconda.dividend_contains_return_of_capital);
    assert_eq!(
        anaconda.remaining_reserve_life_periods,
        Some(RationalU128 { num: 9, den: 1 })
    );

    // Marland Oil 1925 vs 1926 drilling capitalization policy switch: restated earnings invariant.
    let marland_cap = evaluate_wasting_asset_depletion(
        KernelDepletionInput {
            opening_recoverable_units: 100_000,
            depletable_cost_base: 2_000_000,
        },
        &[KernelDepletionPeriod {
            units_extracted: 10_000,
            reported_net_income: 14_799_000,
            reported_depletion_in_income: 200_000,
            capitalized_development_costs: 9_000_000,
            amortized_development_in_income: 3_000_000,
            cash_dividends_paid: 0,
        }],
    )
    .unwrap();
    let marland_exp = evaluate_wasting_asset_depletion(
        KernelDepletionInput {
            opening_recoverable_units: 100_000,
            depletable_cost_base: 2_000_000,
        },
        &[KernelDepletionPeriod {
            units_extracted: 10_000,
            reported_net_income: 8_799_000,
            reported_depletion_in_income: 200_000,
            capitalized_development_costs: 0,
            amortized_development_in_income: 0,
            cash_dividends_paid: 0,
        }],
    )
    .unwrap();
    assert_eq!(
        marland_cap.restated_net_income,
        marland_exp.restated_net_income
    );
    assert_eq!(
        marland_cap.total_earnings_overstatement,
        RationalI128 {
            num: 6_000_000,
            den: 1
        }
    );
    assert_eq!(
        marland_exp.total_earnings_overstatement,
        RationalI128 { num: 0, den: 1 }
    );
}

#[test]
fn depletion_validation_and_overdrawn_reserves() {
    use crate::depletion::{
        DepletionKernelError, KernelDepletionInput, KernelDepletionPeriod,
        evaluate_wasting_asset_depletion,
    };

    // Reserves overdrawn rejected cleanly before overflow.
    assert_eq!(
        evaluate_wasting_asset_depletion(
            KernelDepletionInput {
                opening_recoverable_units: 100,
                depletable_cost_base: 1_000,
            },
            &[KernelDepletionPeriod {
                units_extracted: 101,
                reported_net_income: 0,
                reported_depletion_in_income: 0,
                capitalized_development_costs: 0,
                amortized_development_in_income: 0,
                cash_dividends_paid: 0,
            }],
        ),
        Err(DepletionKernelError::ReservesOverdrawn)
    );
}

#[test]
fn debt_maturity_stokely_bmt_and_fisk_rubber() {
    use crate::debt_maturity::{
        DebtMaturityKernelError, KernelDebtMaturityInput, KernelMaturityHorizon,
        evaluate_debt_maturity_wall,
    };

    // Stokely Brothers May 1937 ($000): CA 9,499, CL 3,286, 1-3 yr bank loans 3,000.
    let stokely = evaluate_debt_maturity_wall(
        KernelDebtMaturityInput {
            opening_unrestricted_cash: 2_176,
            other_quick_current_assets: 0,
            inventory: 7_323,
            other_current_assets: 0,
            trade_current_liabilities: 1_286,
            short_term_bank_debt: 2_000,
            intercompany_current_debt: 0,
            beyond_horizon_funded_debt: 0,
        },
        &[
            KernelMaturityHorizon {
                scheduled_principal_maturing: 1_000,
                sinking_fund_payment: 0,
                projected_operating_cash_after_capex: -353,
                scheduled_dividends: 200,
            },
            KernelMaturityHorizon {
                scheduled_principal_maturing: 2_000,
                sinking_fund_payment: 0,
                projected_operating_cash_after_capex: -713,
                scheduled_dividends: 200,
            },
        ],
    )
    .unwrap();
    assert_eq!(stokely.total_current_assets, 9_499);
    assert_eq!(stokely.total_reported_current_liabilities, 3_286);
    assert_eq!(stokely.augmented_current_liabilities, 6_286);
    assert_eq!(
        stokely.reported_current_ratio,
        Some(RationalU128 {
            num: 9_499,
            den: 3_286
        })
    );
    // 9_499 / 6_286 = (7 * 1_357) / (7 * 898).
    assert_eq!(
        stokely.maturity_adjusted_current_ratio,
        Some(RationalU128 {
            num: 1_357,
            den: 898
        })
    );
    assert!(stokely.refinancing_required);
    assert_eq!(stokely.first_refinancing_wall_horizon, Some(1));
    assert_eq!(stokely.peak_refinancing_shortfall, 1_890);

    // Brooklyn-Manhattan Transit 1932 regime: suspending dividends cures the maturity wall.
    let bmt = evaluate_debt_maturity_wall(
        KernelDebtMaturityInput {
            opening_unrestricted_cash: 2_000,
            other_quick_current_assets: 1_000,
            inventory: 0,
            other_current_assets: 0,
            trade_current_liabilities: 1_000,
            short_term_bank_debt: 500,
            intercompany_current_debt: 0,
            beyond_horizon_funded_debt: 20_000,
        },
        &[KernelMaturityHorizon {
            scheduled_principal_maturing: 4_000,
            sinking_fund_payment: 500,
            projected_operating_cash_after_capex: 3_000,
            scheduled_dividends: 1_000,
        }],
    )
    .unwrap();
    assert!(!bmt.refinancing_required);
    assert!(bmt.dividend_suspension_required);
    assert!(bmt.dividend_suspension_cures_shortfall);
    assert_eq!(bmt.min_cash_before_dividends, 500);
    assert_eq!(bmt.min_cash_after_dividends, -500);

    assert_eq!(
        evaluate_debt_maturity_wall(
            KernelDebtMaturityInput {
                opening_unrestricted_cash: 0,
                other_quick_current_assets: 0,
                inventory: 0,
                other_current_assets: 0,
                trade_current_liabilities: 0,
                short_term_bank_debt: 0,
                intercompany_current_debt: 0,
                beyond_horizon_funded_debt: 0,
            },
            &[],
        ),
        Err(DebtMaturityKernelError::EmptyHorizons)
    );
}

#[test]
fn income_source_copper_companies_and_northern_pipe_line() {
    use crate::income_source::{
        IncomeSourceKernelError, KernelIncomeSourceInput, evaluate_income_source,
    };

    // Ch. 41, pp. 525-526: copper rises 10c -> 13c (+30%).
    let co_a = evaluate_income_source(KernelIncomeSourceInput {
        operating_revenue: 10_000,
        operating_costs: 7_000,
        senior_fixed_charges: 0,
        passive_investment_income: 0,
        operating_book_capital: 30_000,
        passive_investment_assets: 0,
        common_shares: 1_000,
        selling_price_shift_num: 3,
        selling_price_shift_den: 10,
    })
    .unwrap();
    let co_b = evaluate_income_source(KernelIncomeSourceInput {
        operating_revenue: 10_000,
        operating_costs: 7_000,
        senior_fixed_charges: 2_000,
        passive_investment_income: 0,
        operating_book_capital: 10_000,
        passive_investment_assets: 0,
        common_shares: 1_000,
        selling_price_shift_num: 3,
        selling_price_shift_den: 10,
    })
    .unwrap();
    let co_c = evaluate_income_source(KernelIncomeSourceInput {
        operating_revenue: 10_000,
        operating_costs: 9_000,
        senior_fixed_charges: 0,
        passive_investment_income: 0,
        operating_book_capital: 10_000,
        passive_investment_assets: 0,
        common_shares: 1_000,
        selling_price_shift_num: 3,
        selling_price_shift_den: 10,
    })
    .unwrap();
    assert_eq!(
        co_a.shifted_earnings_change_pct,
        Some(RationalI128 { num: 1, den: 1 }) // +100%
    );
    assert_eq!(
        co_b.shifted_earnings_change_pct,
        Some(RationalI128 { num: 3, den: 1 }) // +300%
    );
    assert_eq!(
        co_c.shifted_earnings_change_pct,
        Some(RationalI128 { num: 3, den: 1 }) // +300%, identical to Company B
    );
    assert_eq!(
        co_b.price_leverage_multiplier,
        co_c.price_leverage_multiplier
    );

    // Northern Pipe Line (Ch. 41, p. 528): $80/share Liberty Bonds yielding 4% ($3.20/sh)
    // alongside pipeline operations ($2.92/sh).
    let npl = evaluate_income_source(KernelIncomeSourceInput {
        operating_revenue: 250_000,
        operating_costs: 133_200,
        senior_fixed_charges: 0,
        passive_investment_income: 128_000,
        operating_book_capital: 800_000,
        passive_investment_assets: 3_200_000,
        common_shares: 40_000,
        selling_price_shift_num: 0,
        selling_price_shift_den: 1,
    })
    .unwrap();
    assert_eq!(
        npl.passive_assets_per_share,
        RationalU128 { num: 80, den: 1 }
    );
    assert_eq!(
        npl.passive_investment_yield,
        Some(RationalI128 { num: 1, den: 25 }) // 4%
    );
    assert_eq!(
        npl.operating_eps,
        RationalI128 { num: 73, den: 25 } // $2.92/sh
    );
    assert_eq!(
        npl.passive_eps,
        RationalI128 { num: 16, den: 5 } // $3.20/sh
    );
    assert_eq!(
        evaluate_income_source(KernelIncomeSourceInput {
            operating_revenue: 100,
            operating_costs: 50,
            senior_fixed_charges: 0,
            passive_investment_income: 0,
            operating_book_capital: 100,
            passive_investment_assets: 0,
            common_shares: 0,
            selling_price_shift_num: 0,
            selling_price_shift_den: 1,
        }),
        Err(IncomeSourceKernelError::ZeroCommonShares)
    );
}

#[test]
fn batch7_boundary_cancellations_without_premature_narrowing() {
    use crate::debt_maturity::{
        KernelDebtMaturityInput, KernelMaturityHorizon, evaluate_debt_maturity_wall,
    };
    use crate::depletion::{
        KernelDepletionInput, KernelDepletionPeriod, evaluate_wasting_asset_depletion,
    };
    use crate::income_source::{KernelIncomeSourceInput, evaluate_income_source};

    // Depletion cancellation: reported depletion and true depletion both u128::MAX
    // cancel before adjusting reported net income of 1.
    let dep = evaluate_wasting_asset_depletion(
        KernelDepletionInput {
            opening_recoverable_units: 1,
            depletable_cost_base: u128::MAX,
        },
        &[KernelDepletionPeriod {
            units_extracted: 1,
            reported_net_income: 1,
            reported_depletion_in_income: u128::MAX,
            capitalized_development_costs: 0,
            amortized_development_in_income: 0,
            cash_dividends_paid: 0,
        }],
    )
    .unwrap();
    assert_eq!(
        dep.depletion_understatement,
        RationalI128 { num: 0, den: 1 }
    );
    assert_eq!(
        dep.total_earnings_overstatement,
        RationalI128 { num: 0, den: 1 }
    );
    assert_eq!(dep.restated_net_income, RationalI128 { num: 1, den: 1 });

    // Income source cancellation: rev = i128::MAX, shift = -4/5 has intermediate
    // revenue product 4 * i128::MAX > u128::MAX, but net shifted earnings = i128::MAX / 5.
    let inc = evaluate_income_source(KernelIncomeSourceInput {
        operating_revenue: i128::MAX as u128,
        operating_costs: 0,
        senior_fixed_charges: 0,
        passive_investment_income: 0,
        operating_book_capital: 0,
        passive_investment_assets: 0,
        common_shares: 1,
        selling_price_shift_num: -4,
        selling_price_shift_den: 5,
    })
    .unwrap();
    assert_eq!(
        inc.shifted_common_operating_earnings,
        RationalI128 {
            num: i128::MAX,
            den: 5
        }
    );

    // Debt maturity wide excursion: opening cash = i128::MAX with +1 then -1
    // temporarily exceeds i128::MAX at horizon 0 while ending and min cash are i128::MAX.
    let mat = evaluate_debt_maturity_wall(
        KernelDebtMaturityInput {
            opening_unrestricted_cash: i128::MAX as u128,
            other_quick_current_assets: 0,
            inventory: 0,
            other_current_assets: 0,
            trade_current_liabilities: 0,
            short_term_bank_debt: 0,
            intercompany_current_debt: 0,
            beyond_horizon_funded_debt: 0,
        },
        &[
            KernelMaturityHorizon {
                scheduled_principal_maturing: 0,
                sinking_fund_payment: 0,
                projected_operating_cash_after_capex: 1,
                scheduled_dividends: 0,
            },
            KernelMaturityHorizon {
                scheduled_principal_maturing: 0,
                sinking_fund_payment: 0,
                projected_operating_cash_after_capex: -1,
                scheduled_dividends: 0,
            },
        ],
    )
    .unwrap();
    assert_eq!(mat.ending_cash_before_dividends, i128::MAX);
    assert_eq!(mat.min_cash_before_dividends, i128::MAX);
    assert!(!mat.refinancing_required);
}

#[test]
fn book_tax_park_tilford_and_united_cigar_cases() {
    use crate::book_tax_divergence::{
        BookTaxKernelError, KernelBookTaxPeriod, evaluate_book_tax_divergence,
    };

    // Park and Tilford 1929-1930 (Ch. 33, pp. 436-438): $1,000,000 goodwill
    // write-up deducted from expenses and $229,000 charged directly to surplus.
    let pt = evaluate_book_tax_divergence(&[
        KernelBookTaxPeriod {
            reported_pretax_income: 1_076_000,
            current_tax_accrued: 81_623,
            statutory_tax_rate_num: 11,
            statutory_tax_rate_den: 100,
            intangible_writeup_padding: 600_000,
            direct_surplus_charges: 0,
        },
        KernelBookTaxPeriod {
            reported_pretax_income: 125_000,
            current_tax_accrued: 0,
            statutory_tax_rate_num: 12,
            statutory_tax_rate_den: 100,
            intangible_writeup_padding: 400_000,
            direct_surplus_charges: 229_000,
        },
    ])
    .unwrap();
    assert_eq!(pt.period_count, 2);
    assert_eq!(pt.total_reported_pretax_income, 1_201_000);
    assert_eq!(pt.total_intangible_padding, 1_000_000);
    assert_eq!(pt.total_direct_surplus_charges, 229_000);
    assert_eq!(pt.adjusted_pretax_income, -28_000);
    assert_eq!(
        pt.total_implied_taxable_income,
        RationalU128 {
            num: 8_162_300,
            den: 11,
        }
    );
    assert_eq!(pt.book_exceeds_tax_period_count, 2);
    assert_eq!(pt.padded_period_count, 2);
    assert!(pt.has_padding_or_surplus_artifice);
    assert!(pt.effective_tax_rate.is_some());
    assert!(pt.adjusted_effective_tax_rate.is_none());

    // Exact statutory match across changing rates (13%, 13.5%, 12%, 11%): zero divergence.
    let clean = evaluate_book_tax_divergence(&[
        KernelBookTaxPeriod {
            reported_pretax_income: 100_000,
            current_tax_accrued: 13_000,
            statutory_tax_rate_num: 13,
            statutory_tax_rate_den: 100,
            intangible_writeup_padding: 0,
            direct_surplus_charges: 0,
        },
        KernelBookTaxPeriod {
            reported_pretax_income: 200_000,
            current_tax_accrued: 27_000,
            statutory_tax_rate_num: 27,
            statutory_tax_rate_den: 200,
            intangible_writeup_padding: 0,
            direct_surplus_charges: 0,
        },
    ])
    .unwrap();
    assert_eq!(
        clean.total_implied_taxable_income,
        RationalU128 {
            num: 300_000,
            den: 1,
        }
    );
    assert_eq!(
        clean.book_minus_tax_divergence,
        RationalI128 { num: 0, den: 1 }
    );
    assert_eq!(
        clean.unexplained_book_tax_gap,
        RationalI128 { num: 0, den: 1 }
    );
    assert_eq!(clean.book_exceeds_tax_period_count, 0);
    assert!(!clean.has_padding_or_surplus_artifice);

    // InvalidTaxRate takes precedence over Overflow in earlier periods.
    assert_eq!(
        evaluate_book_tax_divergence(&[
            KernelBookTaxPeriod {
                reported_pretax_income: i128::MAX,
                current_tax_accrued: u128::MAX,
                statutory_tax_rate_num: 1,
                statutory_tax_rate_den: 2,
                intangible_writeup_padding: 0,
                direct_surplus_charges: 0,
            },
            KernelBookTaxPeriod {
                reported_pretax_income: 0,
                current_tax_accrued: 0,
                statutory_tax_rate_num: 101,
                statutory_tax_rate_den: 100,
                intangible_writeup_padding: 0,
                direct_surplus_charges: 0,
            },
        ]),
        Err(BookTaxKernelError::InvalidTaxRate)
    );
    assert_eq!(
        evaluate_book_tax_divergence(&[]),
        Err(BookTaxKernelError::EmptyPeriods)
    );
}

#[test]
fn earnings_record_kress_hudson_and_american_laundry() {
    use crate::earnings_record::{
        EarningsRecordKernelError, KernelEarningsPeriod, evaluate_earnings_record,
    };

    // S. H. Kress 1923-1932 adjusted EPS in cents (Ch. 37, p. 473): tight cluster, zero deficits.
    let kress_vals = [339, 306, 412, 465, 526, 576, 592, 449, 419, 280];
    let kress_periods: Vec<KernelEarningsPeriod> = kress_vals
        .iter()
        .map(|&e| KernelEarningsPeriod { earnings: e })
        .collect();
    let kress = evaluate_earnings_record(&kress_periods).unwrap();
    assert_eq!(kress.period_count, 10);
    assert_eq!(kress.cumulative_earnings, 4_364);
    assert_eq!(kress.average_earnings, RationalI128 { num: 2_182, den: 5 });
    assert_eq!(kress.min_earnings, 280);
    assert_eq!(kress.max_earnings, 592);
    assert_eq!(kress.earnings_range, 312);
    assert_eq!(kress.deficit_period_count, 0);
    assert_eq!(kress.longest_positive_streak, 10);
    assert!(kress.all_periods_positive);
    assert!(kress.range_to_average_ratio.is_some());
    assert!(kress.mad_to_average_ratio.is_some());

    // Hudson Motors 1923-1932 adjusted EPS in cents (Ch. 37, p. 473): wide swing + deficits.
    let hudson_vals = [556, 509, 1_339, 337, 904, 843, 726, 20, -125, -354];
    let hudson_periods: Vec<KernelEarningsPeriod> = hudson_vals
        .iter()
        .map(|&e| KernelEarningsPeriod { earnings: e })
        .collect();
    let hudson = evaluate_earnings_record(&hudson_periods).unwrap();
    assert_eq!(hudson.cumulative_earnings, 4_755);
    assert_eq!(hudson.min_earnings, -354);
    assert_eq!(hudson.max_earnings, 1_339);
    assert_eq!(hudson.earnings_range, 1_693);
    assert_eq!(hudson.peak_to_trough_drawdown, 1_693);
    assert_eq!(hudson.deficit_period_count, 2);
    assert_eq!(hudson.longest_positive_streak, 8);
    assert!(!hudson.all_periods_positive);
    // Kress has much lower dispersion than Hudson despite similar 10-year averages.
    let k_mad = kress.mean_absolute_deviation;
    let h_mad = hudson.mean_absolute_deviation;
    assert!(k_mad.num * h_mad.den < h_mad.num * k_mad.den);

    // American Laundry Machinery 1925-1933 uninterrupted decline (Ch. 37, p. 480):
    // peak-to-trough drawdown equals full earnings range.
    let alm_vals = [5_101, 4_807, 4_221, 4_128, 3_542, 1_849, 772, -986, -1_187];
    let alm_periods: Vec<KernelEarningsPeriod> = alm_vals
        .iter()
        .map(|&e| KernelEarningsPeriod { earnings: e })
        .collect();
    let alm = evaluate_earnings_record(&alm_periods).unwrap();
    assert_eq!(alm.peak_to_trough_drawdown, alm.earnings_range);
    assert_eq!(alm.max_period_index, 0);
    assert_eq!(alm.min_period_index, 8);

    // Extreme i128::MAX / i128::MIN span without overflow on range/drawdown, and
    // flat i128::MAX cancellation in MAD.
    let flat_max = evaluate_earnings_record(&[
        KernelEarningsPeriod {
            earnings: i128::MAX,
        },
        KernelEarningsPeriod {
            earnings: i128::MAX,
        },
    ]);
    assert_eq!(flat_max, Err(EarningsRecordKernelError::Overflow));
    let single_extreme = evaluate_earnings_record(&[KernelEarningsPeriod {
        earnings: i128::MIN,
    }])
    .unwrap();
    assert_eq!(single_extreme.earnings_range, 0);
    assert_eq!(
        single_extreme.mean_absolute_deviation,
        RationalU128 { num: 0, den: 1 }
    );
    assert!(single_extreme.range_to_average_ratio.is_none());
    assert!(single_extreme.first_half_average.is_none());
}

#[test]
fn wc_conversion_manhattan_shirt_plymouth_and_us_rubber() {
    use crate::wc_conversion::{
        KernelBalanceSheetSnapshot, KernelWcConversionInput, evaluate_wc_conversion,
    };

    // Manhattan Shirt 1929-1932 ($000, Ch. 45, pp. 602-604): reported loss alongside
    // sharp liquidation of inventory, receivables, and debt raises liquidating value.
    let manhattan = evaluate_wc_conversion(KernelWcConversionInput {
        opening: KernelBalanceSheetSnapshot {
            cash_and_marketable: 885,
            receivables: 2_621,
            inventory: 4_330,
            fixed_and_other_assets: 2_065,
            current_liabilities: 2_574,
            long_term_debt_and_prior_claims: 299,
        },
        ending: KernelBalanceSheetSnapshot {
            cash_and_marketable: 1_961,
            receivables: 771,
            inventory: 1_289,
            fixed_and_other_assets: 1_124,
            current_liabilities: 100,
            long_term_debt_and_prior_claims: 0,
        },
        cumulative_reported_net_income: -800,
        cash_dividends_paid: 700,
        net_equity_issuance: -500,
        receivables_weight_num: 80,
        inventory_weight_num: 67,
        fixed_weight_num: 25,
        weight_den: 100,
    })
    .unwrap();
    assert_eq!(manhattan.opening_common_book_value, 7_028);
    assert_eq!(manhattan.ending_common_book_value, 5_045);
    assert_eq!(manhattan.delta_common_book_value, -1_983);
    assert!(manhattan.delta_quick_net_assets > 0);
    assert!(manhattan.delta_liquidating_value.num > 0);
    assert!(manhattan.liquidation_conversion_advantage.num > 0);
    assert!(manhattan.manhattan_shirt_paradox);
    assert!(!manhattan.us_rubber_liquidity_deterioration);

    // U.S. Rubber 1919-1920 ($000, Ch. 45, p. 606): large reported profit alongside
    // massive inventory and plant expansion and rising current liabilities.
    let rubber = evaluate_wc_conversion(KernelWcConversionInput {
        opening: KernelBalanceSheetSnapshot {
            cash_and_marketable: 20_000,
            receivables: 29_500,
            inventory: 70_700,
            fixed_and_other_assets: 131_000,
            current_liabilities: 26_500,
            long_term_debt_and_prior_claims: 68_600,
        },
        ending: KernelBalanceSheetSnapshot {
            cash_and_marketable: 20_000,
            receivables: 43_600,
            inventory: 123_500,
            fixed_and_other_assets: 185_500,
            current_liabilities: 74_300,
            long_term_debt_and_prior_claims: 87_000,
        },
        cumulative_reported_net_income: 28_672,
        cash_dividends_paid: 8_580,
        net_equity_issuance: 49_900,
        receivables_weight_num: 80,
        inventory_weight_num: 67,
        fixed_weight_num: 15,
        weight_den: 100,
    })
    .unwrap();
    assert_eq!(rubber.delta_quick_net_assets, -33_700);
    assert!(rubber.us_rubber_liquidity_deterioration);
    assert!(rubber.liquidation_conversion_advantage.num < 0);
    assert!(!rubber.manhattan_shirt_paradox);
}

#[test]
fn wc_conversion_weight_validation() {
    use crate::wc_conversion::{
        KernelBalanceSheetSnapshot, KernelWcConversionInput, WcConversionKernelError,
        evaluate_wc_conversion,
    };

    let zero_snap = KernelBalanceSheetSnapshot {
        cash_and_marketable: 0,
        receivables: 0,
        inventory: 0,
        fixed_and_other_assets: 0,
        current_liabilities: 0,
        long_term_debt_and_prior_claims: 0,
    };
    assert_eq!(
        evaluate_wc_conversion(KernelWcConversionInput {
            opening: zero_snap,
            ending: zero_snap,
            cumulative_reported_net_income: 0,
            cash_dividends_paid: 0,
            net_equity_issuance: 0,
            receivables_weight_num: 1,
            inventory_weight_num: 0,
            fixed_weight_num: 0,
            weight_den: 0,
        }),
        Err(WcConversionKernelError::ZeroWeightDenominator)
    );
    assert_eq!(
        evaluate_wc_conversion(KernelWcConversionInput {
            opening: zero_snap,
            ending: zero_snap,
            cumulative_reported_net_income: 0,
            cash_dividends_paid: 0,
            net_equity_issuance: 0,
            receivables_weight_num: 101,
            inventory_weight_num: 50,
            fixed_weight_num: 20,
            weight_den: 100,
        }),
        Err(WcConversionKernelError::WeightExceedsOne)
    );
}

proptest! {
    #[test]
    fn prop_book_tax_conservation_and_padding_invariance(
        reported in -10_000_000_i128..=10_000_000_i128,
        tax in 0_u128..=2_000_000_u128,
        rate_num in 1_u128..=50_u128,
        rate_den in 50_u128..=100_u128,
        padding in 0_u128..=1_000_000_u128,
        surplus in 0_u128..=1_000_000_u128,
        extra_pad in 1_u128..=500_000_u128,
    ) {
        use crate::book_tax_divergence::{KernelBookTaxPeriod, evaluate_book_tax_divergence};

        let p1 = KernelBookTaxPeriod {
            reported_pretax_income: reported,
            current_tax_accrued: tax,
            statutory_tax_rate_num: rate_num,
            statutory_tax_rate_den: rate_den,
            intangible_writeup_padding: padding,
            direct_surplus_charges: surplus,
        };
        let a1 = evaluate_book_tax_divergence(&[p1]).unwrap();
        // Conservation: div + implied == reported.
        let imp_num = i128::try_from(a1.total_implied_taxable_income.num).unwrap();
        let imp_den = i128::try_from(a1.total_implied_taxable_income.den).unwrap();
        let div_den = i128::try_from(a1.book_minus_tax_divergence.den).unwrap();
        let lhs = a1.book_minus_tax_divergence.num * imp_den + imp_num * div_den;
        let rhs = a1.total_reported_pretax_income * div_den * imp_den;
        prop_assert_eq!(lhs, rhs);

        // Untaxed padding invariance: adding extra_pad to both reported & padding leaves
        // adjusted_pretax_income and unexplained_book_tax_gap invariant.
        let p2 = KernelBookTaxPeriod {
            reported_pretax_income: reported + i128::try_from(extra_pad).unwrap(),
            intangible_writeup_padding: padding + extra_pad,
            ..p1
        };
        let a2 = evaluate_book_tax_divergence(&[p2]).unwrap();
        prop_assert_eq!(a1.adjusted_pretax_income, a2.adjusted_pretax_income);
        prop_assert_eq!(a1.total_implied_taxable_income, a2.total_implied_taxable_income);
        prop_assert_eq!(a1.unexplained_book_tax_gap, a2.unexplained_book_tax_gap);
    }

    #[test]
    fn prop_earnings_record_mad_half_range_and_shift_invariance(
        vals in proptest::collection::vec(-1_000_000_i128..=1_000_000_i128, 1..=16),
        shift in -500_000_i128..=500_000_i128,
    ) {
        use crate::earnings_record::{KernelEarningsPeriod, evaluate_earnings_record};

        let p1: Vec<KernelEarningsPeriod> = vals.iter().map(|&e| KernelEarningsPeriod { earnings: e }).collect();
        let p2: Vec<KernelEarningsPeriod> = vals.iter().map(|&e| KernelEarningsPeriod { earnings: e + shift }).collect();
        let a1 = evaluate_earnings_record(&p1).unwrap();
        let a2 = evaluate_earnings_record(&p2).unwrap();

        // 2 * MAD <= range.
        prop_assert!(2 * a1.mean_absolute_deviation.num <= a1.earnings_range * a1.mean_absolute_deviation.den);
        // Drawdown <= range.
        prop_assert!(a1.peak_to_trough_drawdown <= a1.earnings_range);
        // Partition conservation.
        prop_assert_eq!(a1.positive_period_count + a1.non_positive_period_count, a1.period_count);
        // Shift invariance of dispersion metrics.
        prop_assert_eq!(a1.earnings_range, a2.earnings_range);
        prop_assert_eq!(a1.mean_absolute_deviation, a2.mean_absolute_deviation);
        prop_assert_eq!(a1.peak_to_trough_drawdown, a2.peak_to_trough_drawdown);
        prop_assert_eq!(a1.min_earnings + shift, a2.min_earnings);
        prop_assert_eq!(a1.max_earnings + shift, a2.max_earnings);
    }

    #[test]
    fn prop_wc_conversion_haircut_wedge_and_total_return(
        o_cash in 0_u128..=1_000_000_u128,
        o_rec in 0_u128..=1_000_000_u128,
        o_inv in 0_u128..=1_000_000_u128,
        o_fix in 0_u128..=1_000_000_u128,
        o_cl in 0_u128..=1_000_000_u128,
        o_lt in 0_u128..=1_000_000_u128,
        e_cash in 0_u128..=1_000_000_u128,
        e_rec in 0_u128..=1_000_000_u128,
        e_inv in 0_u128..=1_000_000_u128,
        e_fix in 0_u128..=1_000_000_u128,
        e_cl in 0_u128..=1_000_000_u128,
        e_lt in 0_u128..=1_000_000_u128,
        ni in -1_000_000_i128..=1_000_000_i128,
        div in 0_u128..=500_000_u128,
        iss in -500_000_i128..=500_000_i128,
        w_rec in 0_u128..=100_u128,
        w_inv in 0_u128..=100_u128,
        w_fix in 0_u128..=100_u128,
    ) {
        use crate::wc_conversion::{
            KernelBalanceSheetSnapshot, KernelWcConversionInput, evaluate_wc_conversion,
        };

        let a = evaluate_wc_conversion(KernelWcConversionInput {
            opening: KernelBalanceSheetSnapshot {
                cash_and_marketable: o_cash,
                receivables: o_rec,
                inventory: o_inv,
                fixed_and_other_assets: o_fix,
                current_liabilities: o_cl,
                long_term_debt_and_prior_claims: o_lt,
            },
            ending: KernelBalanceSheetSnapshot {
                cash_and_marketable: e_cash,
                receivables: e_rec,
                inventory: e_inv,
                fixed_and_other_assets: e_fix,
                current_liabilities: e_cl,
                long_term_debt_and_prior_claims: e_lt,
            },
            cumulative_reported_net_income: ni,
            cash_dividends_paid: div,
            net_equity_issuance: iss,
            receivables_weight_num: w_rec,
            inventory_weight_num: w_inv,
            fixed_weight_num: w_fix,
            weight_den: 100,
        })
        .unwrap();

        prop_assert_eq!(a.delta_net_working_capital, a.delta_quick_net_assets + a.delta_inventory);
        prop_assert_eq!(
            a.delta_common_book_value,
            a.indicated_book_change_from_income + a.surplus_and_reserve_discrepancy
        );
        // delta_liq - delta_book == liquidation_conversion_advantage.
        let d_liq_den = i128::try_from(a.delta_liquidating_value.den).unwrap();
        let adv_den = i128::try_from(a.liquidation_conversion_advantage.den).unwrap();
        let lhs = (a.delta_liquidating_value.num - a.delta_common_book_value * d_liq_den) * adv_den;
        let rhs = a.liquidation_conversion_advantage.num * d_liq_den;
        prop_assert_eq!(lhs, rhs);
    }
}

#[test]
fn batch8_wide_division_and_boundary_regressions() {
    use crate::earnings_record::{KernelEarningsPeriod, evaluate_earnings_record};
    use crate::wc_conversion::{
        KernelBalanceSheetSnapshot, KernelWcConversionInput, evaluate_wc_conversion,
    };

    // 1. Full-span pair [i128::MAX, i128::MIN]: MAD = u128::MAX / 2, range = drawdown = u128::MAX.
    let full_span = evaluate_earnings_record(&[
        KernelEarningsPeriod {
            earnings: i128::MAX,
        },
        KernelEarningsPeriod {
            earnings: i128::MIN,
        },
    ])
    .unwrap();
    assert_eq!(full_span.cumulative_earnings, -1);
    assert_eq!(full_span.earnings_range, u128::MAX);
    assert_eq!(full_span.peak_to_trough_drawdown, u128::MAX);
    assert_eq!(
        full_span.mean_absolute_deviation,
        RationalU128 {
            num: u128::MAX,
            den: 2,
        }
    );

    // 2. Wide half-record sums exceeding i128 whose reduced averages fit i128.
    let wide_halves = evaluate_earnings_record(&[
        KernelEarningsPeriod {
            earnings: i128::MAX,
        },
        KernelEarningsPeriod {
            earnings: i128::MAX,
        },
        KernelEarningsPeriod {
            earnings: i128::MIN,
        },
        KernelEarningsPeriod {
            earnings: i128::MIN,
        },
    ])
    .unwrap();
    assert_eq!(wide_halves.cumulative_earnings, -2);
    assert_eq!(
        wide_halves.first_half_average,
        Some(RationalI128 {
            num: i128::MAX,
            den: 1,
        })
    );
    assert_eq!(
        wide_halves.second_half_average,
        Some(RationalI128 {
            num: i128::MIN,
            den: 1,
        })
    );
    assert_eq!(
        wide_halves.mean_absolute_deviation,
        RationalU128 {
            num: u128::MAX,
            den: 2,
        }
    );

    // 3. Cash-only WC conversion with weight_den = u128::MAX reduces cleanly before narrowing.
    let cash_only = KernelBalanceSheetSnapshot {
        cash_and_marketable: 2,
        receivables: 0,
        inventory: 0,
        fixed_and_other_assets: 0,
        current_liabilities: 0,
        long_term_debt_and_prior_claims: 0,
    };
    let wc_big_den = evaluate_wc_conversion(KernelWcConversionInput {
        opening: cash_only,
        ending: cash_only,
        cumulative_reported_net_income: 0,
        cash_dividends_paid: 0,
        net_equity_issuance: 0,
        receivables_weight_num: 1,
        inventory_weight_num: 0,
        fixed_weight_num: 0,
        weight_den: u128::MAX,
    })
    .unwrap();
    assert_eq!(
        wc_big_den.opening_liquidating_value,
        RationalI128 { num: 2, den: 1 }
    );
    assert_eq!(
        wc_big_den.ending_liquidating_value,
        RationalI128 { num: 2, den: 1 }
    );
    assert_eq!(
        wc_big_den.delta_liquidating_value,
        RationalI128 { num: 0, den: 1 }
    );
}

#[test]
fn batch8_book_tax_wide_product_and_order_invariance_regressions() {
    use crate::book_tax_divergence::{KernelBookTaxPeriod, evaluate_book_tax_divergence};

    // 4. Book-vs-tax large product 5 * 2^126 / 3 + 5 * 2 / 3 = 5 * (2^126 + 2) / 3.
    let tax_big: u128 = 1_u128 << 126;
    let bt_wide = evaluate_book_tax_divergence(&[
        KernelBookTaxPeriod {
            reported_pretax_income: 0,
            current_tax_accrued: tax_big,
            statutory_tax_rate_num: 3,
            statutory_tax_rate_den: 5,
            intangible_writeup_padding: 0,
            direct_surplus_charges: 0,
        },
        KernelBookTaxPeriod {
            reported_pretax_income: 0,
            current_tax_accrued: 2,
            statutory_tax_rate_num: 3,
            statutory_tax_rate_den: 5,
            intangible_writeup_padding: 0,
            direct_surplus_charges: 0,
        },
    ])
    .unwrap();
    let expected_implied = tax_big.div_ceil(3) * 5;
    assert_eq!(
        bt_wide.total_implied_taxable_income,
        RationalU128 {
            num: expected_implied,
            den: 1,
        }
    );

    // 5. Reordered complementary fractions cancel before cross-denominator LCM:
    // `huge_den = 2^124 - 1` is coprime to 17 and `17 * huge_den > u128::MAX`, so
    // unbucketed folding of [p_a, p_b, p_c] would overflow while bucketed folding
    // cancels 1/17 + 16/17 = 1 first and yields exact (4 * huge_den + 1) / huge_den.
    let huge_den: u128 = (1_u128 << 124) - 1;
    let p_a = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: 17,
        statutory_tax_rate_den: 18,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let p_b = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: huge_den,
        statutory_tax_rate_den: huge_den + 1,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let p_c = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: 17,
        statutory_tax_rate_den: 33,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let ord1 = evaluate_book_tax_divergence(&[p_a, p_b, p_c]).unwrap();
    let ord2 = evaluate_book_tax_divergence(&[p_b, p_a, p_c]).unwrap();
    let ord3 = evaluate_book_tax_divergence(&[p_a, p_c, p_b]).unwrap();
    assert_eq!(ord1, ord2);
    assert_eq!(ord1, ord3);
    assert_eq!(
        ord1.total_implied_taxable_income,
        RationalU128 {
            num: 4 * huge_den + 1,
            den: huge_den,
        }
    );
}

#[test]
fn batch8_book_tax_cross_denominator_min_lcm_permutations() {
    use crate::book_tax_divergence::{KernelBookTaxPeriod, evaluate_book_tax_divergence};

    // Cross-denominator cancellation where `d < b < 2d` and `d * b > u128::MAX`:
    // d = 2^64 + 1, b = d + 1; rates d/(d+1), 2d/(3d-2), b/(b+1) have implied
    // incomes (1 + 1/d) + (1 + (d-2)/(2d)) + (1 + 1/b) = 7/2 + 1/b = (7*b/2 + 1)/b.
    // All six permutations must merge d and 2d before b and agree identically.
    let d: u128 = (1_u128 << 64) + 1;
    let b: u128 = d + 1;
    let q_d = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: d,
        statutory_tax_rate_den: d + 1,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let q_double = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: 2 * d,
        statutory_tax_rate_den: 3 * d - 2,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let q_b = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: b,
        statutory_tax_rate_den: b + 1,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let perms = [
        [q_d, q_double, q_b],
        [q_d, q_b, q_double],
        [q_double, q_d, q_b],
        [q_double, q_b, q_d],
        [q_b, q_d, q_double],
        [q_b, q_double, q_d],
    ];
    let expected_b_num = (7 * (b / 2)).div_ceil(2);
    let expected_b_den = b / 2;
    for perm in perms {
        let audit = evaluate_book_tax_divergence(&perm).unwrap();
        assert_eq!(
            audit.total_implied_taxable_income,
            RationalU128 {
                num: expected_b_num,
                den: expected_b_den,
            }
        );
    }
}

#[test]
fn batch8_book_tax_exact_bignat_cancellation_all_permutations() {
    use crate::book_tax_divergence::{KernelBookTaxPeriod, evaluate_book_tax_divergence};

    // Exact multi-factor cancellation where every greedy pair heuristic fails in
    // some ordering: t = 2^60, A = 304 = 16 * 19, B = 16*(t+1), C = 19*(t-1).
    // Rates A/(A+3), B/(2B-1), C/(C+1) have exact reduced sum
    // 101270557928863278066642627622994968502 / 25255331919913401585172334145326546925
    // in all 6 permutations.
    let t: u128 = 1_u128 << 60;
    let den_a: u128 = 304;
    let den_b: u128 = 16 * (t + 1);
    let den_c: u128 = 19 * (t - 1);
    let p_a = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: den_a,
        statutory_tax_rate_den: den_a + 3,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let p_b = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: den_b,
        statutory_tax_rate_den: 2 * den_b - 1,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let p_c = KernelBookTaxPeriod {
        reported_pretax_income: 0,
        current_tax_accrued: 1,
        statutory_tax_rate_num: den_c,
        statutory_tax_rate_den: den_c + 1,
        intangible_writeup_padding: 0,
        direct_surplus_charges: 0,
    };
    let perms = [
        [p_a, p_b, p_c],
        [p_a, p_c, p_b],
        [p_b, p_a, p_c],
        [p_b, p_c, p_a],
        [p_c, p_a, p_b],
        [p_c, p_b, p_a],
    ];
    let expected = RationalU128 {
        num: 101_270_557_928_863_278_066_642_627_622_994_968_502,
        den: 25_255_331_919_913_401_585_172_334_145_326_546_925,
    };
    for perm in perms {
        let audit = evaluate_book_tax_divergence(&perm).unwrap();
        assert_eq!(audit.total_implied_taxable_income, expected);
    }
}

#[test]
fn effective_par_tubize_chatillon_coca_cola_and_validation() {
    use crate::effective_par::{
        KernelEffectiveParInput, KernelPreferredTier, evaluate_effective_par,
    };

    // Tubize Chatillon Dec 31, 1932 (Ch. 42, pp. 551-553):
    // Net tangible assets before preferred = $9,676,000.
    // First Preferred: 25,000 shares, $100 par, $7 div -> $2,500,000 claim, $387.04/sh BVPS.
    // Second Preferred: 136,000 shares, $1 stated par, $7 div -> effective par $100 at 7%
    //   ($13,600,000 claim), residual equity $7,176,000 ($52.76/sh BVPS).
    // Common: 293,000 shares -> stated-par equity = +$7,040,000, effective-par equity = -$6,424,000!
    let tubize = evaluate_effective_par(
        KernelEffectiveParInput {
            net_tangible_assets_before_preferred: 9_676_000,
            common_shares: 293_000,
            cap_rate_num: 7,
            cap_rate_den: 100,
        },
        &[
            KernelPreferredTier {
                shares: 25_000,
                stated_par_per_share: 100,
                annual_dividend_per_share: 7,
                call_price_per_share: None,
                cumulative_arrears_per_share: 0,
            },
            KernelPreferredTier {
                shares: 136_000,
                stated_par_per_share: 1,
                annual_dividend_per_share: 7,
                call_price_per_share: None,
                cumulative_arrears_per_share: 0,
            },
        ],
    )
    .unwrap();
    assert_eq!(tubize.total_stated_par_claims, 2_636_000);
    assert_eq!(
        tubize.total_effective_par_claims,
        RationalU128 {
            num: 16_100_000,
            den: 1
        }
    );
    assert_eq!(tubize.stated_par_common_equity, 7_040_000);
    assert_eq!(
        tubize.effective_par_common_equity,
        RationalI128 {
            num: -6_424_000,
            den: 1
        }
    );
    assert_eq!(
        tubize.common_equity_overstatement,
        RationalI128 {
            num: 13_464_000,
            den: 1
        }
    );
    assert!(tubize.nominal_equity_illusion);
    assert_eq!(tubize.tiers.len(), 2);
    assert_eq!(
        tubize.tiers[0].tier_residual_tangible_equity,
        RationalI128 {
            num: 9_676_000,
            den: 1
        }
    );
    assert_eq!(
        tubize.tiers[1].tier_residual_tangible_equity,
        RationalI128 {
            num: 7_176_000,
            den: 1
        }
    );
}

#[test]
fn effective_par_coca_cola_call_cap_and_validation() {
    use crate::effective_par::{
        EffectiveParKernelError, KernelEffectiveParInput, KernelPreferredTier,
        evaluate_effective_par,
    };

    // Coca-Cola Class A (Ch. 42, p. 551): $5 stated value, $3 cumulative div, redeemable at $55.
    // On a 5% basis ($3 / 0.05 = $60), the $55 call cap strictly binds -> $55 effective par.
    let coca_cola = evaluate_effective_par(
        KernelEffectiveParInput {
            net_tangible_assets_before_preferred: 100_000_000,
            common_shares: 1_000_000,
            cap_rate_num: 5,
            cap_rate_den: 100,
        },
        &[KernelPreferredTier {
            shares: 1_000_000,
            stated_par_per_share: 5,
            annual_dividend_per_share: 3,
            call_price_per_share: Some(55),
            cumulative_arrears_per_share: 0,
        }],
    )
    .unwrap();
    assert!(coca_cola.tiers[0].call_cap_binding);
    assert_eq!(
        coca_cola.tiers[0].effective_par_per_share,
        RationalU128 { num: 55, den: 1 }
    );
    assert_eq!(
        coca_cola.effective_par_common_equity,
        RationalI128 {
            num: 45_000_000,
            den: 1
        }
    );
    assert!(!coca_cola.nominal_equity_illusion);

    // Validation precedence: ZeroTierShares takes precedence over Overflow in earlier tiers.
    assert_eq!(
        evaluate_effective_par(
            KernelEffectiveParInput {
                net_tangible_assets_before_preferred: 0,
                common_shares: 1,
                cap_rate_num: 1,
                cap_rate_den: 20,
            },
            &[
                KernelPreferredTier {
                    shares: u128::MAX,
                    stated_par_per_share: u128::MAX,
                    annual_dividend_per_share: u128::MAX,
                    call_price_per_share: None,
                    cumulative_arrears_per_share: u128::MAX,
                },
                KernelPreferredTier {
                    shares: 0,
                    stated_par_per_share: 1,
                    annual_dividend_per_share: 1,
                    call_price_per_share: None,
                    cumulative_arrears_per_share: 0,
                },
            ],
        ),
        Err(EffectiveParKernelError::ZeroTierShares(1))
    );
}

#[test]
fn financing_cost_aeronca_bantam_and_conservation() {
    use crate::financing_cost::{
        FinancingCostKernelError, KernelFinancingCostInput, evaluate_financing_cost,
    };

    // Aeronautical Corp. of America, Dec 1939 (Ch. 47, pp. 639-640) in cents:
    // 66,000 prior shares @ $1.28/sh -> $84,480 prior tangible assets.
    // 60,000 public shares @ $6.25/sh -> $375,000 gross, $0.90/sh cash commission -> $54,000.
    // 45,000 warrants (30k underwriter + 15k officers) @ $6.25 strike, 2x tangible success multiple.
    let aeronca = evaluate_financing_cost(KernelFinancingCostInput {
        prior_net_tangible_assets: 8_448_000,
        promoter_shares: 66_000,
        public_shares: 60_000,
        offering_price_per_share: 625,
        cash_commission_total: 5_400_000,
        underwriter_bonus_shares: 0,
        warrant_shares: 45_000,
        warrant_strike_per_share: 625,
        success_value_multiple_num: 2,
        success_value_multiple_den: 1,
    })
    .unwrap();
    assert_eq!(aeronca.gross_public_proceeds, 37_500_000);
    assert_eq!(aeronca.net_cash_proceeds, 32_100_000);
    assert_eq!(aeronca.post_offering_basic_shares, 126_000);
    assert_eq!(aeronca.post_offering_fully_diluted_shares, 171_000);
    assert_eq!(aeronca.post_offering_tangible_assets, 40_548_000);
    assert!(aeronca.warrants_dilutive_at_success_value);
    assert!(aeronca.public_immediate_book_loss.num > 0);
    assert!(aeronca.promoter_book_value_gain.num > 0);
    // Exact zero-leak conservation: public_loss = cash_commission + promoter_gain + bonus_book.
    assert_eq!(aeronca.underwriter_bonus_book_value.num, 0);
    let lhs = aeronca.public_immediate_book_loss;
    let gain_den = i128::try_from(aeronca.promoter_book_value_gain.den).unwrap();
    let lhs_den = i128::try_from(lhs.den).unwrap();
    let rhs_num = 5_400_000_i128 * gain_den + aeronca.promoter_book_value_gain.num;
    assert_eq!(lhs.num * gain_den, rhs_num * lhs_den);
    // Warrant siphon > 0 at 2x tangible assets (~$6.44 pre-warrant > $6.25 strike).
    assert!(aeronca.warrant_siphon_per_share.unwrap().num > 0);

    // CommissionExceedsProceeds takes precedence over Overflow when gross_wide > u128::MAX is false
    // and also works cleanly when gross_wide fits.
    assert_eq!(
        evaluate_financing_cost(KernelFinancingCostInput {
            prior_net_tangible_assets: 0,
            promoter_shares: 0,
            public_shares: 100,
            offering_price_per_share: 10,
            cash_commission_total: 1_001,
            underwriter_bonus_shares: 0,
            warrant_shares: 0,
            warrant_strike_per_share: 0,
            success_value_multiple_num: 1,
            success_value_multiple_den: 1,
        }),
        Err(FinancingCostKernelError::CommissionExceedsProceeds)
    );
}

#[test]
fn segment_durability_calumet_freeport_and_interborough() {
    use crate::segment_durability::{
        KernelOperatingSegment, KernelSegmentDurabilityInput, KernelSegmentDurabilityKind,
        evaluate_segment_durability,
    };

    // Calumet & Hecla 1936 (Ch. 38, pp. 487-488):
    // Prior copper ($775k nonrecurring), Conglomerate ($1,305k, 1 yr), Reclamation ($1,015k, 6 yrs),
    // Ahmeek ($760k permanent). Total = $3,855k, permanent = $760k, finite runoff = $7,395k.
    let calumet = evaluate_segment_durability(
        KernelSegmentDurabilityInput {
            senior_fixed_charges: 0,
            common_shares: 2_006_000,
        },
        &[
            KernelOperatingSegment {
                current_operating_profit: 775_000,
                durability: KernelSegmentDurabilityKind::Nonrecurring,
                royalty_share_num: 0,
                royalty_share_den: 1,
                contractual_profit_cap: None,
            },
            KernelOperatingSegment {
                current_operating_profit: 1_305_000,
                durability: KernelSegmentDurabilityKind::FiniteLife(1),
                royalty_share_num: 0,
                royalty_share_den: 1,
                contractual_profit_cap: None,
            },
            KernelOperatingSegment {
                current_operating_profit: 1_015_000,
                durability: KernelSegmentDurabilityKind::FiniteLife(6),
                royalty_share_num: 0,
                royalty_share_den: 1,
                contractual_profit_cap: None,
            },
            KernelOperatingSegment {
                current_operating_profit: 760_000,
                durability: KernelSegmentDurabilityKind::Permanent,
                royalty_share_num: 0,
                royalty_share_den: 1,
                contractual_profit_cap: None,
            },
        ],
    )
    .unwrap();
    assert_eq!(calumet.total_reported_profit, 3_855_000);
    assert_eq!(calumet.permanent_pre_royalty_profit, 760_000);
    assert_eq!(calumet.expiring_and_capped_profit, 3_095_000);
    assert_eq!(
        calumet.permanent_post_royalty_profit,
        RationalI128 {
            num: 760_000,
            den: 1
        }
    );
    assert_eq!(calumet.total_finite_runoff_profit, 7_395_000);
    assert_eq!(calumet.permanent_segment_count, 1);
    assert_eq!(calumet.expiring_or_nonrecurring_count, 3);
    assert!(!calumet.permanent_deficit_masked_by_expiring);
}

#[test]
fn segment_durability_interborough_freeport_and_validation() {
    use crate::segment_durability::{
        KernelOperatingSegment, KernelSegmentDurabilityInput, KernelSegmentDurabilityKind,
        SegmentDurabilityKernelError, evaluate_segment_durability,
    };

    // Interborough Consolidated 1917 (Ch. 38, p. 493):
    // Actual $8.8M vs City contract cap $5.0M; senior bond interest + preferred div = $6.26M.
    // Reported common = +$2.54M, permanent common = -$1.26M -> masked permanent deficit!
    let irt = evaluate_segment_durability(
        KernelSegmentDurabilityInput {
            senior_fixed_charges: 6_260_000,
            common_shares: 1_000_000,
        },
        &[KernelOperatingSegment {
            current_operating_profit: 8_800_000,
            durability: KernelSegmentDurabilityKind::Permanent,
            royalty_share_num: 0,
            royalty_share_den: 1,
            contractual_profit_cap: Some(5_000_000),
        }],
    )
    .unwrap();
    assert_eq!(irt.reported_common_balance, 2_540_000);
    assert_eq!(
        irt.permanent_common_balance,
        RationalI128 {
            num: -1_260_000,
            den: 1
        }
    );
    assert!(irt.permanent_deficit_masked_by_expiring);

    // Freeport Sulphur / Grande Ecaille 40% profit-sharing royalty (Ch. 38, pp. 489-490).
    let freeport = evaluate_segment_durability(
        KernelSegmentDurabilityInput {
            senior_fixed_charges: 150_000,
            common_shares: 730_000,
        },
        &[
            KernelOperatingSegment {
                current_operating_profit: 2_000_000,
                durability: KernelSegmentDurabilityKind::FiniteLife(3),
                royalty_share_num: 0,
                royalty_share_den: 1,
                contractual_profit_cap: None,
            },
            KernelOperatingSegment {
                current_operating_profit: 1_000_000,
                durability: KernelSegmentDurabilityKind::Permanent,
                royalty_share_num: 40,
                royalty_share_den: 100,
                contractual_profit_cap: None,
            },
        ],
    )
    .unwrap();
    assert_eq!(
        freeport.permanent_post_royalty_profit,
        RationalI128 {
            num: 600_000,
            den: 1
        }
    );
    assert_eq!(
        freeport.total_royalty_drag,
        RationalU128 {
            num: 400_000,
            den: 1
        }
    );

    // InvalidRoyaltyShare takes precedence over Overflow in earlier segments.
    assert_eq!(
        evaluate_segment_durability(
            KernelSegmentDurabilityInput {
                senior_fixed_charges: 0,
                common_shares: 1,
            },
            &[
                KernelOperatingSegment {
                    current_operating_profit: i128::MAX,
                    durability: KernelSegmentDurabilityKind::FiniteLife(u128::MAX),
                    royalty_share_num: 0,
                    royalty_share_den: 1,
                    contractual_profit_cap: None,
                },
                KernelOperatingSegment {
                    current_operating_profit: 0,
                    durability: KernelSegmentDurabilityKind::Permanent,
                    royalty_share_num: 101,
                    royalty_share_den: 100,
                    contractual_profit_cap: None,
                },
            ],
        ),
        Err(SegmentDurabilityKernelError::InvalidRoyaltyShare(1))
    );
}

proptest! {
    #[test]
    fn prop_effective_par_conservation_and_waterfall_monotonicity(
        net_tangible in -10_000_000_i128..=10_000_000_i128,
        common_shares in 1_u128..=1_000_000_u128,
        cap_num in 1_u128..=20_u128,
        cap_den in 1_u128..=200_u128,
        tiers_raw in proptest::collection::vec(
            (1_u128..=50_000_u128, 0_u128..=200_u128, 0_u128..=30_u128, proptest::option::of(0_u128..=300_u128), 0_u128..=50_u128),
            1..=6,
        ),
    ) {
        use crate::effective_par::{
            KernelEffectiveParInput, KernelPreferredTier, evaluate_effective_par,
        };
        let tiers: Vec<KernelPreferredTier> = tiers_raw
            .into_iter()
            .map(|(shares, stated, div, call, arr)| KernelPreferredTier {
                shares,
                stated_par_per_share: stated,
                annual_dividend_per_share: div,
                call_price_per_share: call,
                cumulative_arrears_per_share: arr,
            })
            .collect();
        let audit = evaluate_effective_par(
            KernelEffectiveParInput {
                net_tangible_assets_before_preferred: net_tangible,
                common_shares,
                cap_rate_num: cap_num,
                cap_rate_den: cap_den,
            },
            &tiers,
        )
        .unwrap();
        // Exact conservation: effective_equity + overstatement == stated_equity
        let eq = audit.effective_par_common_equity;
        let ov = audit.common_equity_overstatement;
        let eq_d = i128::try_from(eq.den).unwrap();
        let ov_d = i128::try_from(ov.den).unwrap();
        prop_assert_eq!(eq.num * ov_d + ov.num * eq_d, audit.stated_par_common_equity * eq_d * ov_d);
        // Monotonic residual equity waterfall down the seniority stack
        for w in audit.tiers.windows(2) {
            let a = w[0].tier_residual_tangible_equity;
            let b = w[1].tier_residual_tangible_equity;
            let a_d = i128::try_from(a.den).unwrap();
            let b_d = i128::try_from(b.den).unwrap();
            prop_assert!(b.num * a_d <= a.num * b_d);
        }
    }

    #[test]
    fn prop_financing_cost_zero_leak_dollar_conservation(
        prior_assets in -1_000_000_i128..=5_000_000_i128,
        promoter_shares in 0_u128..=500_000_u128,
        public_shares in 1_u128..=500_000_u128,
        offering_price in 1_u128..=1_000_u128,
        comm_pct in 0_u128..=50_u128,
        bonus_shares in 0_u128..=50_000_u128,
        warrant_shares in 0_u128..=100_000_u128,
        warrant_strike in 0_u128..=2_000_u128,
        mult_num in 1_u128..=5_u128,
        mult_den in 1_u128..=4_u128,
    ) {
        use crate::financing_cost::{KernelFinancingCostInput, evaluate_financing_cost};
        let gross = public_shares * offering_price;
        let comm = gross * comm_pct / 100;
        let audit = evaluate_financing_cost(KernelFinancingCostInput {
            prior_net_tangible_assets: prior_assets,
            promoter_shares,
            public_shares,
            offering_price_per_share: offering_price,
            cash_commission_total: comm,
            underwriter_bonus_shares: bonus_shares,
            warrant_shares,
            warrant_strike_per_share: warrant_strike,
            success_value_multiple_num: mult_num,
            success_value_multiple_den: mult_den,
        })
        .unwrap();
        // Exact zero-leak conservation: public_loss = comm + promoter_gain + bonus_book
        let l = audit.public_immediate_book_loss;
        let g = audit.promoter_book_value_gain;
        let b = audit.underwriter_bonus_book_value;
        let ld = i128::try_from(l.den).unwrap();
        let gd = i128::try_from(g.den).unwrap();
        let bd = i128::try_from(b.den).unwrap();
        let comm_i = i128::try_from(comm).unwrap();
        prop_assert_eq!(
            l.num * gd * bd,
            (comm_i * gd * bd + g.num * bd + b.num * gd) * ld
        );
        if let (Some(pre), Some(post), Some(siph)) = (
            audit.pre_warrant_success_value_per_share,
            audit.post_warrant_success_value_per_share,
            audit.warrant_siphon_per_share,
        ) {
            let pd = i128::try_from(pre.den).unwrap();
            let qd = i128::try_from(post.den).unwrap();
            let sd = i128::try_from(siph.den).unwrap();
            let sn = i128::try_from(siph.num).unwrap();
            prop_assert_eq!(pre.num * qd * sd - post.num * pd * sd, sn * pd * qd);
        }
    }

    #[test]
    fn prop_segment_durability_conservation_and_trap(
        senior_charges in 0_u128..=2_000_000_u128,
        common_shares in 1_u128..=1_000_000_u128,
        segs_raw in proptest::collection::vec(
            (-1_000_000_i128..=2_000_000_i128, 0_u8..=2_u8, 0_u128..=10_u128, 0_u128..=50_u128, 1_u128..=100_u128, proptest::option::of(0_u128..=1_500_000_u128)),
            1..=6,
        ),
    ) {
        use crate::segment_durability::{
            KernelOperatingSegment, KernelSegmentDurabilityInput, KernelSegmentDurabilityKind,
            evaluate_segment_durability,
        };
        let segs: Vec<KernelOperatingSegment> = segs_raw
            .into_iter()
            .map(|(prof, kind, rem, rnum_raw, rden, cap)| {
                let durability = match kind {
                    0 => KernelSegmentDurabilityKind::Permanent,
                    1 => KernelSegmentDurabilityKind::FiniteLife(rem),
                    _ => KernelSegmentDurabilityKind::Nonrecurring,
                };
                KernelOperatingSegment {
                    current_operating_profit: prof,
                    durability,
                    royalty_share_num: rnum_raw.min(rden),
                    royalty_share_den: rden,
                    contractual_profit_cap: cap,
                }
            })
            .collect();
        let audit = evaluate_segment_durability(
            KernelSegmentDurabilityInput {
                senior_fixed_charges: senior_charges,
                common_shares,
            },
            &segs,
        )
        .unwrap();
        // Conservation: perm_post + royalty_drag + expiring_and_capped == total_reported
        let p = audit.permanent_post_royalty_profit;
        let d = audit.total_royalty_drag;
        let pd = i128::try_from(p.den).unwrap();
        let dd = i128::try_from(d.den).unwrap();
        let dn = i128::try_from(d.num).unwrap();
        prop_assert_eq!(
            p.num * dd + dn * pd + audit.expiring_and_capped_profit * pd * dd,
            audit.total_reported_profit * pd * dd
        );
        prop_assert_eq!(
            audit.permanent_deficit_masked_by_expiring,
            audit.reported_common_balance >= 0 && audit.permanent_common_balance.num < 0
        );
    }
}

#[test]
fn segment_durability_permutation_invariance_at_i128_max() {
    use crate::segment_durability::{
        KernelOperatingSegment, KernelSegmentDurabilityInput, KernelSegmentDurabilityKind,
        evaluate_segment_durability,
    };

    let input = KernelSegmentDurabilityInput {
        senior_fixed_charges: 0,
        common_shares: 1,
    };
    let mk = |profit: i128, r_num: u128, r_den: u128| KernelOperatingSegment {
        current_operating_profit: profit,
        durability: KernelSegmentDurabilityKind::Permanent,
        royalty_share_num: r_num,
        royalty_share_den: r_den,
        contractual_profit_cap: None,
    };

    // Uncapped zero-royalty offsetting profits [i128::MAX, 1, -1] must be order-independent.
    let zero_roy_base = [mk(i128::MAX, 0, 1), mk(1, 0, 1), mk(-1, 0, 1)];
    let zero_roy_orders = [
        [zero_roy_base[0], zero_roy_base[1], zero_roy_base[2]],
        [zero_roy_base[0], zero_roy_base[2], zero_roy_base[1]],
        [zero_roy_base[1], zero_roy_base[0], zero_roy_base[2]],
        [zero_roy_base[2], zero_roy_base[1], zero_roy_base[0]],
    ];
    let first = evaluate_segment_durability(input, &zero_roy_orders[0]).unwrap();
    assert_eq!(first.total_reported_profit, i128::MAX);
    assert_eq!(first.permanent_pre_royalty_profit, i128::MAX);
    assert_eq!(
        first.permanent_post_royalty_profit,
        RationalI128 {
            num: i128::MAX,
            den: 1,
        }
    );
    for order in &zero_roy_orders[1..] {
        assert_eq!(evaluate_segment_durability(input, order).unwrap(), first);
    }

    // Offsetting profits with fractional royalties [i128::MAX, 6 (1/3), -6 (0)].
    let frac_base = [mk(i128::MAX, 0, 1), mk(6, 1, 3), mk(-6, 0, 1)];
    let frac_a = evaluate_segment_durability(input, &frac_base).unwrap();
    let frac_b =
        evaluate_segment_durability(input, &[frac_base[0], frac_base[2], frac_base[1]]).unwrap();
    let frac_c =
        evaluate_segment_durability(input, &[frac_base[1], frac_base[0], frac_base[2]]).unwrap();
    assert_eq!(frac_a, frac_b);
    assert_eq!(frac_a, frac_c);
    assert_eq!(frac_a.total_royalty_drag, RationalU128 { num: 2, den: 1 });
    assert_eq!(
        frac_a.permanent_post_royalty_profit,
        RationalI128 {
            num: i128::MAX - 2,
            den: 1,
        }
    );
}

#[test]
fn segment_durability_large_denominator_permutations() {
    use crate::segment_durability::{
        KernelOperatingSegment, KernelSegmentDurabilityInput, KernelSegmentDurabilityKind,
        evaluate_segment_durability,
    };

    let input = KernelSegmentDurabilityInput {
        senior_fixed_charges: 0,
        common_shares: 1,
    };
    let mk = |profit: i128, r_num: u128, r_den: u128| KernelOperatingSegment {
        current_operating_profit: profit,
        durability: KernelSegmentDurabilityKind::Permanent,
        royalty_share_num: r_num,
        royalty_share_den: r_den,
        contractual_profit_cap: None,
    };

    // Large-denominator fractional royalties cancelling to an integer across all 6 permutations:
    // D = 10^28, [(10^12, 1), (1, 1/D), (1, (D-1)/D)] -> total_royalty_drag = 10^12 + 1, perm_post = 1.
    let d: u128 = 10_000_000_000_000_000_000_000_000_000;
    let p_big: i128 = 1_000_000_000_000;
    let s0 = mk(p_big, 1, 1);
    let s1 = mk(1, 1, d);
    let s2 = mk(1, d - 1, d);
    let all_perms = [
        [s0, s1, s2],
        [s0, s2, s1],
        [s1, s0, s2],
        [s1, s2, s0],
        [s2, s0, s1],
        [s2, s1, s0],
    ];
    let expected_big = evaluate_segment_durability(input, &all_perms[0]).unwrap();
    assert_eq!(
        expected_big.total_royalty_drag,
        RationalU128 {
            num: 1_000_000_000_001,
            den: 1,
        }
    );
    assert_eq!(
        expected_big.permanent_post_royalty_profit,
        RationalI128 { num: 1, den: 1 }
    );
    for perm in &all_perms[1..] {
        assert_eq!(
            evaluate_segment_durability(input, perm).unwrap(),
            expected_big
        );
    }

    // Coprime large-denominator fractional royalties whose pairwise LCM exceeds u128::MAX:
    // D = 2^127, [(1, 1/D), (1, 1/3), (1, (D-1)/D)] -> total_royalty_drag = 4/3, perm_post = 5/3.
    let d127: u128 = 1_u128 << 127;
    let c0 = mk(1, 1, d127);
    let c1 = mk(1, 1, 3);
    let c2 = mk(1, d127 - 1, d127);
    let coprime_perms = [
        [c0, c1, c2],
        [c0, c2, c1],
        [c1, c0, c2],
        [c1, c2, c0],
        [c2, c0, c1],
        [c2, c1, c0],
    ];
    let expected_coprime = evaluate_segment_durability(input, &coprime_perms[0]).unwrap();
    assert_eq!(
        expected_coprime.total_royalty_drag,
        RationalU128 { num: 4, den: 3 }
    );
    assert_eq!(
        expected_coprime.permanent_post_royalty_profit,
        RationalI128 { num: 5, den: 3 }
    );
    for perm in &coprime_perms[1..] {
        assert_eq!(
            evaluate_segment_durability(input, perm).unwrap(),
            expected_coprime
        );
    }
}

#[test]
fn financing_cost_large_scale_warrant_cancellation_without_overflow() {
    use crate::financing_cost::{KernelFinancingCostInput, evaluate_financing_cost};

    let n: u128 = 1_u128 << 90;
    let n_i = i128::try_from(n).unwrap();

    // ITM branch: N public shares @ 1, N warrants @ 0, mult = N/1 -> pre = N, post = N/2, siphon = N/2.
    let itm = evaluate_financing_cost(KernelFinancingCostInput {
        prior_net_tangible_assets: 0,
        promoter_shares: 0,
        public_shares: n,
        offering_price_per_share: 1,
        cash_commission_total: 0,
        underwriter_bonus_shares: 0,
        warrant_shares: n,
        warrant_strike_per_share: 0,
        success_value_multiple_num: n,
        success_value_multiple_den: 1,
    })
    .unwrap();
    assert!(itm.warrants_dilutive_at_success_value);
    assert_eq!(
        itm.pre_warrant_success_value_per_share,
        Some(RationalI128 { num: n_i, den: 1 })
    );
    assert_eq!(
        itm.post_warrant_success_value_per_share,
        Some(RationalI128 {
            num: n_i / 2,
            den: 1,
        })
    );
    assert_eq!(
        itm.warrant_siphon_per_share,
        Some(RationalU128 { num: n / 2, den: 1 })
    );

    // OTM branch: mult = N/(N+1), strike = N -> pre = N/(N+1) < N, OTM without U256 overflow.
    let otm = evaluate_financing_cost(KernelFinancingCostInput {
        prior_net_tangible_assets: 0,
        promoter_shares: 0,
        public_shares: n,
        offering_price_per_share: 1,
        cash_commission_total: 0,
        underwriter_bonus_shares: 0,
        warrant_shares: n,
        warrant_strike_per_share: n,
        success_value_multiple_num: n,
        success_value_multiple_den: n + 1,
    })
    .unwrap();
    assert!(!otm.warrants_dilutive_at_success_value);
    assert_eq!(
        otm.pre_warrant_success_value_per_share,
        Some(RationalI128 {
            num: n_i,
            den: n + 1,
        })
    );
    assert_eq!(
        otm.post_warrant_success_value_per_share,
        Some(RationalI128 {
            num: n_i,
            den: n + 1,
        })
    );
    assert_eq!(
        otm.warrant_siphon_per_share,
        Some(RationalU128 { num: 0, den: 1 })
    );
}

#[test]
fn ttm_alignment_pennsylvania_rr_and_validation_precedence() {
    use crate::ttm_alignment::{
        KernelTtmAlignmentInput, TtmAlignmentKernelError, evaluate_ttm_alignment,
    };

    // Pennsylvania Railroad System 12 months ended June 1939 ($000, Ch. 49, p. 656):
    // FY 1938 gross = 360,384; 6M 1938 = 167,524; 6M 1939 = 189,623 -> TTM = 382,483.
    let prr = evaluate_ttm_alignment(&KernelTtmAlignmentInput {
        fy_prev_sales: 360_384,
        ytd_prev_sales: 167_524,
        ytd_curr_sales: 189_623,
        fy_prev_depreciation: 24_000,
        ytd_prev_depreciation: 12_000,
        ytd_curr_depreciation: 12_500,
        fy_prev_ebit: 72_000,
        ytd_prev_ebit: 30_000,
        ytd_curr_ebit: 38_000,
        fy_prev_fixed_charges: 40_000,
        ytd_prev_fixed_charges: 20_000,
        ytd_curr_fixed_charges: 20_000,
        fy_prev_preferred_dividends: 0,
        ytd_prev_preferred_dividends: 0,
        ytd_curr_preferred_dividends: 0,
        interim_fraction_num: 6,
        interim_fraction_den: 12,
        total_book_capitalization: 1_000_000,
        common_shares: 10_000,
    })
    .unwrap();
    assert_eq!(prr.trailing_stub_sales, 192_860);
    assert_eq!(prr.yoy_interim_sales_delta, 22_099);
    assert_eq!(prr.ttm_sales, 382_483);
    assert_eq!(prr.ttm_ebit, 80_000);
    assert_eq!(prr.ttm_common_balance, 40_000);
    // Naive 6M annualized sales = 2 * 189,623 = 379,246 < 382,483 -> negative distortion (-3,237).
    assert_eq!(
        prr.naive_annualized_sales,
        RationalU128 {
            num: 379_246,
            den: 1
        }
    );
    assert_eq!(
        prr.seasonality_sales_distortion,
        RationalI128 {
            num: -3_237,
            den: 1
        }
    );
    // Naive 6M annualized EBIT = 76,000 < 80,000 -> -4,000 distortion.
    assert_eq!(
        prr.seasonality_ebit_distortion,
        RationalI128 {
            num: -4_000,
            den: 1
        }
    );

    // Validation precedence: ZeroTotalCapital > ZeroCommonShares > InvalidInterimFraction > InterimExceedsFullYear.
    let bad_all = KernelTtmAlignmentInput {
        fy_prev_sales: 10,
        ytd_prev_sales: 20,
        ytd_curr_sales: 10,
        fy_prev_depreciation: 0,
        ytd_prev_depreciation: 0,
        ytd_curr_depreciation: 0,
        fy_prev_ebit: 0,
        ytd_prev_ebit: 0,
        ytd_curr_ebit: 0,
        fy_prev_fixed_charges: 0,
        ytd_prev_fixed_charges: 0,
        ytd_curr_fixed_charges: 0,
        fy_prev_preferred_dividends: 0,
        ytd_prev_preferred_dividends: 0,
        ytd_curr_preferred_dividends: 0,
        interim_fraction_num: 12,
        interim_fraction_den: 12,
        total_book_capitalization: 0,
        common_shares: 0,
    };
    assert_eq!(
        evaluate_ttm_alignment(&bad_all),
        Err(TtmAlignmentKernelError::ZeroTotalCapital)
    );
    assert_eq!(
        evaluate_ttm_alignment(&KernelTtmAlignmentInput {
            total_book_capitalization: 100,
            ..bad_all
        }),
        Err(TtmAlignmentKernelError::ZeroCommonShares)
    );
    assert_eq!(
        evaluate_ttm_alignment(&KernelTtmAlignmentInput {
            total_book_capitalization: 100,
            common_shares: 10,
            ..bad_all
        }),
        Err(TtmAlignmentKernelError::InvalidInterimFraction)
    );
    assert_eq!(
        evaluate_ttm_alignment(&KernelTtmAlignmentInput {
            total_book_capitalization: 100,
            common_shares: 10,
            interim_fraction_num: 6,
            ..bad_all
        }),
        Err(TtmAlignmentKernelError::InterimExceedsFullYear)
    );
}

#[test]
fn repurchase_allocation_white_motor_and_validation_precedence() {
    use crate::repurchase_allocation::{
        KernelRepurchaseAllocationInput, RepurchaseAllocationKernelError,
        evaluate_repurchase_allocation,
    };

    // White Motor-style below-book repurchase (Ch. 44, pp. 586-588):
    // Opening equity = $10,000 across 200 shares ($50 BVPS); repurchase 50 shares
    // at $10/sh ($500 cash spent) with zero cash dividend.
    // Continuing 150 shares hold $9,500 ($63.333... BVPS), gaining $2,000 total
    // transferred dollar-for-dollar from selling holders ($50 - $10 = $40 * 50 = $2,000).
    let wm = evaluate_repurchase_allocation(KernelRepurchaseAllocationInput {
        opening_common_tangible_equity: 10_000,
        opening_cash_assets: 5_000,
        opening_common_shares: 200,
        cash_dividend_total: 0,
        repurchase_cash_spent: 500,
        shares_repurchased: 50,
        normalized_earning_power: 1_000,
        cash_yield_num: 2,
        cash_yield_den: 100,
    })
    .unwrap();
    assert_eq!(wm.ending_common_shares, 150);
    assert_eq!(wm.ending_common_tangible_equity, 9_500);
    assert_eq!(wm.opening_bvps, RationalI128 { num: 50, den: 1 });
    assert_eq!(wm.ending_bvps, RationalI128 { num: 190, den: 3 });
    assert_eq!(
        wm.aggregate_wealth_transfer_from_sellers,
        RationalI128 { num: 2_000, den: 1 }
    );
    assert_eq!(
        wm.bvps_accretion_to_continuing,
        RationalI128 { num: 40, den: 3 }
    );
    assert!(wm.white_motor_asymmetric_transfer);
    // Opening EPS = 5; foregone cash yield = 2% * 500 = 10 -> ending earnings = 990 / 150 = 33/5 = 6.6 > 5.
    assert_eq!(wm.opening_eps, RationalI128 { num: 5, den: 1 });
    assert_eq!(wm.ending_eps, RationalI128 { num: 33, den: 5 });

    // Validation precedence: ZeroOpeningShares > RepurchaseExhaustsShares > CashSpentWithoutShares > InvalidCashYield.
    let bad = KernelRepurchaseAllocationInput {
        opening_common_tangible_equity: 1_000,
        opening_cash_assets: 1_000,
        opening_common_shares: 0,
        cash_dividend_total: 0,
        repurchase_cash_spent: 100,
        shares_repurchased: 0,
        normalized_earning_power: 100,
        cash_yield_num: 2,
        cash_yield_den: 1,
    };
    assert_eq!(
        evaluate_repurchase_allocation(bad),
        Err(RepurchaseAllocationKernelError::ZeroOpeningShares)
    );
    assert_eq!(
        evaluate_repurchase_allocation(KernelRepurchaseAllocationInput {
            opening_common_shares: 10,
            shares_repurchased: 10,
            ..bad
        }),
        Err(RepurchaseAllocationKernelError::RepurchaseExhaustsShares)
    );
    assert_eq!(
        evaluate_repurchase_allocation(KernelRepurchaseAllocationInput {
            opening_common_shares: 10,
            shares_repurchased: 0,
            ..bad
        }),
        Err(RepurchaseAllocationKernelError::CashSpentWithoutShares)
    );
    assert_eq!(
        evaluate_repurchase_allocation(KernelRepurchaseAllocationInput {
            opening_common_shares: 10,
            shares_repurchased: 2,
            ..bad
        }),
        Err(RepurchaseAllocationKernelError::InvalidCashYield)
    );
}

#[test]
fn property_lien_equipment_trust_and_upkeep_substitution() {
    use crate::property_lien_coverage::{
        KernelPropertyLienInput, PropertyLienKernelError, evaluate_property_lien_coverage,
    };

    // Ch. 10 New York utility / equipment-trust example:
    // Gross revenues = 10,000; norm upkeep = 15% (1,500); reported maint = 700, dep = 500 -> combined 1,200 (shortfall 300).
    // Net property = 20,000; funded debt = 12,000 (property/debt = 5/3 = 166.67%, NY statutory test);
    // Serial amortization = 800/yr (> 500 dep).
    let base = KernelPropertyLienInput {
        gross_revenues: 10_000,
        reported_maintenance: 700,
        reported_depreciation: 500,
        standard_upkeep_rate_num: 15,
        standard_upkeep_rate_den: 100,
        reported_ebit: 2_400,
        annual_fixed_charges: 600,
        net_mortgaged_property_cost: 20_000,
        funded_debt_principal: 12_000,
        annual_principal_amortization: 800,
    };
    let a = evaluate_property_lien_coverage(base).unwrap();
    assert_eq!(a.combined_upkeep, 1_200);
    assert_eq!(a.upkeep_shortfall, RationalI128 { num: 300, den: 1 });
    assert_eq!(a.upkeep_adjusted_ebit, RationalI128 { num: 2_100, den: 1 });
    assert_eq!(
        a.reported_interest_coverage,
        RationalI128 { num: 4, den: 1 }
    );
    assert_eq!(
        a.upkeep_adjusted_interest_coverage,
        RationalI128 { num: 7, den: 2 }
    );
    assert_eq!(a.property_to_debt_coverage, RationalU128 { num: 5, den: 3 });
    assert_eq!(
        a.debt_to_property_ratio,
        Some(RationalU128 { num: 3, den: 5 })
    );
    assert_eq!(a.property_excess_cushion, 8_000);
    assert_eq!(a.amortization_minus_depreciation, 300);
    assert!(a.under_maintained);
    assert!(a.debt_retires_faster_than_depreciation);

    // Maintenance-depreciation substitution invariance (shift 200 from maint to dep).
    let shifted = evaluate_property_lien_coverage(KernelPropertyLienInput {
        reported_maintenance: 500,
        reported_depreciation: 700,
        ..base
    })
    .unwrap();
    assert_eq!(shifted.combined_upkeep, a.combined_upkeep);
    assert_eq!(shifted.upkeep_shortfall, a.upkeep_shortfall);
    assert_eq!(shifted.upkeep_adjusted_ebit, a.upkeep_adjusted_ebit);
    assert_eq!(
        shifted.upkeep_adjusted_interest_coverage,
        a.upkeep_adjusted_interest_coverage
    );
    assert_eq!(shifted.under_maintained, a.under_maintained);

    // Validation precedence: ZeroGrossRevenues > InvalidUpkeepRate > ZeroFixedCharges > ZeroFundedDebt.
    let bad = KernelPropertyLienInput {
        gross_revenues: 0,
        standard_upkeep_rate_num: 101,
        standard_upkeep_rate_den: 100,
        annual_fixed_charges: 0,
        funded_debt_principal: 0,
        ..base
    };
    assert_eq!(
        evaluate_property_lien_coverage(bad),
        Err(PropertyLienKernelError::ZeroGrossRevenues)
    );
    assert_eq!(
        evaluate_property_lien_coverage(KernelPropertyLienInput {
            gross_revenues: 100,
            ..bad
        }),
        Err(PropertyLienKernelError::InvalidUpkeepRate)
    );
    assert_eq!(
        evaluate_property_lien_coverage(KernelPropertyLienInput {
            gross_revenues: 100,
            standard_upkeep_rate_num: 15,
            ..bad
        }),
        Err(PropertyLienKernelError::ZeroFixedCharges)
    );
    assert_eq!(
        evaluate_property_lien_coverage(KernelPropertyLienInput {
            gross_revenues: 100,
            standard_upkeep_rate_num: 15,
            annual_fixed_charges: 10,
            ..bad
        }),
        Err(PropertyLienKernelError::ZeroFundedDebt)
    );
}

#[test]
fn property_lien_boundary_zero_shortfall_does_not_overflow() {
    use crate::property_lien_coverage::{KernelPropertyLienInput, evaluate_property_lien_coverage};

    // Boundary cancellation regression: M = u128::MAX with zero shortfall must not
    // overflow when computing upkeep_adjusted_ebit and upkeep_adjusted_interest_coverage.
    let m = u128::MAX;
    let boundary = evaluate_property_lien_coverage(KernelPropertyLienInput {
        gross_revenues: m,
        reported_maintenance: m - 1,
        reported_depreciation: 0,
        standard_upkeep_rate_num: m - 1,
        standard_upkeep_rate_den: m,
        reported_ebit: 4,
        annual_fixed_charges: 1,
        net_mortgaged_property_cost: 1,
        funded_debt_principal: 1,
        annual_principal_amortization: 0,
    })
    .unwrap();
    assert_eq!(boundary.upkeep_shortfall, RationalI128 { num: 0, den: 1 });
    assert_eq!(
        boundary.upkeep_adjusted_ebit,
        RationalI128 { num: 4, den: 1 }
    );
    assert_eq!(
        boundary.upkeep_adjusted_interest_coverage,
        RationalI128 { num: 4, den: 1 }
    );
    assert!(!boundary.under_maintained);
}

#[test]
fn guaranteed_obligations_indiana_harbor_kansas_city_united_drug_and_precedence() {
    use crate::guaranteed_obligations::{
        KernelGuaranteedObligationInput, KernelGuarantorSpec, KernelGuarantyRegime,
        evaluate_guaranteed_obligations,
    };

    // Indiana Harbor Belt / New York Central (Ch. 17, p. 226): standalone issuer
    // covers charges 3.0x while distressed guarantor covers 0.5x. Guaranty cannot
    // detract from standalone strength, and naive consolidated distress is masked.
    let ihb_guar = [KernelGuarantorSpec {
        guarantor_ebit: 500,
        guarantor_own_fixed_charges: 1_000,
        several_weight: 1,
    }];
    let ihb = evaluate_guaranteed_obligations(
        KernelGuaranteedObligationInput {
            regime: KernelGuarantyRegime::JointAndSeveral,
            issuer_ebit: 300,
            issuer_fixed_charges: 100,
        },
        &ihb_guar,
    )
    .unwrap();
    assert_eq!(ihb.standalone_coverage, RationalI128 { num: 3, den: 1 });
    assert_eq!(
        ihb.naive_consolidated_coverage,
        RationalI128 { num: 8, den: 11 }
    );
    assert_eq!(
        ihb.double_barreled_consolidated_coverage,
        RationalI128 { num: 3, den: 1 }
    );
    assert_eq!(
        ihb.effective_backed_coverage,
        RationalI128 { num: 3, den: 1 }
    );
    assert!(!ihb.guaranty_adds_value);
    assert!(ihb.guarantor_distress_masked);

    // Kansas City Terminal joint-and-several vs. several pro-rata (Ch. 16, p. 212):
    // issuer shortfall = 100; guarantor A has cushion 200, guarantor B is distressed (0).
    let kct_guars = [
        KernelGuarantorSpec {
            guarantor_ebit: 300,
            guarantor_own_fixed_charges: 100,
            several_weight: 1,
        },
        KernelGuarantorSpec {
            guarantor_ebit: 50,
            guarantor_own_fixed_charges: 100,
            several_weight: 1,
        },
    ];
    let joint = evaluate_guaranteed_obligations(
        KernelGuaranteedObligationInput {
            regime: KernelGuarantyRegime::JointAndSeveral,
            issuer_ebit: 0,
            issuer_fixed_charges: 100,
        },
        &kct_guars,
    )
    .unwrap();
    let several = evaluate_guaranteed_obligations(
        KernelGuaranteedObligationInput {
            regime: KernelGuarantyRegime::SeveralProRata,
            issuer_ebit: 0,
            issuer_fixed_charges: 100,
        },
        &kct_guars,
    )
    .unwrap();
    assert_eq!(
        joint.uncovered_charge_shortfall,
        RationalU128 { num: 0, den: 1 }
    );
    assert_eq!(
        several.uncovered_charge_shortfall,
        RationalU128 { num: 50, den: 1 }
    );
    assert_eq!(
        joint.effective_backed_coverage,
        RationalI128 { num: 2, den: 1 }
    );
    assert_eq!(
        several.effective_backed_coverage,
        RationalI128 { num: 1, den: 2 }
    );

    // United Drug / Drug, Inc. (Ch. 17, pp. 227-228): unguaranteed subsidiary
    // receives zero parent support even when parent cushion is huge.
    let unguar = evaluate_guaranteed_obligations(
        KernelGuaranteedObligationInput {
            regime: KernelGuarantyRegime::Unguaranteed,
            issuer_ebit: 0,
            issuer_fixed_charges: 100,
        },
        &kct_guars,
    )
    .unwrap();
    assert_eq!(
        unguar.effective_guarantor_support,
        RationalU128 { num: 0, den: 1 }
    );
    assert_eq!(
        unguar.uncovered_charge_shortfall,
        RationalU128 { num: 100, den: 1 }
    );
    assert!(!unguar.guaranty_adds_value);
    assert!(!unguar.guarantor_distress_masked);
}

#[test]
fn guaranteed_obligations_validation_precedence() {
    use crate::guaranteed_obligations::{
        GuaranteedObligationKernelError, KernelGuaranteedObligationInput, KernelGuarantorSpec,
        KernelGuarantyRegime, MAX_GUARANTORS, evaluate_guaranteed_obligations,
    };

    let ihb_guar = [KernelGuarantorSpec {
        guarantor_ebit: 500,
        guarantor_own_fixed_charges: 1_000,
        several_weight: 1,
    }];
    // Validation precedence: ZeroIssuerFixedCharges > TooManyGuarantors > MissingGuarantors > ZeroSeveralWeight.
    let too_many = [ihb_guar[0]; MAX_GUARANTORS + 1];
    assert_eq!(
        evaluate_guaranteed_obligations(
            KernelGuaranteedObligationInput {
                regime: KernelGuarantyRegime::SeveralProRata,
                issuer_ebit: 0,
                issuer_fixed_charges: 0,
            },
            &too_many,
        ),
        Err(GuaranteedObligationKernelError::ZeroIssuerFixedCharges)
    );
    assert_eq!(
        evaluate_guaranteed_obligations(
            KernelGuaranteedObligationInput {
                regime: KernelGuarantyRegime::SeveralProRata,
                issuer_ebit: 0,
                issuer_fixed_charges: 10,
            },
            &too_many,
        ),
        Err(GuaranteedObligationKernelError::TooManyGuarantors)
    );
    assert_eq!(
        evaluate_guaranteed_obligations(
            KernelGuaranteedObligationInput {
                regime: KernelGuarantyRegime::JointAndSeveral,
                issuer_ebit: 0,
                issuer_fixed_charges: 10,
            },
            &[],
        ),
        Err(GuaranteedObligationKernelError::MissingGuarantors)
    );
    let bad_w = [
        KernelGuarantorSpec {
            guarantor_ebit: 10,
            guarantor_own_fixed_charges: 0,
            several_weight: 1,
        },
        KernelGuarantorSpec {
            guarantor_ebit: 10,
            guarantor_own_fixed_charges: 0,
            several_weight: 0,
        },
    ];
    assert_eq!(
        evaluate_guaranteed_obligations(
            KernelGuaranteedObligationInput {
                regime: KernelGuarantyRegime::SeveralProRata,
                issuer_ebit: 0,
                issuer_fixed_charges: 10,
            },
            &bad_w,
        ),
        Err(GuaranteedObligationKernelError::ZeroSeveralWeight(1))
    );
}

#[test]
fn senior_maximum_valuation_american_hide_and_validation_precedence() {
    use crate::senior_maximum_valuation::{
        KernelSeniorMaxValInput, SeniorMaxValKernelError, evaluate_senior_maximum_valuation,
    };

    // American Hide & Leather Preferred (Ch. 26, p. 334): $2/sh communized earning
    // power capitalized at 10% = $20/sh ceiling, despite $100 par + $175 arrears = $275.
    let base = KernelSeniorMaxValInput {
        enterprise_net_tangible_assets: 5_000_000,
        enterprise_net_current_assets: 3_000_000,
        enterprise_earning_power: 200_000,
        senior_units: 100_000,
        senior_par_per_unit: 100,
        senior_arrears_per_unit: 120,
        cap_rate_num: 1,
        cap_rate_den: 10,
        common_carveout_num: 1,
        common_carveout_den: 10,
    };
    let a1 = evaluate_senior_maximum_valuation(base).unwrap();
    let a2 = evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
        senior_arrears_per_unit: 175,
        ..base
    })
    .unwrap();
    assert_eq!(
        a1.communized_earning_power_per_unit,
        RationalI128 { num: 2, den: 1 }
    );
    assert_eq!(
        a1.communized_earnings_value_per_unit,
        RationalI128 { num: 20, den: 1 }
    );
    assert_eq!(
        a1.max_senior_value_per_unit,
        RationalI128 { num: 20, den: 1 }
    );
    assert_eq!(
        a2.max_senior_value_per_unit,
        RationalI128 { num: 20, den: 1 }
    );
    assert_eq!(
        a1.net_senior_value_per_unit,
        RationalI128 { num: 18, den: 1 }
    );
    assert_eq!(
        a1.unbacked_claim_illusion_per_unit,
        RationalU128 { num: 200, den: 1 }
    );
    assert_eq!(
        a2.unbacked_claim_illusion_per_unit,
        RationalU128 { num: 255, den: 1 }
    );
    assert_eq!(
        a1.implied_common_residual_value,
        RationalU128 { num: 0, den: 1 }
    );
    assert!(a1.communized_cap_binding);
    assert!(!a1.ncav_covers_par_in_full);

    // Validation precedence: ZeroSeniorUnits > ZeroSeniorPar > ZeroCapRate > InvalidCommonCarveout.
    let bad = KernelSeniorMaxValInput {
        senior_units: 0,
        senior_par_per_unit: 0,
        cap_rate_num: 0,
        common_carveout_num: 10,
        common_carveout_den: 10,
        ..base
    };
    assert_eq!(
        evaluate_senior_maximum_valuation(bad),
        Err(SeniorMaxValKernelError::ZeroSeniorUnits)
    );
    assert_eq!(
        evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
            senior_units: 1,
            ..bad
        }),
        Err(SeniorMaxValKernelError::ZeroSeniorPar)
    );
    assert_eq!(
        evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
            senior_units: 1,
            senior_par_per_unit: 100,
            ..bad
        }),
        Err(SeniorMaxValKernelError::ZeroCapRate)
    );
    assert_eq!(
        evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
            senior_units: 1,
            senior_par_per_unit: 100,
            cap_rate_num: 1,
            ..bad
        }),
        Err(SeniorMaxValKernelError::InvalidCommonCarveout)
    );
}

#[test]
fn sinking_fund_retirement_belding_leggett_and_validation_precedence() {
    use crate::sinking_fund_retirement::{
        KernelSinkingFundInput, KernelSinkingFundPeriod, evaluate_sinking_fund_retirement,
    };

    // Belding, Heminway 6s (Ch. 26, p. 329): 80% retired below par, remaining 20%
    // called at 101; ending coverage jumps 5x from 2.0x to 10.0x.
    let input = KernelSinkingFundInput {
        opening_principal: 1_000_000,
        coupon_rate_num: 6,
        coupon_rate_den: 100,
        normalized_ebit: 120_000,
        call_price_num: 101,
        call_price_den: 100,
    };
    let periods = [
        KernelSinkingFundPeriod {
            cash_applied: 280_000,
            principal_retired: 400_000,
        },
        KernelSinkingFundPeriod {
            cash_applied: 320_000,
            principal_retired: 400_000,
        },
    ];
    let audit = evaluate_sinking_fund_retirement(input, &periods).unwrap();
    assert_eq!(audit.total_cash_applied, 600_000);
    assert_eq!(audit.total_principal_retired, 800_000);
    assert_eq!(audit.ending_principal, 200_000);
    assert_eq!(audit.net_retirement_discount_gain, 200_000);
    assert_eq!(
        audit.cumulative_retirement_fraction,
        RationalU128 { num: 4, den: 5 }
    );
    assert_eq!(
        audit.average_retirement_price_to_par,
        Some(RationalU128 { num: 3, den: 4 })
    );
    assert_eq!(
        audit.opening_coverage,
        Some(RationalI128 { num: 2, den: 1 })
    );
    assert_eq!(
        audit.ending_coverage,
        Some(RationalI128 { num: 10, den: 1 })
    );
    assert_eq!(
        audit.call_payoff_remaining,
        RationalU128 {
            num: 202_000,
            den: 1
        }
    );
    assert_eq!(
        audit.total_cash_to_extinguish,
        RationalU128 {
            num: 802_000,
            den: 1
        }
    );
    assert_eq!(
        audit.opening_full_call_cost,
        RationalU128 {
            num: 1_010_000,
            den: 1
        }
    );
    assert_eq!(
        audit.extinguishment_savings_vs_full_call,
        RationalI128 {
            num: 208_000,
            den: 1
        }
    );
    assert!(audit.retired_at_net_discount);
    assert!(!audit.fully_retired);
}

#[test]
fn sinking_fund_retirement_validation_precedence() {
    use crate::sinking_fund_retirement::{
        KernelSinkingFundInput, KernelSinkingFundPeriod, MAX_SINKING_FUND_PERIODS,
        SinkingFundKernelError, evaluate_sinking_fund_retirement,
    };

    let periods = [KernelSinkingFundPeriod {
        cash_applied: 280_000,
        principal_retired: 400_000,
    }];
    // Validation precedence: EmptyPeriods > TooManyPeriods > ZeroOpeningPrincipal >
    // InvalidCouponRate > InvalidCallPrice > RetirementExceedsPrincipal > Overflow.
    let bad_in = KernelSinkingFundInput {
        opening_principal: 0,
        coupon_rate_num: 101,
        coupon_rate_den: 100,
        normalized_ebit: 0,
        call_price_num: 99,
        call_price_den: 100,
    };
    assert_eq!(
        evaluate_sinking_fund_retirement(bad_in, &[]),
        Err(SinkingFundKernelError::EmptyPeriods)
    );
    let too_many = [periods[0]; MAX_SINKING_FUND_PERIODS + 1];
    assert_eq!(
        evaluate_sinking_fund_retirement(bad_in, &too_many),
        Err(SinkingFundKernelError::TooManyPeriods)
    );
    assert_eq!(
        evaluate_sinking_fund_retirement(bad_in, &periods),
        Err(SinkingFundKernelError::ZeroOpeningPrincipal)
    );
    assert_eq!(
        evaluate_sinking_fund_retirement(
            KernelSinkingFundInput {
                opening_principal: 100,
                ..bad_in
            },
            &periods
        ),
        Err(SinkingFundKernelError::InvalidCouponRate)
    );
    assert_eq!(
        evaluate_sinking_fund_retirement(
            KernelSinkingFundInput {
                opening_principal: 100,
                coupon_rate_num: 5,
                ..bad_in
            },
            &periods
        ),
        Err(SinkingFundKernelError::InvalidCallPrice)
    );
    // RetirementExceedsPrincipal must precede cash-sum Overflow.
    let excess_with_cash_ovf = [
        KernelSinkingFundPeriod {
            cash_applied: u128::MAX,
            principal_retired: 60,
        },
        KernelSinkingFundPeriod {
            cash_applied: 1,
            principal_retired: 50,
        },
    ];
    assert_eq!(
        evaluate_sinking_fund_retirement(
            KernelSinkingFundInput {
                opening_principal: 100,
                coupon_rate_num: 5,
                call_price_num: 100,
                ..bad_in
            },
            &excess_with_cash_ovf
        ),
        Err(SinkingFundKernelError::RetirementExceedsPrincipal)
    );
}

#[test]
fn batch11_boundary_and_edge_cases() {
    use crate::senior_maximum_valuation::{
        KernelSeniorMaxValInput, evaluate_senior_maximum_valuation,
    };
    use crate::sinking_fund_retirement::{
        KernelSinkingFundInput, KernelSinkingFundPeriod, evaluate_sinking_fund_retirement,
    };

    // Senior max valuation: negative earnings + carveout preserves communized ceiling,
    // while positive uncapped earnings expose residual common value and NCAV >= par.
    let neg_ev = evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
        enterprise_net_tangible_assets: 100,
        enterprise_net_current_assets: 1_000,
        enterprise_earning_power: -50,
        senior_units: 10,
        senior_par_per_unit: 100,
        senior_arrears_per_unit: 20,
        cap_rate_num: 1,
        cap_rate_den: 10,
        common_carveout_num: 1,
        common_carveout_den: 4,
    })
    .unwrap();
    assert_eq!(
        neg_ev.communized_earnings_value_per_unit,
        RationalI128 { num: -50, den: 1 }
    );
    assert_eq!(
        neg_ev.max_senior_value_per_unit,
        RationalI128 { num: -50, den: 1 }
    );
    assert_eq!(
        neg_ev.net_senior_value_per_unit,
        RationalI128 { num: -50, den: 1 }
    );
    assert_eq!(
        neg_ev.unbacked_claim_illusion_per_unit,
        RationalU128 { num: 170, den: 1 }
    );
    assert!(neg_ev.communized_cap_binding);
    assert!(neg_ev.ncav_covers_par_in_full);

    // Sinking fund: full retirement, zero retirement, and zero coupon edge cases.
    let sf_base = KernelSinkingFundInput {
        opening_principal: 1_000,
        coupon_rate_num: 6,
        coupon_rate_den: 100,
        normalized_ebit: 120,
        call_price_num: 105,
        call_price_den: 100,
    };
    let full = evaluate_sinking_fund_retirement(
        sf_base,
        &[KernelSinkingFundPeriod {
            cash_applied: 900,
            principal_retired: 1_000,
        }],
    )
    .unwrap();
    assert!(full.fully_retired);
    assert_eq!(full.ending_principal, 0);
    assert_eq!(full.ending_coverage, None);
    assert_eq!(
        full.extinguishment_savings_vs_full_call,
        RationalI128 { num: 150, den: 1 }
    );

    let zero_ret = evaluate_sinking_fund_retirement(
        KernelSinkingFundInput {
            coupon_rate_num: 0,
            ..sf_base
        },
        &[KernelSinkingFundPeriod {
            cash_applied: 0,
            principal_retired: 0,
        }],
    )
    .unwrap();
    assert!(!zero_ret.fully_retired);
    assert_eq!(zero_ret.average_retirement_price_to_par, None);
    assert_eq!(zero_ret.opening_coverage, None);
    assert_eq!(zero_ret.ending_coverage, None);
    assert_eq!(
        zero_ret.extinguishment_savings_vs_full_call,
        RationalI128 { num: 0, den: 1 }
    );
}

#[test]
fn batch11_guaranteed_obligations_wide_and_cap_regressions() {
    use crate::guaranteed_obligations::{
        KernelGuaranteedObligationInput, KernelGuarantorSpec, KernelGuarantyRegime,
        evaluate_guaranteed_obligations,
    };

    // P1 regression: SeveralProRata covered shortfall never exceeds legally creditable support.
    let neg_several = evaluate_guaranteed_obligations(
        KernelGuaranteedObligationInput {
            regime: KernelGuarantyRegime::SeveralProRata,
            issuer_ebit: -50,
            issuer_fixed_charges: 100,
        },
        &[KernelGuarantorSpec {
            guarantor_ebit: 200,
            guarantor_own_fixed_charges: 50,
            several_weight: 1,
        }],
    )
    .unwrap();
    assert_eq!(
        neg_several.effective_guarantor_support,
        RationalU128 { num: 100, den: 1 }
    );
    assert_eq!(
        neg_several.effective_backed_coverage,
        RationalI128 { num: 1, den: 2 }
    );
    assert_eq!(
        neg_several.shortfall_covered_by_guarantors,
        RationalU128 { num: 100, den: 1 }
    );
    assert_eq!(
        neg_several.uncovered_charge_shortfall,
        RationalU128 { num: 50, den: 1 }
    );

    // P2 regression: SeveralProRata weights normalize by common GCD before summation.
    let w_unit = [
        KernelGuarantorSpec {
            guarantor_ebit: 50,
            guarantor_own_fixed_charges: 0,
            several_weight: 1,
        },
        KernelGuarantorSpec {
            guarantor_ebit: 50,
            guarantor_own_fixed_charges: 0,
            several_weight: 1,
        },
    ];
    let w_max = [
        KernelGuarantorSpec {
            several_weight: u128::MAX,
            ..w_unit[0]
        },
        KernelGuarantorSpec {
            several_weight: u128::MAX,
            ..w_unit[1]
        },
    ];
    let sev_in = KernelGuaranteedObligationInput {
        regime: KernelGuarantyRegime::SeveralProRata,
        issuer_ebit: 0,
        issuer_fixed_charges: 100,
    };
    assert_eq!(
        evaluate_guaranteed_obligations(sev_in, &w_unit).unwrap(),
        evaluate_guaranteed_obligations(sev_in, &w_max).unwrap()
    );

    // P2 regression: consolidated denominator crossing 2^128 cancels common factor 2 -> 1 / 2^127.
    let wide_cons = evaluate_guaranteed_obligations(
        KernelGuaranteedObligationInput {
            regime: KernelGuarantyRegime::JointAndSeveral,
            issuer_ebit: 1,
            issuer_fixed_charges: 1,
        },
        &[KernelGuarantorSpec {
            guarantor_ebit: 1,
            guarantor_own_fixed_charges: u128::MAX,
            several_weight: 1,
        }],
    )
    .unwrap();
    assert_eq!(
        wide_cons.naive_consolidated_coverage,
        RationalI128 {
            num: 1,
            den: 1u128 << 127
        }
    );
}

#[test]
fn batch11_senior_max_val_wide_and_boundary_regressions() {
    use crate::senior_maximum_valuation::{
        KernelSeniorMaxValInput, evaluate_senior_maximum_valuation,
    };

    // P2 regression: binding enterprise ceiling succeeds even when unsigned claim = 2^127 > i128::MAX.
    let above_i128_claim = evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
        enterprise_net_tangible_assets: 0,
        enterprise_net_current_assets: 0,
        enterprise_earning_power: 0,
        senior_units: 1,
        senior_par_per_unit: 1u128 << 127,
        senior_arrears_per_unit: 0,
        cap_rate_num: 1,
        cap_rate_den: 1,
        common_carveout_num: 0,
        common_carveout_den: 1,
    })
    .unwrap();
    assert_eq!(
        above_i128_claim.max_senior_value_per_unit,
        RationalI128 { num: 0, den: 1 }
    );
    assert_eq!(
        above_i128_claim.net_senior_value_per_unit,
        RationalI128 { num: 0, den: 1 }
    );
    assert_eq!(
        above_i128_claim.unbacked_claim_illusion_per_unit,
        RationalU128 {
            num: 1u128 << 127,
            den: 1
        }
    );

    // P2 regression: carveout comparison uses wide arithmetic before narrowing when cap binds.
    let wide_carve = evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
        enterprise_net_tangible_assets: 0,
        enterprise_net_current_assets: 0,
        enterprise_earning_power: 4,
        senior_units: 1,
        senior_par_per_unit: 1,
        senior_arrears_per_unit: 0,
        cap_rate_num: 1,
        cap_rate_den: 1,
        common_carveout_num: 1,
        common_carveout_den: u128::MAX,
    })
    .unwrap();
    assert_eq!(
        wide_carve.net_senior_value_per_unit,
        RationalI128 { num: 1, den: 1 }
    );

    // P2 regression: negative earnings illusion normalizes equivalent capitalization rates.
    let m = u128::MAX;
    let norm_rate = evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
        enterprise_net_tangible_assets: 0,
        enterprise_net_current_assets: 0,
        enterprise_earning_power: -3,
        senior_units: 3,
        senior_par_per_unit: m / 3,
        senior_arrears_per_unit: 0,
        cap_rate_num: 1,
        cap_rate_den: 1,
        common_carveout_num: 0,
        common_carveout_den: 1,
    })
    .unwrap();
    let unnorm_rate = evaluate_senior_maximum_valuation(KernelSeniorMaxValInput {
        enterprise_net_tangible_assets: 0,
        enterprise_net_current_assets: 0,
        enterprise_earning_power: -3,
        senior_units: 3,
        senior_par_per_unit: m / 3,
        senior_arrears_per_unit: 0,
        cap_rate_num: m,
        cap_rate_den: m,
        common_carveout_num: 0,
        common_carveout_den: 1,
    })
    .unwrap();
    assert_eq!(norm_rate, unnorm_rate);
    assert_eq!(
        unnorm_rate.unbacked_claim_illusion_per_unit,
        RationalU128 {
            num: m / 3 + 1,
            den: 1
        }
    );
}

#[test]
fn inventory_valuation_cycle_cancellation_rising_illusion_and_liquidation_dip() {
    use crate::inventory_valuation::{
        InventoryValuationKernelError, KernelInventoryPeriod, KernelInventoryValuationInput,
        MAX_INVENTORY_PERIODS, evaluate_inventory_valuation,
    };

    // Validation precedence: base cost -> opening cost -> empty -> too many -> period zero cost.
    let zero_period = [KernelInventoryPeriod {
        operating_flow_before_inventory_change: 0,
        ending_units: 100,
        ending_unit_cost: 0,
    }];
    assert_eq!(
        evaluate_inventory_valuation(
            KernelInventoryValuationInput {
                base_stock_units: 100,
                base_unit_cost: 0,
                opening_units: 100,
                opening_unit_cost: 0,
            },
            &[],
        ),
        Err(InventoryValuationKernelError::ZeroBaseUnitCost)
    );
    assert_eq!(
        evaluate_inventory_valuation(
            KernelInventoryValuationInput {
                base_stock_units: 100,
                base_unit_cost: 5,
                opening_units: 100,
                opening_unit_cost: 0,
            },
            &[],
        ),
        Err(InventoryValuationKernelError::ZeroOpeningUnitCost)
    );
    assert_eq!(
        evaluate_inventory_valuation(
            KernelInventoryValuationInput {
                base_stock_units: 100,
                base_unit_cost: 5,
                opening_units: 100,
                opening_unit_cost: 6,
            },
            &[],
        ),
        Err(InventoryValuationKernelError::EmptyPeriods)
    );
    let too_many = [KernelInventoryPeriod {
        operating_flow_before_inventory_change: 10,
        ending_units: 100,
        ending_unit_cost: 0,
    }; MAX_INVENTORY_PERIODS + 1];
    assert_eq!(
        evaluate_inventory_valuation(
            KernelInventoryValuationInput {
                base_stock_units: 100,
                base_unit_cost: 5,
                opening_units: 100,
                opening_unit_cost: 6,
            },
            &too_many,
        ),
        Err(InventoryValuationKernelError::TooManyPeriods)
    );
    assert_eq!(
        evaluate_inventory_valuation(
            KernelInventoryValuationInput {
                base_stock_units: 100,
                base_unit_cost: 5,
                opening_units: 100,
                opening_unit_cost: 6,
            },
            &zero_period,
        ),
        Err(InventoryValuationKernelError::ZeroPeriodUnitCost(0))
    );
}

#[test]
fn inventory_valuation_cycle_cancellation_rising_illusion_and_liquidation_dip_cases() {
    use crate::inventory_valuation::{
        KernelInventoryPeriod, KernelInventoryValuationInput, evaluate_inventory_valuation,
    };

    // Full price-cycle self-cancellation (National Lead, Ch. 32 pp. 429-430):
    // Unit cost spikes 6 -> 11 -> 4 -> 6 while physical units stay at/above base stock (100).
    let cycle_periods = [
        KernelInventoryPeriod {
            operating_flow_before_inventory_change: 1_000,
            ending_units: 120,
            ending_unit_cost: 11,
        },
        KernelInventoryPeriod {
            operating_flow_before_inventory_change: 1_000,
            ending_units: 110,
            ending_unit_cost: 4,
        },
        KernelInventoryPeriod {
            operating_flow_before_inventory_change: 1_000,
            ending_units: 100,
            ending_unit_cost: 6,
        },
    ];
    let cycle = evaluate_inventory_valuation(
        KernelInventoryValuationInput {
            base_stock_units: 100,
            base_unit_cost: 5,
            opening_units: 100,
            opening_unit_cost: 6,
        },
        &cycle_periods,
    )
    .unwrap();
    assert_eq!(cycle.opening_valuation_reserve, 100);
    assert_eq!(cycle.ending_valuation_reserve, 100);
    assert_eq!(cycle.cumulative_paper_inventory_profit, 0);
    assert_eq!(
        cycle.cumulative_fifo_earnings,
        cycle.cumulative_normal_stock_earnings
    );
    assert!(cycle.cycle_self_canceled);
    assert!(!cycle.fifo_overstates_cumulative);
    // Period 1 reserve jump: 600 - 100 = +500; Period 2: -100 - 600 = -700 (peak); Period 3: 100 - (-100) = +200.
    assert_eq!(cycle.total_abs_period_paper_profit, 1_400);
    assert_eq!(cycle.max_abs_period_paper_profit, 700);
    assert_eq!(cycle.peak_distortion_period_index, 1);
    assert_eq!(cycle.base_stock_dip_period_count, 0);

    // Rising-market paper-profit illusion: unit cost rises 6 -> 10 on base stock 100.
    let rising = evaluate_inventory_valuation(
        KernelInventoryValuationInput {
            base_stock_units: 100,
            base_unit_cost: 4,
            opening_units: 120,
            opening_unit_cost: 6,
        },
        &[KernelInventoryPeriod {
            operating_flow_before_inventory_change: 500,
            ending_units: 130,
            ending_unit_cost: 10,
        }],
    )
    .unwrap();
    assert_eq!(rising.cumulative_paper_inventory_profit, 400);
    assert!(rising.fifo_overstates_cumulative);
    assert_eq!(
        rising.cumulative_fifo_earnings - rising.cumulative_normal_stock_earnings,
        rising.ending_valuation_reserve - rising.opening_valuation_reserve
    );

    // LIFO / Normal-stock liquidation dip: constant unit cost 10 > base cost 4, units dip 100 -> 60.
    let dip = evaluate_inventory_valuation(
        KernelInventoryValuationInput {
            base_stock_units: 100,
            base_unit_cost: 4,
            opening_units: 100,
            opening_unit_cost: 10,
        },
        &[KernelInventoryPeriod {
            operating_flow_before_inventory_change: 500,
            ending_units: 60,
            ending_unit_cost: 10,
        }],
    )
    .unwrap();
    assert_eq!(dip.base_stock_dip_period_count, 1);
    assert_eq!(dip.opening_valuation_reserve, 600);
    assert_eq!(dip.ending_valuation_reserve, 360);
    // Normal-stock releases (100 - 60) * (10 - 4) = 240 of hidden reserve into earnings.
    assert_eq!(dip.cumulative_paper_inventory_profit, -240);
    assert_eq!(
        dip.cumulative_normal_stock_earnings - dip.cumulative_fifo_earnings,
        240
    );
    assert!(!dip.fifo_overstates_cumulative);
}

#[test]
fn inventory_valuation_zero_base_stock_collapses_to_fifo() {
    use crate::inventory_valuation::{
        KernelInventoryPeriod, KernelInventoryValuationInput, evaluate_inventory_valuation,
    };

    let periods = [
        KernelInventoryPeriod {
            operating_flow_before_inventory_change: 1_000,
            ending_units: 120,
            ending_unit_cost: 11,
        },
        KernelInventoryPeriod {
            operating_flow_before_inventory_change: 1_000,
            ending_units: 100,
            ending_unit_cost: 6,
        },
    ];
    let zero_base = evaluate_inventory_valuation(
        KernelInventoryValuationInput {
            base_stock_units: 0,
            base_unit_cost: 4,
            opening_units: 100,
            opening_unit_cost: 6,
        },
        &periods,
    )
    .unwrap();
    assert_eq!(zero_base.opening_valuation_reserve, 0);
    assert_eq!(zero_base.ending_valuation_reserve, 0);
    assert_eq!(zero_base.cumulative_paper_inventory_profit, 0);
    assert_eq!(zero_base.total_abs_period_paper_profit, 0);
    assert!(zero_base.cycle_self_canceled);
}

#[test]
fn idle_plant_cumberland_stewart_warner_and_exit_cost_crossover() {
    use crate::idle_plant_abandonment::{
        IdlePlantKernelError, KernelIdlePlantInput, evaluate_idle_plant_abandonment,
    };

    // Validation precedence.
    assert_eq!(
        evaluate_idle_plant_abandonment(KernelIdlePlantInput {
            reported_ebit: 100,
            idle_plant_carrying_expense: 10,
            idle_plant_depreciation_to_surplus: 0,
            annual_fixed_charges: 0,
            common_shares: 0,
            net_disposal_proceeds: 0,
            disposal_costs: 0,
            cap_rate_num: 0,
            cap_rate_den: 0,
        }),
        Err(IdlePlantKernelError::ZeroFixedCharges)
    );
    assert_eq!(
        evaluate_idle_plant_abandonment(KernelIdlePlantInput {
            reported_ebit: 100,
            idle_plant_carrying_expense: 10,
            idle_plant_depreciation_to_surplus: 0,
            annual_fixed_charges: 10,
            common_shares: 0,
            net_disposal_proceeds: 0,
            disposal_costs: 0,
            cap_rate_num: 0,
            cap_rate_den: 0,
        }),
        Err(IdlePlantKernelError::ZeroCommonShares)
    );
    assert_eq!(
        evaluate_idle_plant_abandonment(KernelIdlePlantInput {
            reported_ebit: 100,
            idle_plant_carrying_expense: 10,
            idle_plant_depreciation_to_surplus: 0,
            annual_fixed_charges: 10,
            common_shares: 100,
            net_disposal_proceeds: 0,
            disposal_costs: 0,
            cap_rate_num: 0,
            cap_rate_den: 10,
        }),
        Err(IdlePlantKernelError::InvalidCapRate)
    );
}

#[test]
fn idle_plant_cumberland_stewart_warner_and_exit_cost_crossover_cases() {
    use crate::idle_plant_abandonment::{KernelIdlePlantInput, evaluate_idle_plant_abandonment};

    // Cumberland Pipe Line pure abandonment (zero proceeds, zero exit cost) with Stewart Warner surplus bypass.
    let cumberland = evaluate_idle_plant_abandonment(KernelIdlePlantInput {
        reported_ebit: 500_000,
        idle_plant_carrying_expense: 200_000,
        idle_plant_depreciation_to_surplus: 100_000,
        annual_fixed_charges: 100_000,
        common_shares: 100_000,
        net_disposal_proceeds: 0,
        disposal_costs: 0,
        cap_rate_num: 1,
        cap_rate_den: 10, // 10% cap rate -> 10x multiplier
    })
    .unwrap();
    assert_eq!(cumberland.full_inclusive_ebit, 400_000);
    assert_eq!(cumberland.core_operating_ebit, 700_000);
    assert_eq!(
        cumberland.full_inclusive_coverage,
        RationalI128 { num: 4, den: 1 }
    );
    assert_eq!(
        cumberland.reported_coverage,
        RationalI128 { num: 5, den: 1 }
    );
    assert_eq!(cumberland.core_coverage, RationalI128 { num: 7, den: 1 });
    assert_eq!(
        cumberland.capitalized_drag_eliminated,
        RationalU128 {
            num: 2_000_000,
            den: 1
        }
    );
    assert_eq!(
        cumberland.total_abandonment_value_uplift,
        RationalI128 {
            num: 2_000_000,
            den: 1
        }
    );
    assert_eq!(
        cumberland.abandonment_value_uplift_per_share,
        RationalI128 { num: 20, den: 1 }
    );
    assert_eq!(
        cumberland.post_abandonment_intrinsic_value,
        RationalI128 {
            num: 7_000_000,
            den: 1
        }
    );
    assert!(cumberland.abandonment_value_accretive);
    assert!(cumberland.surplus_bypass_detected);

    // Exit cost exceeding capitalized drag + salvage flips accretion to false.
    let costly_exit = evaluate_idle_plant_abandonment(KernelIdlePlantInput {
        reported_ebit: 500_000,
        idle_plant_carrying_expense: 200_000,
        idle_plant_depreciation_to_surplus: 0,
        annual_fixed_charges: 100_000,
        common_shares: 100_000,
        net_disposal_proceeds: 500_000,
        disposal_costs: 3_000_000,
        cap_rate_num: 1,
        cap_rate_den: 10,
    })
    .unwrap();
    assert!(!costly_exit.abandonment_value_accretive);
    assert_eq!(
        costly_exit.total_abandonment_value_uplift,
        RationalI128 {
            num: -500_000,
            den: 1
        }
    );
}

#[test]
fn operating_ratio_safety_illusion_form_i_partition_and_breakeven() {
    use crate::operating_ratio_safety::{
        KernelOperatingRatioInput, OperatingRatioKernelError, evaluate_operating_ratio_safety,
    };

    // Validation precedence.
    assert_eq!(
        evaluate_operating_ratio_safety(KernelOperatingRatioInput {
            gross_revenues: 0,
            operating_expenses: 0,
            fixed_charges: 0,
            preferred_dividends: 0,
            revenue_decline_num: 1,
            revenue_decline_den: 1,
            variable_expense_share_num: 2,
            variable_expense_share_den: 1,
        }),
        Err(OperatingRatioKernelError::ZeroGrossRevenues)
    );
    assert_eq!(
        evaluate_operating_ratio_safety(KernelOperatingRatioInput {
            gross_revenues: 100,
            operating_expenses: 50,
            fixed_charges: 0,
            preferred_dividends: 0,
            revenue_decline_num: 1,
            revenue_decline_den: 1,
            variable_expense_share_num: 2,
            variable_expense_share_den: 1,
        }),
        Err(OperatingRatioKernelError::ZeroFixedCharges)
    );
    assert_eq!(
        evaluate_operating_ratio_safety(KernelOperatingRatioInput {
            gross_revenues: 100,
            operating_expenses: 50,
            fixed_charges: 10,
            preferred_dividends: 0,
            revenue_decline_num: 1,
            revenue_decline_den: 1,
            variable_expense_share_num: 2,
            variable_expense_share_den: 1,
        }),
        Err(OperatingRatioKernelError::InvalidRevenueDecline)
    );
    assert_eq!(
        evaluate_operating_ratio_safety(KernelOperatingRatioInput {
            gross_revenues: 100,
            operating_expenses: 50,
            fixed_charges: 10,
            preferred_dividends: 0,
            revenue_decline_num: 1,
            revenue_decline_den: 10,
            variable_expense_share_num: 2,
            variable_expense_share_den: 1,
        }),
        Err(OperatingRatioKernelError::InvalidVariableExpenseShare)
    );
}

#[test]
fn operating_ratio_safety_illusion_form_i_partition_and_breakeven_cases() {
    use crate::operating_ratio_safety::{
        KernelOperatingRatioInput, evaluate_operating_ratio_safety,
    };

    // High-operating-ratio illusion at equal 2.0x coverage (rigid costs v = 0):
    // Issuer A: 60% operating ratio, 20% fixed charges -> 2.0x coverage, 20% margin of safety.
    // Issuer B: 90% operating ratio, 5% fixed charges -> 2.0x coverage, only 5% margin of safety.
    // Under a 10% revenue decline, A stays covered (1.5x) while B collapses to 0.0x!
    let low_op = evaluate_operating_ratio_safety(KernelOperatingRatioInput {
        gross_revenues: 1_000,
        operating_expenses: 600,
        fixed_charges: 200,
        preferred_dividends: 50,
        revenue_decline_num: 1,
        revenue_decline_den: 10,
        variable_expense_share_num: 0,
        variable_expense_share_den: 1,
    })
    .unwrap();
    let high_op = evaluate_operating_ratio_safety(KernelOperatingRatioInput {
        gross_revenues: 1_000,
        operating_expenses: 900,
        fixed_charges: 50,
        preferred_dividends: 0,
        revenue_decline_num: 1,
        revenue_decline_den: 10,
        variable_expense_share_num: 0,
        variable_expense_share_den: 1,
    })
    .unwrap();
    assert_eq!(
        low_op.fixed_charge_coverage,
        RationalI128 { num: 2, den: 1 }
    );
    assert_eq!(
        high_op.fixed_charge_coverage,
        RationalI128 { num: 2, den: 1 }
    );
    assert_eq!(
        low_op.net_to_gross_margin_of_safety,
        RationalI128 { num: 1, den: 5 }
    );
    assert_eq!(
        high_op.net_to_gross_margin_of_safety,
        RationalI128 { num: 1, den: 20 }
    );
    assert_eq!(
        low_op.breakeven_revenue_decline,
        Some(low_op.net_to_gross_margin_of_safety)
    );
    assert_eq!(
        high_op.breakeven_revenue_decline,
        Some(high_op.net_to_gross_margin_of_safety)
    );
    assert!(low_op.shocked_covers_fixed_charges);
    assert_eq!(
        low_op.shocked_fixed_charge_coverage,
        RationalI128 { num: 3, den: 2 }
    );
    assert!(!high_op.shocked_covers_fixed_charges);
    assert_eq!(
        high_op.shocked_fixed_charge_coverage,
        RationalI128 { num: 0, den: 1 }
    );

    // Variable cost flexibility v = 1/2 raises breakeven decline from 20% to 200/700 = 2/7.
    let flex = evaluate_operating_ratio_safety(KernelOperatingRatioInput {
        gross_revenues: 1_000,
        operating_expenses: 600,
        fixed_charges: 200,
        preferred_dividends: 50,
        revenue_decline_num: 1,
        revenue_decline_den: 10,
        variable_expense_share_num: 1,
        variable_expense_share_den: 2,
    })
    .unwrap();
    assert_eq!(
        flex.breakeven_revenue_decline,
        Some(RationalI128 { num: 2, den: 7 })
    );
    // Shocked EBIT = 400 - 0.1 * (1000 - 300) = 330 -> coverage 33/20.
    assert_eq!(
        flex.shocked_operating_income,
        RationalI128 { num: 330, den: 1 }
    );
    assert_eq!(
        flex.shocked_fixed_charge_coverage,
        RationalI128 { num: 33, den: 20 }
    );
    assert!(flex.shocked_covers_fixed_charges);
}

#[test]
fn batch12_wide_boundaries_and_edge_cases() {
    use crate::idle_plant_abandonment::{KernelIdlePlantInput, evaluate_idle_plant_abandonment};
    use crate::inventory_valuation::{
        KernelInventoryPeriod, KernelInventoryValuationInput, evaluate_inventory_valuation,
    };
    use crate::operating_ratio_safety::{
        KernelOperatingRatioInput, evaluate_operating_ratio_safety,
    };

    // Unnormalized u128::MAX/u128::MAX cap_rate matches 1/1 in idle_plant_abandonment.
    let m = u128::MAX;
    let norm = evaluate_idle_plant_abandonment(KernelIdlePlantInput {
        reported_ebit: -500,
        idle_plant_carrying_expense: 200,
        idle_plant_depreciation_to_surplus: 50,
        annual_fixed_charges: 100,
        common_shares: 10,
        net_disposal_proceeds: 300,
        disposal_costs: 100,
        cap_rate_num: 1,
        cap_rate_den: 1,
    })
    .unwrap();
    let unnorm = evaluate_idle_plant_abandonment(KernelIdlePlantInput {
        reported_ebit: -500,
        idle_plant_carrying_expense: 200,
        idle_plant_depreciation_to_surplus: 50,
        annual_fixed_charges: 100,
        common_shares: 10,
        net_disposal_proceeds: 300,
        disposal_costs: 100,
        cap_rate_num: m,
        cap_rate_den: m,
    })
    .unwrap();
    assert_eq!(norm, unnorm);

    // Negative contribution margin (v * opex >= gross) yields breakeven_revenue_decline = None.
    let neg_cm = evaluate_operating_ratio_safety(KernelOperatingRatioInput {
        gross_revenues: 1_000,
        operating_expenses: 2_500,
        fixed_charges: 100,
        preferred_dividends: 0,
        revenue_decline_num: 1,
        revenue_decline_den: 5,
        variable_expense_share_num: 1,
        variable_expense_share_den: 2, // 0.5 * 2500 = 1250 > 1000
    })
    .unwrap();
    assert_eq!(neg_cm.breakeven_revenue_decline, None);
    assert!(!neg_cm.shocked_covers_fixed_charges);
    // Shrinking revenue actually improves EBIT when variable cost > revenue:
    // -1500 - 0.2 * (1000 - 1250) = -1500 + 50 = -1450.
    assert_eq!(
        neg_cm.shocked_operating_income,
        RationalI128 {
            num: -1_450,
            den: 1
        }
    );

    // Inventory valuation with negative reserve (unit cost falls below base cost).
    let below_base = evaluate_inventory_valuation(
        KernelInventoryValuationInput {
            base_stock_units: 50,
            base_unit_cost: 10,
            opening_units: 50,
            opening_unit_cost: 10,
        },
        &[KernelInventoryPeriod {
            operating_flow_before_inventory_change: 0,
            ending_units: 50,
            ending_unit_cost: 6,
        }],
    )
    .unwrap();
    assert_eq!(below_base.opening_valuation_reserve, 0);
    assert_eq!(below_base.ending_valuation_reserve, -200);
    assert_eq!(below_base.cumulative_paper_inventory_profit, -200);
    assert_eq!(below_base.total_abs_period_paper_profit, 200);
    assert!(!below_base.fifo_overstates_cumulative);
    assert!(!below_base.cycle_self_canceled);
}

#[test]
fn batch12_wide_cancellation_regressions() {
    use crate::inventory_valuation::{
        KernelInventoryPeriod, KernelInventoryValuationInput, evaluate_inventory_valuation,
    };
    use crate::operating_ratio_safety::{
        KernelOperatingRatioInput, evaluate_operating_ratio_safety,
    };

    // P2 regression: 2^127 ending FIFO inventory cancels i128::MIN operating flow cleanly to 0
    // inside SignedAcc256 without premature i128 narrowing of the inventory delta.
    let inv_cancel = evaluate_inventory_valuation(
        KernelInventoryValuationInput {
            base_stock_units: 0,
            base_unit_cost: 1,
            opening_units: 0,
            opening_unit_cost: 1,
        },
        &[KernelInventoryPeriod {
            operating_flow_before_inventory_change: i128::MIN,
            ending_units: 1u128 << 127,
            ending_unit_cost: 1,
        }],
    )
    .unwrap();
    assert_eq!(inv_cancel.cumulative_fifo_earnings, 0);
    assert_eq!(inv_cancel.cumulative_normal_stock_earnings, 0);
    assert_eq!(inv_cancel.cumulative_paper_inventory_profit, 0);
    assert_eq!(inv_cancel.opening_valuation_reserve, 0);
    assert_eq!(inv_cancel.ending_valuation_reserve, 0);
    assert!(inv_cancel.cycle_self_canceled);

    // P2 regression: 129-bit contribution-margin denominator reduces against numerator factors
    // before narrowing, yielding exact breakeven 4/15 and shocked coverage 1/8.
    let wide_be = evaluate_operating_ratio_safety(KernelOperatingRatioInput {
        gross_revenues: 1u128 << 126,
        operating_expenses: 1u128 << 125,
        fixed_charges: 1u128 << 124,
        preferred_dividends: 0,
        revenue_decline_num: 1,
        revenue_decline_den: 2,
        variable_expense_share_num: 1,
        variable_expense_share_den: 8,
    })
    .unwrap();
    assert_eq!(
        wide_be.breakeven_revenue_decline,
        Some(RationalI128 { num: 4, den: 15 })
    );
    assert_eq!(
        wide_be.shocked_fixed_charge_coverage,
        RationalI128 { num: 1, den: 8 }
    );
    assert!(!wide_be.shocked_covers_fixed_charges);
}

#[test]
fn sliding_scale_conversion_hiram_walker_and_forestalling() {
    use crate::sliding_scale_conversion::{
        KernelConversionBlock, KernelSlidingScaleInput, evaluate_sliding_scale_conversion,
    };

    // Three $6,000,000 blocks converting at $40, $50, and $60 per share.
    let blocks = [
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 150_000,
        },
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 120_000,
        },
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 100_000,
        },
    ];

    // Partially converted: $8,000,000 converted ($6M in block 0 + $2M in block 1).
    let partial = evaluate_sliding_scale_conversion(
        KernelSlidingScaleInput {
            opening_common_shares: 1_000_000,
            already_converted_principal: 8_000_000,
        },
        &blocks,
    )
    .unwrap();
    assert_eq!(partial.block_count, 3);
    assert_eq!(partial.total_issue_principal, 18_000_000);
    assert_eq!(partial.remaining_principal, 10_000_000);
    assert_eq!(partial.total_max_conversion_shares, 370_000);
    assert_eq!(partial.post_full_conversion_common_shares, 1_370_000);
    assert_eq!(partial.active_block_index, 1);
    assert_eq!(partial.remaining_in_active_block, 4_000_000);
    assert_eq!(
        partial.initial_conversion_price,
        RationalU128 { num: 40, den: 1 }
    );
    assert_eq!(
        partial.active_conversion_price,
        RationalU128 { num: 50, den: 1 }
    );
    assert_eq!(
        partial.final_conversion_price,
        RationalU128 { num: 60, den: 1 }
    );
    assert_eq!(
        partial.blended_conversion_price,
        RationalU128 {
            num: 1_800,
            den: 37
        }
    );
    assert_eq!(
        partial.remaining_blended_conversion_price,
        Some(RationalU128 { num: 500, den: 9 })
    );
    assert_eq!(
        partial.already_converted_shares,
        RationalU128 {
            num: 190_000,
            den: 1
        }
    );
    assert_eq!(
        partial.remaining_conversion_shares,
        RationalU128 {
            num: 180_000,
            den: 1
        }
    );
    assert_eq!(
        partial.naive_initial_conversion_shares,
        RationalU128 {
            num: 450_000,
            den: 1
        }
    );
    assert_eq!(
        partial.overhang_shares_saved_by_sliding_scale,
        RationalU128 {
            num: 80_000,
            den: 1
        }
    );
    assert_eq!(
        partial.active_to_initial_conversion_ratio,
        RationalU128 { num: 4, den: 5 }
    );
    assert_eq!(
        partial.final_to_initial_conversion_ratio,
        RationalU128 { num: 2, den: 3 }
    );
    assert_eq!(
        partial.max_dilution_ownership_share,
        RationalU128 { num: 37, den: 137 }
    );
    assert!(!partial.fully_converted);
    assert!(partial.sliding_scale_step_up_present);
    assert!(partial.competitive_forestalling_active);
}

#[test]
fn sliding_scale_conversion_final_block_clears_forestalling() {
    use crate::sliding_scale_conversion::{
        KernelConversionBlock, KernelSlidingScaleInput, evaluate_sliding_scale_conversion,
    };

    let blocks = [
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 150_000,
        },
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 120_000,
        },
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 100_000,
        },
    ];

    // Entering the final block eliminates competitive forestalling.
    let final_block = evaluate_sliding_scale_conversion(
        KernelSlidingScaleInput {
            opening_common_shares: 1_000_000,
            already_converted_principal: 12_000_000,
        },
        &blocks,
    )
    .unwrap();
    assert_eq!(final_block.active_block_index, 2);
    assert_eq!(final_block.remaining_in_active_block, 6_000_000);
    assert_eq!(
        final_block.remaining_blended_conversion_price,
        Some(RationalU128 { num: 60, den: 1 })
    );
    assert!(!final_block.fully_converted);
    assert!(!final_block.competitive_forestalling_active);
}

#[test]
fn sliding_scale_conversion_boundaries_and_precedence() {
    use crate::sliding_scale_conversion::{
        KernelConversionBlock, KernelSlidingScaleInput, evaluate_sliding_scale_conversion,
    };

    let blocks = [
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 150_000,
        },
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 120_000,
        },
        KernelConversionBlock {
            block_principal: 6_000_000,
            block_shares: 100_000,
        },
    ];

    // Fully converted collapses remaining shares and remaining blended price.
    let full = evaluate_sliding_scale_conversion(
        KernelSlidingScaleInput {
            opening_common_shares: 1_000_000,
            already_converted_principal: 18_000_000,
        },
        &blocks,
    )
    .unwrap();
    assert!(full.fully_converted);
    assert_eq!(full.active_block_index, 2);
    assert_eq!(full.remaining_principal, 0);
    assert_eq!(full.remaining_in_active_block, 0);
    assert_eq!(
        full.already_converted_shares,
        RationalU128 {
            num: 370_000,
            den: 1
        }
    );
    assert_eq!(
        full.remaining_conversion_shares,
        RationalU128 { num: 0, den: 1 }
    );
    assert_eq!(full.remaining_blended_conversion_price, None);
    assert!(!full.competitive_forestalling_active);

    // Flat schedule collapse (equal conversion price across all blocks).
    let flat_blocks = [
        KernelConversionBlock {
            block_principal: 5_000_000,
            block_shares: 100_000,
        },
        KernelConversionBlock {
            block_principal: 10_000_000,
            block_shares: 200_000,
        },
    ];
    let flat = evaluate_sliding_scale_conversion(
        KernelSlidingScaleInput {
            opening_common_shares: 500_000,
            already_converted_principal: 0,
        },
        &flat_blocks,
    )
    .unwrap();
    assert!(!flat.sliding_scale_step_up_present);
    assert!(!flat.competitive_forestalling_active);
    assert_eq!(
        flat.overhang_shares_saved_by_sliding_scale,
        RationalU128 { num: 0, den: 1 }
    );
    assert_eq!(flat.blended_conversion_price, flat.initial_conversion_price);
    assert_eq!(flat.final_conversion_price, flat.initial_conversion_price);
}

#[test]
fn sliding_scale_conversion_validation_precedence() {
    use crate::sliding_scale_conversion::{
        KernelConversionBlock, KernelSlidingScaleInput, MAX_CONVERSION_BLOCKS,
        SlidingScaleKernelError, evaluate_sliding_scale_conversion,
    };

    // Validation precedence.
    assert_eq!(
        evaluate_sliding_scale_conversion(
            KernelSlidingScaleInput {
                opening_common_shares: 0,
                already_converted_principal: 0,
            },
            &[],
        ),
        Err(SlidingScaleKernelError::ZeroOpeningShares)
    );
    assert_eq!(
        evaluate_sliding_scale_conversion(
            KernelSlidingScaleInput {
                opening_common_shares: 1,
                already_converted_principal: 0,
            },
            &[],
        ),
        Err(SlidingScaleKernelError::EmptyBlocks)
    );
    let too_many = [KernelConversionBlock {
        block_principal: 100,
        block_shares: 1,
    }; MAX_CONVERSION_BLOCKS + 1];
    assert_eq!(
        evaluate_sliding_scale_conversion(
            KernelSlidingScaleInput {
                opening_common_shares: 1,
                already_converted_principal: 0,
            },
            &too_many,
        ),
        Err(SlidingScaleKernelError::TooManyBlocks)
    );
    assert_eq!(
        evaluate_sliding_scale_conversion(
            KernelSlidingScaleInput {
                opening_common_shares: 1,
                already_converted_principal: 999,
            },
            &[
                KernelConversionBlock {
                    block_principal: 100,
                    block_shares: 2,
                },
                KernelConversionBlock {
                    block_principal: 100,
                    block_shares: 4,
                },
            ],
        ),
        Err(SlidingScaleKernelError::NonMonotoneConversionPrice(1))
    );
    assert_eq!(
        evaluate_sliding_scale_conversion(
            KernelSlidingScaleInput {
                opening_common_shares: 1,
                already_converted_principal: 101,
            },
            &[KernelConversionBlock {
                block_principal: 100,
                block_shares: 2,
            }],
        ),
        Err(SlidingScaleKernelError::ConvertedExceedsTotalPrincipal)
    );
}

#[test]
fn deferred_charges_kraft_cheese_surplus_bypass_and_cycle_cancellation() {
    use crate::deferred_charges::{KernelDeferredChargePeriod, evaluate_deferred_charges};

    // Kraft Cheese / IT&T surplus-bypass artifice: ending balance returns to 0,
    // yet cumulative earnings remain permanently overstated by the $600k surplus write-off.
    let kraft = evaluate_deferred_charges(
        0,
        &[
            KernelDeferredChargePeriod {
                reported_earnings: 2_000_000,
                cash_outlay_incurred: 1_000_000,
                expensed_to_income: 200_000,
                amortized_to_income: 100_000,
                written_off_to_surplus: 0,
            },
            KernelDeferredChargePeriod {
                reported_earnings: 1_500_000,
                cash_outlay_incurred: 300_000,
                expensed_to_income: 300_000,
                amortized_to_income: 100_000,
                written_off_to_surplus: 600_000,
            },
        ],
    )
    .unwrap();
    assert_eq!(kraft.period_count, 2);
    assert_eq!(kraft.opening_deferred_balance, 0);
    assert_eq!(kraft.ending_deferred_balance, 0);
    assert_eq!(kraft.net_deferred_balance_change, 0);
    assert_eq!(kraft.total_cash_outlays, 1_300_000);
    assert_eq!(kraft.total_expensed_to_income, 500_000);
    assert_eq!(kraft.total_capitalized_additions, 800_000);
    assert_eq!(kraft.total_amortized_to_income, 200_000);
    assert_eq!(kraft.total_written_off_to_surplus, 600_000);
    assert_eq!(kraft.total_reported_earnings, 3_500_000);
    assert_eq!(kraft.total_surplus_restored_earnings, 2_900_000);
    assert_eq!(kraft.total_cash_expensed_earnings, 2_900_000);
    assert_eq!(kraft.cumulative_overstatement_vs_cash_expensing, 600_000);
    assert_eq!(kraft.total_abs_period_deferral_distortion, 800_000);
    assert_eq!(kraft.max_abs_period_deferral_distortion, 700_000);
    assert_eq!(kraft.peak_distortion_period_index, 0);
    assert!(kraft.surplus_bypass_detected);
    assert!(kraft.reported_overstates_cash_expensing);
    assert!(!kraft.deferral_cycle_self_canceled);

    // Pure income-account deferral cycle self-cancels cumulatively while tracking peak distortion.
    let cycle = evaluate_deferred_charges(
        500,
        &[
            KernelDeferredChargePeriod {
                reported_earnings: 1_000,
                cash_outlay_incurred: 400,
                expensed_to_income: 0,
                amortized_to_income: 100,
                written_off_to_surplus: 0,
            },
            KernelDeferredChargePeriod {
                reported_earnings: 700,
                cash_outlay_incurred: 0,
                expensed_to_income: 0,
                amortized_to_income: 300,
                written_off_to_surplus: 0,
            },
        ],
    )
    .unwrap();
    assert_eq!(cycle.ending_deferred_balance, 500);
    assert_eq!(cycle.net_deferred_balance_change, 0);
    assert_eq!(cycle.cumulative_overstatement_vs_cash_expensing, 0);
    assert_eq!(cycle.total_abs_period_deferral_distortion, 600);
    assert_eq!(cycle.max_abs_period_deferral_distortion, 300);
    assert_eq!(cycle.peak_distortion_period_index, 0);
    assert!(!cycle.surplus_bypass_detected);
    assert!(!cycle.reported_overstates_cash_expensing);
    assert!(cycle.deferral_cycle_self_canceled);
}

#[test]
fn deferred_charges_overdraft_and_validation_precedence() {
    use crate::deferred_charges::{
        DeferredChargeKernelError, KernelDeferredChargePeriod, MAX_DEFERRED_CHARGE_PERIODS,
        evaluate_deferred_charges,
    };

    // Exact U256 overdraft check: u128::MAX + 10 available vs u128::MAX + 11 drawn is overdraft, not overflow.
    assert_eq!(
        evaluate_deferred_charges(
            u128::MAX,
            &[KernelDeferredChargePeriod {
                reported_earnings: 0,
                cash_outlay_incurred: 10,
                expensed_to_income: 0,
                amortized_to_income: u128::MAX,
                written_off_to_surplus: 11,
            }],
        ),
        Err(DeferredChargeKernelError::DeferredBalanceOverdraft(0))
    );

    // Validation precedence: ExpensedExceedsOutlay on period 1 beats DeferredBalanceOverdraft on period 0.
    assert_eq!(
        evaluate_deferred_charges(
            0,
            &[
                KernelDeferredChargePeriod {
                    reported_earnings: 0,
                    cash_outlay_incurred: 0,
                    expensed_to_income: 0,
                    amortized_to_income: 1,
                    written_off_to_surplus: 0,
                },
                KernelDeferredChargePeriod {
                    reported_earnings: 0,
                    cash_outlay_incurred: 5,
                    expensed_to_income: 6,
                    amortized_to_income: 0,
                    written_off_to_surplus: 0,
                },
            ],
        ),
        Err(DeferredChargeKernelError::ExpensedExceedsOutlay(1))
    );
    assert_eq!(
        evaluate_deferred_charges(0, &[]),
        Err(DeferredChargeKernelError::EmptyPeriods)
    );
    let too_many = [KernelDeferredChargePeriod {
        reported_earnings: 0,
        cash_outlay_incurred: 0,
        expensed_to_income: 0,
        amortized_to_income: 0,
        written_off_to_surplus: 0,
    }; MAX_DEFERRED_CHARGE_PERIODS + 1];
    assert_eq!(
        evaluate_deferred_charges(0, &too_many),
        Err(DeferredChargeKernelError::TooManyPeriods)
    );
}

#[test]
fn balance_sheet_earnings_proof_us_industrial_alcohol_and_invariances() {
    use crate::balance_sheet_earnings_proof::{
        KernelBalanceSheetEarningsInput, evaluate_balance_sheet_earnings_proof,
    };

    // U.S. Industrial Alcohol 1929-1938 (Ch. 45, pp. 601-603, in $ thousands).
    let usia = evaluate_balance_sheet_earnings_proof(KernelBalanceSheetEarningsInput {
        reported_cumulative_earnings: 4_940,
        cumulative_dividends_paid: 5_884,
        new_capital_stock_proceeds: 5_000,
        stock_repurchase_outlays: 0,
        opening_net_working_capital: 11_131,
        ending_net_working_capital: 8_125,
        opening_net_fixed_and_other_assets: 19_656,
        ending_net_fixed_and_other_assets: 9_365,
        opening_senior_obligations: 0,
        ending_senior_obligations: 0,
        common_shares: 391,
        period_count: 10,
    })
    .unwrap();
    assert_eq!(usia.opening_common_equity, 30_787);
    assert_eq!(usia.ending_common_equity, 17_490);
    assert_eq!(usia.net_external_equity_inflow, 5_000);
    assert_eq!(usia.nominal_working_capital_change, -3_006);
    assert_eq!(usia.real_working_capital_change, -8_006);
    assert_eq!(usia.net_fixed_asset_change, -10_291);
    assert_eq!(usia.senior_obligation_reduction, 0);
    assert_eq!(usia.reported_retained_earnings, -944);
    assert_eq!(usia.verified_cumulative_earnings, -12_413);
    assert_eq!(usia.verified_retained_earnings, -18_297);
    assert_eq!(usia.unaccounted_earnings_gap, 17_353);
    assert_eq!(
        usia.reported_annual_earnings,
        RationalI128 { num: 494, den: 1 }
    );
    assert_eq!(
        usia.verified_annual_earnings,
        RationalI128 {
            num: -12_413,
            den: 10
        }
    );
    assert_eq!(
        usia.unaccounted_gap_per_share,
        RationalI128 {
            num: 17_353,
            den: 391
        }
    );
    assert_eq!(
        usia.reported_annual_eps,
        RationalI128 { num: 494, den: 391 }
    );
    assert_eq!(
        usia.verified_annual_eps,
        RationalI128 {
            num: -12_413,
            den: 3_910
        }
    );
    assert!(usia.reported_earnings_overstated);
    assert!(usia.masked_cumulative_loss);
    assert!(usia.working_capital_eroded_ex_financing);
    assert!(!usia.earnings_fully_corroborated);
}

#[test]
fn balance_sheet_earnings_proof_invariances_and_validation() {
    use crate::balance_sheet_earnings_proof::{
        BalanceSheetEarningsKernelError, KernelBalanceSheetEarningsInput,
        evaluate_balance_sheet_earnings_proof,
    };

    // Plymouth Cordage reallocation invariance + dividend cash-substitution invariance.
    let base = KernelBalanceSheetEarningsInput {
        reported_cumulative_earnings: 4_000,
        cumulative_dividends_paid: 1_500,
        new_capital_stock_proceeds: 0,
        stock_repurchase_outlays: 0,
        opening_net_working_capital: 10_000,
        ending_net_working_capital: 12_500,
        opening_net_fixed_and_other_assets: 5_000,
        ending_net_fixed_and_other_assets: 5_000,
        opening_senior_obligations: 2_000,
        ending_senior_obligations: 2_000,
        common_shares: 100,
        period_count: 4,
    };
    let a = evaluate_balance_sheet_earnings_proof(base).unwrap();
    assert!(a.earnings_fully_corroborated);
    assert_eq!(a.verified_cumulative_earnings, 4_000);
    assert_eq!(a.unaccounted_earnings_gap, 0);

    // Move $2,000 of ending WC into $1,200 fixed assets + $800 debt retirement, and pay $500 more dividend from WC.
    let shifted = evaluate_balance_sheet_earnings_proof(KernelBalanceSheetEarningsInput {
        cumulative_dividends_paid: 2_000,
        ending_net_working_capital: 10_000,
        ending_net_fixed_and_other_assets: 6_200,
        ending_senior_obligations: 1_200,
        ..base
    })
    .unwrap();
    assert_eq!(
        shifted.verified_cumulative_earnings,
        a.verified_cumulative_earnings
    );
    assert_eq!(shifted.unaccounted_earnings_gap, a.unaccounted_earnings_gap);
    assert_eq!(
        shifted.verified_retained_earnings,
        a.verified_retained_earnings - 500
    );
    assert!(shifted.earnings_fully_corroborated);

    // Wide i128::MIN + 2^127 cancellation inside SignedAcc256.
    let wide = evaluate_balance_sheet_earnings_proof(KernelBalanceSheetEarningsInput {
        reported_cumulative_earnings: 0,
        cumulative_dividends_paid: 0,
        new_capital_stock_proceeds: 0,
        stock_repurchase_outlays: 0,
        opening_net_working_capital: i128::MIN,
        ending_net_working_capital: i128::MIN,
        opening_net_fixed_and_other_assets: 1u128 << 127,
        ending_net_fixed_and_other_assets: 1u128 << 127,
        opening_senior_obligations: 0,
        ending_senior_obligations: 0,
        common_shares: 1,
        period_count: 1,
    })
    .unwrap();
    assert_eq!(wide.opening_common_equity, 0);
    assert_eq!(wide.ending_common_equity, 0);
    assert_eq!(wide.verified_cumulative_earnings, 0);
    assert!(wide.earnings_fully_corroborated);

    // Validation precedence: ZeroCommonShares precedes ZeroPeriodCount.
    assert_eq!(
        evaluate_balance_sheet_earnings_proof(KernelBalanceSheetEarningsInput {
            common_shares: 0,
            period_count: 0,
            ..base
        }),
        Err(BalanceSheetEarningsKernelError::ZeroCommonShares)
    );
    assert_eq!(
        evaluate_balance_sheet_earnings_proof(KernelBalanceSheetEarningsInput {
            period_count: 0,
            ..base
        }),
        Err(BalanceSheetEarningsKernelError::ZeroPeriodCount)
    );
}

#[test]
fn batch13_wide_roll_forward_and_precedence_regressions() {
    use crate::deferred_charges::{
        DeferredChargeKernelError, KernelDeferredChargePeriod, evaluate_deferred_charges,
    };
    use crate::sliding_scale_conversion::{
        KernelConversionBlock, KernelSlidingScaleInput, SlidingScaleKernelError,
        evaluate_sliding_scale_conversion,
    };

    // P2 regression 1: running balance crosses u128::MAX in period 0 (u128::MAX + 1)
    // and returns to u128::MAX in period 1 without spurious intermediate overflow.
    let wide_bal = evaluate_deferred_charges(
        u128::MAX,
        &[
            KernelDeferredChargePeriod {
                reported_earnings: 10,
                cash_outlay_incurred: 1,
                expensed_to_income: 0,
                amortized_to_income: 0,
                written_off_to_surplus: 0,
            },
            KernelDeferredChargePeriod {
                reported_earnings: 10,
                cash_outlay_incurred: 0,
                expensed_to_income: 0,
                amortized_to_income: 1,
                written_off_to_surplus: 0,
            },
        ],
    )
    .unwrap();
    assert_eq!(wide_bal.ending_deferred_balance, u128::MAX);
    assert_eq!(wide_bal.net_deferred_balance_change, 0);
    assert_eq!(wide_bal.cumulative_overstatement_vs_cash_expensing, 0);
    assert!(wide_bal.deferral_cycle_self_canceled);

    // P2 regression 2: earlier aggregate total_outlays overflow does not mask a later
    // DeferredBalanceOverdraft(2).
    assert_eq!(
        evaluate_deferred_charges(
            0,
            &[
                KernelDeferredChargePeriod {
                    reported_earnings: 0,
                    cash_outlay_incurred: u128::MAX,
                    expensed_to_income: u128::MAX,
                    amortized_to_income: 0,
                    written_off_to_surplus: 0,
                },
                KernelDeferredChargePeriod {
                    reported_earnings: 0,
                    cash_outlay_incurred: 1,
                    expensed_to_income: 1,
                    amortized_to_income: 0,
                    written_off_to_surplus: 0,
                },
                KernelDeferredChargePeriod {
                    reported_earnings: 0,
                    cash_outlay_incurred: 0,
                    expensed_to_income: 0,
                    amortized_to_income: 1,
                    written_off_to_surplus: 0,
                },
            ],
        ),
        Err(DeferredChargeKernelError::DeferredBalanceOverdraft(2))
    );

    // P2 regression 3: ConvertedExceedsTotalPrincipal precedes share-sum Overflow.
    assert_eq!(
        evaluate_sliding_scale_conversion(
            KernelSlidingScaleInput {
                opening_common_shares: 1,
                already_converted_principal: 3,
            },
            &[
                KernelConversionBlock {
                    block_principal: 1,
                    block_shares: u128::MAX,
                },
                KernelConversionBlock {
                    block_principal: 1,
                    block_shares: u128::MAX,
                },
            ],
        ),
        Err(SlidingScaleKernelError::ConvertedExceedsTotalPrincipal)
    );
}

#[test]
fn additional_bonds_capacity_ny_edison_pere_marquette_and_precedence() {
    use crate::additional_bonds_capacity::{
        AdditionalBondsConstraint, KernelAdditionalBondsInput, evaluate_additional_bonds_capacity,
    };

    // New York Edison style: 75% property additions, 1.75x (7/4) interest coverage, 3x debt-to-stock.
    // Earnings = 10_500, existing interest = 4_000 -> max total interest = 6_000 -> headroom = 2_000.
    // At 5% (1/20) coupon, earnings_capacity = 40_000.
    // Property: cost = 50_000, fv = 40_000 (Pere Marquette lower-of-cost-or-fv -> 40_000) -> 75% = 30_000.
    // Debt-to-stock: capital_stock = 100_000, max 3x = 300_000, existing debt = 80_000 -> 220_000.
    let base = KernelAdditionalBondsInput {
        consolidated_net_earnings: 10_500,
        existing_funded_debt: 80_000,
        existing_annual_interest: 4_000,
        capital_stock_base: 100_000,
        property_additions_cost: 50_000,
        property_additions_fair_value: 40_000,
        new_bond_coupon_num: 5,
        new_bond_coupon_den: 100,
        property_advance_num: 75,
        property_advance_den: 100,
        min_coverage_num: 7,
        min_coverage_den: 4,
        max_debt_to_stock_num: 3,
        max_debt_to_stock_den: 1,
        proposed_new_bonds: 30_000,
    };
    let audit = evaluate_additional_bonds_capacity(base).expect("valid NY Edison case");
    assert_eq!(audit.eligible_property_base, 40_000);
    assert_eq!(audit.property_additions_capacity.num, 30_000);
    assert_eq!(audit.property_additions_capacity.den, 1);
    assert_eq!(audit.earnings_coverage_capacity.num, 40_000);
    assert_eq!(audit.earnings_coverage_capacity.den, 1);
    assert_eq!(audit.debt_to_stock_capacity.num, 220_000);
    assert_eq!(audit.debt_to_stock_capacity.den, 1);
    assert_eq!(audit.effective_issuance_capacity.num, 30_000);
    assert_eq!(
        audit.binding_constraint,
        AdditionalBondsConstraint::PropertyAdditions
    );
    assert_eq!(audit.pro_forma_funded_debt, 110_000);
    assert_eq!(audit.pro_forma_annual_interest.num, 5_500);
    assert_eq!(
        audit.pro_forma_interest_coverage,
        Some(RationalI128 { num: 21, den: 11 })
    );
    assert!(audit.proposed_issuance_permitted && !audit.issuance_completely_blocked);

    let over = evaluate_additional_bonds_capacity(KernelAdditionalBondsInput {
        proposed_new_bonds: 30_001,
        ..base
    })
    .expect("valid over-limit proposal");
    assert!(!over.proposed_passes_property_test && over.proposed_passes_earnings_test);
    assert!(over.proposed_passes_debt_to_stock_test && !over.proposed_issuance_permitted);

    // Pere Marquette invariance: inflating cost above fair value changes nothing.
    let inflated_cost = evaluate_additional_bonds_capacity(KernelAdditionalBondsInput {
        property_additions_cost: 999_999,
        ..base
    })
    .expect("valid inflated cost");
    assert_eq!(inflated_cost, audit);

    // Deficit earnings block issuance completely and fail earnings test even at proposed = 0.
    let deficit = evaluate_additional_bonds_capacity(KernelAdditionalBondsInput {
        consolidated_net_earnings: -1_000,
        proposed_new_bonds: 0,
        ..base
    })
    .expect("valid deficit case");
    assert_eq!(deficit.effective_issuance_capacity.num, 0);
    assert_eq!(
        deficit.binding_constraint,
        AdditionalBondsConstraint::EarningsCoverage
    );
    assert!(deficit.issuance_completely_blocked && !deficit.proposed_passes_earnings_test);
    assert!(!deficit.proposed_issuance_permitted);
}

#[test]
fn additional_bonds_capacity_validation_precedence() {
    use crate::additional_bonds_capacity::{
        AdditionalBondsKernelError, KernelAdditionalBondsInput, evaluate_additional_bonds_capacity,
    };

    let base = KernelAdditionalBondsInput {
        consolidated_net_earnings: 10_500,
        existing_funded_debt: 80_000,
        existing_annual_interest: 4_000,
        capital_stock_base: 100_000,
        property_additions_cost: 50_000,
        property_additions_fair_value: 40_000,
        new_bond_coupon_num: 5,
        new_bond_coupon_den: 100,
        property_advance_num: 75,
        property_advance_den: 100,
        min_coverage_num: 7,
        min_coverage_den: 4,
        max_debt_to_stock_num: 3,
        max_debt_to_stock_den: 1,
        proposed_new_bonds: 30_000,
    };

    // Strict validation precedence: InvalidNewBondCoupon < InvalidPropertyAdvanceRate < InvalidMinCoverage < InvalidMaxDebtToStock.
    assert_eq!(
        evaluate_additional_bonds_capacity(KernelAdditionalBondsInput {
            new_bond_coupon_num: 0,
            property_advance_num: 200,
            min_coverage_num: 1,
            min_coverage_den: 2,
            max_debt_to_stock_num: 0,
            ..base
        }),
        Err(AdditionalBondsKernelError::InvalidNewBondCoupon)
    );
    assert_eq!(
        evaluate_additional_bonds_capacity(KernelAdditionalBondsInput {
            property_advance_num: 101,
            property_advance_den: 100,
            min_coverage_num: 1,
            min_coverage_den: 2,
            max_debt_to_stock_num: 0,
            ..base
        }),
        Err(AdditionalBondsKernelError::InvalidPropertyAdvanceRate)
    );
    assert_eq!(
        evaluate_additional_bonds_capacity(KernelAdditionalBondsInput {
            min_coverage_num: 3,
            min_coverage_den: 4,
            max_debt_to_stock_num: 0,
            ..base
        }),
        Err(AdditionalBondsKernelError::InvalidMinCoverage)
    );
    assert_eq!(
        evaluate_additional_bonds_capacity(KernelAdditionalBondsInput {
            max_debt_to_stock_den: 0,
            ..base
        }),
        Err(AdditionalBondsKernelError::InvalidMaxDebtToStock)
    );
}

#[test]
fn restricted_shares_dilution_trico_1929_releases_and_precedence() {
    use crate::restricted_shares_dilution::{
        KernelRestrictedReleaseTranche, KernelRestrictedSharesInput, MAX_RELEASE_TRANCHES,
        RestrictedSharesKernelError, evaluate_restricted_shares_dilution,
    };

    // Graham & Dodd (1940) Ch. 39 p. 506: Trico Products 1929.
    // Earnings = $2,250,000, unrestricted = 337,500, restricted = 337,500 (total = 675,000),
    // dividend preference = $2.50/share (5/2), no management bonus.
    // Col A = 2_250_000 / 337_500 = 20/3 (~$6.67)
    // Col B = (2_250_000 + 337_500 * 5/2) / 675_000 = 55/12 (~$4.58)
    // Col C = 2_250_000 / 675_000 = 10/3 (~$3.33)
    let trico = KernelRestrictedSharesInput {
        unrestricted_shares: 337_500,
        restricted_shares: 337_500,
        earnings_for_common: 2_250_000,
        unrestricted_preference_num: 5,
        unrestricted_preference_den: 2,
        management_profit_share_num: 0,
        management_profit_share_den: 1,
    };
    let tranches = [
        KernelRestrictedReleaseTranche {
            earnings_threshold: 2_000_000,
            shares_released: 112_500,
        },
        KernelRestrictedReleaseTranche {
            earnings_threshold: 3_000_000,
            shares_released: 225_000,
        },
    ];
    let audit = evaluate_restricted_shares_dilution(trico, &tranches).expect("Trico 1929 valid");
    assert_eq!(audit.total_common_shares, 675_000);
    assert_eq!(audit.triggered_released_shares, 112_500);
    assert_eq!(audit.post_trigger_unrestricted_shares, 450_000);
    assert_eq!(audit.post_trigger_restricted_shares, 225_000);
    assert_eq!(
        audit.eps_ignoring_restricted,
        RationalI128 { num: 20, den: 3 }
    );
    assert_eq!(
        audit.eps_max_unrestricted_distribution,
        RationalI128 { num: 55, den: 12 }
    );
    assert_eq!(
        audit.eps_restricted_current_share,
        RationalU128 { num: 25, den: 12 }
    );
    assert_eq!(
        audit.eps_full_release_total_capitalization,
        RationalI128 { num: 10, den: 3 }
    );
    // Post-trigger Col A = 2_250_000 / 450_000 = 5, Col B = (2_250_000 + 225_000*2.5)/675_000 = 25/6.
    assert_eq!(
        audit.post_trigger_eps_ignoring_restricted,
        RationalI128 { num: 5, den: 1 }
    );
    assert_eq!(
        audit.post_trigger_eps_max_unrestricted,
        RationalI128 { num: 25, den: 6 }
    );
    assert_eq!(
        audit.post_trigger_eps_restricted_share,
        RationalU128 { num: 5, den: 3 }
    );
    assert!(audit.excess_participation_active);
    assert!(audit.release_tranches_triggered);
    assert!(!audit.all_restricted_released);

    // Strict precedence: ReleaseSharesExceedRestricted precedes total-share Overflow (via wide U256).
    assert_eq!(
        evaluate_restricted_shares_dilution(
            KernelRestrictedSharesInput {
                unrestricted_shares: u128::MAX,
                restricted_shares: 10,
                ..trico
            },
            &[
                KernelRestrictedReleaseTranche {
                    earnings_threshold: 0,
                    shares_released: u128::MAX,
                },
                KernelRestrictedReleaseTranche {
                    earnings_threshold: 0,
                    shares_released: 1,
                },
            ],
        ),
        Err(RestrictedSharesKernelError::ReleaseSharesExceedRestricted)
    );

    // TooManyReleaseTranches precedes ZeroTrancheShares.
    let too_many = [KernelRestrictedReleaseTranche {
        earnings_threshold: 0,
        shares_released: 0,
    }; MAX_RELEASE_TRANCHES + 1];
    assert_eq!(
        evaluate_restricted_shares_dilution(trico, &too_many),
        Err(RestrictedSharesKernelError::TooManyReleaseTranches)
    );
}

#[test]
fn stock_dividend_artifice_tobacco_products_1926_and_nyse_rule() {
    use crate::stock_dividend_artifice::{
        KernelStockDividendArtificeInput, StockDividendArtificeKernelError,
        evaluate_stock_dividend_artifice,
    };

    // Graham & Dodd (1940) Ch. 33 pp. 442-443: Tobacco Products / United Cigar Stores (1926).
    // Parent standalone net after tax = 2_100_000, Class A div = 3_136_000, shares = 659_455,
    // ownership = 80% (4/5), cash div = 2_950_000, stock div booked = 5_340_000,
    // subsidiary surplus charge = 1_840_000, sub reported = 9_722_000, sub revaluation = 2_437_000
    // -> sub true = 7_285_000 -> 80% = 5_828_000 -> cons total = 7_928_000 -> cons common = 4_792_000.
    let tp = KernelStockDividendArtificeInput {
        parent_standalone_net_income: 2_100_000,
        parent_preferred_dividends: 3_136_000,
        parent_common_shares: 659_455,
        ownership_num: 4,
        ownership_den: 5,
        cash_dividends_received: 2_950_000,
        stock_dividend_booked_income: 5_340_000,
        stock_dividend_subsidiary_surplus_charge: 1_840_000,
        subsidiary_reported_earnings: 9_722_000,
        subsidiary_fictitious_revaluation_in_earnings: 2_437_000,
    };
    let audit = evaluate_stock_dividend_artifice(tp).expect("Tobacco Products 1926 valid");
    assert_eq!(audit.parent_reported_total_income, 10_390_000);
    assert_eq!(audit.parent_reported_common_earnings, 7_254_000);
    assert_eq!(audit.stock_dividend_markup_over_surplus, 3_500_000);
    assert_eq!(audit.nyse_capped_total_income, 6_890_000);
    assert_eq!(audit.nyse_capped_common_earnings, 3_754_000);
    assert_eq!(audit.subsidiary_true_operating_earnings, 7_285_000);
    assert_eq!(
        audit.parent_share_of_subsidiary_true_earnings,
        RationalI128 {
            num: 5_828_000,
            den: 1
        }
    );
    assert_eq!(
        audit.consolidated_true_total_income,
        RationalI128 {
            num: 7_928_000,
            den: 1
        }
    );
    assert_eq!(
        audit.consolidated_true_common_earnings,
        RationalI128 {
            num: 4_792_000,
            den: 1
        }
    );
    assert_eq!(
        audit.total_parent_overstatement,
        RationalI128 {
            num: 2_462_000,
            den: 1
        }
    );
    assert_eq!(
        audit.stock_dividend_markup_multiple,
        Some(RationalU128 { num: 267, den: 92 })
    );
    assert!(audit.nyse_stock_dividend_rule_violated);
    assert!(audit.subsidiary_revaluation_artifice_present);
    assert!(audit.parent_overstates_consolidated_earnings);
    assert!(!audit.masked_consolidated_deficit);

    // NYSE rule alone cannot stop subsidiary revaluation pass-through.
    let nyse_compliant_reval = evaluate_stock_dividend_artifice(KernelStockDividendArtificeInput {
        parent_standalone_net_income: 100,
        parent_preferred_dividends: 0,
        parent_common_shares: 10,
        ownership_num: 1,
        ownership_den: 1,
        cash_dividends_received: 500,
        stock_dividend_booked_income: 500,
        stock_dividend_subsidiary_surplus_charge: 500,
        subsidiary_reported_earnings: 1_000,
        subsidiary_fictitious_revaluation_in_earnings: 600,
    })
    .expect("NYSE compliant with revaluation");
    assert!(!nyse_compliant_reval.nyse_stock_dividend_rule_violated);
    assert!(nyse_compliant_reval.subsidiary_revaluation_artifice_present);
    assert!(nyse_compliant_reval.parent_overstates_consolidated_earnings);
    assert_eq!(
        nyse_compliant_reval.total_parent_overstatement,
        RationalI128 { num: 600, den: 1 }
    );

    // Strict validation precedence: ZeroCommonShares < InvalidOwnershipFraction.
    assert_eq!(
        evaluate_stock_dividend_artifice(KernelStockDividendArtificeInput {
            parent_common_shares: 0,
            ownership_num: 0,
            ..tp
        }),
        Err(StockDividendArtificeKernelError::ZeroCommonShares)
    );
    assert_eq!(
        evaluate_stock_dividend_artifice(KernelStockDividendArtificeInput {
            ownership_num: 6,
            ownership_den: 5,
            ..tp
        }),
        Err(StockDividendArtificeKernelError::InvalidOwnershipFraction)
    );
}

#[test]
fn batch14_u384_highest_limb_cancellation_boundaries() {
    use crate::additional_bonds_capacity::{
        KernelAdditionalBondsInput, evaluate_additional_bonds_capacity,
    };
    use crate::restricted_shares_dilution::{
        KernelRestrictedSharesInput, evaluate_restricted_shares_dilution,
    };

    // Exercise U384 w2 > 0 in additional_bonds_capacity:
    // earnings = 2^120, min_coverage = (2 * 2^110) / 2^110 = 2x, coupon = (2^110) / (20 * 2^110) = 5%.
    // headroom * coupon_den = (2^120 * 2^110) * (20 * 2^110) = 20 * 2^340 >> 2^256 (w2 > 0!),
    // yet cancels cleanly to (2^120 / 2) * 20 = 10 * 2^120.
    let s = 1u128 << 110;
    let e = 1u128 << 120;
    let b = evaluate_additional_bonds_capacity(KernelAdditionalBondsInput {
        consolidated_net_earnings: i128::try_from(e).expect("fits i128"),
        existing_funded_debt: 0,
        existing_annual_interest: 0,
        capital_stock_base: 100 * e,
        property_additions_cost: 100 * e,
        property_additions_fair_value: 100 * e,
        new_bond_coupon_num: s,
        new_bond_coupon_den: 20 * s,
        property_advance_num: 1,
        property_advance_den: 1,
        min_coverage_num: 2 * s,
        min_coverage_den: s,
        max_debt_to_stock_num: 1,
        max_debt_to_stock_den: 1,
        proposed_new_bonds: 10 * e,
    })
    .expect("U384 highest-limb cancellation succeeds");
    assert_eq!(
        b.earnings_coverage_capacity,
        RationalU128 {
            num: 10 * e,
            den: 1
        }
    );
    assert!(b.proposed_passes_earnings_test);
    assert!(b.proposed_issuance_permitted);

    // Exercise U384 w2 > 0 in restricted_shares_dilution:
    // dist = 2^120 / 1 (mgmt = 0/1), unres = res = 2^100, pref = (5 * 2^100) / (2 * 2^100) = 5/2.
    // res * pref_num * dist.den = 2^100 * (5 * 2^100) * 1 and lhs = 2^120 * (2 * 2^100),
    // scale dist.den by 2^60 via mgmt = 1 / (2^60 + 1) -> 2^100 * (5 * 2^100) * 2^60 > 2^256 (w2 > 0!).
    let sh = 1u128 << 100;
    let d_factor = 1u128 << 60;
    let r = evaluate_restricted_shares_dilution(
        KernelRestrictedSharesInput {
            unrestricted_shares: sh,
            restricted_shares: sh,
            earnings_for_common: i128::try_from(10 * sh).expect("fits i128"),
            unrestricted_preference_num: 5 * sh,
            unrestricted_preference_den: 2 * sh,
            management_profit_share_num: 1,
            management_profit_share_den: d_factor,
        },
        &[],
    )
    .expect("U384 highest-limb Column B cancellation succeeds");
    assert!(r.excess_participation_active);
    assert_eq!(r.total_common_shares, 2 * sh);
}

#[test]
fn collateral_margin_covenant_affiliated_fund_and_reynolds_cliff() {
    use crate::collateral_margin_covenant::{
        KernelCollateralMarginInput, evaluate_collateral_margin_covenant,
    };

    // Affiliated Fund (Ch. 19, pp. 247-248): 125% maintenance (5/4), 150% dividend (3/2),
    // 150% new-debt issuance (3/2). Assets = 115, Debt = 100 -> shortfall E_min = 10,
    // forced par liquidation S_min = 10 / (1/4) = 40 (4x amplification!),
    // post_assets = 75, post_debt = 60 -> 75/60 = 5/4 = 125%, net equity 75 - 60 = 15 = 115 - 100.
    let af = KernelCollateralMarginInput {
        portfolio_asset_value: 115,
        funded_debt: 100,
        maintenance_ratio_num: 5,
        maintenance_ratio_den: 4,
        dividend_ratio_num: 3,
        dividend_ratio_den: 2,
        issuance_ratio_num: 3,
        issuance_ratio_den: 2,
    };
    let out = evaluate_collateral_margin_covenant(af).expect("Affiliated Fund case");
    assert_eq!(out.net_asset_equity, 15);
    assert_eq!(
        out.current_asset_coverage,
        Some(RationalU128 { num: 23, den: 20 })
    );
    assert_eq!(
        out.maintenance_shortfall_equity_cure,
        RationalU128 { num: 10, den: 1 }
    );
    assert_eq!(
        out.required_liquidation_debt_retirement,
        Some(RationalU128 { num: 40, den: 1 })
    );
    assert_eq!(
        out.post_liquidation_assets,
        Some(RationalU128 { num: 75, den: 1 })
    );
    assert_eq!(
        out.post_liquidation_debt,
        Some(RationalU128 { num: 60, den: 1 })
    );
    assert_eq!(out.max_safe_dividend, RationalU128 { num: 0, den: 1 });
    assert_eq!(out.max_new_debt_issuance, RationalU128 { num: 0, den: 1 });
    assert!(out.maintenance_breached);
    assert!(!out.underwater_insolvent);
    assert!(out.liquidation_cure_feasible);
    assert!(out.dividend_distribution_blocked);
    assert!(out.new_debt_issuance_blocked);

    // Reynolds Investing / Guardian Investors (fn. 6, p. 247): underwater A = 90 < D = 100.
    let underwater = evaluate_collateral_margin_covenant(KernelCollateralMarginInput {
        portfolio_asset_value: 90,
        ..af
    })
    .expect("underwater case");
    assert_eq!(underwater.net_asset_equity, -10);
    assert_eq!(
        underwater.maintenance_shortfall_equity_cure,
        RationalU128 { num: 35, den: 1 }
    );
    assert_eq!(underwater.required_liquidation_debt_retirement, None);
    assert_eq!(underwater.post_liquidation_assets, None);
    assert_eq!(underwater.post_liquidation_debt, None);
    assert!(underwater.maintenance_breached);
    assert!(underwater.underwater_insolvent);
    assert!(!underwater.liquidation_cure_feasible);
}

#[test]
fn collateral_margin_covenant_headroom_and_validation_precedence() {
    use crate::collateral_margin_covenant::{
        CollateralMarginKernelError, KernelCollateralMarginInput,
        evaluate_collateral_margin_covenant,
    };

    let af = KernelCollateralMarginInput {
        portfolio_asset_value: 115,
        funded_debt: 100,
        maintenance_ratio_num: 5,
        maintenance_ratio_den: 4,
        dividend_ratio_num: 3,
        dividend_ratio_den: 2,
        issuance_ratio_num: 3,
        issuance_ratio_den: 2,
    };

    // Niagara Shares 250% (5/2) issuance + Central States Electric 175% (7/4) dividend headroom:
    // Assets = 300, Debt = 100 -> max safe dividend = 300 - 175 = 125;
    // max new debt = (300 - 250) / (3/2) = 100/3 (check: (300 + 100/3) / (100 + 100/3) = 1000/400 = 5/2!).
    let strong = evaluate_collateral_margin_covenant(KernelCollateralMarginInput {
        portfolio_asset_value: 300,
        funded_debt: 100,
        maintenance_ratio_num: 5,
        maintenance_ratio_den: 4,
        dividend_ratio_num: 7,
        dividend_ratio_den: 4,
        issuance_ratio_num: 5,
        issuance_ratio_den: 2,
    })
    .expect("headroom case");
    assert!(!strong.maintenance_breached);
    assert_eq!(strong.max_safe_dividend, RationalU128 { num: 125, den: 1 });
    assert_eq!(
        strong.max_new_debt_issuance,
        RationalU128 { num: 100, den: 3 }
    );
    assert!(!strong.dividend_distribution_blocked);
    assert!(!strong.new_debt_issuance_blocked);

    // Strict validation precedence: Maintenance < Dividend < Issuance.
    assert_eq!(
        evaluate_collateral_margin_covenant(KernelCollateralMarginInput {
            maintenance_ratio_num: 4,
            maintenance_ratio_den: 4,
            dividend_ratio_den: 0,
            issuance_ratio_den: 0,
            ..af
        }),
        Err(CollateralMarginKernelError::InvalidMaintenanceRatio)
    );
    assert_eq!(
        evaluate_collateral_margin_covenant(KernelCollateralMarginInput {
            dividend_ratio_num: 6,
            dividend_ratio_den: 5,
            issuance_ratio_den: 0,
            ..af
        }),
        Err(CollateralMarginKernelError::InvalidDividendRatio)
    );
    assert_eq!(
        evaluate_collateral_margin_covenant(KernelCollateralMarginInput {
            issuance_ratio_num: 6,
            issuance_ratio_den: 5,
            ..af
        }),
        Err(CollateralMarginKernelError::InvalidIssuanceRatio)
    );
}

#[test]
fn intangible_writeup_artifice_park_tilford_1929_1930_and_1939() {
    use crate::intangible_writeup_artifice::{
        KernelIntangibleWriteupInput, KernelIntangibleWriteupPeriod,
        evaluate_intangible_writeup_artifice,
    };

    // Park and Tilford, Inc. (Ch. 33, pp. 435-437, 15 months Sept. 30, 1929 to Dec. 31, 1930):
    // Opening goodwill $1,000,000; Q4 1929 reported +$72,000 with $600,000 goodwill write-up
    // (corrected -$528,000); FY 1930 reported +$125,000 with $400,000 goodwill write-up and
    // $229,000 direct surplus charges (corrected -$504,000). Ending equity $4,341,000; ending
    // goodwill $2,000,000 -> tangible ending equity $2,341,000.
    let periods = [
        KernelIntangibleWriteupPeriod {
            reported_earnings: 72_000,
            intangible_writeup_credited_to_income: 600_000,
            opening_intangible_amortization_charged_to_income: 0,
            writeup_amortization_charged_to_income: 0,
            opening_intangible_written_off_to_surplus: 0,
            writeup_written_off_to_surplus: 0,
            other_direct_surplus_charges: 0,
        },
        KernelIntangibleWriteupPeriod {
            reported_earnings: 125_000,
            intangible_writeup_credited_to_income: 400_000,
            opening_intangible_amortization_charged_to_income: 0,
            writeup_amortization_charged_to_income: 0,
            opening_intangible_written_off_to_surplus: 0,
            writeup_written_off_to_surplus: 0,
            other_direct_surplus_charges: 229_000,
        },
    ];
    let pt = KernelIntangibleWriteupInput {
        opening_intangible_balance: 1_000_000,
        reported_ending_common_equity: 4_341_000,
        common_shares: 212_000,
    };
    let out = evaluate_intangible_writeup_artifice(pt, &periods).expect("Park & Tilford 1929-30");
    assert_eq!(out.ending_intangible_balance, 2_000_000);
    assert_eq!(out.net_intangible_balance_change, 1_000_000);
    assert_eq!(out.total_writeups_credited_to_income, 1_000_000);
    assert_eq!(out.total_opening_amortization_charged_to_income, 0);
    assert_eq!(out.total_writeup_amortization_charged_to_income, 0);
    assert_eq!(out.total_other_direct_surplus_charges, 229_000);
    assert_eq!(out.total_reported_earnings, 197_000);
    assert_eq!(out.total_corrected_earnings, -1_032_000);
    assert_eq!(out.total_earnings_overstatement, 1_229_000);
    assert_eq!(out.tangible_ending_common_equity, 2_341_000);
    assert_eq!(out.max_period_earnings_overstatement, 629_000);
    assert_eq!(out.peak_overstatement_period_index, 1);
    assert!(out.writeup_padding_detected);
    assert!(out.surplus_writeoff_bypass_detected);
    assert!(out.masked_cumulative_loss);
    assert!(!out.tangible_equity_deficit);

    // 1939 permanent surplus write-off of the $1,000,000 write-up restores ending goodwill to
    // $1,000,000 while leaving cumulative reported earnings permanently overstated by $1,229,000.
    let periods_1939 = [
        periods[0],
        periods[1],
        KernelIntangibleWriteupPeriod {
            reported_earnings: 0,
            intangible_writeup_credited_to_income: 0,
            opening_intangible_amortization_charged_to_income: 0,
            writeup_amortization_charged_to_income: 0,
            opening_intangible_written_off_to_surplus: 0,
            writeup_written_off_to_surplus: 1_000_000,
            other_direct_surplus_charges: 0,
        },
    ];
    let out_39 = evaluate_intangible_writeup_artifice(
        KernelIntangibleWriteupInput {
            reported_ending_common_equity: 3_341_000,
            ..pt
        },
        &periods_1939,
    )
    .expect("Park & Tilford 1939 surplus write-off");
    assert_eq!(out_39.ending_intangible_balance, 1_000_000);
    assert_eq!(out_39.net_intangible_balance_change, 0);
    assert_eq!(out_39.total_earnings_overstatement, 1_229_000);
    assert_eq!(out_39.tangible_ending_common_equity, 2_341_000);
}

#[test]
fn intangible_writeup_artifice_amortization_cycle_and_split_pools() {
    use crate::intangible_writeup_artifice::{
        KernelIntangibleWriteupInput, KernelIntangibleWriteupPeriod,
        evaluate_intangible_writeup_artifice,
    };

    // Complete write-up and income-account amortization cycle: removing the artificial
    // write-up also restores its subsequent income-account amortization expense.
    let cycle_in = KernelIntangibleWriteupInput {
        opening_intangible_balance: 0,
        reported_ending_common_equity: 0,
        common_shares: 100,
    };
    let cycle_periods = [
        KernelIntangibleWriteupPeriod {
            reported_earnings: 100,
            intangible_writeup_credited_to_income: 100,
            opening_intangible_amortization_charged_to_income: 0,
            writeup_amortization_charged_to_income: 0,
            opening_intangible_written_off_to_surplus: 0,
            writeup_written_off_to_surplus: 0,
            other_direct_surplus_charges: 0,
        },
        KernelIntangibleWriteupPeriod {
            reported_earnings: -100,
            intangible_writeup_credited_to_income: 0,
            opening_intangible_amortization_charged_to_income: 0,
            writeup_amortization_charged_to_income: 100,
            opening_intangible_written_off_to_surplus: 0,
            writeup_written_off_to_surplus: 0,
            other_direct_surplus_charges: 0,
        },
    ];
    let cycle_out =
        evaluate_intangible_writeup_artifice(cycle_in, &cycle_periods).expect("amortized cycle");
    assert_eq!(cycle_out.ending_intangible_balance, 0);
    assert_eq!(cycle_out.total_reported_earnings, 0);
    assert_eq!(cycle_out.total_corrected_earnings, 0);
    assert_eq!(cycle_out.total_earnings_overstatement, 0);
    assert_eq!(cycle_out.total_writeup_amortization_charged_to_income, 100);
    assert!(!cycle_out.masked_cumulative_loss);

    // Opening-asset surplus write-off followed by artificial-asset income amortization:
    // orthogonal pool tracking accepts both without imposing an artificial-first priority.
    let split_out = evaluate_intangible_writeup_artifice(
        KernelIntangibleWriteupInput {
            opening_intangible_balance: 100,
            reported_ending_common_equity: 0,
            common_shares: 10,
        },
        &[
            KernelIntangibleWriteupPeriod {
                reported_earnings: 100,
                intangible_writeup_credited_to_income: 100,
                opening_intangible_amortization_charged_to_income: 0,
                writeup_amortization_charged_to_income: 0,
                opening_intangible_written_off_to_surplus: 0,
                writeup_written_off_to_surplus: 0,
                other_direct_surplus_charges: 0,
            },
            KernelIntangibleWriteupPeriod {
                reported_earnings: 0,
                intangible_writeup_credited_to_income: 0,
                opening_intangible_amortization_charged_to_income: 0,
                writeup_amortization_charged_to_income: 0,
                opening_intangible_written_off_to_surplus: 100,
                writeup_written_off_to_surplus: 0,
                other_direct_surplus_charges: 0,
            },
            KernelIntangibleWriteupPeriod {
                reported_earnings: -100,
                intangible_writeup_credited_to_income: 0,
                opening_intangible_amortization_charged_to_income: 0,
                writeup_amortization_charged_to_income: 100,
                opening_intangible_written_off_to_surplus: 0,
                writeup_written_off_to_surplus: 0,
                other_direct_surplus_charges: 0,
            },
        ],
    )
    .expect("opening surplus write-off then artificial amortization");
    assert_eq!(split_out.ending_intangible_balance, 0);
    assert_eq!(split_out.total_opening_written_off_to_surplus, 100);
    assert_eq!(split_out.total_writeup_amortization_charged_to_income, 100);
    assert_eq!(split_out.total_earnings_overstatement, 0);
    assert_eq!(split_out.total_corrected_earnings, 0);
}

#[test]
fn intangible_writeup_artifice_wide_cancellation_and_validation() {
    use crate::intangible_writeup_artifice::{
        IntangibleWriteupKernelError, KernelIntangibleWriteupInput, KernelIntangibleWriteupPeriod,
        evaluate_intangible_writeup_artifice,
    };

    let pt = KernelIntangibleWriteupInput {
        opening_intangible_balance: 1_000_000,
        reported_ending_common_equity: 4_341_000,
        common_shares: 212_000,
    };

    // Wide cancellation boundary: writeup = u128::MAX, writeup_amort = u128::MAX, other_surplus = 1
    // overflows u128 in gross (writeup + other_surplus) but cancels cleanly to net = 1 in U256.
    let cancel_out = evaluate_intangible_writeup_artifice(
        KernelIntangibleWriteupInput {
            opening_intangible_balance: 0,
            reported_ending_common_equity: 0,
            common_shares: 1,
        },
        &[KernelIntangibleWriteupPeriod {
            reported_earnings: 0,
            intangible_writeup_credited_to_income: u128::MAX,
            opening_intangible_amortization_charged_to_income: 0,
            writeup_amortization_charged_to_income: u128::MAX,
            opening_intangible_written_off_to_surplus: 0,
            writeup_written_off_to_surplus: 0,
            other_direct_surplus_charges: 1,
        }],
    )
    .expect("wide cancellation without spurious u128 overflow");
    assert_eq!(cancel_out.max_period_earnings_overstatement, 1);
    assert_eq!(cancel_out.total_earnings_overstatement, 1);
    assert_eq!(cancel_out.total_corrected_earnings, -1);

    // Strict validation precedence: ZeroCommonShares < EmptyPeriods < TooManyPeriods < Overdraft.
    assert_eq!(
        evaluate_intangible_writeup_artifice(
            KernelIntangibleWriteupInput {
                common_shares: 0,
                ..pt
            },
            &[]
        ),
        Err(IntangibleWriteupKernelError::ZeroCommonShares)
    );
    assert_eq!(
        evaluate_intangible_writeup_artifice(pt, &[]),
        Err(IntangibleWriteupKernelError::EmptyPeriods)
    );
    assert_eq!(
        evaluate_intangible_writeup_artifice(
            pt,
            &[KernelIntangibleWriteupPeriod {
                reported_earnings: 0,
                intangible_writeup_credited_to_income: 0,
                opening_intangible_amortization_charged_to_income: 1_000_001,
                writeup_amortization_charged_to_income: 0,
                opening_intangible_written_off_to_surplus: 0,
                writeup_written_off_to_surplus: 0,
                other_direct_surplus_charges: 0,
            }]
        ),
        Err(IntangibleWriteupKernelError::IntangibleBalanceOverdraft(0))
    );
    // Cannot amortize artificial write-ups beyond the artificial pool.
    assert_eq!(
        evaluate_intangible_writeup_artifice(
            pt,
            &[KernelIntangibleWriteupPeriod {
                reported_earnings: 0,
                intangible_writeup_credited_to_income: 0,
                opening_intangible_amortization_charged_to_income: 0,
                writeup_amortization_charged_to_income: 1,
                opening_intangible_written_off_to_surplus: 0,
                writeup_written_off_to_surplus: 0,
                other_direct_surplus_charges: 0,
            }]
        ),
        Err(IntangibleWriteupKernelError::IntangibleBalanceOverdraft(0))
    );
}

#[test]
fn circular_dividend_artifice_western_pacific_and_wabash_ann_arbor() {
    use crate::circular_dividend_artifice::{
        KernelCircularDividendInput, evaluate_circular_dividend_artifice,
    };

    // Western Pacific Railroad Corp. (1925, Ch. 33, p. 448):
    // Operating sub earned $2,450,000; parent donated $1,500,000 from surplus and took back
    // $4,450,000 in dividends ($1,500,000 round-trip + $500,000 prior sub surplus + $2,450,000
    // current sub earnings). Total overstatement = $2,000,000.
    let wp = KernelCircularDividendInput {
        parent_standalone_ebit: 0,
        parent_fixed_charges: 0,
        parent_preferred_dividends: 2_079_000,
        parent_common_shares: 475_000,
        ownership_num: 1,
        ownership_den: 1,
        subsidiary_current_earnings: 2_450_000,
        parent_surplus_donation_to_sub: 1_500_000,
        cash_dividends_paid_by_sub: 4_450_000,
        unpaid_declared_dividends_booked: 0,
        coverage_threshold_num: 3,
        coverage_threshold_den: 2,
    };
    let out_wp = evaluate_circular_dividend_artifice(wp).expect("Western Pacific 1925");
    assert_eq!(out_wp.round_trip_laundered_component, 1_500_000);
    assert_eq!(out_wp.net_cash_dividends_ex_round_trip, 2_950_000);
    assert_eq!(
        out_wp.prior_surplus_draw_component,
        RationalI128 {
            num: 500_000,
            den: 1
        }
    );
    assert_eq!(
        out_wp.total_earnings_overstatement,
        RationalI128 {
            num: 2_000_000,
            den: 1
        }
    );
    assert!(out_wp.round_trip_laundering_detected);
    assert!(!out_wp.unpaid_dividend_booking_detected);
    assert!(out_wp.prior_surplus_stripping_detected);
    assert!(!out_wp.concealed_sub_loss_detected);
    assert_eq!(
        out_wp.concealed_sub_loss_component,
        RationalI128 { num: 0, den: 1 }
    );
    assert!(out_wp.parent_overstates_current_earnings);

    // Loss-making subsidiary with zero dividends and zero fixed charges:
    // unconsolidated loss is isolated cleanly without falsely flagging
    // surplus stripping or manufactured fixed-charge coverage.
    let unlevered_loss = KernelCircularDividendInput {
        parent_standalone_ebit: 0,
        parent_fixed_charges: 0,
        parent_preferred_dividends: 0,
        parent_common_shares: 100,
        ownership_num: 1,
        ownership_den: 1,
        subsidiary_current_earnings: -100,
        parent_surplus_donation_to_sub: 0,
        cash_dividends_paid_by_sub: 0,
        unpaid_declared_dividends_booked: 0,
        coverage_threshold_num: 3,
        coverage_threshold_den: 2,
    };
    let out_loss = evaluate_circular_dividend_artifice(unlevered_loss).expect("unlevered sub loss");
    assert_eq!(
        out_loss.prior_surplus_draw_component,
        RationalI128 { num: 0, den: 1 }
    );
    assert_eq!(
        out_loss.concealed_sub_loss_component,
        RationalI128 { num: 100, den: 1 }
    );
    assert_eq!(
        out_loss.total_earnings_overstatement,
        RationalI128 { num: 100, den: 1 }
    );
    assert!(!out_loss.prior_surplus_stripping_detected);
    assert!(out_loss.concealed_sub_loss_detected);
    assert!(out_loss.parent_overstates_current_earnings);
    assert_eq!(out_loss.reported_fixed_charge_coverage, None);
    assert_eq!(out_loss.true_fixed_charge_coverage, None);
    assert!(!out_loss.coverage_threshold_manufactured);
    assert!(out_loss.masked_consolidated_deficit);
}

#[test]
fn circular_dividend_artifice_wabash_ann_arbor_and_validation() {
    use crate::circular_dividend_artifice::{
        CircularDividendKernelError, KernelCircularDividendInput,
        evaluate_circular_dividend_artifice,
    };

    // Wabash Railway / Ann Arbor Railroad (Dec. 1930, Ch. 33, p. 449, fn. 10):
    // Unpaid declared dividends of $1,073,455 lift fixed-charge coverage from ~1.3x to >1.5x.
    let wabash = KernelCircularDividendInput {
        parent_standalone_ebit: 6_500_000,
        parent_fixed_charges: 5_000_000,
        parent_preferred_dividends: 0,
        parent_common_shares: 1_000_000,
        ownership_num: 99,
        ownership_den: 100,
        subsidiary_current_earnings: 100_000,
        parent_surplus_donation_to_sub: 0,
        cash_dividends_paid_by_sub: 0,
        unpaid_declared_dividends_booked: 1_073_455,
        coverage_threshold_num: 3,
        coverage_threshold_den: 2,
    };
    let out_wab = evaluate_circular_dividend_artifice(wabash).expect("Wabash / Ann Arbor 1930");
    assert!(out_wab.unpaid_dividend_booking_detected);
    assert!(out_wab.reported_passes_legal_threshold);
    assert!(!out_wab.true_passes_legal_threshold);
    assert!(out_wab.coverage_threshold_manufactured);
    assert!(out_wab.parent_overstates_current_earnings);

    // Strict validation precedence: ZeroCommonShares < InvalidOwnershipFraction < InvalidCoverageThreshold.
    assert_eq!(
        evaluate_circular_dividend_artifice(KernelCircularDividendInput {
            parent_common_shares: 0,
            ownership_den: 0,
            coverage_threshold_den: 0,
            ..wabash
        }),
        Err(CircularDividendKernelError::ZeroCommonShares)
    );
    assert_eq!(
        evaluate_circular_dividend_artifice(KernelCircularDividendInput {
            ownership_num: 101,
            ownership_den: 100,
            coverage_threshold_den: 0,
            ..wabash
        }),
        Err(CircularDividendKernelError::InvalidOwnershipFraction)
    );
    assert_eq!(
        evaluate_circular_dividend_artifice(KernelCircularDividendInput {
            coverage_threshold_num: 2,
            coverage_threshold_den: 3,
            ..wabash
        }),
        Err(CircularDividendKernelError::InvalidCoverageThreshold)
    );
}

#[test]
fn long_range_capital_productivity_us_steel_three_decades_and_precedence() {
    use crate::long_range_capital_productivity::{
        KernelCapitalEraSpec, KernelLongRangeCapitalInput, evaluate_long_range_capital_productivity,
    };

    // Graham and Dodd (1940), Ch. 45, p. 608: United States Steel Corp. 1903-1932 (millions).
    // Stock dividend of $204M in decade 3 is disclosed but excluded from cash distributions.
    let input = KernelLongRangeCapitalInput {
        initial_total_capital: 987,
        initial_common_equity: 150,
    };
    let eras = [
        KernelCapitalEraSpec {
            years: 10,
            ending_total_capital: 1_416,
            ending_common_equity: 324,
            net_earnings: 979,
            bond_interest: 303,
            preferred_dividends: 257,
            cash_common_dividends: 140,
            stock_dividends_nominal: 0,
        },
        KernelCapitalEraSpec {
            years: 10,
            ending_total_capital: 2_072,
            ending_common_equity: 916,
            net_earnings: 1_674,
            bond_interest: 301,
            preferred_dividends: 252,
            cash_common_dividends: 356,
            stock_dividends_nominal: 0,
        },
        KernelCapitalEraSpec {
            years: 10,
            ending_total_capital: 2_112,
            ending_common_equity: 1_862,
            net_earnings: 1_096,
            bond_interest: 184,
            preferred_dividends: 252,
            cash_common_dividends: 405,
            stock_dividends_nominal: 204,
        },
    ];

    let out = evaluate_long_range_capital_productivity(input, &eras).expect("valid US Steel");
    assert_eq!(out.era_count, 3);
    assert_eq!(out.total_years, 30);
    assert_eq!(out.net_total_capital_added, 1_125);
    assert_eq!(out.cumulative_net_earnings, 3_749);
    assert_eq!(out.cumulative_common_earnings, 2_200);
    assert_eq!(out.cumulative_cash_distributions, 2_450);
    assert_eq!(out.cumulative_cash_common_dividends, 901);
    assert_eq!(out.cumulative_retained_earnings, 1_299);
    assert_eq!(out.cumulative_stock_dividends_nominal, 204);
    assert!(out.capital_productivity_eroded);
    assert!(!out.reinvestment_earnings_destructive);
    let inc = out
        .incremental_return_on_added_capital
        .expect("capital expanded");
    // Final era (1096 / (10 * 2092)) < first era (979 / (10 * 1201.5)) => incremental < first era.
    assert!(
        inc.num * i128::try_from(out.first_era_return_on_capital.den).unwrap()
            < out.first_era_return_on_capital.num * i128::try_from(inc.den).unwrap()
    );

    // Stock-dividend non-distribution invariance.
    let mut eras_no_stock_div = eras;
    eras_no_stock_div[2].stock_dividends_nominal = 0;
    let out_no_sd = evaluate_long_range_capital_productivity(input, &eras_no_stock_div).unwrap();
    assert_eq!(out.earned_on_avg_capital, out_no_sd.earned_on_avg_capital);
    assert_eq!(out.paid_on_avg_capital, out_no_sd.paid_on_avg_capital);
    assert_eq!(
        out.retained_on_avg_capital,
        out_no_sd.retained_on_avg_capital
    );
    assert_eq!(
        out.incremental_return_on_added_capital,
        out_no_sd.incremental_return_on_added_capital
    );
}

#[test]
fn long_range_capital_productivity_validation_precedence() {
    use crate::long_range_capital_productivity::{
        KernelCapitalEraSpec, KernelLongRangeCapitalInput, LongRangeCapitalKernelError,
        MAX_CAPITAL_ERAS, evaluate_long_range_capital_productivity,
    };

    let input = KernelLongRangeCapitalInput {
        initial_total_capital: 987,
        initial_common_equity: 150,
    };
    let era0 = KernelCapitalEraSpec {
        years: 10,
        ending_total_capital: 1_416,
        ending_common_equity: 324,
        net_earnings: 979,
        bond_interest: 303,
        preferred_dividends: 257,
        cash_common_dividends: 140,
        stock_dividends_nominal: 0,
    };

    // Strict validation precedence.
    assert_eq!(
        evaluate_long_range_capital_productivity(
            KernelLongRangeCapitalInput {
                initial_total_capital: 10,
                initial_common_equity: 20,
            },
            &[]
        ),
        Err(LongRangeCapitalKernelError::EmptyEras)
    );
    let too_many = [era0; MAX_CAPITAL_ERAS + 1];
    assert_eq!(
        evaluate_long_range_capital_productivity(
            KernelLongRangeCapitalInput {
                initial_total_capital: 10,
                initial_common_equity: 20,
            },
            &too_many
        ),
        Err(LongRangeCapitalKernelError::TooManyEras)
    );
    assert_eq!(
        evaluate_long_range_capital_productivity(
            KernelLongRangeCapitalInput {
                initial_total_capital: 10,
                initial_common_equity: 20,
            },
            &[KernelCapitalEraSpec { years: 0, ..era0 }]
        ),
        Err(LongRangeCapitalKernelError::InitialCommonEquityExceedsTotalCapital)
    );
    assert_eq!(
        evaluate_long_range_capital_productivity(
            input,
            &[KernelCapitalEraSpec {
                years: 0,
                ending_total_capital: 0,
                ending_common_equity: 10,
                ..era0
            }]
        ),
        Err(LongRangeCapitalKernelError::ZeroEraYears(0))
    );
}

#[test]
fn wasting_asset_sinking_fund_iron_steamboat_and_federal_mining() {
    use crate::wasting_asset_sinking_fund::{
        KernelWastingSinkingFundInput, KernelWastingSinkingFundPeriod,
        evaluate_wasting_asset_sinking_fund,
    };

    // Graham and Dodd (1940), Ch. 20, p. 250: Iron Steamboat General 4s due 1932 ($500,000),
    // zero sinking fund, $700,000 common dividends paid, auction salvage $15,050.
    let iron_input = KernelWastingSinkingFundInput {
        senior_principal_opening: 500_000,
        asset_opening_value: 600_000,
        terminal_salvage_value: 15_050,
        total_useful_life_periods: 1,
    };
    let iron_periods = [KernelWastingSinkingFundPeriod {
        depletion_or_decay: 584_950,
        scheduled_sinking_fund_retirement: 0,
        common_dividends_paid: 700_000,
        net_cash_available: 700_000,
    }];
    let out = evaluate_wasting_asset_sinking_fund(iron_input, &iron_periods).expect("valid");
    assert_eq!(out.ending_asset_value, 15_050);
    assert_eq!(out.ending_senior_principal, 500_000);
    assert_eq!(out.unprotected_principal_at_salvage, 484_950);
    assert_eq!(out.ending_principal_deficiency_vs_salvage, 484_950);
    assert_eq!(out.ending_principal_deficiency_vs_asset, 484_950);
    assert_eq!(out.divertible_common_dividends_for_retirement, 484_950);
    assert_eq!(out.pro_forma_ending_principal_if_dividends_redirected, 0);
    assert!(out.senior_undercollateralized_at_end);
    assert!(out.sinking_fund_behind_expiration_pace);
    assert!(out.iron_steamboat_full_retirement_forgone);
    assert!(out.federal_mining_premature_common_dividend_detected);

    // Redirecting $500,000 from common dividends to sinking fund retires the entire issue.
    let cured_periods = [KernelWastingSinkingFundPeriod {
        depletion_or_decay: 584_950,
        scheduled_sinking_fund_retirement: 500_000,
        common_dividends_paid: 200_000,
        net_cash_available: 700_000,
    }];
    let cured = evaluate_wasting_asset_sinking_fund(iron_input, &cured_periods).expect("cured");
    assert_eq!(cured.ending_senior_principal, 0);
    assert_eq!(cured.ending_asset_coverage, None);
    assert_eq!(cured.terminal_salvage_coverage, None);
    assert_eq!(cured.ending_principal_deficiency_vs_salvage, 0);
    assert_eq!(cured.cumulative_cash_shortfall, 0);
    assert!(!cured.senior_undercollateralized_at_end);
    assert!(!cured.sinking_fund_behind_expiration_pace);
    assert!(!cured.iron_steamboat_full_retirement_forgone);
    assert!(!cured.federal_mining_premature_common_dividend_detected);
}

#[test]
fn wasting_asset_sinking_fund_salvage_later_cure_and_validation() {
    use crate::wasting_asset_sinking_fund::{
        KernelWastingSinkingFundInput, KernelWastingSinkingFundPeriod, MAX_WASTING_SF_PERIODS,
        WastingSinkingFundKernelError, evaluate_wasting_asset_sinking_fund,
    };

    let iron_input = KernelWastingSinkingFundInput {
        senior_principal_opening: 500_000,
        asset_opening_value: 600_000,
        terminal_salvage_value: 15_050,
        total_useful_life_periods: 1,
    };
    let iron_periods = [KernelWastingSinkingFundPeriod {
        depletion_or_decay: 584_950,
        scheduled_sinking_fund_retirement: 0,
        common_dividends_paid: 700_000,
        net_cash_available: 700_000,
    }];

    // Positive salvage regression: ending principal 100, salvage 40, dividends 60 eliminates
    // salvage deficiency (60) but does NOT suffice for full retirement (leaves 40 principal).
    let partial_salvage = evaluate_wasting_asset_sinking_fund(
        KernelWastingSinkingFundInput {
            senior_principal_opening: 100,
            asset_opening_value: 100,
            terminal_salvage_value: 40,
            total_useful_life_periods: 2,
        },
        &[KernelWastingSinkingFundPeriod {
            depletion_or_decay: 60,
            scheduled_sinking_fund_retirement: 0,
            common_dividends_paid: 60,
            net_cash_available: 60,
        }],
    )
    .expect("partial salvage");
    assert_eq!(partial_salvage.ending_principal_deficiency_vs_salvage, 60);
    assert_eq!(
        partial_salvage.pro_forma_ending_principal_if_dividends_redirected,
        40
    );
    assert!(!partial_salvage.iron_steamboat_full_retirement_forgone);
    assert!(partial_salvage.federal_mining_premature_common_dividend_detected);

    // Two-period later-cure regression: period 0 pays common dividend while exposed (100 > 0),
    // period 1 retires all 100; premature dividend remains detected despite full later cure.
    let later_cure = evaluate_wasting_asset_sinking_fund(
        KernelWastingSinkingFundInput {
            senior_principal_opening: 100,
            asset_opening_value: 100,
            terminal_salvage_value: 0,
            total_useful_life_periods: 2,
        },
        &[
            KernelWastingSinkingFundPeriod {
                depletion_or_decay: 50,
                scheduled_sinking_fund_retirement: 0,
                common_dividends_paid: 10,
                net_cash_available: 10,
            },
            KernelWastingSinkingFundPeriod {
                depletion_or_decay: 50,
                scheduled_sinking_fund_retirement: 100,
                common_dividends_paid: 0,
                net_cash_available: 100,
            },
        ],
    )
    .expect("later cure");
    assert_eq!(later_cure.ending_senior_principal, 0);
    assert!(!later_cure.iron_steamboat_full_retirement_forgone);
    assert!(later_cure.federal_mining_premature_common_dividend_detected);

    // Strict validation precedence.
    assert_eq!(
        evaluate_wasting_asset_sinking_fund(
            KernelWastingSinkingFundInput {
                senior_principal_opening: 0,
                ..iron_input
            },
            &[]
        ),
        Err(WastingSinkingFundKernelError::ZeroOpeningSeniorPrincipal)
    );
    let too_many = [iron_periods[0]; MAX_WASTING_SF_PERIODS + 1];
    assert_eq!(
        evaluate_wasting_asset_sinking_fund(iron_input, &too_many),
        Err(WastingSinkingFundKernelError::TooManyPeriods)
    );
    assert_eq!(
        evaluate_wasting_asset_sinking_fund(
            KernelWastingSinkingFundInput {
                terminal_salvage_value: 700_000,
                ..iron_input
            },
            &iron_periods
        ),
        Err(WastingSinkingFundKernelError::SalvageExceedsOpeningAsset)
    );
    assert_eq!(
        evaluate_wasting_asset_sinking_fund(
            KernelWastingSinkingFundInput {
                total_useful_life_periods: 0,
                ..iron_input
            },
            &iron_periods
        ),
        Err(WastingSinkingFundKernelError::PeriodsExceedUsefulLife)
    );
}

#[test]
fn leasehold_appreciation_united_cigar_stores_reverse_sign_paradox() {
    use crate::leasehold_appreciation_artifice::{
        KernelLeaseholdAppreciationInput, LeaseholdAppreciationKernelError,
        evaluate_leasehold_appreciation_artifice,
    };

    // Graham and Dodd (1940), Ch. 33, pp. 438-440: United Cigar Stores 1925 exhibit.
    // $20M leasehold appraisal, $0 historical cost, $1,295,000 booked to income,
    // $1,737,770 par stock dividend (unexplained $442,770 gap), 20-year remaining life.
    let ucs_1925 = KernelLeaseholdAppreciationInput {
        opening_common_shares: 1_410_000,
        stock_dividend_shares: 70_500,
        reported_earnings: 8_813_000,
        leasehold_appreciation_credited_to_income: 1_295_000,
        stock_dividend_par_capitalized: 1_737_770,
        historical_leasehold_cost: 0,
        appraised_leasehold_value: 20_000_000,
        prior_booked_appreciation: 1_248_000,
        actual_leasehold_amortization_charged: 0,
        remaining_lease_years: 20,
    };

    let out = evaluate_leasehold_appreciation_artifice(ucs_1925).expect("valid UCS 1925");
    assert_eq!(out.ending_common_shares, 1_480_500);
    assert_eq!(out.appraisal_writeup_above_cost, 20_000_000);
    assert_eq!(out.unbooked_appraisal_balance, 17_457_000);
    assert_eq!(out.appraisal_absorption_discrepancy, 442_770);
    assert_eq!(out.required_appraisal_amortization.num, 1_000_000);
    assert_eq!(out.required_appraisal_amortization.den, 1);
    assert_eq!(out.omitted_appraisal_amortization.num, 1_000_000);
    assert_eq!(out.omitted_appraisal_amortization.den, 1);
    assert_eq!(out.cost_basis_corrected_earnings, 7_518_000);
    assert_eq!(out.appraisal_amortized_earnings.num, 6_518_000);
    assert_eq!(out.appraisal_amortized_earnings.den, 1);
    assert_eq!(out.total_appraisal_consistent_overstatement.num, 2_295_000);
    assert_eq!(out.total_appraisal_consistent_overstatement.den, 1);
    assert!(out.leasehold_appreciation_padded);
    assert!(out.appraisal_amortization_undercharged);
    assert!(out.reverse_sign_paradox_active);
    assert!(out.unexplained_stock_dividend_gap_detected);
    assert!(!out.masked_cost_basis_loss);
    assert!(!out.masked_appraisal_basis_loss);

    // Strict validation precedence.
    assert_eq!(
        evaluate_leasehold_appreciation_artifice(KernelLeaseholdAppreciationInput {
            opening_common_shares: 0,
            remaining_lease_years: 0,
            ..ucs_1925
        }),
        Err(LeaseholdAppreciationKernelError::ZeroOpeningCommonShares)
    );
    assert_eq!(
        evaluate_leasehold_appreciation_artifice(KernelLeaseholdAppreciationInput {
            remaining_lease_years: 0,
            appraised_leasehold_value: 0,
            historical_leasehold_cost: 10,
            ..ucs_1925
        }),
        Err(LeaseholdAppreciationKernelError::ZeroRemainingLeaseYears)
    );
    assert_eq!(
        evaluate_leasehold_appreciation_artifice(KernelLeaseholdAppreciationInput {
            historical_leasehold_cost: 25_000_000,
            ..ucs_1925
        }),
        Err(LeaseholdAppreciationKernelError::AppraisedValueBelowCost)
    );
    assert_eq!(
        evaluate_leasehold_appreciation_artifice(KernelLeaseholdAppreciationInput {
            prior_booked_appreciation: 19_000_000,
            ..ucs_1925
        }),
        Err(LeaseholdAppreciationKernelError::BookedExceedsAppraisalWriteup)
    );

    // Nonzero historical cost: writeup = 100 - 80 = 20; booking 5 prior + 15 current
    // exhausts the entire writeup (unbooked = 0), and booking 16 fails.
    let nz_cost = KernelLeaseholdAppreciationInput {
        opening_common_shares: 100,
        stock_dividend_shares: 0,
        reported_earnings: 50,
        leasehold_appreciation_credited_to_income: 15,
        stock_dividend_par_capitalized: 15,
        historical_leasehold_cost: 80,
        appraised_leasehold_value: 100,
        prior_booked_appreciation: 5,
        actual_leasehold_amortization_charged: 8,
        remaining_lease_years: 10,
    };
    let nz_out =
        evaluate_leasehold_appreciation_artifice(nz_cost).expect("exact writeup exhaustion");
    assert_eq!(nz_out.appraisal_writeup_above_cost, 20);
    assert_eq!(nz_out.unbooked_appraisal_balance, 0);
    assert_eq!(
        evaluate_leasehold_appreciation_artifice(KernelLeaseholdAppreciationInput {
            leasehold_appreciation_credited_to_income: 16,
            ..nz_cost
        }),
        Err(LeaseholdAppreciationKernelError::BookedExceedsAppraisalWriteup)
    );
}

#[test]
fn contractual_earnings_ceiling_interborough_1917_1928_and_validation() {
    use crate::contractual_earnings_ceiling::{
        KernelContractualCeilingInput, evaluate_contractual_earnings_ceiling,
    };

    // Interborough Rapid Transit / Interborough Consolidated Corp., 1917
    // (Graham and Dodd, Ch. 38, p. 493):
    // Actual I.R.T. balance $9,100,000, contractual maximum $5,200,000,
    // ownership 88/91 (~96.7%), Inter. Consol. bond interest $3,520,000,
    // preferred dividends $2,740,000, ~457,405 preferred shares, ~932,627 common.
    // Use exact integer ownership 88/91 (9_100_000 * 88 / 91 = 8_800_000).
    let irt_1917 = KernelContractualCeilingInput {
        operating_earnings: 9_100_000,
        temporary_preferential_accruals: 0,
        contractual_operating_ceiling: 5_200_000,
        ownership_num: 88,
        ownership_den: 91,
        holding_bond_interest: 3_520_000,
        holding_preferred_dividends: 2_740_000,
        holding_preferred_shares: 457_000,
        holding_common_shares: 932_000,
    };
    let out = evaluate_contractual_earnings_ceiling(irt_1917).expect("irt 1917");
    assert_eq!(out.recurring_operating_earnings, 9_100_000);
    assert_eq!(out.capped_operating_earnings, 5_200_000);
    assert_eq!(out.ceiling_haircut_amount, 3_900_000);
    assert_eq!(
        out.actual_holding_share,
        RationalI128 {
            num: 8_800_000,
            den: 1
        }
    );
    assert_eq!(
        out.actual_balance_for_preferred,
        RationalI128 {
            num: 5_280_000,
            den: 1
        }
    );
    assert_eq!(
        out.actual_balance_for_common,
        RationalI128 {
            num: 2_540_000,
            den: 1
        }
    );
    // At ceiling: 5_200_000 * 88 / 91 = 35_200_000 / 7 (~$5,028,571),
    // minus $3,520,000 bond interest = 10_560_000 / 7 (~$1,508,571),
    // minus $2,740,000 preferred = -8_620_000 / 7 (~-$1,231,429).
    assert_eq!(
        out.ceiling_max_holding_share,
        RationalI128 {
            num: 35_200_000,
            den: 7
        }
    );
    assert_eq!(
        out.ceiling_max_balance_for_common,
        RationalI128 {
            num: -8_620_000,
            den: 7
        }
    );
    assert!(out.ceiling_binding_on_actual);
    assert!(out.ceiling_extinguishes_common_earnings);
    assert!(out.ceiling_impairs_preferred_dividend);
    assert!(!out.ceiling_defaults_holding_bonds);
    assert!(out.illusion_of_positive_actual_common);
    assert!(!out.preferential_exhaustion_masks_operating_deficit);

    // Interborough 1928 (Ch. 38, p. 494): $3,000,000 reported including
    // $4,000,000 temporary back preferentials masks a -$1,000,000 recurring deficit.
    let irt_1928 = KernelContractualCeilingInput {
        operating_earnings: 3_000_000,
        temporary_preferential_accruals: 4_000_000,
        contractual_operating_ceiling: 5_200_000,
        ownership_num: 1,
        ownership_den: 1,
        holding_bond_interest: 0,
        holding_preferred_dividends: 0,
        holding_preferred_shares: 1,
        holding_common_shares: 350_000,
    };
    let out28 = evaluate_contractual_earnings_ceiling(irt_1928).expect("irt 1928");
    assert_eq!(out28.recurring_operating_earnings, -1_000_000);
    assert_eq!(out28.capped_recurring_operating_earnings, -1_000_000);
    assert!(!out28.ceiling_binding_on_actual);
    assert!(out28.preferential_exhaustion_masks_operating_deficit);
}

#[test]
fn contractual_earnings_ceiling_validation_precedence() {
    use crate::contractual_earnings_ceiling::{
        ContractualCeilingKernelError, KernelContractualCeilingInput,
        evaluate_contractual_earnings_ceiling,
    };

    let base = KernelContractualCeilingInput {
        operating_earnings: 9_100_000,
        temporary_preferential_accruals: 0,
        contractual_operating_ceiling: 5_200_000,
        ownership_num: 88,
        ownership_den: 91,
        holding_bond_interest: 3_520_000,
        holding_preferred_dividends: 2_740_000,
        holding_preferred_shares: 457_000,
        holding_common_shares: 932_000,
    };
    assert_eq!(
        evaluate_contractual_earnings_ceiling(KernelContractualCeilingInput {
            ownership_den: 0,
            ownership_num: 0,
            holding_preferred_shares: 0,
            holding_common_shares: 0,
            ..base
        }),
        Err(ContractualCeilingKernelError::ZeroOwnershipDen)
    );
    assert_eq!(
        evaluate_contractual_earnings_ceiling(KernelContractualCeilingInput {
            ownership_num: 0,
            holding_preferred_shares: 0,
            ..base
        }),
        Err(ContractualCeilingKernelError::ZeroOwnershipNum)
    );
    assert_eq!(
        evaluate_contractual_earnings_ceiling(KernelContractualCeilingInput {
            ownership_num: 92,
            ..base
        }),
        Err(ContractualCeilingKernelError::OwnershipExceedsOne)
    );
    assert_eq!(
        evaluate_contractual_earnings_ceiling(KernelContractualCeilingInput {
            holding_preferred_shares: 0,
            holding_common_shares: 0,
            ..base
        }),
        Err(ContractualCeilingKernelError::ZeroPreferredShares)
    );
    assert_eq!(
        evaluate_contractual_earnings_ceiling(KernelContractualCeilingInput {
            holding_common_shares: 0,
            ..base
        }),
        Err(ContractualCeilingKernelError::ZeroCommonShares)
    );
}

#[test]
fn maintenance_adequacy_form_i_under_maintenance_invariance_and_validation() {
    use crate::maintenance_adequacy::{
        KernelMaintenanceAdequacyInput, evaluate_maintenance_adequacy,
    };

    // Railroad with $100M gross, standard maintenance+depreciation 30% ($30M),
    // actually charging only $22M ($10M way + $9M equipment + $3M dep),
    // reporting $12M operating income against $8M fixed charges and $2M preferred.
    let under = KernelMaintenanceAdequacyInput {
        gross_revenues: 100_000_000,
        maintenance_primary: 10_000_000,
        maintenance_secondary: 9_000_000,
        depreciation_charge: 3_000_000,
        reported_operating_income: 12_000_000,
        fixed_charges: 8_000_000,
        preferred_dividends: 2_000_000,
        common_shares: 1_000_000,
        standard_ratio_num: 3,
        standard_ratio_den: 10,
    };
    let out = evaluate_maintenance_adequacy(under).expect("under maintained");
    assert_eq!(out.actual_total_upkeep, 22_000_000);
    assert_eq!(
        out.standard_upkeep_required,
        RationalU128 {
            num: 30_000_000,
            den: 1
        }
    );
    assert_eq!(
        out.maintenance_variance,
        RationalI128 {
            num: -8_000_000,
            den: 1
        }
    );
    assert_eq!(
        out.normalized_operating_income,
        RationalI128 {
            num: 4_000_000,
            den: 1
        }
    );
    assert_eq!(out.reported_balance_for_common, 2_000_000);
    assert_eq!(
        out.normalized_balance_for_common,
        RationalI128 {
            num: -6_000_000,
            den: 1
        }
    );
    assert_eq!(
        out.reported_fixed_charge_coverage,
        Some(RationalI128 { num: 3, den: 2 })
    );
    assert_eq!(
        out.normalized_fixed_charge_coverage,
        Some(RationalI128 { num: 1, den: 2 })
    );
    assert!(out.under_maintained);
    assert!(!out.over_maintained);
    assert!(!out.deferred_maintenance_masks_operating_deficit);
    assert!(out.deferred_maintenance_masks_common_deficit);
    assert!(out.deferred_maintenance_manufactures_fixed_coverage);

    // Maintenance-gaming invariance: cutting maintenance_primary by $5M and
    // boosting reported_operating_income by $5M leaves all normalized metrics
    // identically invariant.
    let gamed = evaluate_maintenance_adequacy(KernelMaintenanceAdequacyInput {
        maintenance_primary: 5_000_000,
        reported_operating_income: 17_000_000,
        ..under
    })
    .expect("gamed");
    assert_eq!(
        gamed.normalized_operating_income,
        out.normalized_operating_income
    );
    assert_eq!(
        gamed.normalized_operating_margin,
        out.normalized_operating_margin
    );
    assert_eq!(
        gamed.normalized_balance_for_common,
        out.normalized_balance_for_common
    );
    assert_eq!(gamed.normalized_common_eps, out.normalized_common_eps);
    assert_eq!(
        gamed.normalized_fixed_charge_coverage,
        out.normalized_fixed_charge_coverage
    );
    assert_eq!(
        gamed.normalized_overall_coverage,
        out.normalized_overall_coverage
    );
}

#[test]
fn maintenance_adequacy_validation_precedence() {
    use crate::maintenance_adequacy::{
        KernelMaintenanceAdequacyInput, MaintenanceAdequacyKernelError,
        evaluate_maintenance_adequacy,
    };

    let base = KernelMaintenanceAdequacyInput {
        gross_revenues: 100_000_000,
        maintenance_primary: 10_000_000,
        maintenance_secondary: 9_000_000,
        depreciation_charge: 3_000_000,
        reported_operating_income: 12_000_000,
        fixed_charges: 8_000_000,
        preferred_dividends: 2_000_000,
        common_shares: 1_000_000,
        standard_ratio_num: 3,
        standard_ratio_den: 10,
    };
    assert_eq!(
        evaluate_maintenance_adequacy(KernelMaintenanceAdequacyInput {
            gross_revenues: 0,
            standard_ratio_den: 0,
            common_shares: 0,
            ..base
        }),
        Err(MaintenanceAdequacyKernelError::ZeroGrossRevenues)
    );
    assert_eq!(
        evaluate_maintenance_adequacy(KernelMaintenanceAdequacyInput {
            standard_ratio_den: 0,
            common_shares: 0,
            ..base
        }),
        Err(MaintenanceAdequacyKernelError::ZeroStandardRatioDen)
    );
    assert_eq!(
        evaluate_maintenance_adequacy(KernelMaintenanceAdequacyInput {
            standard_ratio_num: 11,
            standard_ratio_den: 10,
            ..base
        }),
        Err(MaintenanceAdequacyKernelError::StandardRatioExceedsOne)
    );
    assert_eq!(
        evaluate_maintenance_adequacy(KernelMaintenanceAdequacyInput {
            common_shares: 0,
            ..base
        }),
        Err(MaintenanceAdequacyKernelError::ZeroCommonShares)
    );
}

#[test]
fn redundant_cash_distribution_white_motor_northern_pipeline_and_validation() {
    use crate::redundant_cash_distribution::{
        KernelRedundantCashInput, RedundantCashKernelError, evaluate_redundant_cash_distribution,
    };

    // White Motor / Northern Pipe Line style redundant-cash hoard:
    // $20M cash, $10M other CA, $10M fixed, $4M CL, $1M senior claims ->
    // tangible equity $35M, cash_reserve_floor = max($6M op need, $5M claims) = $6M,
    // distributable redundant cash = $14M, post_return operating equity = $21M.
    // Operating business earns $4.2M (20% on $21M operating equity); redundant
    // cash yields $420k (3% on $14M) -> reported ROE = $4.62M / $35M = 13.2% < 20%.
    // Management cuts $2M regular dividend to $0 while spending $2.8M on buybacks.
    let white_motor = KernelRedundantCashInput {
        cash_and_marketable_securities: 20_000_000,
        other_current_assets: 10_000_000,
        fixed_and_other_tangible_assets: 10_000_000,
        current_liabilities: 4_000_000,
        senior_debt_and_preferred: 1_000_000,
        operating_cash_requirement: 6_000_000,
        operating_earnings_before_cash_yield: 4_200_000,
        redundant_cash_yield: 420_000,
        historical_annual_common_dividend: 2_000_000,
        current_common_dividend_paid: 0,
        open_market_repurchase_cash_spent: 2_800_000,
        common_shares: 1_000_000,
    };
    let out = evaluate_redundant_cash_distribution(white_motor).expect("white motor");
    assert_eq!(out.total_reported_earnings, 4_620_000);
    assert_eq!(out.tangible_common_equity, 35_000_000);
    assert_eq!(out.net_cash_over_all_claims, 15_000_000);
    assert_eq!(out.cash_reserve_floor, 6_000_000);
    assert_eq!(out.distributable_redundant_cash, 14_000_000);
    assert_eq!(out.post_return_cash, 6_000_000);
    assert_eq!(out.post_return_tangible_common_equity, 21_000_000);
    assert_eq!(out.remaining_cash_after_outflows, 17_200_000);
    assert_eq!(out.pro_rata_dividend_shortfall, 2_000_000);
    assert_eq!(out.hoarded_redundant_cash, 14_000_000);
    assert_eq!(
        out.redundant_cash_per_share,
        RationalU128 { num: 14, den: 1 }
    );
    assert_eq!(
        out.dividend_coverage_years_from_redundant_cash,
        Some(RationalU128 { num: 7, den: 1 })
    );
    assert_eq!(
        out.reported_return_on_tangible_equity,
        Some(RationalI128 { num: 33, den: 250 })
    );
    assert_eq!(
        out.operating_return_on_operating_equity,
        Some(RationalI128 { num: 1, den: 5 })
    );
    assert!(out.has_redundant_cash);
    assert!(out.white_motor_repurchase_over_dividend_asymmetry);
    assert!(out.westmoreland_buyback_exceeds_dividend);
    assert!(!out.redundant_cash_masks_operating_loss);
    assert!(out.redundant_cash_dilutes_operating_roe);

    // Validation precedence, including u128::MAX outflow check in U256.
    assert_eq!(
        evaluate_redundant_cash_distribution(KernelRedundantCashInput {
            common_shares: 0,
            current_common_dividend_paid: u128::MAX,
            open_market_repurchase_cash_spent: u128::MAX,
            ..white_motor
        }),
        Err(RedundantCashKernelError::ZeroCommonShares)
    );
    assert_eq!(
        evaluate_redundant_cash_distribution(KernelRedundantCashInput {
            current_common_dividend_paid: u128::MAX,
            open_market_repurchase_cash_spent: 1,
            ..white_motor
        }),
        Err(RedundantCashKernelError::CashOutflowsExceedLiquidCash)
    );
}

#[test]
fn redundant_cash_partial_dividend_cut_asymmetry_boundary() {
    use crate::redundant_cash_distribution::{
        KernelRedundantCashInput, evaluate_redundant_cash_distribution,
    };

    // Partial dividend cut where pre-distribution redundant cash (10) >= shortfall (7),
    // but remaining hoarded_redundant_cash (10 - 8 = 2) < shortfall (7): restoring the
    // full historical dividend (15) would breach the reserve floor (90).
    let insufficient = KernelRedundantCashInput {
        cash_and_marketable_securities: 100,
        other_current_assets: 50,
        fixed_and_other_tangible_assets: 50,
        current_liabilities: 40,
        senior_debt_and_preferred: 0,
        operating_cash_requirement: 90,
        operating_earnings_before_cash_yield: 10,
        redundant_cash_yield: 1,
        historical_annual_common_dividend: 15,
        current_common_dividend_paid: 8,
        open_market_repurchase_cash_spent: 2,
        common_shares: 10,
    };
    let out_insuff = evaluate_redundant_cash_distribution(insufficient).unwrap();
    assert_eq!(out_insuff.distributable_redundant_cash, 10);
    assert_eq!(out_insuff.pro_rata_dividend_shortfall, 7);
    assert_eq!(out_insuff.hoarded_redundant_cash, 2);
    assert!(!out_insuff.white_motor_repurchase_over_dividend_asymmetry);

    // Exact sufficiency boundary: cash = 105, floor = 90 -> redundant = 15,
    // hoarded = 15 - 8 = 7 == shortfall (7) -> asymmetry is true.
    let exact = KernelRedundantCashInput {
        cash_and_marketable_securities: 105,
        ..insufficient
    };
    let out_exact = evaluate_redundant_cash_distribution(exact).unwrap();
    assert_eq!(out_exact.distributable_redundant_cash, 15);
    assert_eq!(out_exact.hoarded_redundant_cash, 7);
    assert!(out_exact.white_motor_repurchase_over_dividend_asymmetry);
}
