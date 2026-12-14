use proptest::prelude::*;

use super::{
    BOX_FTC_FLOOR_DEN, BOX_FTC_FLOOR_NUM, BOX_QUARTER_CIRCLE_FLOOR_DEN,
    BOX_QUARTER_CIRCLE_FLOOR_NUM, BoxCoercivityPruningParams, BoxCoercivityStarFastStepError,
    ExactBaseRadiiParams, MAX_BOX_PRUNING_PARAM, MAX_OCTREE_FORTIN_PARAM, MAX_RADII_PARAM,
    MAX_RADII_SCALE_PARAM, OCTREE_FORTIN_CANONICAL_CAP, OCTREE_FORTIN_TIGHTENED_CAP,
    OctreeFortinBudgetParams, verify_box_coercivity_pruning, verify_exact_base_radii_contraction,
    verify_octree_fortin_budget,
};

#[test]
fn conducting_box_10499_tightened_box_and_branch_guard() {
    // At r = 10499/1000, FTC-65 + 4-sign majority certifies 1.2548 < M < 1.7306 and L < 6.694,
    // while the coarser 2 M^3 cap fails at 1.7306 (since 2 * 1.7306^3 = 10.366 < 10.499).
    let audit = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: 10_499,
        r_den: 1_000,
        m_lo_num: 12_548,
        m_lo_den: 10_000,
        m_hi_num: 17_306,
        m_hi_den: 10_000,
        l_hi_num: 6_694,
        l_hi_den: 1_000,
    })
    .expect("10499/1000 parameters valid");
    assert!(!audit.sublevel_empty_below_585_64);
    assert!(!audit.sublevel_empty_below_9617_1000);
    assert!(audit.m_lo_on_decreasing_branch);
    assert!(audit.m_lo_certified_ftc65);
    assert!(audit.m_hi_certified_majority);
    assert!(!audit.m_hi_certified_2m3);
    assert!(audit.l_hi_certified);

    // Isolated slope rejection: keep certified m_lo = 12548/10000 and tighten ONLY l_hi to
    // 6693/1000 so l_hi_certified fails due to the (5/4) l_hi m_lo >= r check itself.
    let tighter_l_only = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: 10_499,
        r_den: 1_000,
        m_lo_num: 12_548,
        m_lo_den: 10_000,
        m_hi_num: 17_306,
        m_hi_den: 10_000,
        l_hi_num: 6_693,
        l_hi_den: 1_000,
    })
    .expect("isolated slope parameter valid");
    assert!(tighter_l_only.m_lo_certified_ftc65);
    assert!(tighter_l_only.m_hi_certified_majority);
    assert!(!tighter_l_only.l_hi_certified);

    // Just tighter on m_lo and m_hi flips both peak bounds to false.
    let tighter_peaks = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: 10_499,
        r_den: 1_000,
        m_lo_num: 12_549,
        m_lo_den: 10_000,
        m_hi_num: 17_305,
        m_hi_den: 10_000,
        l_hi_num: 6_694,
        l_hi_den: 1_000,
    })
    .expect("tighter peak parameters valid");
    assert!(!tighter_peaks.m_lo_certified_ftc65);
    assert!(!tighter_peaks.m_hi_certified_majority);
    assert!(!tighter_peaks.l_hi_certified);

    // Exact upper-peak equality at r = 16, m_hi = 2: both (7/4)*8 + (1/2)*4 + (1/4)*2 - 1/2 = 16
    // and 2*8 = 16 equal r, so both strict M < m_hi flags must be false; stepping r down to
    // 15999/1000 turns both true.
    let at_mhi_eq = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: 16,
        r_den: 1,
        m_lo_num: 5,
        m_lo_den: 4,
        m_hi_num: 2,
        m_hi_den: 1,
        l_hi_num: 20,
        l_hi_den: 1,
    })
    .expect("m_hi equality valid");
    assert!(!at_mhi_eq.m_hi_certified_majority);
    assert!(!at_mhi_eq.m_hi_certified_2m3);
    assert_eq!(at_mhi_eq.majority_lhs, at_mhi_eq.majority_rhs);

    let below_mhi_eq = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: 15_999,
        r_den: 1_000,
        m_lo_num: 5,
        m_lo_den: 4,
        m_hi_num: 2,
        m_hi_den: 1,
        l_hi_num: 20,
        l_hi_den: 1,
    })
    .expect("below m_hi equality valid");
    assert!(below_mhi_eq.m_hi_certified_majority);
    assert!(below_mhi_eq.m_hi_certified_2m3);

    // Regression guard: on the increasing branch past the upper root (e.g. m_lo = 3),
    // 65 m_lo^3 > 48 r (m_lo - 1) holds algebraically, yet M > 3 is FALSE because M = 3/2 is
    // feasible at r = 10499/1000. The decreasing-branch guard must reject m_lo = 3!
    let past_upper_root = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: 10_499,
        r_den: 1_000,
        m_lo_num: 3,
        m_lo_den: 1,
        m_hi_num: 2,
        m_hi_den: 1,
        l_hi_num: 10,
        l_hi_den: 1,
    })
    .expect("large m_lo valid domain");
    assert!(!past_upper_root.m_lo_on_decreasing_branch);
    assert!(!past_upper_root.m_lo_certified_ftc65);
    assert!(!past_upper_root.l_hi_certified);
}

#[test]
fn conducting_box_exact_floor_boundaries() {
    // Exact 585/64 boundary is NOT empty under FTC (M = 3/2 achieves equality), but IS empty under
    // the strict quarter-circle floor 9617/1000.
    let at_585_64 = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: BOX_FTC_FLOOR_NUM,
        r_den: BOX_FTC_FLOOR_DEN,
        m_lo_num: 3,
        m_lo_den: 2,
        m_hi_num: 2,
        m_hi_den: 1,
        l_hi_num: 10,
        l_hi_den: 1,
    })
    .expect("exact 585/64 valid");
    assert!(!at_585_64.sublevel_empty_below_585_64);
    assert!(at_585_64.sublevel_empty_below_9617_1000);
    assert!(at_585_64.m_lo_on_decreasing_branch);
    assert!(!at_585_64.m_lo_certified_ftc65);

    // Strictly below 585/64 empties unconditionally.
    let below_585_64 = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: BOX_FTC_FLOOR_NUM * 10 - 1,
        r_den: BOX_FTC_FLOOR_DEN * 10,
        m_lo_num: 3,
        m_lo_den: 2,
        m_hi_num: 2,
        m_hi_den: 1,
        l_hi_num: 1,
        l_hi_den: 1,
    })
    .expect("below 585/64 valid");
    assert!(below_585_64.sublevel_empty_below_585_64);
    assert!(below_585_64.sublevel_empty_below_9617_1000);

    // Exact 9617/1000 is empty under quarter-circle (since Lean proves strict 9617/1000 < R);
    // 9618/1000 is not.
    let at_9617 = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: BOX_QUARTER_CIRCLE_FLOOR_NUM,
        r_den: BOX_QUARTER_CIRCLE_FLOOR_DEN,
        m_lo_num: 5,
        m_lo_den: 4,
        m_hi_num: 2,
        m_hi_den: 1,
        l_hi_num: 8,
        l_hi_den: 1,
    })
    .expect("9617/1000 valid");
    assert!(at_9617.sublevel_empty_below_9617_1000);

    let at_9618 = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
        r_num: BOX_QUARTER_CIRCLE_FLOOR_NUM + 1,
        r_den: BOX_QUARTER_CIRCLE_FLOOR_DEN,
        m_lo_num: 5,
        m_lo_den: 4,
        m_hi_num: 2,
        m_hi_den: 1,
        l_hi_num: 8,
        l_hi_den: 1,
    })
    .expect("9618/1000 valid");
    assert!(!at_9618.sublevel_empty_below_9617_1000);
}

#[test]
fn octree_fortin_budget_exact_margins_and_boundaries() {
    // Canonical (r, a) = (10, 4) at budget 140 -> squared margin 217.
    let at_140 = verify_octree_fortin_budget(OctreeFortinBudgetParams {
        r_num: 10,
        r_den: 1,
        a_num: 4,
        a_den: 1,
        budget_num: OCTREE_FORTIN_TIGHTENED_CAP,
        budget_den: 1,
    })
    .expect("budget 140 valid");
    assert!(at_140.within_budget_le);
    assert!(at_140.within_budget_lt);
    assert!(at_140.within_canonical_150);
    assert!(at_140.within_tightened_140);
    assert_eq!(at_140.cleared_lhs, [16_683, 0, 0, 0]);
    assert_eq!(at_140.cleared_rhs, [16_900, 0, 0, 0]);
    assert_eq!(at_140.cleared_margin_if_within, [217, 0, 0, 0]);

    // At budget 150 -> squared margin 2917.
    let at_150 = verify_octree_fortin_budget(OctreeFortinBudgetParams {
        r_num: 10,
        r_den: 1,
        a_num: 4,
        a_den: 1,
        budget_num: OCTREE_FORTIN_CANONICAL_CAP,
        budget_den: 1,
    })
    .expect("budget 150 valid");
    assert!(at_150.within_budget_le);
    assert!(at_150.within_budget_lt);
    assert_eq!(at_150.cleared_margin_if_within, [2_917, 0, 0, 0]);

    // Exact equality witness: r = 13, a = 3, B = 147 ->
    // 536 * 9 + 67 * 14^2 = 4824 + 13132 = 17956 = (147 - 13)^2 = 134^2.
    let exact_eq = verify_octree_fortin_budget(OctreeFortinBudgetParams {
        r_num: 13,
        r_den: 1,
        a_num: 3,
        a_den: 1,
        budget_num: 147,
        budget_den: 1,
    })
    .expect("exact equality witness valid");
    assert!(exact_eq.within_budget_le);
    assert!(!exact_eq.within_budget_lt);
    assert!(exact_eq.within_canonical_150);
    assert!(!exact_eq.within_tightened_140);
    assert_eq!(exact_eq.cleared_lhs, [17_956, 0, 0, 0]);
    assert_eq!(exact_eq.cleared_rhs, [17_956, 0, 0, 0]);
    assert_eq!(exact_eq.cleared_margin_if_within, [0; 4]);

    // All-fractional Fortin equality (B = 104/7) and strict rejection (B = 103/7) at r = 1/2,
    // a = 9/28, ensuring every non-unit denominator participates in cleared scaling:
    // cleared_lhs = 536 * 126^2 + 67 * 588^2 = 31_674_384;
    // at B = 104/7: cleared_rhs = 5628^2 = 31_674_384;
    // at B = 103/7: cleared_rhs = 5572^2 = 31_047_184.
    let frac_eq = verify_octree_fortin_budget(OctreeFortinBudgetParams {
        r_num: 1,
        r_den: 2,
        a_num: 9,
        a_den: 28,
        budget_num: 104,
        budget_den: 7,
    })
    .expect("fractional Fortin equality valid");
    assert!(frac_eq.within_budget_le);
    assert!(!frac_eq.within_budget_lt);
    assert_eq!(frac_eq.cleared_lhs, [31_674_384, 0, 0, 0]);
    assert_eq!(frac_eq.cleared_rhs, [31_674_384, 0, 0, 0]);
    assert_eq!(frac_eq.cleared_margin_if_within, [0; 4]);

    let frac_below = verify_octree_fortin_budget(OctreeFortinBudgetParams {
        r_num: 1,
        r_den: 2,
        a_num: 9,
        a_den: 28,
        budget_num: 103,
        budget_den: 7,
    })
    .expect("fractional Fortin below valid");
    assert!(!frac_below.within_budget_le);
    assert!(!frac_below.within_budget_lt);
    assert_eq!(frac_below.cleared_lhs, [31_674_384, 0, 0, 0]);
    assert_eq!(frac_below.cleared_rhs, [31_047_184, 0, 0, 0]);
    assert_eq!(frac_below.cleared_margin_if_within, [0; 4]);

    // Check r > B fails cleanly (does not falsely accept via negative (B - r)^2).
    let r_exceeds = verify_octree_fortin_budget(OctreeFortinBudgetParams {
        r_num: 200,
        r_den: 1,
        a_num: 0,
        a_den: 1,
        budget_num: 150,
        budget_den: 1,
    })
    .expect("r > B valid domain");
    assert!(!r_exceeds.within_budget_le);
    assert!(!r_exceeds.within_budget_lt);
    assert!(!r_exceeds.within_canonical_150);
    assert!(!r_exceeds.within_tightened_140);
    assert_eq!(r_exceeds.cleared_rhs, [0; 4]);
    assert_eq!(r_exceeds.cleared_margin_if_within, [0; 4]);

    // Full-cap stress test to verify U256 arithmetic does not overflow at MAX_OCTREE_FORTIN_PARAM.
    let max_cap = verify_octree_fortin_budget(OctreeFortinBudgetParams {
        r_num: MAX_OCTREE_FORTIN_PARAM,
        r_den: MAX_OCTREE_FORTIN_PARAM,
        a_num: MAX_OCTREE_FORTIN_PARAM,
        a_den: MAX_OCTREE_FORTIN_PARAM,
        budget_num: MAX_OCTREE_FORTIN_PARAM,
        budget_den: MAX_OCTREE_FORTIN_PARAM,
    })
    .expect("max cap must not overflow U256");
    assert!(!max_cap.within_budget_le);
}

#[test]
fn exact_base_radii_contraction_recipe_and_boundary_rejections() {
    // Constructive recipe witness: B = 2, M2 = 3, CY = 1, CN = 2, r_max = 1/2 ->
    // r = min(1/4, 1/12) = 1/12;
    // lam = min(1/2, 3*(1/12)/(8*2*(1 + 2/12)), 1/(4*2*2)) = min(1/2, 3/224, 1/16) = 3/224.
    let ok = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: 2,
        b_den: 1,
        m2_num: 3,
        m2_den: 1,
        cy_num: 1,
        cy_den: 1,
        cn_num: 2,
        cn_den: 1,
        r_max_num: 1,
        r_max_den: 2,
        r_num: 1,
        r_den: 12,
        lambda_num: 3,
        lambda_den: 224,
    })
    .expect("recipe witness valid");
    assert!(ok.r_within_rmax);
    assert!(ok.sufficient_recipe_satisfied);
    assert!(ok.direct_radii_polynomial_negative);
    assert!(ok.direct_derivative_contraction);
    assert!(ok.contraction_certified);

    // If r > r_max, even if the algebraic polynomial is negative, contraction_certified must be false.
    let outside_rmax = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: 1,
        b_den: 10,
        m2_num: 1,
        m2_den: 10,
        cy_num: 1,
        cy_den: 10,
        cn_num: 1,
        cn_den: 10,
        r_max_num: 1,
        r_max_den: 10,
        r_num: 1,
        r_den: 5,
        lambda_num: 1,
        lambda_den: 100,
    })
    .expect("r > r_max valid domain");
    assert!(!outside_rmax.r_within_rmax);
    assert!(outside_rmax.direct_radii_polynomial_negative);
    assert!(outside_rmax.direct_derivative_contraction);
    assert!(!outside_rmax.contraction_certified);

    // Exact radii-polynomial zero while r <= r_max and B C_N lam + B M_2 r = 3/4 < 1:
    // B = M2 = CY = CN = r_max = 1, r = 1/2, lam = 1/4 ->
    // 1*(1/4) + (1/4 - 1)*(1/2) + (1/2)*(1/4) = 1/4 - 3/8 + 1/8 = 0.
    let at_poly_zero = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: 1,
        b_den: 1,
        m2_num: 1,
        m2_den: 1,
        cy_num: 1,
        cy_den: 1,
        cn_num: 1,
        cn_den: 1,
        r_max_num: 1,
        r_max_den: 1,
        r_num: 1,
        r_den: 2,
        lambda_num: 1,
        lambda_den: 4,
    })
    .expect("poly zero boundary valid");
    assert!(at_poly_zero.r_within_rmax);
    assert!(at_poly_zero.direct_derivative_contraction);
    assert!(!at_poly_zero.direct_radii_polynomial_negative);
    assert_eq!(at_poly_zero.poly_pos_lhs, at_poly_zero.poly_neg_rhs);
    assert!(!at_poly_zero.contraction_certified);

    // All-fractional radii-polynomial equality with non-unit denominators on every parameter:
    // B = 3/2, M_2 = 4/5, C_Y = 6/11, C_N = 5/3, r_max = 4/13, r = 2/7, lam = 319/2065 ->
    // poly_pos_lhs == poly_neg_rhs == 19_080_600 and derivative bound = 3011/4130 < 1.
    let frac_poly_eq = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: 3,
        b_den: 2,
        m2_num: 4,
        m2_den: 5,
        cy_num: 6,
        cy_den: 11,
        cn_num: 5,
        cn_den: 3,
        r_max_num: 4,
        r_max_den: 13,
        r_num: 2,
        r_den: 7,
        lambda_num: 319,
        lambda_den: 2_065,
    })
    .expect("fractional radii equality valid");
    assert!(frac_poly_eq.r_within_rmax);
    assert!(frac_poly_eq.direct_derivative_contraction);
    assert!(!frac_poly_eq.direct_radii_polynomial_negative);
    assert!(!frac_poly_eq.contraction_certified);
    assert_eq!(frac_poly_eq.poly_pos_lhs, [19_080_600, 0, 0, 0, 0, 0, 0, 0]);
    assert_eq!(frac_poly_eq.poly_neg_rhs, [19_080_600, 0, 0, 0, 0, 0, 0, 0]);

    // Stepping lam down by 1/2065 (`318/2065`) makes the polynomial strictly negative.
    let frac_poly_strict = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: 3,
        b_den: 2,
        m2_num: 4,
        m2_den: 5,
        cy_num: 6,
        cy_den: 11,
        cn_num: 5,
        cn_den: 3,
        r_max_num: 4,
        r_max_den: 13,
        r_num: 2,
        r_den: 7,
        lambda_num: 318,
        lambda_den: 2_065,
    })
    .expect("fractional radii strict valid");
    assert!(frac_poly_strict.r_within_rmax);
    assert!(frac_poly_strict.direct_derivative_contraction);
    assert!(frac_poly_strict.direct_radii_polynomial_negative);
    assert!(frac_poly_strict.contraction_certified);

    // Exact boundary B C_N lam + B M_2 r == 1 must fail strict contraction.
    let at_deriv_one = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: 1,
        b_den: 1,
        m2_num: 1,
        m2_den: 1,
        cy_num: 1,
        cy_den: 100,
        cn_num: 1,
        cn_den: 1,
        r_max_num: 1,
        r_max_den: 1,
        r_num: 1,
        r_den: 2,
        lambda_num: 1,
        lambda_den: 2,
    })
    .expect("boundary valid");
    assert!(!at_deriv_one.direct_derivative_contraction);
    assert!(!at_deriv_one.contraction_certified);

    // Isolated lambda_within_half flip: B = M_2 = r_max = 1, C_Y = C_N = 1/100, r = 1/4.
    // At lam = 1/2 all five recipe flags pass; at lam = 51/100 ONLY lambda_within_half (and
    // sufficient_recipe_satisfied) flip false while contraction_certified remains true.
    let lam_half = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: 1,
        b_den: 1,
        m2_num: 1,
        m2_den: 1,
        cy_num: 1,
        cy_den: 100,
        cn_num: 1,
        cn_den: 100,
        r_max_num: 1,
        r_max_den: 1,
        r_num: 1,
        r_den: 4,
        lambda_num: 1,
        lambda_den: 2,
    })
    .expect("lam = 1/2 valid");
    assert!(lam_half.r_within_half_rmax);
    assert!(lam_half.r_within_quadratic_cap);
    assert!(lam_half.lambda_within_half);
    assert!(lam_half.lambda_within_linear_cap);
    assert!(lam_half.lambda_within_residual_cap);
    assert!(lam_half.sufficient_recipe_satisfied);
    assert!(lam_half.contraction_certified);

    let lam_above_half = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: 1,
        b_den: 1,
        m2_num: 1,
        m2_den: 1,
        cy_num: 1,
        cy_den: 100,
        cn_num: 1,
        cn_den: 100,
        r_max_num: 1,
        r_max_den: 1,
        r_num: 1,
        r_den: 4,
        lambda_num: 51,
        lambda_den: 100,
    })
    .expect("lam = 51/100 valid");
    assert!(lam_above_half.r_within_half_rmax);
    assert!(lam_above_half.r_within_quadratic_cap);
    assert!(!lam_above_half.lambda_within_half);
    assert!(lam_above_half.lambda_within_linear_cap);
    assert!(lam_above_half.lambda_within_residual_cap);
    assert!(!lam_above_half.sufficient_recipe_satisfied);
    assert!(lam_above_half.contraction_certified);

    // Full-cap product has more than 448 bits.
    let max_radii = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        b_num: MAX_RADII_PARAM,
        b_den: MAX_RADII_PARAM,
        m2_num: MAX_RADII_PARAM,
        m2_den: MAX_RADII_PARAM,
        cy_num: MAX_RADII_PARAM,
        cy_den: MAX_RADII_PARAM,
        cn_num: MAX_RADII_PARAM,
        cn_den: MAX_RADII_PARAM,
        r_max_num: MAX_RADII_SCALE_PARAM,
        r_max_den: MAX_RADII_SCALE_PARAM,
        r_num: MAX_RADII_SCALE_PARAM,
        r_den: MAX_RADII_SCALE_PARAM,
        lambda_num: MAX_RADII_SCALE_PARAM,
        lambda_den: MAX_RADII_SCALE_PARAM,
    })
    .expect("max radii caps must not overflow U512");
    assert_ne!(max_radii.poly_pos_lhs[7], 0);
    assert!(!max_radii.contraction_certified);
}

#[test]
fn shock_radii_accepts_a_recipe_with_lambda_below_the_u64_rational_range() {
    // Use the published M_2 with illustrative inverse and perturbation bounds.
    let params = ExactBaseRadiiParams {
        b_num: 1 << 24,
        b_den: 1,
        m2_num: 135_405,
        m2_den: 1,
        cy_num: 1 << 17,
        cy_den: 1,
        cn_num: 1 << 23,
        cn_den: 1,
        r_max_num: 1,
        r_max_den: 1 << 42,
        r_num: 1,
        r_den: 1 << 43,
        lambda_num: 1,
        lambda_den: 1 << 88,
    };
    let audit = verify_exact_base_radii_contraction(params).unwrap();
    assert!(audit.sufficient_recipe_satisfied);
    assert!(audit.contraction_certified);
    assert_eq!(
        verify_exact_base_radii_contraction(ExactBaseRadiiParams {
            lambda_den: MAX_RADII_SCALE_PARAM + 1,
            ..params
        }),
        Err(BoxCoercivityStarFastStepError::Domain)
    );
    assert_eq!(
        verify_exact_base_radii_contraction(ExactBaseRadiiParams {
            b_num: MAX_RADII_PARAM + 1,
            ..params
        }),
        Err(BoxCoercivityStarFastStepError::Domain)
    );
}

#[test]
fn shock_radii_preserves_strictness_at_a_wide_rational_boundary() {
    // With B = C_Y = C_N = 1 and M_2 = 2, the polynomial vanishes at
    // lambda = r(1-r)/(1+r). Move one numerator unit to either side.
    let r_den = 1_u128 << 45;
    let params = ExactBaseRadiiParams {
        b_num: 1,
        b_den: 1,
        m2_num: 2,
        m2_den: 1,
        cy_num: 1,
        cy_den: 1,
        cn_num: 1,
        cn_den: 1,
        r_max_num: 1,
        r_max_den: 1,
        r_num: 1,
        r_den,
        lambda_num: r_den - 1,
        lambda_den: r_den * (r_den + 1),
    };
    let below = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        lambda_num: params.lambda_num - 1,
        ..params
    })
    .unwrap();
    let at = verify_exact_base_radii_contraction(params).unwrap();
    let above = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
        lambda_num: params.lambda_num + 1,
        ..params
    })
    .unwrap();
    assert!(below.contraction_certified);
    assert_eq!(at.poly_pos_lhs, at.poly_neg_rhs);
    assert!(at.direct_derivative_contraction);
    assert!(!at.contraction_certified);
    assert!(!above.contraction_certified);
}

#[test]
fn domain_rejections_enforced() {
    assert_eq!(
        verify_box_coercivity_pruning(BoxCoercivityPruningParams {
            r_num: 10,
            r_den: 1,
            m_lo_num: 1,
            m_lo_den: 1,
            m_hi_num: 2,
            m_hi_den: 1,
            l_hi_num: 5,
            l_hi_den: 1,
        }),
        Err(BoxCoercivityStarFastStepError::Domain)
    );
    assert_eq!(
        verify_box_coercivity_pruning(BoxCoercivityPruningParams {
            r_num: MAX_BOX_PRUNING_PARAM + 1,
            r_den: 1,
            m_lo_num: 2,
            m_lo_den: 1,
            m_hi_num: 3,
            m_hi_den: 1,
            l_hi_num: 5,
            l_hi_den: 1,
        }),
        Err(BoxCoercivityStarFastStepError::Domain)
    );
    assert_eq!(
        verify_octree_fortin_budget(OctreeFortinBudgetParams {
            r_num: 10,
            r_den: 0,
            a_num: 4,
            a_den: 1,
            budget_num: 150,
            budget_den: 1,
        }),
        Err(BoxCoercivityStarFastStepError::Domain)
    );
    assert_eq!(
        verify_exact_base_radii_contraction(ExactBaseRadiiParams {
            b_num: 0,
            b_den: 1,
            m2_num: 1,
            m2_den: 1,
            cy_num: 1,
            cy_den: 1,
            cn_num: 1,
            cn_den: 1,
            r_max_num: 1,
            r_max_den: 1,
            r_num: 1,
            r_den: 2,
            lambda_num: 1,
            lambda_den: 10,
        }),
        Err(BoxCoercivityStarFastStepError::Domain)
    );
}

proptest! {
    #[test]
    fn majority_cubic_dominates_2m3_on_m_in_open_1_2(
        r_num in 1_u64..100_000,
        r_den in 1_u64..10_000,
        m_den in 2_u64..5_000,
        frac in 1_u64..5_000,
    ) {
        // Construct m_hi strictly in (1, 2): m_hi = (m_den + offset) / m_den with 1 <= offset < m_den.
        let offset = 1 + (frac % (m_den - 1));
        let m_hi_num = m_den + offset;
        let audit = verify_box_coercivity_pruning(BoxCoercivityPruningParams {
            r_num,
            r_den,
            m_lo_num: m_hi_num,
            m_lo_den: m_den,
            m_hi_num,
            m_hi_den: m_den,
            l_hi_num: 10,
            l_hi_den: 1,
        }).expect("valid params");
        // On 1 < M < 2, (7/4) M^3 + (1/2) M^2 + (1/4) M - 1/2 > 2 M^3, so whenever 2 M^3 > r
        // certifies M < m_hi, the 4-sign majority cubic must also certify it.
        if audit.m_hi_certified_2m3 {
            prop_assert!(audit.m_hi_certified_majority);
        }
    }

    #[test]
    fn radii_recipe_always_implies_strict_contraction(
        b_num in 1_u64..100,
        b_den in 1_u64..100,
        m2_num in 1_u64..100,
        m2_den in 1_u64..100,
        cy_num in 1_u64..100,
        cy_den in 1_u64..100,
        cn_num in 1_u64..100,
        cn_den in 1_u64..100,
        r_max_num in 1_u128..100,
        r_max_den in 1_u128..100,
        r_num in 1_u128..100,
        r_den in 1_u128..10_000,
        lambda_num in 1_u128..100,
        lambda_den in 1_u128..100_000,
    ) {
        let audit = verify_exact_base_radii_contraction(ExactBaseRadiiParams {
            b_num,
            b_den,
            m2_num,
            m2_den,
            cy_num,
            cy_den,
            cn_num,
            cn_den,
            r_max_num,
            r_max_den,
            r_num,
            r_den,
            lambda_num,
            lambda_den,
        }).expect("valid radii params");
        if audit.sufficient_recipe_satisfied {
            prop_assert!(audit.r_within_rmax);
            prop_assert!(audit.direct_radii_polynomial_negative);
            prop_assert!(audit.direct_derivative_contraction);
            prop_assert!(audit.contraction_certified);
        }
    }

    #[test]
    fn fortin_tightened_140_implies_canonical_150(
        r_num in 0_u64..200_000,
        r_den in 1_u64..2_000,
        a_num in 0_u64..200_000,
        a_den in 1_u64..2_000,
    ) {
        let audit = verify_octree_fortin_budget(OctreeFortinBudgetParams {
            r_num,
            r_den,
            a_num,
            a_den,
            budget_num: OCTREE_FORTIN_TIGHTENED_CAP,
            budget_den: 1,
        }).expect("valid fortin params");
        prop_assert_eq!(audit.within_budget_le, audit.within_tightened_140);
        if audit.within_tightened_140 {
            prop_assert!(audit.within_canonical_150);
        }
    }
}
