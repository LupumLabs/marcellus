use proptest::prelude::*;

use super::*;

#[test]
fn two_temp_sonic_threshold_nonconnection_and_4to1_resonance_sign_change() {
    // Exact sonic root s = 19/15.
    let sonic = verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
        s_num: 19,
        s_den: 15,
        a_num: 1,
        a_den: 1,
    })
    .expect("s = 19/15");
    assert_eq!(sonic.sonic_regime, DownstreamSonicRegime::ExactSonic);
    assert!(sonic.zero_equilibration_nonconnection_positive);
    assert_eq!(sonic.resonance_4to1_sign, ResonanceSign::Positive);

    // Strictly subcritical point s = 379997 / 300000 just below 19/15.
    let subcrit = verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
        s_num: 379_997,
        s_den: 300_000,
        a_num: 1,
        a_den: 1,
    })
    .expect("s = 379997/300000");
    assert_eq!(subcrit.sonic_regime, DownstreamSonicRegime::Subcritical);
    assert!(subcrit.zero_equilibration_nonconnection_positive);

    // Supercritical point s = 4/3 > 19/15.
    let supercrit = verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
        s_num: 4,
        s_den: 3,
        a_num: 1,
        a_den: 1,
    })
    .expect("s = 4/3");
    assert_eq!(supercrit.sonic_regime, DownstreamSonicRegime::Supercritical);
    assert!(supercrit.zero_equilibration_nonconnection_positive);

    // Exact 4:1 downstream resonance sign change across B_* at s = 11/10:
    //   C(11/10, 99/100)  =  285561 / 585640000 > 0
    //   C(11/10, 101/100) = -544653 / 1171280000 < 0.
    let res_pos = verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
        s_num: 11,
        s_den: 10,
        a_num: 99,
        a_den: 100,
    })
    .expect("C(11/10, 99/100)");
    assert_eq!(res_pos.sonic_regime, DownstreamSonicRegime::Subcritical);
    assert_eq!(res_pos.resonance_4to1_sign, ResonanceSign::Positive);

    let res_neg = verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
        s_num: 11,
        s_den: 10,
        a_num: 101,
        a_den: 100,
    })
    .expect("C(11/10, 101/100)");
    assert_eq!(res_neg.sonic_regime, DownstreamSonicRegime::Subcritical);
    assert_eq!(res_neg.resonance_4to1_sign, ResonanceSign::Negative);

    // Exact zero-discriminant point s = 331/295, A = 1026/425 exercises ResonanceSign::Zero.
    let res_zero = verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
        s_num: 331,
        s_den: 295,
        a_num: 1_026,
        a_den: 425,
    })
    .expect("C(331/295, 1026/425)");
    assert_eq!(res_zero.sonic_regime, DownstreamSonicRegime::Subcritical);
    assert_eq!(res_zero.resonance_4to1_sign, ResonanceSign::Zero);
    assert_eq!(res_zero.resonance_term1, res_zero.resonance_term2_mag);

    // Domain rejects s <= 1 and A = 0.
    assert_eq!(
        verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
            s_num: 1,
            s_den: 1,
            a_num: 1,
            a_den: 1,
        }),
        Err(CornerConeSubshockBoxError::Domain)
    );
    assert_eq!(
        verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
            s_num: 2,
            s_den: 1,
            a_num: 0,
            a_den: 1,
        }),
        Err(CornerConeSubshockBoxError::Domain)
    );
}

#[test]
fn isothermal_subshock_necessary_conditions_and_log_bracket_checks() {
    // Necessary-condition fixture (not an exact transcendental jump-law root:
    // (q(u_R) - q(u_L)) / T_j = 39/125 = 0.312 while ln(15/11) ~= 0.310155, yet it satisfies
    // sonic straddling, positive ion temperatures, and the coarse rational logarithm bracket).
    let bracket_ok = audit_isothermal_subshock_necessary_conditions(IsothermalSubshockParams {
        s_num: 2,
        s_den: 1,
        tj_num: 1,
        tj_den: 10,
        u_r_num: 66,
        u_l_num: 90,
        u_den: 100,
    })
    .expect("necessary-condition fixture straddling u_{s,+}");
    assert!(bracket_ok.straddles_upper_sonic_root);
    assert!(bracket_ok.ion_temperatures_positive);
    assert!(bracket_ok.heat_flux_jump_strictly_positive);
    assert!(bracket_ok.jump_within_rational_log_bracket);

    // Pair with both velocities supersonic (u_R = 80/100 > u_{s,+}) does not straddle u_{s,+}.
    let both_supersonic =
        audit_isothermal_subshock_necessary_conditions(IsothermalSubshockParams {
            s_num: 2,
            s_den: 1,
            tj_num: 1,
            tj_den: 10,
            u_r_num: 80,
            u_l_num: 90,
            u_den: 100,
        })
        .expect("both supersonic");
    assert!(!both_supersonic.straddles_upper_sonic_root);
    assert!(!both_supersonic.heat_flux_jump_strictly_positive);
    assert!(!both_supersonic.jump_within_rational_log_bracket);
}

#[test]
fn corner_3d_two_sided_envelope_and_power_law_cone_counterexample() {
    // Hierarchical uniform cone: a = 1/16, b = 1/4, c = 1/2 (a = b^2, b = c^2).
    let uniform = verify_corner_3d_inf_sup_envelope(Corner3dEnvelopeParams {
        a_num: 1,
        a_den: 16,
        b_num: 1,
        b_den: 4,
        c_num: 1,
        c_den: 2,
        target_num: 1,
        target_den: 139,
    })
    .expect("hierarchical uniform corner");
    assert_eq!(uniform.active_branch, Corner3dEnvelopeBranch::Uniform);
    assert!(uniform.cross_term_cancelled);
    assert!(uniform.guaranteed_above_target);
    assert!(!uniform.refuted_below_target);

    // Same corner tested against unreachable target 7 > 20/3 is refuted.
    let refuted = verify_corner_3d_inf_sup_envelope(Corner3dEnvelopeParams {
        a_num: 1,
        a_den: 16,
        b_num: 1,
        b_den: 4,
        c_num: 1,
        c_den: 2,
        target_num: 7,
        target_den: 1,
    })
    .expect("refuted target");
    assert!(!refuted.guaranteed_above_target);
    assert!(refuted.refuted_below_target);

    // PairAB branch: (1/16, 1/8, 1/2) has b^2/a = 1/4 and c^2/b = 2, so min^2 = 1/4.
    let pair_ab_ok = verify_corner_3d_inf_sup_envelope(Corner3dEnvelopeParams {
        a_num: 1,
        a_den: 16,
        b_num: 1,
        b_den: 8,
        c_num: 1,
        c_den: 2,
        target_num: 1,
        target_den: 278,
    })
    .expect("PairAB at exact lower-bound threshold 1/278");
    assert_eq!(pair_ab_ok.active_branch, Corner3dEnvelopeBranch::PairAB);
    assert_eq!(
        pair_ab_ok.min_branch_sq_num * 4,
        pair_ab_ok.min_branch_sq_den
    );
    assert!(pair_ab_ok.guaranteed_above_target);
    assert!(!pair_ab_ok.refuted_below_target);

    let pair_ab_above = verify_corner_3d_inf_sup_envelope(Corner3dEnvelopeParams {
        a_num: 1,
        a_den: 16,
        b_num: 1,
        b_den: 8,
        c_num: 1,
        c_den: 2,
        target_num: 1,
        target_den: 277,
    })
    .expect("PairAB just above 1/278");
    assert_eq!(pair_ab_above.active_branch, Corner3dEnvelopeBranch::PairAB);
    assert!(!pair_ab_above.guaranteed_above_target);
    assert!(!pair_ab_above.refuted_below_target);

    // PairBC branch: (1/64, 1/4, 1/4) has b^2/a = 4 and c^2/b = 1/4, so min^2 = 1/4.
    let pair_bc_ok = verify_corner_3d_inf_sup_envelope(Corner3dEnvelopeParams {
        a_num: 1,
        a_den: 64,
        b_num: 1,
        b_den: 4,
        c_num: 1,
        c_den: 4,
        target_num: 1,
        target_den: 278,
    })
    .expect("PairBC at exact lower-bound threshold 1/278");
    assert_eq!(pair_bc_ok.active_branch, Corner3dEnvelopeBranch::PairBC);
    assert_eq!(
        pair_bc_ok.min_branch_sq_num * 4,
        pair_bc_ok.min_branch_sq_den
    );
    assert!(pair_bc_ok.guaranteed_above_target);
    assert!(!pair_bc_ok.refuted_below_target);

    let pair_bc_above = verify_corner_3d_inf_sup_envelope(Corner3dEnvelopeParams {
        a_num: 1,
        a_den: 64,
        b_num: 1,
        b_den: 4,
        c_num: 1,
        c_den: 4,
        target_num: 1,
        target_den: 277,
    })
    .expect("PairBC just above 1/278");
    assert_eq!(pair_bc_above.active_branch, Corner3dEnvelopeBranch::PairBC);
    assert!(!pair_bc_above.guaranteed_above_target);
    assert!(!pair_bc_above.refuted_below_target);

    // Power-law cone: (1, 2, 4) is exact boundary of uniform stability cone (Gamma = 0).
    let cone_ok = verify_corner_3d_power_law_cone(Corner3dPowerLawConeParams {
        p1_num: 1,
        p1_den: 1,
        p2_num: 2,
        p2_den: 1,
        p3_num: 4,
        p3_den: 1,
    })
    .expect("(1, 2, 4)");
    assert!(cone_ok.in_uniform_cone);
    assert_eq!(cone_ok.collapse_branch, CollapseExponentBranch::UniformZero);
    assert_eq!(cone_ok.gamma_num, 0);
    assert!(!cone_ok.multiplicative_compounding_strictly_larger);

    // Double violation (1, 1, 1) refutes multiplicative compounding:
    // true two-sided collapse exponent is Gamma = 1/2, NOT (1/2 + 1/2 = 1).
    let double_viol = verify_corner_3d_power_law_cone(Corner3dPowerLawConeParams {
        p1_num: 1,
        p1_den: 1,
        p2_num: 1,
        p2_den: 1,
        p3_num: 1,
        p3_den: 1,
    })
    .expect("(1, 1, 1)");
    assert!(!double_viol.in_uniform_cone);
    assert!(double_viol.multiplicative_compounding_strictly_larger);
    assert_eq!(double_viol.gamma_num * 2, double_viol.gamma_den);

    // Pair23 dominance: (1, 2, 3) -> p1 - p2/2 = 0, p2 - p3/2 = 1/2.
    let pair23 = verify_corner_3d_power_law_cone(Corner3dPowerLawConeParams {
        p1_num: 1,
        p1_den: 1,
        p2_num: 2,
        p2_den: 1,
        p3_num: 3,
        p3_den: 1,
    })
    .expect("(1, 2, 3)");
    assert_eq!(pair23.collapse_branch, CollapseExponentBranch::Pair23);
    assert_eq!(pair23.gamma_num * 2, pair23.gamma_den);
}

#[test]
fn conducting_box_135_16_floor_and_tightened_sublevel_pruning() {
    // Best-known upper bound r = 10521/1000 certifies 1.211 < M < 2.1 and L < 6.951 (< 10.521).
    let audit = verify_conducting_box_sublevel_pruning(ConductingBoxSublevelParams {
        r_num: 10_521,
        r_den: 1_000,
        m_lo_num: 1_211,
        m_lo_den: 1_000,
        m_hi_num: 21,
        m_hi_den: 10,
        l_hi_num: 6_951,
        l_hi_den: 1_000,
    })
    .expect("r = 10521/1000 tightened box");
    assert!(!audit.sublevel_empty_below_135_16);
    assert!(audit.m_lo_certified);
    assert!(audit.m_hi_certified);
    assert!(audit.l_hi_certified);
    assert!(audit.strictly_tighter_than_naive_l_bound);

    // Too-aggressive lower bound m_lo = 149/100 at r = 10521/1000 is not certified.
    let uncertified = verify_conducting_box_sublevel_pruning(ConductingBoxSublevelParams {
        r_num: 10_521,
        r_den: 1_000,
        m_lo_num: 149,
        m_lo_den: 100,
        m_hi_num: 21,
        m_hi_den: 10,
        l_hi_num: 6_951,
        l_hi_den: 1_000,
    })
    .expect("too-tight m_lo");
    assert!(!uncertified.m_lo_certified);
    assert!(uncertified.m_hi_certified);
    assert!(!uncertified.l_hi_certified);

    // Below analytical coercivity floor 135/16 = 8.4375, sublevel is unconditionally empty.
    let below = verify_conducting_box_sublevel_pruning(ConductingBoxSublevelParams {
        r_num: 134,
        r_den: 16,
        m_lo_num: 149,
        m_lo_den: 100,
        m_hi_num: 151,
        m_hi_den: 100,
        l_hi_num: 10,
        l_hi_den: 1,
    })
    .expect("below 135/16");
    assert!(below.sublevel_empty_below_135_16);
    assert!(below.m_lo_certified);
    assert!(below.m_hi_certified);

    // At the exact analytical floor r = 135/16, strict inequality r < 135/16 is false (not empty).
    let exact_floor = verify_conducting_box_sublevel_pruning(ConductingBoxSublevelParams {
        r_num: 135,
        r_den: 16,
        m_lo_num: 149,
        m_lo_den: 100,
        m_hi_num: 151,
        m_hi_den: 100,
        l_hi_num: 5,
        l_hi_den: 1,
    })
    .expect("exact floor 135/16");
    assert!(!exact_floor.sublevel_empty_below_135_16);
    assert!(exact_floor.m_lo_certified);
    assert!(exact_floor.m_hi_certified);

    // Domain rejects m_lo >= 3/2 or m_hi <= 3/2.
    assert_eq!(
        verify_conducting_box_sublevel_pruning(ConductingBoxSublevelParams {
            r_num: 10,
            r_den: 1,
            m_lo_num: 3,
            m_lo_den: 2,
            m_hi_num: 2,
            m_hi_den: 1,
            l_hi_num: 10,
            l_hi_den: 1,
        }),
        Err(CornerConeSubshockBoxError::Domain)
    );
}

proptest! {
    #[test]
    fn prop_two_temp_zero_equilibration_always_positive_for_s_gt_1(
        s_den in 1u64..10_000,
        s_extra in 1u64..10_000,
        a_num in 1u64..10_000,
        a_den in 1u64..10_000,
    ) {
        let audit = verify_two_temp_sonic_and_resonance(TwoTempSonicResonanceParams {
            s_num: s_den + s_extra,
            s_den,
            a_num,
            a_den,
        }).unwrap();
        prop_assert!(audit.zero_equilibration_nonconnection_positive);
    }

    #[test]
    fn prop_corner_3d_envelope_mutually_exclusive_verdicts(
        a_num in 1u64..100,
        b_step in 0u64..100,
        c_step in 0u64..100,
        den_extra in 0u64..200,
        target_num in 1u64..1_000,
        target_den in 1u64..1_000,
    ) {
        let b_num = a_num + b_step;
        let c_num = b_num + c_step;
        let den = 2 * c_num + den_extra;
        let audit = verify_corner_3d_inf_sup_envelope(Corner3dEnvelopeParams {
            a_num,
            a_den: den,
            b_num,
            b_den: den,
            c_num,
            c_den: den,
            target_num,
            target_den,
        }).unwrap();
        prop_assert!(audit.cross_term_cancelled);
        prop_assert!(!(audit.guaranteed_above_target && audit.refuted_below_target));
    }

    #[test]
    fn prop_corner_3d_cone_iff_gamma_zero(
        p1 in 1u64..500,
        d2 in 0u64..500,
        d3 in 0u64..500,
        den in 1u64..100,
    ) {
        let p2 = p1 + d2;
        let p3 = p2 + d3;
        let audit = verify_corner_3d_power_law_cone(Corner3dPowerLawConeParams {
            p1_num: p1,
            p1_den: den,
            p2_num: p2,
            p2_den: den,
            p3_num: p3,
            p3_den: den,
        }).unwrap();
        prop_assert_eq!(audit.in_uniform_cone, audit.gamma_num == 0);
        prop_assert_eq!(
            audit.in_uniform_cone,
            audit.collapse_branch == CollapseExponentBranch::UniformZero
        );
    }

    #[test]
    fn prop_conducting_box_below_135_16_always_prunes(
        r_den in 16u64..1_000,
        r_frac in 1u64..1_000,
        m_lo_num in 101u64..150,
        m_hi_num in 151u64..400,
    ) {
        let max_r_num = (135 * r_den - 1) / 16;
        let r_num = 1 + (r_frac % max_r_num);
        let audit = verify_conducting_box_sublevel_pruning(ConductingBoxSublevelParams {
            r_num,
            r_den,
            m_lo_num,
            m_lo_den: 100,
            m_hi_num,
            m_hi_den: 100,
            l_hi_num: 100,
            l_hi_den: 1,
        }).unwrap();
        prop_assert!(audit.sublevel_empty_below_135_16);
        prop_assert!(audit.m_lo_certified);
        prop_assert!(audit.m_hi_certified);
    }
}
