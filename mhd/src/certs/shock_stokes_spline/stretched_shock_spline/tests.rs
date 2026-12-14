use proptest::prelude::*;

use super::{
    CurvedRoofObstructionParams, EndpointRepairQuarticParams, ExactRatioU128,
    NoslipCornerParetoParams, ShockMaterialNorm, SinglePieceC2JetParams, SonicSecondGreenParams,
    SonicSecondGreenVerdict, StretchedShockSplineError, audit_stretched_block_transfer,
    classify_all_sonic_second_green_cutoff, verify_c2_flux_single_piece_jet_and_wall,
    verify_curved_roof_obstruction, verify_endpoint_c3_repair_regularity_bracket,
    verify_noslip_corner_and_envelope_pareto, verify_two_pattern_primal_ceiling_below_target,
};

fn ratio_eq(a: ExactRatioU128, num: u128, den: u128) -> bool {
    a.num * den == num * a.den
}

#[test]
fn curved_roof_obstruction_witnesses() {
    use StretchedShockSplineError::{Domain, MarginFailed};

    // exact benchmark: s = 633/500, z = 843/1000, a = 2^-28, lam = 2^20.
    let baseline_roof = CurvedRoofObstructionParams {
        s_num: 633,
        s_den: 500,
        z_num: 843,
        z_den: 1000,
        w_hi_num: 6,
        w_hi_den: 25,
        e_lo_num: 241,
        e_lo_den: 1000,
        q_inv: 6_000,
        a_neg_exp: 28,
        lam_pos_exp: 20,
    };
    let s1 = verify_curved_roof_obstruction(baseline_roof).expect("s=633/500 roof refutes");
    assert_eq!(s1.gap_num * 1000, s1.gap_den);
    assert!(s1.at_or_sharper_than_reference_s);

    // Too-large a (2^-16 => rise exceeds 1/1000) fails MarginFailed.
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            a_neg_exp: 16,
            ..baseline_roof
        }),
        Err(MarginFailed)
    );
    // Too-short lambda (2^15 => 32*6000 >= 2^15) fails MarginFailed.
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            lam_pos_exp: 15,
            ..baseline_roof
        }),
        Err(MarginFailed)
    );
    // Individual inequality boundaries: w_hi too low, e_lo too high, q_inv too small.
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            w_hi_num: 23,
            w_hi_den: 100,
            ..baseline_roof
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            e_lo_num: 25,
            e_lo_den: 100,
            ..baseline_roof
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            q_inv: 5_000,
            ..baseline_roof
        }),
        Err(MarginFailed)
    );
    // Slightly above benchmark s = 6331/5000 < 19/15 passes with at_or_sharper_than_reference_s = false.
    let s_above = verify_curved_roof_obstruction(CurvedRoofObstructionParams {
        s_num: 6331,
        s_den: 5000,
        e_lo_num: 481,
        e_lo_den: 2000,
        ..baseline_roof
    })
    .expect("s=6331/5000 passes with adjusted e_lo");
    assert!(!s_above.at_or_sharper_than_reference_s);

    // sharper witness 4x closer to s_0: s = 631/500, z = 8443/10000, a = 2^-38, lam = 2^28.
    let sharp_roof = CurvedRoofObstructionParams {
        s_num: 631,
        s_den: 500,
        z_num: 8443,
        z_den: 10_000,
        w_hi_num: 603,
        w_hi_den: 2500,
        e_lo_num: 151,
        e_lo_den: 625,
        q_inv: 650_000,
        a_neg_exp: 38,
        lam_pos_exp: 28,
    };
    let s2 = verify_curved_roof_obstruction(sharp_roof).expect("s=631/500 roof refutes");
    assert_eq!(s2.gap_num * 2500, s2.gap_den);
    assert!(s2.at_or_sharper_than_reference_s);

    // Below s_0 (s = 63/50): u_+ = 213/252 = 0.845238..., m = 465/504 = 0.922619...,
    // so z = 85/100 lies strictly in (u_+, m) with m - z < 1/10, yet W_son(u_+) > e(m)
    // so no (w_hi < e_lo) ceiling passes.
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            s_num: 63,
            s_den: 50,
            z_num: 85,
            z_den: 100,
            w_hi_num: 242,
            w_hi_den: 1000,
            e_lo_num: 243,
            e_lo_den: 1000,
            q_inv: 10_000,
            a_neg_exp: 40,
            lam_pos_exp: 30,
        }),
        Err(MarginFailed)
    );
    // Out-of-band s <= 5/4, s >= 19/15, and e_lo <= w_hi fail Domain.
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            s_num: 5,
            s_den: 4,
            ..baseline_roof
        }),
        Err(Domain)
    );
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            s_num: 19,
            s_den: 15,
            ..baseline_roof
        }),
        Err(Domain)
    );
    assert_eq!(
        verify_curved_roof_obstruction(CurvedRoofObstructionParams {
            e_lo_num: 6,
            e_lo_den: 25,
            ..baseline_roof
        }),
        Err(Domain)
    );
}

#[test]
fn sonic_dichotomy_and_multi_mach_cutoffs() {
    use ShockMaterialNorm::{Canonical, WeakSpitzer};
    use SonicSecondGreenVerdict::{
        BelowSecondGreenCutoff, ExcludedBySecondGreen, SubNineFifthsSonicFailure,
    };
    use StretchedShockSplineError::Domain;

    // s = 3/2 in (19/15, 9/5) fails all-sonic second-Green exclusion inside collapse zone.
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 3,
            s_den: 2,
            a_num: 1,
            a_den: 50,
            lam_num: 1000,
            lam_den: 1,
            material: Canonical,
        }),
        Ok(SubNineFifthsSonicFailure)
    );
    // WeakSpitzer at s = 3/2: a = 1/30 (k = 1/12 < 9/98) fails C(J/2) <= 0, while a = 1/25
    // (67/25 <= 3, k = 1/10 > 9/98) yields C(J/2) > 0 with uniform_to_zero_blend == false!
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 3,
            s_den: 2,
            a_num: 1,
            a_den: 30,
            lam_num: 1000,
            lam_den: 1,
            material: WeakSpitzer,
        }),
        Ok(SubNineFifthsSonicFailure)
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 3,
            s_den: 2,
            a_num: 1,
            a_den: 25,
            lam_num: 1000,
            lam_den: 1,
            material: WeakSpitzer,
        }),
        Ok(ExcludedBySecondGreen {
            uniform_to_zero_blend: false,
        })
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 3,
            s_den: 2,
            a_num: 1,
            a_den: 25,
            lam_num: 1,
            lam_den: 100,
            material: WeakSpitzer,
        }),
        Ok(BelowSecondGreenCutoff {
            uniform_to_zero_blend: false,
        })
    );
    // Exact s = 9/5 boundary: C(J/2) = (a * A / 6) * J^2 > 0 for a > 0, but not uniform to a -> 0+.
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 9,
            s_den: 5,
            a_num: 1,
            a_den: 50,
            lam_num: 100,
            lam_den: 1,
            material: Canonical,
        }),
        Ok(ExcludedBySecondGreen {
            uniform_to_zero_blend: false,
        })
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 9,
            s_den: 5,
            a_num: 1,
            a_den: 50,
            lam_num: 1,
            lam_den: 100,
            material: Canonical,
        }),
        Ok(BelowSecondGreenCutoff {
            uniform_to_zero_blend: false,
        })
    );

    // Exact cutoff equality boundary: at s = 9/5, a = 1/16, Canonical, exact cutoff is 80/189.
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 9,
            s_den: 5,
            a_num: 1,
            a_den: 16,
            lam_num: 80,
            lam_den: 189,
            material: Canonical,
        }),
        Ok(BelowSecondGreenCutoff {
            uniform_to_zero_blend: false,
        })
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 9,
            s_den: 5,
            a_num: 1,
            a_den: 16,
            lam_num: 801,
            lam_den: 1890,
            material: Canonical,
        }),
        Ok(ExcludedBySecondGreen {
            uniform_to_zero_blend: false,
        })
    );

    // H1b: s = 6 canonical lambda = 1/72 excludes, lambda = 1/80 lies below cutoff.
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 6,
            s_den: 1,
            a_num: 1,
            a_den: 100,
            lam_num: 1,
            lam_den: 72,
            material: Canonical,
        }),
        Ok(ExcludedBySecondGreen {
            uniform_to_zero_blend: true,
        })
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 6,
            s_den: 1,
            a_num: 1,
            a_den: 1000,
            lam_num: 1,
            lam_den: 80,
            material: Canonical,
        }),
        Ok(BelowSecondGreenCutoff {
            uniform_to_zero_blend: true,
        })
    );

    // H1b: s = 6 weak Spitzer lambda = 2/7 excludes, lambda = 1/4 lies below cutoff.
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 6,
            s_den: 1,
            a_num: 1,
            a_den: 100,
            lam_num: 2,
            lam_den: 7,
            material: WeakSpitzer,
        }),
        Ok(ExcludedBySecondGreen {
            uniform_to_zero_blend: true,
        })
    );
    // Regression pair pinning the WeakSpitzer squared-comparison constant (33_075_000) at
    // fixed s = 6, a = 1/100: 2687/10000 lies below cutoff and 2688/10000 is excluded.
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 6,
            s_den: 1,
            a_num: 1,
            a_den: 100,
            lam_num: 2687,
            lam_den: 10000,
            material: WeakSpitzer,
        }),
        Ok(BelowSecondGreenCutoff {
            uniform_to_zero_blend: true,
        })
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 6,
            s_den: 1,
            a_num: 1,
            a_den: 100,
            lam_num: 2688,
            lam_den: 10000,
            material: WeakSpitzer,
        }),
        Ok(ExcludedBySecondGreen {
            uniform_to_zero_blend: true,
        })
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 6,
            s_den: 1,
            a_num: 1,
            a_den: 1000,
            lam_num: 1,
            lam_den: 4,
            material: WeakSpitzer,
        }),
        Ok(BelowSecondGreenCutoff {
            uniform_to_zero_blend: true,
        })
    );

    // extends below s = 6 down to s = 2 (lambda >= 41/100) and s = 3 (lambda >= 1/20).
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 2,
            s_den: 1,
            a_num: 1,
            a_den: 1000,
            lam_num: 41,
            lam_den: 100,
            material: Canonical,
        }),
        Ok(ExcludedBySecondGreen {
            uniform_to_zero_blend: true,
        })
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 3,
            s_den: 1,
            a_num: 1,
            a_den: 1000,
            lam_num: 1,
            lam_den: 20,
            material: Canonical,
        }),
        Ok(ExcludedBySecondGreen {
            uniform_to_zero_blend: true,
        })
    );

    // Outside collapse zone (43*a > 3 canonical, 67*a > 3 weak) or s <= 19/15 fails Domain.
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 6,
            s_den: 1,
            a_num: 1,
            a_den: 10,
            lam_num: 1,
            lam_den: 1,
            material: Canonical,
        }),
        Err(Domain)
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 6,
            s_den: 1,
            a_num: 1,
            a_den: 20,
            lam_num: 1,
            lam_den: 1,
            material: WeakSpitzer,
        }),
        Err(Domain)
    );
    assert_eq!(
        classify_all_sonic_second_green_cutoff(SonicSecondGreenParams {
            s_num: 19,
            s_den: 15,
            a_num: 1,
            a_den: 100,
            lam_num: 1,
            lam_den: 1,
            material: Canonical,
        }),
        Err(Domain)
    );
}

#[test]
fn transfers_and_noslip_pareto() {
    use StretchedShockSplineError::Domain;

    // exact abrupt witnesses: [1, 2, 1] -> 14/9 and [1, 1, 5, 1, 1] -> 199/72.
    let a121 = audit_stretched_block_transfer(&[1, 2, 1], 14, 9).expect("[1,2,1] passes");
    assert!(ratio_eq(a121.deterministic_c_sq_upper, 14, 9));
    assert!(ratio_eq(a121.optimal_dp_c_sq_upper, 14, 9));
    assert!(a121.deterministic_meets_target);
    assert!(!a121.dp_strictly_improves_deterministic);
    // Tight target strictly below 14/9 reports both meet flags false.
    let a121_tight = audit_stretched_block_transfer(&[1, 2, 1], 13, 9).expect("[1,2,1] tight");
    assert!(!a121_tight.deterministic_meets_target && !a121_tight.optimal_dp_meets_target);

    let a11511 = audit_stretched_block_transfer(&[1, 1, 5, 1, 1], 199, 72).expect("[1,1,5,1,1]");
    assert!(ratio_eq(a11511.deterministic_c_sq_upper, 199, 72));
    assert!(ratio_eq(a11511.optimal_dp_c_sq_upper, 199, 72));
    assert!(a11511.deterministic_meets_target);

    // counterexample [1, 1, 1, 64, 64, 64]: deterministic blows up to 4097/64,
    // while optimal {2, 3}-block DP ([1,1,1] + [64,64,64]) certifies 11/8 <= 2!
    let sep = audit_stretched_block_transfer(&[1, 1, 1, 64, 64, 64], 2, 1).expect("separation");
    assert!(ratio_eq(sep.deterministic_c_sq_upper, 4097, 64));
    assert!(ratio_eq(sep.optimal_dp_c_sq_upper, 11, 8));
    assert!(!sep.deterministic_meets_target);
    assert!(sep.optimal_dp_meets_target);
    assert!(sep.dp_strictly_improves_deterministic);

    // interior-triple regression [1, 1, 64, 64, 64, 1, 1]: only the [2, 3, 2] partition
    // ([1, 1] -> 2, [64, 64, 64] -> 11/8, [1, 1] -> 2) meets the target ceiling 2; deterministic
    // pairing [2, 2, 3] straddles the jump and misses the target.
    let interior_triple = audit_stretched_block_transfer(&[1, 1, 64, 64, 64, 1, 1], 2, 1)
        .expect("interior-triple separation");
    assert!(ratio_eq(interior_triple.optimal_dp_c_sq_upper, 2, 1));
    assert!(interior_triple.optimal_dp_meets_target);
    assert!(!interior_triple.deterministic_meets_target);
    assert!(interior_triple.dp_strictly_improves_deterministic);

    // Invalid empty/1-cell/zero-width slice fails Domain.
    assert_eq!(audit_stretched_block_transfer(&[1], 2, 1), Err(Domain));
    assert_eq!(
        audit_stretched_block_transfer(&[1, 0, 1], 2, 1),
        Err(Domain)
    );

    // +: m = 16 (H = 1/16, eps = 1/256):
    // MAC beta_h^2 < 2/16 = 1/8; any symmetric local weight cannot satisfy r_min = 3/16 and res_max = 1/100;
    // global smooth envelope with alpha = 1/10 rescues BOTH (3*(1/10)*(15/16)^2 = 0.263 >= 3/16 and
    // 2*(1/10)*(1/16)^2*(255/256)^2 = 0.000775 <= 1/100)!
    let p_m16 = NoslipCornerParetoParams {
        coarse_h_num: 1,
        coarse_h_den: 16,
        fine_eps_num: 1,
        fine_eps_den: 256,
        mac_ub_num: 1,
        mac_ub_den: 8,
        r_min_num: 3,
        r_min_den: 16,
        res_max_num: 1,
        res_max_den: 100,
        env_alpha_num: 1,
        env_alpha_den: 10,
    };
    let res16 = verify_noslip_corner_and_envelope_pareto(p_m16).expect("m=16 Pareto audit");
    assert!(res16.mac_corner_upper_certified);
    assert!(res16.symmetric_local_weight_refuted);
    assert!(res16.smooth_envelope_rescues_both_orientations);

    // Exact equality boundaries at H = 1/2, eps = 1/4:
    // - MAC upper bound = 3*(1/4) / (2*(3/4)*(1 - 1/64)) = 32/63 (<= passes at equality, < fails).
    // - Pareto ratio = (1/8)*(3/4)*(63/64) / (3/16) = 63/128 (strict > does NOT refute at equality,
    //   strictly tighter cap refutes).
    // - Smooth envelope at alpha = 4/3 hits coarse corner equality 3*(4/3)*(1/2)^2 = 1 == r_min
    //   and fine residual 2*(4/3)*(1/4)*(3/4)^2 = 3/8 <= 63/128.
    let p_eq = NoslipCornerParetoParams {
        coarse_h_num: 1,
        coarse_h_den: 2,
        fine_eps_num: 1,
        fine_eps_den: 4,
        mac_ub_num: 32,
        mac_ub_den: 63,
        r_min_num: 1,
        r_min_den: 1,
        res_max_num: 63,
        res_max_den: 128,
        env_alpha_num: 4,
        env_alpha_den: 3,
    };
    let res_eq = verify_noslip_corner_and_envelope_pareto(p_eq).expect("exact equality audit");
    assert!(res_eq.mac_corner_upper_certified);
    assert!(!res_eq.symmetric_local_weight_refuted);
    assert!(res_eq.smooth_envelope_rescues_both_orientations);

    let res_eq_tight = verify_noslip_corner_and_envelope_pareto(NoslipCornerParetoParams {
        mac_ub_num: 319,
        mac_ub_den: 630,
        res_max_num: 629,
        res_max_den: 1280,
        env_alpha_num: 133,
        env_alpha_den: 100,
        ..p_eq
    })
    .expect("just below equality");
    assert!(!res_eq_tight.mac_corner_upper_certified);
    assert!(res_eq_tight.symmetric_local_weight_refuted);
    assert!(!res_eq_tight.smooth_envelope_rescues_both_orientations);

    // At the exact saturation residual res_max = 1/10 > (1/3)*(3/16)*(17/16) = 0.0664, symmetric weight
    // is NOT refuted at this loose cap (confirming sharp boundary behavior).
    let res_loose = verify_noslip_corner_and_envelope_pareto(NoslipCornerParetoParams {
        res_max_num: 1,
        res_max_den: 10,
        ..p_m16
    })
    .expect("loose cap");
    assert!(!res_loose.symmetric_local_weight_refuted);
    // Tight MAC upper bound below 3*(1/256) / (2*(17/256)*(1 - 1/256^3)) (~0.0882) sets mac_corner_upper_certified = false.
    let res_mac_fail = verify_noslip_corner_and_envelope_pareto(NoslipCornerParetoParams {
        mac_ub_num: 1,
        mac_ub_den: 20,
        ..p_m16
    })
    .expect("tight mac_ub");
    assert!(!res_mac_fail.mac_corner_upper_certified);
    // Independent smooth-envelope failures: alpha too small (coarse corner fails) and alpha too large (fine residual fails).
    let res_env_coarse_fail = verify_noslip_corner_and_envelope_pareto(NoslipCornerParetoParams {
        env_alpha_num: 1,
        env_alpha_den: 20,
        ..p_m16
    })
    .expect("small env_alpha");
    assert!(!res_env_coarse_fail.smooth_envelope_rescues_both_orientations);
    let res_env_fine_fail = verify_noslip_corner_and_envelope_pareto(NoslipCornerParetoParams {
        env_alpha_num: 2,
        env_alpha_den: 1,
        ..p_m16
    })
    .expect("large env_alpha");
    assert!(!res_env_fine_fail.smooth_envelope_rescues_both_orientations);
    // Domain rejections: eps > H and H + eps > 1.
    assert_eq!(
        verify_noslip_corner_and_envelope_pareto(NoslipCornerParetoParams {
            fine_eps_num: 1,
            fine_eps_den: 8,
            ..p_m16
        }),
        Err(Domain)
    );
    assert_eq!(
        verify_noslip_corner_and_envelope_pareto(NoslipCornerParetoParams {
            coarse_h_num: 2,
            coarse_h_den: 3,
            fine_eps_num: 1,
            fine_eps_den: 2,
            ..p_m16
        }),
        Err(Domain)
    );
}

#[test]
fn primal_ceiling_and_endpoint_repair() {
    use StretchedShockSplineError::{IdentityFailed, MarginFailed};

    // N = 6 certifies < 199/20 = 9.95 < 10; N = 8 certifies < 99/10 = 9.90 < 10.
    let p6 = verify_two_pattern_primal_ceiling_below_target(6, 199, 20)
        .expect("N=6 certifies 199/20 < 10");
    assert_eq!(p6.symmetric_box_pairs_checked, 21);
    assert!(p6.strictly_below_ten);

    let p8 = verify_two_pattern_primal_ceiling_below_target(8, 99, 10)
        .expect("N=8 certifies 99/10 < 10");
    assert_eq!(p8.symmetric_box_pairs_checked, 36);
    assert!(p8.strictly_below_ten);

    // True peak is ~9.76875, so target 97/10 = 9.70 MUST fail!
    assert_eq!(
        verify_two_pattern_primal_ceiling_below_target(8, 97, 10),
        Err(MarginFailed)
    );
    // Target == 10 certifies with strictly_below_ten == false; N = 1 is too coarse for 199/20.
    let p_ten = verify_two_pattern_primal_ceiling_below_target(6, 10, 1).expect("target=10 passes");
    assert!(!p_ten.strictly_below_ten);
    assert_eq!(
        verify_two_pattern_primal_ceiling_below_target(1, 199, 20),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_two_pattern_primal_ceiling_below_target(0, 10, 1),
        Err(StretchedShockSplineError::Domain)
    );

    // dyadic 4-piece quartic repair: knots (1/4, 1/2, 3/4), slopes (-25/3, 23/3, -13/3, 1).
    let dyad = verify_endpoint_c3_repair_regularity_bracket(EndpointRepairQuarticParams {
        knot_den: 4,
        knot_nums: [1, 2, 3],
        slope_nums: [-25, 23, -13, 1],
        slope_dens: [3, 3, 3, 1],
    })
    .expect("dyadic 4-piece repair valid");
    assert_eq!(dyad.max_slope_num, 25);
    assert_eq!(dyad.max_slope_den, 3);
    assert!(dyad.respects_universal_dual_floor);
    assert!(dyad.strictly_beats_quartic_beta_16);
    assert!(!dyad.at_or_below_reference_4piece_cap);

    // 4-piece quartic reference witness: knots (3/10, 5/8, 9/10) = (12, 25, 36) / 40,
    // slopes (-317/45, 27403/4095, -4295/693, 45/7) -> max = 317/45 = 7.0444 (2.27x below 16).
    let ref_rep = verify_endpoint_c3_repair_regularity_bracket(EndpointRepairQuarticParams {
        knot_den: 40,
        knot_nums: [12, 25, 36],
        slope_nums: [-317, 27403, -4295, 45],
        slope_dens: [45, 4095, 693, 7],
    })
    .expect("reference 4-piece repair valid");
    assert_eq!(ref_rep.max_slope_num, 317);
    assert_eq!(ref_rep.max_slope_den, 45);
    assert!(ref_rep.respects_universal_dual_floor);
    assert!(ref_rep.strictly_beats_quartic_beta_16);
    assert!(ref_rep.at_or_below_reference_4piece_cap);

    // Tighter 4-piece witness: knots (21, 45, 63) / 70 with slopes (-7, 179/28, -2188/315, 243/35)
    // beats the 317/45 reference cap cleanly with max slope = 7.
    let tight_rep = verify_endpoint_c3_repair_regularity_bracket(EndpointRepairQuarticParams {
        knot_den: 70,
        knot_nums: [21, 45, 63],
        slope_nums: [-7, 179, -2188, 243],
        slope_dens: [1, 28, 315, 35],
    })
    .expect("tighter 4-piece repair valid");
    assert_eq!(tight_rep.max_slope_num, 7);
    assert_eq!(tight_rep.max_slope_den, 1);
    assert!(tight_rep.respects_universal_dual_floor);
    assert!(tight_rep.strictly_beats_quartic_beta_16);
    assert!(tight_rep.at_or_below_reference_4piece_cap);

    // Skewed knots (1/10, 2/10, 3/10) satisfy exact moments with max slope 58/3 > 16.
    let coarse_rep = verify_endpoint_c3_repair_regularity_bracket(EndpointRepairQuarticParams {
        knot_den: 10,
        knot_nums: [1, 2, 3],
        slope_nums: [-58, 14, -19, 1],
        slope_dens: [3, 1, 4, 84],
    })
    .expect("skewed 4-piece repair valid");
    assert_eq!(coarse_rep.max_slope_num, 58);
    assert_eq!(coarse_rep.max_slope_den, 3);
    assert!(coarse_rep.respects_universal_dual_floor);
    assert!(!coarse_rep.strictly_beats_quartic_beta_16);
    assert!(!coarse_rep.at_or_below_reference_4piece_cap);

    // Perturbing one slope breaks moment identity cleanly; unsorted knots fail Domain.
    assert_eq!(
        verify_endpoint_c3_repair_regularity_bracket(EndpointRepairQuarticParams {
            knot_den: 4,
            knot_nums: [1, 2, 3],
            slope_nums: [-24, 23, -13, 1],
            slope_dens: [3, 3, 3, 1],
        }),
        Err(IdentityFailed)
    );
    assert_eq!(
        verify_endpoint_c3_repair_regularity_bracket(EndpointRepairQuarticParams {
            knot_den: 4,
            knot_nums: [2, 2, 3],
            slope_nums: [-25, 23, -13, 1],
            slope_dens: [3, 3, 3, 1],
        }),
        Err(StretchedShockSplineError::Domain)
    );

    // single-piece deg 11, 13, 15 masks with wall P(t) = t/4 + 3 t^3 / 4.
    let wall_ok = [0, 1, 0, 3];
    verify_c2_flux_single_piece_jet_and_wall(SinglePieceC2JetParams {
        coeff_count: 3,
        eta_den: 16,
        eta_nums: [15, 15, -54, 0, 0, 0, 0, 0],
        wall_den: 4,
        wall_nums: wall_ok,
    })
    .expect("deg 11 jets pass");
    verify_c2_flux_single_piece_jet_and_wall(SinglePieceC2JetParams {
        coeff_count: 4,
        eta_den: 32,
        eta_nums: [32, -25, 172, -227, 0, 0, 0, 0],
        wall_den: 4,
        wall_nums: wall_ok,
    })
    .expect("deg 13 jets pass");
    verify_c2_flux_single_piece_jet_and_wall(SinglePieceC2JetParams {
        coeff_count: 5,
        eta_den: 32,
        eta_nums: [37, 62, -235, 610, -522, 0, 0, 0],
        wall_den: 4,
        wall_nums: wall_ok,
    })
    .expect("deg 15 jets pass");
    // Independent jet identity rejections: eta_sum != -3/2, P(0) != 0, P'(0) != 1/4, P(1) != 1.
    assert_eq!(
        verify_c2_flux_single_piece_jet_and_wall(SinglePieceC2JetParams {
            coeff_count: 3,
            eta_den: 16,
            eta_nums: [15, 15, -53, 0, 0, 0, 0, 0],
            wall_den: 4,
            wall_nums: wall_ok,
        }),
        Err(IdentityFailed)
    );
    assert_eq!(
        verify_c2_flux_single_piece_jet_and_wall(SinglePieceC2JetParams {
            coeff_count: 3,
            eta_den: 16,
            eta_nums: [15, 15, -54, 0, 0, 0, 0, 0],
            wall_den: 4,
            wall_nums: [1, 1, 0, 2],
        }),
        Err(IdentityFailed)
    );
    assert_eq!(
        verify_c2_flux_single_piece_jet_and_wall(SinglePieceC2JetParams {
            coeff_count: 3,
            eta_den: 16,
            eta_nums: [15, 15, -54, 0, 0, 0, 0, 0],
            wall_den: 4,
            wall_nums: [0, 2, 0, 2],
        }),
        Err(IdentityFailed)
    );
    assert_eq!(
        verify_c2_flux_single_piece_jet_and_wall(SinglePieceC2JetParams {
            coeff_count: 3,
            eta_den: 16,
            eta_nums: [15, 15, -54, 0, 0, 0, 0, 0],
            wall_den: 4,
            wall_nums: [0, 1, 0, 0],
        }),
        Err(IdentityFailed)
    );
    // Ignored trailing eta_nums slots beyond coeff_count do not affect verification.
    verify_c2_flux_single_piece_jet_and_wall(SinglePieceC2JetParams {
        coeff_count: 3,
        eta_den: 16,
        eta_nums: [15, 15, -54, 999_999, 0, 0, 0, 0],
        wall_den: 4,
        wall_nums: wall_ok,
    })
    .expect("trailing ignored eta_nums tolerated");
}

fn brute_force_optimal_23_partition(widths: &[u64]) -> Option<ExactRatioU128> {
    fn block_ratio(slice: &[u64]) -> ExactRatioU128 {
        let l: u128 = slice.iter().map(|&w| w as u128).sum();
        let q: u128 = slice
            .iter()
            .map(|&w| {
                let u = w as u128;
                u * u * u
            })
            .sum();
        let l3 = l * l * l;
        ExactRatioU128 {
            num: l3 + 2 * q,
            den: l3 - q,
        }
    }
    fn le(a: ExactRatioU128, b: ExactRatioU128) -> bool {
        a.num * b.den <= b.num * a.den
    }
    if widths.is_empty() {
        return Some(ExactRatioU128 { num: 0, den: 1 });
    }
    if widths.len() == 1 {
        return None;
    }
    let mut best: Option<ExactRatioU128> = None;
    for step in [2_usize, 3_usize] {
        if widths.len() >= step
            && let Some(rest) = brute_force_optimal_23_partition(&widths[step..])
        {
            let b = block_ratio(&widths[..step]);
            let cand = if le(b, rest) { rest } else { b };
            best = Some(match best {
                Some(cur) if le(cur, cand) => cur,
                _ => cand,
            });
        }
    }
    best
}

proptest! {
    #[test]
    fn prop_dp_always_sandwiched_between_dense_lower_and_deterministic_and_ratio(
        widths in prop::collection::vec(1_u64..=64, 2..=12),
    ) {
        let audit = audit_stretched_block_transfer(&widths, 100_000, 1).expect("valid mesh");
        let brute = brute_force_optimal_23_partition(&widths).expect("partition exists for len >= 2");
        // Invariant: DP matches exact brute-force optimum over ALL {2, 3}-block partitions.
        prop_assert_eq!(
            audit.optimal_dp_c_sq_upper.num * brute.den,
            brute.num * audit.optimal_dp_c_sq_upper.den
        );
        // Invariant: global_dense_lower <= optimal_dp <= deterministic <= adjacent_ratio_bound.
        prop_assert!(
            audit.global_dense_c_sq_lower.num * audit.optimal_dp_c_sq_upper.den
                <= audit.optimal_dp_c_sq_upper.num * audit.global_dense_c_sq_lower.den
        );
        prop_assert!(
            audit.optimal_dp_c_sq_upper.num * audit.deterministic_c_sq_upper.den
                <= audit.deterministic_c_sq_upper.num * audit.optimal_dp_c_sq_upper.den
        );
        prop_assert!(
            audit.deterministic_c_sq_upper.num * audit.adjacent_ratio_c_sq_upper.den
                <= audit.adjacent_ratio_c_sq_upper.num * audit.deterministic_c_sq_upper.den
        );
    }
}
