use super::*;
use proptest::prelude::*;

#[test]
fn unpinned_core_and_conditional_sh3() {
    // exact rational witnesses below 19/15:
    // s = 631/500 => D_+ = 14917 / 6370576; s = 633/500 => D_+ = 237 / 712336.
    let w631 = audit_unpinned_singular_shock_core(UnpinnedShockCoreParams {
        s_num: 631,
        s_den: 500,
    })
    .expect("s = 631/500 valid");
    assert_eq!((w631.t_minus_num, w631.t_minus_den), (1500, 6310));
    match w631.regime {
        UnpinnedShockRegime::SubcriticalSonicFreeCore {
            d_plus_num,
            d_plus_den,
        } => {
            assert_eq!(d_plus_num * 6_370_576, 14_917 * d_plus_den);
        }
        other => panic!("expected SubcriticalSonicFreeCore, got {other:?}"),
    }

    let w633 = audit_unpinned_singular_shock_core(UnpinnedShockCoreParams {
        s_num: 633,
        s_den: 500,
    })
    .expect("s = 633/500 valid");
    match w633.regime {
        UnpinnedShockRegime::SubcriticalSonicFreeCore {
            d_plus_num,
            d_plus_den,
        } => {
            assert_eq!(d_plus_num * 712_336, 237 * d_plus_den);
        }
        other => panic!("expected SubcriticalSonicFreeCore, got {other:?}"),
    }

    // Exact equilibrium sonic threshold s = 19/15 vs transonic s = 3/2 vs all-sonic s = 2.
    assert_eq!(
        audit_unpinned_singular_shock_core(UnpinnedShockCoreParams {
            s_num: 19,
            s_den: 15,
        })
        .expect("s = 19/15")
        .regime,
        UnpinnedShockRegime::EquilibriumSonicThreshold
    );
    assert_eq!(
        audit_unpinned_singular_shock_core(UnpinnedShockCoreParams { s_num: 3, s_den: 2 })
            .expect("s = 3/2")
            .regime,
        UnpinnedShockRegime::SupercriticalDownstreamSubsonic {
            in_transonic_band: true,
        }
    );
    assert_eq!(
        audit_unpinned_singular_shock_core(UnpinnedShockCoreParams { s_num: 2, s_den: 1 })
            .expect("s = 2")
            .regime,
        UnpinnedShockRegime::SupercriticalDownstreamSubsonic {
            in_transonic_band: false,
        }
    );

    // Proposition SH3 & necessity at s = 3/2, a = 1/100 (Canonical):
    // Exact cutoff is 9.983358; lam = 998/100 is below, lam = 999/100 excludes; C(J/2) = -401/15000 < 0.
    let below = classify_conditional_transonic_sh3(ConditionalTransonicParams {
        s_num: 3,
        s_den: 2,
        a_num: 1,
        a_den: 100,
        lam_num: 998,
        lam_den: 100,
        material: UnpinnedShockMaterial::Canonical,
    })
    .expect("valid transonic canonical");
    assert!(!below.excluded_under_u_ge_uplus);
    assert!(below.left_slab_edge_c_negative);

    let excl = classify_conditional_transonic_sh3(ConditionalTransonicParams {
        s_num: 3,
        s_den: 2,
        a_num: 1,
        a_den: 100,
        lam_num: 999,
        lam_den: 100,
        material: UnpinnedShockMaterial::Canonical,
    })
    .expect("valid transonic canonical");
    assert!(excl.excluded_under_u_ge_uplus);
    assert!(excl.left_slab_edge_c_negative);

    // WeakSpitzer at s = 3/2, a = 1/100 (a*A = 5/200 = 1/40 <= 3/28):
    // Cutoff is (99/100) * (10/3)^(5/2) * (7/10)^7 / (7 * 7/2400) = 9.983358 * (10/3)^(5/2) * (2/5) ~ 81.0315.
    let ws_lo = classify_conditional_transonic_sh3(ConditionalTransonicParams {
        s_num: 3,
        s_den: 2,
        a_num: 1,
        a_den: 100,
        lam_num: 81,
        lam_den: 1,
        material: UnpinnedShockMaterial::WeakSpitzer,
    })
    .expect("valid transonic weak Spitzer");
    assert!(!ws_lo.excluded_under_u_ge_uplus);
    assert!(ws_lo.left_slab_edge_c_negative);

    let ws_hi = classify_conditional_transonic_sh3(ConditionalTransonicParams {
        s_num: 3,
        s_den: 2,
        a_num: 1,
        a_den: 100,
        lam_num: 82,
        lam_den: 1,
        material: UnpinnedShockMaterial::WeakSpitzer,
    })
    .expect("valid transonic weak Spitzer");
    assert!(ws_hi.excluded_under_u_ge_uplus);

    // Reject a * A > 3/28 (WeakSpitzer at a = 1/20 gives a * A = 1/8 > 3/28),
    // and accept exact boundaries a * A == 3/28 (Canonical a = 3/28, s = 9/5) while rejecting s = 19/15.
    assert_eq!(
        classify_conditional_transonic_sh3(ConditionalTransonicParams {
            s_num: 3,
            s_den: 2,
            a_num: 1,
            a_den: 20,
            lam_num: 100,
            lam_den: 1,
            material: UnpinnedShockMaterial::WeakSpitzer,
        }),
        Err(UnpinnedShockRepairError::Domain)
    );
    let bd_ok = classify_conditional_transonic_sh3(ConditionalTransonicParams {
        s_num: 9,
        s_den: 5,
        a_num: 3,
        a_den: 28,
        lam_num: 10,
        lam_den: 1,
        material: UnpinnedShockMaterial::Canonical,
    })
    .expect("exact boundary s = 9/5, a * A = 3/28 valid");
    assert!(bd_ok.excluded_under_u_ge_uplus);
    assert!(!bd_ok.left_slab_edge_c_negative);
    assert_eq!(
        classify_conditional_transonic_sh3(ConditionalTransonicParams {
            s_num: 19,
            s_den: 15,
            a_num: 1,
            a_den: 100,
            lam_num: 10,
            lam_den: 1,
            material: UnpinnedShockMaterial::Canonical,
        }),
        Err(UnpinnedShockRepairError::Domain)
    );
}

#[test]
fn mac_weight_cokernel_and_cubic_cliff() {
    // strong-wall tau = 2/eps at eps = 1/100, H = 1/2 collapses below floor 1/10;
    // weak-wall tau = 2/(eps + H) = 200/51 matches Robin slip H/2 and avoids the corner bound.
    let strong = audit_mac_wall_weight_and_slip(MacWallWeightParams {
        eps_num: 1,
        eps_den: 100,
        h_num: 1,
        h_den: 2,
        tau_num: 200,
        tau_den: 1,
        floor_num: 1,
        floor_den: 10,
    })
    .expect("strong MAC audit");
    assert!(strong.corner_collapses_below_floor);
    assert!(strong.strong_wall_shear_consistent);
    assert!(!strong.matches_half_h_robin_slip);

    let weak = audit_mac_wall_weight_and_slip(MacWallWeightParams {
        eps_num: 1,
        eps_den: 100,
        h_num: 1,
        h_den: 2,
        tau_num: 200,
        tau_den: 51,
        floor_num: 1,
        floor_den: 10,
    })
    .expect("weak MAC audit");
    assert!(!weak.corner_collapses_below_floor);
    assert!(!weak.strong_wall_shear_consistent);
    assert!(weak.matches_half_h_robin_slip);

    // Independence of corner_collapses_below_floor and matches_half_h_robin_slip:
    // at eps = 1/100, H = 1/2, tau = 200/51, ceiling is ~1.5000015 < 2, so both flags are true.
    let weak_high_floor = audit_mac_wall_weight_and_slip(MacWallWeightParams {
        eps_num: 1,
        eps_den: 100,
        h_num: 1,
        h_den: 2,
        tau_num: 200,
        tau_den: 51,
        floor_num: 2,
        floor_den: 1,
    })
    .expect("weak MAC audit with high floor");
    assert!(weak_high_floor.corner_collapses_below_floor);
    assert!(!weak_high_floor.strong_wall_shear_consistent);
    assert!(weak_high_floor.matches_half_h_robin_slip);

    // H2b: 4x4x4 centered tensor-product no-slip gradient G has 125 pressure DOFs,
    // gradient nullity dim ker(G) = dim coker(G^T) = 52, gradient rank 73; on
    // (h, eps, eps, eps) = (1/10, 1/1000, 1/1000, 1/1000) (p = 3 > 5/2), kappa = 1, C = 1 =>
    // -r_2 >= 4.990... > 4.9.
    let cliff = audit_collocated_noslip_cokernel_and_cubic_cliff(ThreePointCubicCliffParams {
        nx: 4,
        ny: 4,
        nz: 4,
        first_four_widths_num: [1, 1, 1, 1],
        first_four_widths_den: [10, 1000, 1000, 1000],
        kappa_num: 1,
        kappa_den: 1,
        c_num: 1,
        c_den: 1,
        target_num: 49,
        target_den: 10,
    })
    .expect("cubic cliff p = 3");
    assert_eq!(cliff.pressure_dofs, 125);
    assert_eq!(cliff.gradient_nullity, 52);
    assert_eq!(cliff.gradient_rank, 73);
    assert!(cliff.in_non_consistent_exponent_regime);
    assert!(cliff.forces_positive_cubic_defect);
    assert!(cliff.exceeds_cliff_target);

    // Unequal fine-width counterexample regressions:
    // On (1/10, 1/1000, 1/10, 1/10) or (1/10, 1/1000, 1/1000, 1/10), positive slope-jump weights
    // can satisfy K00/W00 = 1 and |q_i| <= 2 h^2 with -r_2 = 0.1969599 < 4.9, so any prefix
    // violating h_1 == h_2 == h_3 must be rejected with Domain.
    assert_eq!(
        audit_collocated_noslip_cokernel_and_cubic_cliff(ThreePointCubicCliffParams {
            nx: 4,
            ny: 4,
            nz: 4,
            first_four_widths_num: [1, 1, 1, 1],
            first_four_widths_den: [10, 1000, 10, 10],
            kappa_num: 1,
            kappa_den: 1,
            c_num: 2,
            c_den: 1,
            target_num: 49,
            target_den: 10,
        }),
        Err(UnpinnedShockRepairError::Domain)
    );
    assert_eq!(
        audit_collocated_noslip_cokernel_and_cubic_cliff(ThreePointCubicCliffParams {
            nx: 4,
            ny: 4,
            nz: 4,
            first_four_widths_num: [1, 1, 1, 1],
            first_four_widths_den: [10, 1000, 1000, 10],
            kappa_num: 1,
            kappa_den: 1,
            c_num: 2,
            c_den: 1,
            target_num: 49,
            target_den: 10,
        }),
        Err(UnpinnedShockRepairError::Domain)
    );

    // Contrast p = 2: h = 1/10, eps = 1/100 (outside p >= 5/2 regime, consistent O(h) scale).
    let p2 = audit_collocated_noslip_cokernel_and_cubic_cliff(ThreePointCubicCliffParams {
        nx: 4,
        ny: 4,
        nz: 4,
        first_four_widths_num: [1, 1, 1, 1],
        first_four_widths_den: [10, 100, 100, 100],
        kappa_num: 1,
        kappa_den: 1,
        c_num: 1,
        c_den: 1,
        target_num: 1,
        target_den: 2,
    })
    .expect("p = 2 grading");
    assert!(!p2.in_non_consistent_exponent_regime);
    assert!(!p2.exceeds_cliff_target);

    // Exact p = 5/2 threshold with fractional kappa = 3/2 and C = 5/3:
    // h = 1/4, eps = 1/32 (with equivalent unreduced 2/64 and 3/96 fine widths) => eps^2 == h^5.
    let p25_exact = audit_collocated_noslip_cokernel_and_cubic_cliff(ThreePointCubicCliffParams {
        nx: 3,
        ny: 3,
        nz: 3,
        first_four_widths_num: [1, 1, 2, 3],
        first_four_widths_den: [4, 32, 64, 96],
        kappa_num: 3,
        kappa_den: 2,
        c_num: 5,
        c_den: 3,
        target_num: 9,
        target_den: 20,
    })
    .expect("exact p = 5/2 fractional kappa/C");
    assert_eq!(p25_exact.pressure_dofs, 64);
    assert_eq!(p25_exact.gradient_nullity, 40);
    assert_eq!(p25_exact.gradient_rank, 24);
    assert!(p25_exact.in_non_consistent_exponent_regime);
    assert!(p25_exact.forces_positive_cubic_defect);
    assert!(p25_exact.exceeds_cliff_target);

    let p25_outside =
        audit_collocated_noslip_cokernel_and_cubic_cliff(ThreePointCubicCliffParams {
            nx: 3,
            ny: 3,
            nz: 3,
            first_four_widths_num: [1, 1, 1, 1],
            first_four_widths_den: [4, 31, 31, 31],
            kappa_num: 3,
            kappa_den: 2,
            c_num: 5,
            c_den: 3,
            target_num: 1,
            target_den: 2,
        })
        .expect("just below p = 5/2");
    assert!(!p25_outside.in_non_consistent_exponent_regime);
    assert!(!p25_outside.exceeds_cliff_target);

    // Translated-mesh boundary-local (x - x_0)^2, (x - x_0)^3 regression:
    // On widths (h, eps, eps, eps) = (1/10, 1/1000, 1/1000, 1/1000) with translated origin
    // x_0 = 1/2 and slope-jump weights sigma = (1/2000, 1030301/40_000_000, 262701/10_000_000):
    // M_i = sigma_i * (h_{i-1} + h_i) = (1_010_000, 1_030_301, 1_050_804) / 20_000_000_000,
    // K_00 / W_00 = 1, q_0 = q_1 = q_2 = 101 / 10_000 = (101/100) * h^2.
    // The audit certifies -r_2((x - x_0)^3) > 4.98, matching exact -r_2((x - x_0)^3) = 4.9903191
    // (whereas global x^3 shifts r_2 by 3 * x_0 * q_2 = +0.01515 to -r_2(x^3) = 4.9751691 < 4.98).
    let translated = audit_collocated_noslip_cokernel_and_cubic_cliff(ThreePointCubicCliffParams {
        nx: 4,
        ny: 4,
        nz: 4,
        first_four_widths_num: [1, 1, 1, 1],
        first_four_widths_den: [10, 1000, 1000, 1000],
        kappa_num: 1,
        kappa_den: 1,
        c_num: 101,
        c_den: 100,
        target_num: 498,
        target_den: 100,
    })
    .expect("translated mesh boundary-local cubic cliff");
    assert!(translated.exceeds_cliff_target);
    // Construct the exact slope-jump operator K = J^T diag(sigma) J on x_i = x_0 + y_i (scaled by 1000):
    let x0_milli: i128 = 500;
    let y_milli: [i128; 5] = [0, 100, 101, 102, 103];
    let x_milli: [i128; 5] = [
        x0_milli + y_milli[0],
        x0_milli + y_milli[1],
        x0_milli + y_milli[2],
        x0_milli + y_milli[3],
        x0_milli + y_milli[4],
    ];
    // sigma_i * 40_000_000 = [20_000, 1_030_301, 1_050_804].
    let sigma_scaled: [i128; 3] = [20_000, 1_030_301, 1_050_804];
    // Verify K_00 / W_00 = 2 * sigma_1 / h^3 == 1:
    assert_eq!(2 * sigma_scaled[0] * 1_000, 40_000_000);
    let eval_k_over_w = |p_num: [i128; 5]| -> [i128; 3] {
        // Scaled slope jumps j_i = 100_000 * (J p_real)_i on widths (1/10, 1/1000, 1/1000, 1/1000).
        let j1 = 100 * (p_num[2] - p_num[1]) - (p_num[1] - p_num[0]);
        let j2 = 100 * (p_num[3] - 2 * p_num[2] + p_num[1]);
        let j3 = 100 * (p_num[4] - 2 * p_num[3] + p_num[2]);
        // W_{00} = h / 2 = 1/20, W_{11} = (h + eps) / 2 = 101/2000, W_{22} = eps = 1/1000.
        // Return [q_0 * 40_000_000_000, q_1 * 20_200_000_000, q_2 * 4_000_000] (for degree-2 inputs):
        let k0_over_w0 = 2 * sigma_scaled[0] * j1;
        let k1_num = -101 * sigma_scaled[0] * j1 + 100 * sigma_scaled[1] * j2;
        let k2_over_w2 = sigma_scaled[0] * j1 - 2 * sigma_scaled[1] * j2 + sigma_scaled[2] * j3;
        [k0_over_w0, k1_num, k2_over_w2]
    };
    let y2: [i128; 5] = [
        y_milli[0].pow(2),
        y_milli[1].pow(2),
        y_milli[2].pow(2),
        y_milli[3].pow(2),
        y_milli[4].pow(2),
    ];
    let x2: [i128; 5] = [
        x_milli[0].pow(2),
        x_milli[1].pow(2),
        x_milli[2].pow(2),
        x_milli[3].pow(2),
        x_milli[4].pow(2),
    ];
    let q_local = eval_k_over_w(y2);
    let q_global = eval_k_over_w(x2);
    // All three quadratic residuals equal 101 / 10_000 and are translation-invariant:
    assert_eq!(q_local[0] * 10_000, 101 * 40_000_000_000);
    assert_eq!(q_local[1] * 10_000, 101 * 20_200_000_000);
    assert_eq!(q_local[2] * 10_000, 101 * 4_000_000);
    assert_eq!(q_global, q_local);

    // Degree-3 inputs carry an extra factor of 1000, so row 2 is scaled by 4_000_000_000:
    let y3: [i128; 5] = [
        y_milli[0].pow(3),
        y_milli[1].pow(3),
        y_milli[2].pow(3),
        y_milli[3].pow(3),
        y_milli[4].pow(3),
    ];
    let x3: [i128; 5] = [
        x_milli[0].pow(3),
        x_milli[1].pow(3),
        x_milli[2].pow(3),
        x_milli[3].pow(3),
        x_milli[4].pow(3),
    ];
    let r2_local_scaled = eval_k_over_w(y3)[2];
    let r2_global_scaled = eval_k_over_w(x3)[2];
    // Exact translation law: r_2(x^3) = r_2((x - x_0)^3) + 3 * x_0 * q_2 (x_0 = 500 / 1000):
    assert_eq!(
        r2_global_scaled - r2_local_scaled,
        3 * x0_milli * q_local[2]
    );
    assert_eq!(-r2_local_scaled, 19_961_276_400); // 4.9903191 * 4e9 > 4.98 * 4e9
    assert_eq!(-r2_global_scaled, 19_900_676_400); // 4.9751691 * 4e9 < 4.98 * 4e9
    assert!(-r2_local_scaled * 100 > 498 * 4_000_000_000);
    assert!(-r2_global_scaled * 100 < 498 * 4_000_000_000);
}

#[test]
fn exact_sextic_isolation_and_300face_circulation() {
    // Full 16-digit exact rational isolating interval for C_* in U512:
    // 6.9300993432242463 < C_* < 6.9300993432242464.
    let iso = verify_sextic_endpoint_repair_bracket(SexticRepairBracketParams {
        lo_num: 69_300_993_432_242_463,
        lo_den: 10_000_000_000_000_000,
        hi_num: 69_300_993_432_242_464,
        hi_den: 10_000_000_000_000_000,
    })
    .expect("16-digit sextic isolation");
    assert!(iso.inside_693_to_694_window);
    assert!(iso.width_at_most_1e_minus_15);

    // Reject a bracket that lies strictly below C_* (both endpoints negative).
    assert_eq!(
        verify_sextic_endpoint_repair_bracket(SexticRepairBracketParams {
            lo_num: 69_300_993_432_242_462,
            lo_den: 10_000_000_000_000_000,
            hi_num: 69_300_993_432_242_463,
            hi_den: 10_000_000_000_000_000,
        }),
        Err(UnpinnedShockRepairError::MarginFailed)
    );
    // Reject a bracket that lies strictly above C_* (both endpoints positive).
    assert_eq!(
        verify_sextic_endpoint_repair_bracket(SexticRepairBracketParams {
            lo_num: 69_300_993_432_242_464,
            lo_den: 10_000_000_000_000_000,
            hi_num: 69_300_993_432_242_465,
            hi_den: 10_000_000_000_000_000,
        }),
        Err(UnpinnedShockRepairError::MarginFailed)
    );
    // Reject lo < 6 (outside the monotone branch [6, +infinity)).
    assert_eq!(
        verify_sextic_endpoint_repair_bracket(SexticRepairBracketParams {
            lo_num: 599,
            lo_den: 100,
            hi_num: 7,
            hi_den: 1,
        }),
        Err(UnpinnedShockRepairError::Domain)
    );

    // Full 300-face conducting-box circulation & bulk/wall F3 extraction replay.
    let audit = verify_300face_circulation_and_f3_extraction()
        .expect("300-face circulation & F3 extraction");
    assert!(audit.bulk_and_wall_f3_extraction_verified);
    assert_eq!(audit.circulation.nonzero_face_count, 246);
    assert_eq!(audit.circulation.dx_scaled_2_30, 8 * 453_837_357);
    assert_eq!(audit.circulation.dy_scaled_2_30, 8 * 4 * 122_257_419);
    assert_eq!(audit.circulation.dz_scaled_2_30, 8 * 4 * 122_257_419);
    assert_eq!(audit.circulation.abs_row_sum_scaled_2_30, 8 * 1_431_896_709);
    assert!(audit.circulation.exceeds_ten_at_dyadic_point);

    // Accept exact monotone-branch boundary lo = 6 with wide hi = 7 (flags both false).
    let wide = verify_sextic_endpoint_repair_bracket(SexticRepairBracketParams {
        lo_num: 6,
        lo_den: 1,
        hi_num: 7,
        hi_den: 1,
    })
    .expect("wide [6, 7] bracket valid");
    assert!(!wide.inside_693_to_694_window);
    assert!(!wide.width_at_most_1e_minus_15);

    // Mutating a single face entry breaks cell divergence and must be rejected;
    // an out-of-range face entry (|f| > 1) must fail Domain, and an all-zero box passes Ok with <= 10.
    let mut broken = CANONICAL_300FACE_PLANES;
    broken[0][0][0] = 0;
    assert_eq!(
        verify_5cell_conducting_box_circulation(&broken),
        Err(UnpinnedShockRepairError::IdentityFailed)
    );
    let mut over_cap = [[[0_i8; 5]; 5]; 12];
    over_cap[0][0][0] = 2;
    assert_eq!(
        verify_5cell_conducting_box_circulation(&over_cap),
        Err(UnpinnedShockRepairError::Domain)
    );
    let zero_box = verify_5cell_conducting_box_circulation(&[[[0_i8; 5]; 5]; 12])
        .expect("zero conducting box is divergence-free");
    assert_eq!(zero_box.nonzero_face_count, 0);
    assert_eq!(zero_box.abs_row_sum_scaled_2_30, 0);
    assert!(!zero_box.exceeds_ten_at_dyadic_point);

    // Wall F3 one-sided boundary stencil regression:
    // Zeroing the entire z = 0 layer of the wall planar circulation preserves exact unit cap and
    // zero divergence on all 125 cells, yet must fail the (y = 0, z = 0) wall cell (2, 0, 0)
    // one-sided stencil verifier (which inspects y in 0..=2, z in 0..=2).
    let mut wall_zero_z0 = kernel::build_planar_f3_planes([1, -1, 1, -1, 0]);
    assert!(kernel::verify_planar_f3_stencil(&wall_zero_z0, 0, 0));
    for plane in &mut wall_zero_z0[0..8] {
        for row in plane {
            row[0] = 0;
        }
    }
    // Still unit-capped and divergence-free on all 125 cells:
    assert!(verify_5cell_conducting_box_circulation(&wall_zero_z0).is_ok());
    // Must fail the (y = 0, z = 0) one-sided boundary stencil check:
    assert!(!kernel::verify_planar_f3_stencil(&wall_zero_z0, 0, 0));

    // Bulk vs. one-sided wall reconstruction regression on the verified (1, -1, 1) stencil:
    // Both satisfy B_x(y) = psi_0(y) - psi_1(y) + psi_2(y) = 1 - 2 * psi_1(y), but the profiles
    // differ: for the bulk quartic w_q(y) = 5 y (1 - y)(1 + y (1 - y)), B_x^{bulk}(0) = 0 and
    // B_x^{bulk}(1/2) = -25/16, whereas for the authored minimax wall basis (P(y) = y / 4, p_0 = 0)
    // psi_w(0) = (5/4, 0, -1/4) and psi_w(1/2) = (35/32, -6/32, 3/32), yielding
    // B_x^{wall}(0) = 1 and B_x^{wall}(1/2) = 11/8.
    let wall_planes = kernel::build_planar_f3_planes([1, -1, 1, -1, 0]);
    let s0 = wall_planes[0][0][0] as i64;
    let s1 = wall_planes[0][1][0] as i64;
    let s2 = wall_planes[0][2][0] as i64;
    assert_eq!((s0, s1, s2), (1, -1, 1));
    // Wall basis scaled by 4 at y = 0: [5, 0, -1] (sums to 4).
    let wall_psi_0: [i64; 3] = [5, 0, -1];
    assert_eq!(wall_psi_0[0] + wall_psi_0[1] + wall_psi_0[2], 4);
    let bx_wall_0_num = s0 * wall_psi_0[0] + s1 * wall_psi_0[1] + s2 * wall_psi_0[2];
    assert_eq!(bx_wall_0_num, 4 - 2 * wall_psi_0[1]);
    assert_eq!(bx_wall_0_num, 4); // B_x^{wall}(0) = 4/4 = 1 != 0 = -w_q(0).
    // Wall basis scaled by 32 at y = 1/2: [35, -6, 3] (sums to 32).
    let wall_psi_half: [i64; 3] = [35, -6, 3];
    assert_eq!(wall_psi_half[0] + wall_psi_half[1] + wall_psi_half[2], 32);
    let bx_wall_half_num = s0 * wall_psi_half[0] + s1 * wall_psi_half[1] + s2 * wall_psi_half[2];
    assert_eq!(bx_wall_half_num, 32 - 2 * wall_psi_half[1]);
    assert_eq!(bx_wall_half_num, 44); // B_x^{wall}(1/2) = 44/32 = 11/8 != -25/16 = -w_q(1/2).
    // Bulk quartic basis scaled by 64 at y = 1/2: w_q(1/2) = 25/16 => psi_bulk(1/2) = [-9/64, 82/64, -9/64].
    let bulk_planes = kernel::build_planar_f3_planes([-1, 1, -1, 1, 0]);
    let b0 = bulk_planes[0][1][1] as i64;
    let b1 = bulk_planes[0][2][1] as i64;
    let b2 = bulk_planes[0][3][1] as i64;
    let bulk_psi_half: [i64; 3] = [-9, 82, -9];
    assert_eq!(bulk_psi_half[0] + bulk_psi_half[1] + bulk_psi_half[2], 64);
    let bx_bulk_half_num = b0 * bulk_psi_half[0] + b1 * bulk_psi_half[1] + b2 * bulk_psi_half[2];
    assert_eq!(bx_bulk_half_num, 64 - 2 * bulk_psi_half[1]);
    assert_eq!(bx_bulk_half_num, -100); // B_x^{bulk}(1/2) = -100/64 = -25/16 = -w_q(1/2).
}

proptest! {
    #[test]
    fn prop_unpinned_core_entropy_and_regime_consistency(
        s_den in 1_u64..=200,
        delta in 1_u64..=400,
    ) {
        let s_num = s_den + delta;
        let audit = audit_unpinned_singular_shock_core(UnpinnedShockCoreParams { s_num, s_den })
            .expect("every s > 1 passes exact entropy factorization");
        prop_assert!(audit.t_minus_num > 0 && audit.t_plus_num > 0);
        if 15 * s_num < 19 * s_den {
            let subcritical = matches!(
                audit.regime,
                UnpinnedShockRegime::SubcriticalSonicFreeCore { d_plus_num, .. } if d_plus_num > 0
            );
            prop_assert!(subcritical);
        } else if 15 * s_num == 19 * s_den {
            prop_assert_eq!(audit.regime, UnpinnedShockRegime::EquilibriumSonicThreshold);
        } else {
            prop_assert_eq!(
                audit.regime,
                UnpinnedShockRegime::SupercriticalDownstreamSubsonic {
                    in_transonic_band: 5 * s_num <= 9 * s_den,
                }
            );
        }
    }
}
