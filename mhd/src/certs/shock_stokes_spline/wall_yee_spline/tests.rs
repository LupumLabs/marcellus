use super::{
    AffineCorridorFrame, AffineCorridorStepParams, CellBoundarySide, CellWallMask, CirculationFace,
    DyadicIv, FoldCofactorIntervalParams, FoldKrawczyk4DParams, FoldOrientation,
    GuideFieldCorridorParams, HighOrderSplineEval1D, HighOrderSplineKind,
    MAX_HIGH_ORDER_SPLINE_DEN, MAX_QUOTIENT_SCALE_BITS, MAX_SPLINE_EVAL_DEN, MacCartanMarginParams,
    ReproducingCellClass, ReproducingSplineOrder, ResistiveSbpWallRateParams, SbpBoxOrder,
    SbpPolarizedStabilityParams, SeamFoldParams, SignedI256, SplineOrder, WallCertError,
    WallCertReject, WallRt0ReactionParams, WhitneySmoothHelicityParams, Width4ParityClass,
    WindingExclusionParams, YeeConsistencyFloorParams, YeeFloorRegime, classify_axis_cell,
    classify_width4_c2_parity_perturbation, enclose_close_biermann_weight,
    eval_1d_high_order_c2_spline_exact, eval_1d_reproducing_c1_spline_exact,
    eval_1d_spline_basis_exact, stencil_first_global_node, verify_4d_fold_cofactor_sign,
    verify_4d_fold_krawczyk, verify_affine_corridor_step, verify_circulation_weak_duality,
    verify_guide_field_slab_corridor, verify_interval_quotient_enclosure,
    verify_mac_cartan_anisotropic_margin, verify_q1_nonneg_cone, verify_resistive_sbp_wall_rate,
    verify_sbp_1d_operator_contract, verify_sbp_normal_only_wall_traction,
    verify_sbp_polarized_stability_constant, verify_sbp_two_point_maxwell_pointwise,
    verify_seam_fold_certificate, verify_trace_free_3x3_jacobian_envelope,
    verify_wall_cell_div_free, verify_whitney_smooth_helicity_ledger_bound,
    verify_winding_exclusion, verify_yee_slab_consistency_floor, verify_yee_wall_rt0_reaction,
};

#[test]
fn h1_h2_wall_rt0_reaction_mac_cartan_and_resistive_sbp_certify_and_reject() {
    // 1. Exact H1 lumped vs RT0 wall pressure & reaction gap:
    //    by = (1, 3), bz = (-2, 4), den = 2:
    //    p_h_x4 = 1 + 9 + 4 + 16 = 30,
    //    p_rt_x6 = (1 + 3 + 9) + (4 - 8 + 16) = 13 + 12 = 25,
    //    gap_x12 = (3 - 1)^2 + (4 - (-2))^2 = 4 + 36 = 40 = 3*30 - 2*25!
    let rt0_ok = WallRt0ReactionParams {
        by_m_num: 1,
        by_p_num: 3,
        bz_m_num: -2,
        bz_p_num: 4,
        den: 2,
        p_h_num_x4: [30, 0, 0, 0],
        p_rt_num_x6: [25, 0, 0, 0],
        gap_num_x12: [40, 0, 0, 0],
    };
    verify_yee_wall_rt0_reaction(rt0_ok).expect("exact RT0 gap identity certifies");
    let mut rt0_bad_gap = rt0_ok;
    rt0_bad_gap.gap_num_x12 = [39, 0, 0, 0];
    assert_eq!(
        verify_yee_wall_rt0_reaction(rt0_bad_gap),
        Err(WallCertError::MarginFailed)
    );
    let mut rt0_zero_den = rt0_ok;
    rt0_zero_den.den = 0;
    assert_eq!(
        verify_yee_wall_rt0_reaction(rt0_zero_den),
        Err(WallCertError::Domain)
    );
    // Extreme signed-input regression 1: all four components equal to i64::MIN (-2^63):
    //   p_h_x4 = 4 * 2^126 = 2^128, p_rt_x6 = 6 * 2^126 = 3 * 2^127, gap_x12 = 0 (all > u128!).
    let rt0_all_min = WallRt0ReactionParams {
        by_m_num: i64::MIN,
        by_p_num: i64::MIN,
        bz_m_num: i64::MIN,
        bz_p_num: i64::MIN,
        den: 1,
        p_h_num_x4: [0, 0, 1, 0],
        p_rt_num_x6: [0, 1_u64 << 63, 1, 0],
        gap_num_x12: [0, 0, 0, 0],
    };
    verify_yee_wall_rt0_reaction(rt0_all_min)
        .expect("all-i64::MIN 129-bit claims certify cleanly via U256/U512");
    // Extreme signed-input regression 2: (by_m, by_p) = (bz_m, bz_p) = (i64::MIN, i64::MAX):
    //   p_h_x4 = 2^128 - 2^65 + 2, p_rt_x6 = 2^127 - 2^64 + 2,
    //   gap_x12 = 2 * (2^64 - 1)^2 = 2^129 - 2^66 + 2 (129 bits, requires U256!).
    let rt0_min_max = WallRt0ReactionParams {
        by_m_num: i64::MIN,
        by_p_num: i64::MAX,
        bz_m_num: i64::MIN,
        bz_p_num: i64::MAX,
        den: 1,
        p_h_num_x4: [2, u64::MAX - 1, 0, 0],
        p_rt_num_x6: [2, (1_u64 << 63) - 1, 0, 0],
        gap_num_x12: [2, u64::MAX - 3, 1, 0],
    };
    verify_yee_wall_rt0_reaction(rt0_min_max)
        .expect("(i64::MIN, i64::MAX) 129-bit gap certifies cleanly via U256/U512");

    // 2. H2 aspect-free (7/2) L MAC Cartan margin: 7 * tau * L <= 4 * (1 - gamma).
    //    Exact equality: tau = 1/7, L = 2, gamma = 1/2 => 7*(1/7)*2 = 2 == 4*(1/2)!
    let mac_eq = MacCartanMarginParams {
        tau_num: 1,
        tau_den: 7,
        lip_num: 2,
        lip_den: 1,
        gamma_num: 1,
        gamma_den: 2,
    };
    verify_mac_cartan_anisotropic_margin(mac_eq).expect("exact equality 7*tau*L == 4*(1-gamma)");
    let mut mac_fail = mac_eq;
    mac_fail.gamma_num = 1_001;
    mac_fail.gamma_den = 2_000;
    assert_eq!(
        verify_mac_cartan_anisotropic_margin(mac_fail),
        Err(WallCertError::MarginFailed)
    );
    // Large u64 encoding evaluates cleanly in U512 without overflow.
    let m52 = 1_u64 << 52;
    let mac_wide = MacCartanMarginParams {
        tau_num: m52,
        tau_den: 7 * m52,
        lip_num: 2 * m52,
        lip_den: m52,
        gamma_num: m52,
        gamma_den: 2 * m52,
    };
    verify_mac_cartan_anisotropic_margin(mac_wide)
        .expect("wide 2^52 MAC Cartan encoding certifies cleanly in U512");

    // 3. H2 resistive collocated SBP wall growth-rate bound:
    //    (9/2) * L + 2 * a / L_x + 8 * a^2 / eta <= R.
    //    L = 2, a = 1/2, L_x = 1, eta = 1 => 9 + 1 + 2 = 12 exact!
    let sbp_eq = ResistiveSbpWallRateParams {
        lip_num: 2,
        lip_den: 1,
        a_num: 1,
        a_den: 2,
        lx_num: 1,
        lx_den: 1,
        eta_num: 1,
        eta_den: 1,
        rate_num: 12,
        rate_den: 1,
    };
    verify_resistive_sbp_wall_rate(sbp_eq).expect("exact equality R = 12 passes");
    let mut sbp_fail = sbp_eq;
    sbp_fail.rate_num = 11_999;
    sbp_fail.rate_den = 1_000;
    assert_eq!(
        verify_resistive_sbp_wall_rate(sbp_fail),
        Err(WallCertError::MarginFailed)
    );
    let mut sbp_zero_eta = sbp_eq;
    sbp_zero_eta.eta_num = 0;
    assert_eq!(
        verify_resistive_sbp_wall_rate(sbp_zero_eta),
        Err(WallCertError::Domain)
    );
}

#[test]
fn h3a_zero_ghost_cubic_and_quartic_splines_and_wall_div_free_verify() {
    // Verify partition of unity and exact de Rham incidence phi'_j = psi_{j-1} - psi_j
    // across BOTH orders (CubicC0, QuarticC1) and ALL 3 cell positions (LeftWall, Interior, RightWall)
    // at arbitrary interior rational points t in {0, 1/7, 3/8, 5/9, 1}.
    let orders = [SplineOrder::CubicC0, SplineOrder::QuarticC1];
    let sides = [
        CellBoundarySide::LeftWall,
        CellBoundarySide::Interior,
        CellBoundarySide::RightWall,
    ];
    let samples = [(0_u64, 1_u64), (1, 7), (3, 8), (5, 9), (1, 1)];
    for &order in &orders {
        for &side in &sides {
            for &(tn, td) in &samples {
                let ev = eval_1d_spline_basis_exact(order, side, tn, td)
                    .expect("valid spline evaluation succeeds");
                let node_sum: i128 = ev.node_num[..ev.node_len].iter().sum();
                let edge_sum: i128 = ev.edge_num[..ev.edge_len].iter().sum();
                assert_eq!(node_sum, ev.common_den);
                assert_eq!(edge_sum, ev.common_den);
                for j in 0..ev.node_len {
                    let left = if j > 0 { ev.edge_num[j - 1] } else { 0 };
                    let right = if j < ev.edge_len { ev.edge_num[j] } else { 0 };
                    assert_eq!(ev.dnode_num[j], left - right);
                }
            }
            // Exact cardinal (Kronecker-delta) endpoint interpolation ensures conducting-wall
            // normal-flux zeroing at LeftWall(t = 0) and RightWall(t = 1) and C^0 face values
            // for both CubicC0 and QuarticC1.
            let at_0 = eval_1d_spline_basis_exact(order, side, 0, 1).expect("endpoint t = 0");
            let at_1 = eval_1d_spline_basis_exact(order, side, 1, 1).expect("endpoint t = 1");
            let (idx_0, idx_1) = match side {
                CellBoundarySide::LeftWall => (0_usize, 1_usize),
                CellBoundarySide::Interior => (1_usize, 2_usize),
                CellBoundarySide::RightWall => (1_usize, 2_usize),
            };
            for j in 0..at_0.node_len {
                assert_eq!(
                    at_0.node_num[j],
                    if j == idx_0 { at_0.common_den } else { 0 }
                );
                assert_eq!(
                    at_1.node_num[j],
                    if j == idx_1 { at_1.common_den } else { 0 }
                );
            }
        }
    }

    // Verify exact C^0/C^1 wall-to-interior seam continuity for QuarticC1 across EVERY aligned
    // nodal basis function and EVERY aligned edge flux weight (including weights outside one
    // side's stencil that must vanish with zero slope!).
    // For any degree-3 edge polynomial p(t), the 4-point stencil at t in {0, 1/3, 2/3, 1} recovers
    // exact endpoint derivatives:
    //   2 * p'(0) = -11 p(0) + 18 p(1/3) -  9 p(2/3) +  2 p(1),
    //   2 * p'(1) =  -2 p(0) +  9 p(1/3) - 18 p(2/3) + 11 p(1).
    let q_left: Vec<_> = (0..=3)
        .map(|k| {
            eval_1d_spline_basis_exact(SplineOrder::QuarticC1, CellBoundarySide::LeftWall, k, 3)
                .expect("quartic left wall at k/3")
        })
        .collect();
    let q_int: Vec<_> = (0..=3)
        .map(|k| {
            eval_1d_spline_basis_exact(SplineOrder::QuarticC1, CellBoundarySide::Interior, k, 3)
                .expect("quartic interior at k/3")
        })
        .collect();
    let q_right: Vec<_> = (0..=3)
        .map(|k| {
            eval_1d_spline_basis_exact(SplineOrder::QuarticC1, CellBoundarySide::RightWall, k, 3)
                .expect("quartic right wall at k/3")
        })
        .collect();
    let edge_d0 = |ev: &[super::SplineBasisEval1D], idx: usize| -> i128 {
        -11 * ev[0].edge_num[idx] + 18 * ev[1].edge_num[idx] - 9 * ev[2].edge_num[idx]
            + 2 * ev[3].edge_num[idx]
    };
    let edge_d1 = |ev: &[super::SplineBasisEval1D], idx: usize| -> i128 {
        -2 * ev[0].edge_num[idx] + 9 * ev[1].edge_num[idx] - 18 * ev[2].edge_num[idx]
            + 11 * ev[3].edge_num[idx]
    };

    // Left seam: LeftWall(t = 1) vs Interior(t = 0) on aligned nodes [0, 1, 2, (3)] & edges [0, 1, (2)].
    assert_eq!(q_left[3].common_den, q_int[0].common_den);
    for j in 0..3 {
        assert_eq!(q_left[3].node_num[j], q_int[0].node_num[j]);
        assert_eq!(q_left[3].dnode_num[j], q_int[0].dnode_num[j]);
    }
    assert_eq!(q_int[0].node_num[3], 0);
    assert_eq!(q_int[0].dnode_num[3], 0);
    for k in 0..2 {
        assert_eq!(q_left[3].edge_num[k], q_int[0].edge_num[k]);
        assert_eq!(edge_d1(&q_left, k), edge_d0(&q_int, k));
    }
    assert_eq!(q_int[0].edge_num[2], 0);
    assert_eq!(edge_d0(&q_int, 2), 0);

    // Right seam: Interior(t = 1) vs RightWall(t = 0) on aligned nodes [(0), 1, 2, 3] & edges [(0), 1, 2].
    assert_eq!(q_int[3].common_den, q_right[0].common_den);
    assert_eq!(q_int[3].node_num[0], 0);
    assert_eq!(q_int[3].dnode_num[0], 0);
    for j in 0..3 {
        assert_eq!(q_int[3].node_num[j + 1], q_right[0].node_num[j]);
        assert_eq!(q_int[3].dnode_num[j + 1], q_right[0].dnode_num[j]);
    }
    assert_eq!(q_int[3].edge_num[0], 0);
    assert_eq!(edge_d1(&q_int, 0), 0);
    for k in 0..2 {
        assert_eq!(q_int[3].edge_num[k + 1], q_right[0].edge_num[k]);
        assert_eq!(edge_d1(&q_int, k + 1), edge_d0(&q_right, k));
    }
    // Minimum 2-cell axis (n = 2): direct LeftWall(t = 1) vs RightWall(t = 0) seam shares the
    // exact 3-node / 2-edge stencil with full C^1 edge continuity for QuarticC1.
    for j in 0..3 {
        assert_eq!(q_left[3].node_num[j], q_right[0].node_num[j]);
        assert_eq!(q_left[3].dnode_num[j], q_right[0].dnode_num[j]);
    }
    for k in 0..2 {
        assert_eq!(q_left[3].edge_num[k], q_right[0].edge_num[k]);
        assert_eq!(edge_d1(&q_left, k), edge_d0(&q_right, k));
    }

    // Out-of-range t_num > t_den and t_den > MAX_SPLINE_EVAL_DEN rejected with Domain.
    assert_eq!(
        eval_1d_spline_basis_exact(SplineOrder::CubicC0, CellBoundarySide::LeftWall, 2, 1),
        Err(WallCertError::Domain)
    );
    assert_eq!(
        eval_1d_spline_basis_exact(
            SplineOrder::QuarticC1,
            CellBoundarySide::Interior,
            1,
            MAX_SPLINE_EVAL_DEN + 1,
        ),
        Err(WallCertError::Domain)
    );

    // Wall cell D_2 F = 0 + zero wall normal flux check:
    let mask_x0 = CellWallMask {
        x_wall: [true, false],
        y_wall: [false, false],
        z_wall: [false, false],
    };
    verify_wall_cell_div_free([0, 5], [10, 7], [2, 0], mask_x0)
        .expect("wall cell with fx_m = 0 and (5 - 0) + (7 - 10) + (0 - 2) = 0 passes");
    assert_eq!(
        verify_wall_cell_div_free([1, 6], [10, 7], [2, 0], mask_x0),
        Err(WallCertError::DivergenceFailed)
    );
    assert_eq!(
        verify_wall_cell_div_free([0, 6], [10, 7], [2, 0], mask_x0),
        Err(WallCertError::DivergenceFailed)
    );
    // Extreme cancelling i128 fluxes [0, i128::MAX], [0, 1], [0, i128::MIN] sum to exact 0
    // without order-dependent intermediate i128 overflow.
    verify_wall_cell_div_free([0, i128::MAX], [0, 1], [0, i128::MIN], mask_x0)
        .expect("cancelling extreme i128 fluxes certify exact zero divergence without overflow");
}

#[test]
fn h3b_h4_h5_fold_corridor_quotient_and_close_biermann_certify_and_reject() {
    // 1. 4D fold Krawczyk fixture (r = 1/32, center = 0, q = 1/8 on every row):
    //    B = diag(4r, 0, 2r) + ... with row sums <= 4r = 1/8!
    let fold_ok = FoldKrawczyk4DParams {
        center_abs: [0, 0, 0, 0],
        center_den: 1,
        lip_rows: [
            [1, 0, 0, 0], // 1/8
            [0, 0, 0, 0], // 0
            [1, 0, 1, 0], // 2/16 = 1/8 if lip_den = 16 -> use lip_den = 16!
            [1, 0, 0, 0], // 1/16
        ],
        lip_den: 16,
        radii: [1, 1, 1, 1],
        rad_den: 32,
    };
    verify_4d_fold_krawczyk(fold_ok).expect("4D fold Krawczyk q = 1/8 certifies");
    // Exact contraction equality (row sum == lip_den * r_i) must fail closed with MarginFailed!
    let mut fold_eq_fail = fold_ok;
    fold_eq_fail.lip_rows[0][0] = 16;
    assert_eq!(
        verify_4d_fold_krawczyk(fold_eq_fail),
        Err(WallCertError::MarginFailed)
    );
    // Unequal-radius, nonzero-center regression:
    //   radii = [4, 2, 1, 1] / 8, lip_den = 16, center_den = 16.
    //   Row 0: row_dot = 1*4 + 2*2 = 8 < 16*4 = 64 (strict weighted contraction q_0 = 1/8).
    //   Weighted inclusion on row 0: center_abs[0]/16 + 8/128 == 4/8 = 8/16 at center_abs[0] == 7!
    let fold_weighted_eq = FoldKrawczyk4DParams {
        center_abs: [7, 0, 0, 0],
        center_den: 16,
        lip_rows: [[1, 2, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]],
        lip_den: 16,
        radii: [4, 2, 1, 1],
        rad_den: 8,
    };
    assert_eq!(
        verify_4d_fold_krawczyk(fold_weighted_eq),
        Err(WallCertError::MarginFailed)
    );
    let mut fold_weighted_in = fold_weighted_eq;
    fold_weighted_in.center_abs[0] = 6;
    verify_4d_fold_krawczyk(fold_weighted_in)
        .expect("unequal-radius nonzero-center Krawczyk just inside strict inclusion passes");

    // 2. Non-null guide-field slab-corridor fixture (coord_den = 1024):
    //    ix = [256, 288], iy = [256, 272], tube_x = [224, 320], tube_y = [224, 512],
    //    dx = [-12, 12], dy = [96, 153], old_exit_y = [256, 272], voltage >= 3/16.
    let corr_ok = GuideFieldCorridorParams {
        ix: [256, 288],
        iy: [256, 272],
        tube_x: [224, 320],
        tube_y: [224, 512],
        dx: [-12, 12],
        dy: [96, 153],
        old_exit_y: [256, 272],
        coord_den: 1_024,
        v_min_num: 3,
        v_den: 16,
    };
    verify_guide_field_slab_corridor(corr_ok)
        .expect("guide-field corridor containment, disjoint exits, and voltage certify");
    // Overlapping exits (dy_lo = 16 => new_y_lo = 272 == old_exit_y[1]) fail closed!
    let mut corr_overlap = corr_ok;
    corr_overlap.dy[0] = 16;
    assert_eq!(
        verify_guide_field_slab_corridor(corr_overlap),
        Err(WallCertError::MarginFailed)
    );
    // Zero voltage lower bound fails closed!
    let mut corr_zero_v = corr_ok;
    corr_zero_v.v_min_num = 0;
    assert_eq!(
        verify_guide_field_slab_corridor(corr_zero_v),
        Err(WallCertError::MarginFailed)
    );
    // Regression: B = (8(1 - 2z), 1, 1) on z in [0, 1] leaves tube_x = [-1, 1] at z = 1/2 (x = 2)
    // and reenters at z = 1 (x = 0). Under the required pointwise slope contract L_z * [l_x, u_x]
    // = [-8, 8], containment inside tube_x = [-1, 1] properly fails closed with MarginFailed!
    let corr_exit_reenter = GuideFieldCorridorParams {
        ix: [0, 0],
        iy: [0, 0],
        tube_x: [-1, 1],
        tube_y: [-1, 2],
        dx: [-8, 8],
        dy: [1, 1],
        old_exit_y: [0, 0],
        coord_den: 1,
        v_min_num: 1,
        v_den: 1,
    };
    assert_eq!(
        verify_guide_field_slab_corridor(corr_exit_reenter),
        Err(WallCertError::MarginFailed)
    );

    // 3. Sealed DyadicIv quotient enclosure (closing inverted-Iv bug):
    assert_eq!(
        DyadicIv::new(SignedI256::from_i64(5), SignedI256::from_i64(-1)),
        Err(WallCertReject::Domain)
    );
    let num = DyadicIv::new(SignedI256::from_i64(-3), SignedI256::from_i64(5)).unwrap();
    let den = DyadicIv::new(SignedI256::from_i64(2), SignedI256::from_i64(3)).unwrap();
    let claim_ok = DyadicIv::new(SignedI256::from_i64(-6), SignedI256::from_i64(10)).unwrap();
    let claim_tight = DyadicIv::new(SignedI256::from_i64(-5), SignedI256::from_i64(10)).unwrap();
    let den_zero = DyadicIv::new(SignedI256::from_i64(0), SignedI256::from_i64(3)).unwrap();
    verify_interval_quotient_enclosure(num, den, claim_ok, 2)
        .expect("[-6, 10] encloses 2^2 * [-3, 5] / [2, 3]");
    assert_eq!(
        verify_interval_quotient_enclosure(num, den, claim_tight, 2),
        Err(WallCertError::MarginFailed)
    );
    assert_eq!(
        verify_interval_quotient_enclosure(num, den_zero, claim_ok, 2),
        Err(WallCertError::Domain)
    );
    assert_eq!(
        verify_interval_quotient_enclosure(num, den, claim_ok, MAX_QUOTIENT_SCALE_BITS + 1),
        Err(WallCertError::Domain)
    );
    // Positive-only and negative-only cases where den.hi = 3 (not den.lo = 2) determines the
    // violated endpoint:
    //   [6, 6] / [2, 3] = [2, 3] => [3, 3] violates lower bound (3 * den.hi = 9 > 6);
    //   [-6, -6] / [2, 3] = [-3, -2] => [-3, -3] violates upper bound (-3 * den.hi = -9 < -6).
    let pos_six = DyadicIv::new(SignedI256::from_i64(6), SignedI256::from_i64(6)).unwrap();
    let pos_ok = DyadicIv::new(SignedI256::from_i64(2), SignedI256::from_i64(3)).unwrap();
    let pos_bad_den_hi = DyadicIv::new(SignedI256::from_i64(3), SignedI256::from_i64(3)).unwrap();
    verify_interval_quotient_enclosure(pos_six, den, pos_ok, 0)
        .expect("[2, 3] encloses [6, 6] / [2, 3]");
    assert_eq!(
        verify_interval_quotient_enclosure(pos_six, den, pos_bad_den_hi, 0),
        Err(WallCertError::MarginFailed)
    );
    let neg_six = DyadicIv::new(SignedI256::from_i64(-6), SignedI256::from_i64(-6)).unwrap();
    let neg_ok = DyadicIv::new(SignedI256::from_i64(-3), SignedI256::from_i64(-2)).unwrap();
    let neg_bad_den_hi = DyadicIv::new(SignedI256::from_i64(-3), SignedI256::from_i64(-3)).unwrap();
    verify_interval_quotient_enclosure(neg_six, den, neg_ok, 0)
        .expect("[-3, -2] encloses [-6, -6] / [2, 3]");
    assert_eq!(
        verify_interval_quotient_enclosure(neg_six, den, neg_bad_den_hi, 0),
        Err(WallCertError::MarginFailed)
    );
    // Full-width U256 + scale_bits = 128 regression exercising multi-limb widening product AND
    // 2-word left shift: p = 2^128 - 1, num = [p^2, p^2], den = [p, p], exact scaled quotient = p * 2^128.
    let wide_p = SignedI256::new(false, [u64::MAX, u64::MAX, 0, 0]);
    let wide_p2 = SignedI256::new(false, [1, 0, u64::MAX - 1, u64::MAX]);
    let wide_exact = SignedI256::new(false, [0, 0, u64::MAX, u64::MAX]);
    let wide_minus_1 = SignedI256::new(false, [u64::MAX, u64::MAX, u64::MAX - 1, u64::MAX]);
    let wide_plus_1 = SignedI256::new(false, [1, 0, u64::MAX, u64::MAX]);
    let wide_num = DyadicIv::new(wide_p2, wide_p2).unwrap();
    let wide_den = DyadicIv::new(wide_p, wide_p).unwrap();
    let wide_claim_ok = DyadicIv::new(wide_exact, wide_exact).unwrap();
    let wide_claim_hi_tight = DyadicIv::new(wide_minus_1, wide_minus_1).unwrap();
    let wide_claim_lo_tight = DyadicIv::new(wide_plus_1, wide_plus_1).unwrap();
    verify_interval_quotient_enclosure(wide_num, wide_den, wide_claim_ok, MAX_QUOTIENT_SCALE_BITS)
        .expect("exact wide U256 quotient p^2 / p * 2^128 == p * 2^128 certifies");
    assert_eq!(
        verify_interval_quotient_enclosure(
            wide_num,
            wide_den,
            wide_claim_hi_tight,
            MAX_QUOTIENT_SCALE_BITS,
        ),
        Err(WallCertError::MarginFailed)
    );
    assert_eq!(
        verify_interval_quotient_enclosure(
            wide_num,
            wide_den,
            wide_claim_lo_tight,
            MAX_QUOTIENT_SCALE_BITS,
        ),
        Err(WallCertError::MarginFailed)
    );

    // 4. Close-input Biermann weight (A - L) / (b - a) in Q64:
    //    Equal temperatures => exact [0, 0].
    let eq_w = enclose_close_biermann_weight(1_000_000, 1_000_000)
        .expect("equal positive temperatures return exact [0, 0]");
    assert_eq!(eq_w.lo_q64, 0);
    assert_eq!(eq_w.hi_q64, 0);

    //    Antisymmetry and positive-series accuracy at z = 1/9 (a = 8, b = 10 => z = 2/18 = 1/9 <= 1/8):
    //    Exact (9 - 2 / ln(5/4)) / 2 * 2^64 = 342_738_333_254_882_357.16...
    let w_pos = enclose_close_biermann_weight(8, 10).expect("a = 8, b = 10 lies in |z| <= 1/8");
    let w_neg = enclose_close_biermann_weight(10, 8).expect("a = 10, b = 8 lies in |z| <= 1/8");
    assert_eq!(w_neg.lo_q64, -w_pos.hi_q64);
    assert_eq!(w_neg.hi_q64, -w_pos.lo_q64);
    assert!(w_pos.lo_q64 <= 342_738_333_254_882_357);
    assert!(342_738_333_254_882_358 <= w_pos.hi_q64);
    assert!(w_pos.hi_q64 - w_pos.lo_q64 <= 16);
    // Tiny-gap non-cancellation test: a = 2^50, b = 2^50 + 1 => z = 1 / (2^51 + 1),
    // (A - L)/(b - a) ~= z/6 ~= 2^-51 / 6 => in Q64 ~= 2^13 / 6 = 1365.333...
    let a50 = 1_u64 << 50;
    let w_tiny = enclose_close_biermann_weight(a50, a50 + 1)
        .expect("tiny gap 2^-50 certifies without catastrophic cancellation");
    assert!(w_tiny.lo_q64 <= 1_365 && 1_366 <= w_tiny.hi_q64);
    assert!(w_tiny.hi_q64 - w_tiny.lo_q64 <= 4);

    // Inclusive close-regime boundary |z| = 1/8: a = 7, b = 9 => z = 2/16 = 1/8.
    // Exact (8 - 2 / ln(9/7)) / 2 * 2^64 = 385_921_688_093_745_025.63...
    let w_bdy =
        enclose_close_biermann_weight(7, 9).expect("boundary |z| = 1/8 is inclusively accepted");
    assert!(w_bdy.lo_q64 <= 385_921_688_093_745_025);
    assert!(385_921_688_093_745_026 <= w_bdy.hi_q64);
    assert!(w_bdy.hi_q64 - w_bdy.lo_q64 <= 16);

    // Out of close regime: a = 7, b = 10 => diff = 3, sum = 17, 3*8 = 24 > 17 => OutOfCloseRegime!
    assert_eq!(
        enclose_close_biermann_weight(7, 10),
        Err(WallCertError::OutOfCloseRegime)
    );
    assert_eq!(
        enclose_close_biermann_weight(0, 1),
        Err(WallCertError::Domain)
    );
}

#[test]
fn reproducing_c1_splines_reproduce_polynomials_and_match_c2_seams() {
    // 1. Exact polynomial reproduction (1, x, x^2 for q=2; 1, x, x^2, x^3 for q=3),
    //    exact de Rham incidence phi'_j = psi_{j-1} - psi_j, and cardinal endpoints across
    //    ALL 4 reproducing spline families and ALL valid cell classes!
    let cases: &[(ReproducingSplineOrder, usize, usize)] = &[
        (ReproducingSplineOrder::QuinticNarrowC1, 2, 2),
        (ReproducingSplineOrder::QuinticNarrowC1, 4, 2),
        (ReproducingSplineOrder::QuinticBalancedWallC1, 3, 2),
        (ReproducingSplineOrder::QuinticBalancedWallC1, 5, 2),
        (ReproducingSplineOrder::QuarticQuadraticC1, 3, 3),
        (ReproducingSplineOrder::QuarticQuadraticC1, 6, 3),
        (ReproducingSplineOrder::SixNodeQuinticWallC1, 5, 3),
        (ReproducingSplineOrder::SixNodeQuinticWallC1, 7, 3),
    ];
    let samples = [(0_u64, 1_u64), (1, 5), (3, 7), (5, 8), (1, 1)];

    for &(order, n_cells, max_deg) in cases {
        for cell in 0..n_cells {
            let class = classify_axis_cell(order, n_cells, cell)
                .expect("valid cell classification succeeds");
            let start_node = stencil_first_global_node(order, n_cells, cell)
                .expect("valid stencil start node") as i128;

            for &(tn, td) in &samples {
                let ev = eval_1d_reproducing_c1_spline_exact(order, class, tn, td)
                    .expect("reproducing spline evaluation succeeds");
                let node_sum: i128 = ev.node_num[..ev.node_len].iter().sum();
                let edge_sum: i128 = ev.edge_num[..ev.edge_len].iter().sum();
                assert_eq!(node_sum, ev.common_den);
                assert_eq!(edge_sum, ev.common_den);
                for j in 0..ev.node_len {
                    let left = if j > 0 { ev.edge_num[j - 1] } else { 0 };
                    let right = if j < ev.edge_len { ev.edge_num[j] } else { 0 };
                    assert_eq!(ev.dnode_num[j], left - right);
                    let dleft = if j > 0 { ev.dedge_num[j - 1] } else { 0 };
                    let dright = if j < ev.edge_len { ev.dedge_num[j] } else { 0 };
                    assert_eq!(ev.d2node_num[j], dleft - dright);
                }
                // Check exact reproduction of x^p for p = 1..=max_deg at x = cell + tn / td!
                let x_num = (cell as i128) * (td as i128) + (tn as i128);
                let x_den = td as i128;
                let mut x_pow = x_num;
                let mut d_pow = x_den;
                for p in 1..=max_deg {
                    let mut lhs = 0_i128;
                    for (j, &w_node) in ev.node_num.iter().enumerate().take(ev.node_len) {
                        let node_x = start_node + (j as i128);
                        let mut npow = 1_i128;
                        for _ in 0..p {
                            npow *= node_x;
                        }
                        lhs += npow * w_node;
                    }
                    assert_eq!(
                        lhs * d_pow,
                        ev.common_den * x_pow,
                        "order={order:?} n={n_cells} cell={cell} deg={p} t={tn}/{td}"
                    );
                    x_pow *= x_num;
                    d_pow *= x_den;
                }
            }

            // Explicit cardinal (Kronecker-delta) endpoint interpolation at t = 0 and t = 1:
            // node slot j is one-hot at global node `cell` (t = 0) and `cell + 1` (t = 1) for
            // EVERY stencil class including both conducting walls (enforcing normal-flux zeroing).
            let at_0 =
                eval_1d_reproducing_c1_spline_exact(order, class, 0, 1).expect("endpoint t = 0");
            let at_1 =
                eval_1d_reproducing_c1_spline_exact(order, class, 1, 1).expect("endpoint t = 1");
            for j in 0..at_0.node_len {
                let g_node = start_node + (j as i128);
                assert_eq!(
                    at_0.node_num[j],
                    if g_node == cell as i128 {
                        at_0.common_den
                    } else {
                        0
                    },
                    "cardinal t=0 failed for order={order:?} n={n_cells} cell={cell} j={j}"
                );
                assert_eq!(
                    at_1.node_num[j],
                    if g_node == (cell as i128) + 1 {
                        at_1.common_den
                    } else {
                        0
                    },
                    "cardinal t=1 failed for order={order:?} n={n_cells} cell={cell} j={j}"
                );
            }

            // Exact C^2 potential and C^1 flux seam matching with next cell!
            if cell + 1 < n_cells {
                let next_class = classify_axis_cell(order, n_cells, cell + 1)
                    .expect("next cell classification succeeds");
                let left_ev = eval_1d_reproducing_c1_spline_exact(order, class, 1, 1)
                    .expect("left cell at t=1");
                let right_ev = eval_1d_reproducing_c1_spline_exact(order, next_class, 0, 1)
                    .expect("right cell at t=0");
                let next_start = stencil_first_global_node(order, n_cells, cell + 1)
                    .expect("next cell stencil start node")
                    as i128;
                // Cross-multiply by common_den (handles SixNodeQuinticWallC1 mult 48 vs 12!).
                for g_node in 0..=(n_cells as i128) {
                    let lv = if g_node >= start_node
                        && (g_node - start_node) < (left_ev.node_len as i128)
                    {
                        let idx = (g_node - start_node) as usize;
                        (
                            left_ev.node_num[idx],
                            left_ev.dnode_num[idx],
                            left_ev.d2node_num[idx],
                        )
                    } else {
                        (0, 0, 0)
                    };
                    let rv = if g_node >= next_start
                        && (g_node - next_start) < (right_ev.node_len as i128)
                    {
                        let idx = (g_node - next_start) as usize;
                        (
                            right_ev.node_num[idx],
                            right_ev.dnode_num[idx],
                            right_ev.d2node_num[idx],
                        )
                    } else {
                        (0, 0, 0)
                    };
                    assert_eq!(lv.0 * right_ev.common_den, rv.0 * left_ev.common_den);
                    assert_eq!(lv.1 * right_ev.common_den, rv.1 * left_ev.common_den);
                    assert_eq!(lv.2 * right_ev.common_den, rv.2 * left_ev.common_den);
                }
                for g_edge in 0..(n_cells as i128) {
                    let le = if g_edge >= start_node
                        && (g_edge - start_node) < (left_ev.edge_len as i128)
                    {
                        let idx = (g_edge - start_node) as usize;
                        (left_ev.edge_num[idx], left_ev.dedge_num[idx])
                    } else {
                        (0, 0)
                    };
                    let re = if g_edge >= next_start
                        && (g_edge - next_start) < (right_ev.edge_len as i128)
                    {
                        let idx = (g_edge - next_start) as usize;
                        (right_ev.edge_num[idx], right_ev.dedge_num[idx])
                    } else {
                        (0, 0)
                    };
                    assert_eq!(le.0 * right_ev.common_den, re.0 * left_ev.common_den);
                    assert_eq!(le.1 * right_ev.common_den, re.1 * left_ev.common_den);
                }
            }
        }
    }

    // Fail-closed domain checks on axis minima and inapplicable classes.
    assert_eq!(
        classify_axis_cell(ReproducingSplineOrder::QuinticBalancedWallC1, 2, 0),
        Err(WallCertError::Domain)
    );
    assert_eq!(
        classify_axis_cell(ReproducingSplineOrder::SixNodeQuinticWallC1, 4, 0),
        Err(WallCertError::Domain)
    );
    assert_eq!(
        eval_1d_reproducing_c1_spline_exact(
            ReproducingSplineOrder::QuinticNarrowC1,
            ReproducingCellClass::LeftFirstRing,
            1,
            2,
        ),
        Err(WallCertError::Domain)
    );
    assert_eq!(
        eval_1d_reproducing_c1_spline_exact(
            ReproducingSplineOrder::SixNodeQuinticWallC1,
            ReproducingCellClass::CentralOfThree,
            1,
            2,
        ),
        Err(WallCertError::Domain)
    );
}

#[test]
fn cofactor_folds_affine_corridor_winding_helicity_and_circulation_duality() {
    // 1. Smooth fold witness: d in [-9/8, -7/8], a in [7/8, 9/8], b in [-729/256, -343/256]
    //    -> Birth; flipping sigma_row to -1 leaves orientation invariant; reversing mu -> Annihilation!
    let smooth_birth = FoldCofactorIntervalParams {
        sigma_row: 1,
        d_lo: -9,
        d_hi: -7,
        d_den: 8,
        a_lo: 7,
        a_hi: 9,
        a_den: 8,
        b_lo: -729,
        b_hi: -343,
        b_den: 256,
    };
    assert_eq!(
        verify_4d_fold_cofactor_sign(smooth_birth),
        Ok(FoldOrientation::Birth)
    );
    let mut smooth_odd_parity = smooth_birth;
    smooth_odd_parity.sigma_row = -1;
    assert_eq!(
        verify_4d_fold_cofactor_sign(smooth_odd_parity),
        Ok(FoldOrientation::Birth)
    );
    let mut smooth_annih = smooth_birth;
    smooth_annih.a_lo = -9;
    smooth_annih.a_hi = -7;
    assert_eq!(
        verify_4d_fold_cofactor_sign(smooth_annih),
        Ok(FoldOrientation::Annihilation)
    );
    let mut zero_crossing_b = smooth_birth;
    zero_crossing_b.b_hi = 0;
    assert_eq!(
        verify_4d_fold_cofactor_sign(zero_crossing_b),
        Err(WallCertError::MarginFailed)
    );

    // 2. 12^3 spline seam fold witness on a SINGLE seam-spanning parent box
    //    K = [-1/16, 1/16]^4 centered at the seam root (0, 0, 0, 0):
    //    G_left = (z^2 - mu, x, y), G_right = (2 z^2 - (4/3) z^3 - mu, x, y),
    //    common preconditioner M = [[0,1,0,0],[0,0,1,0],[0,0,0,1/3],[-1,0,0,0]]:
    //    - On K_left (z in [-1/16, 0]): |I - M DF| has entry (2,2) <= 1/3, (3,2) <= 1/8;
    //    - On K_right (z in [0, 1/16]): |I - M DF| has entry (2,2) <= 1/3, (3,2) <= 1/4;
    //    - Same pivot (rows [1,2], cols [0,1], sigma_row = +1): d = 1, a = -1,
    //      left b = 2, right b in [7/2, 4] -> Birth!
    let left_lip = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 8, 0], [0, 0, 3, 0]];
    let right_lip = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 8, 0], [0, 0, 6, 0]];
    let left_c = FoldCofactorIntervalParams {
        sigma_row: 1,
        d_lo: 1,
        d_hi: 1,
        d_den: 1,
        a_lo: -1,
        a_hi: -1,
        a_den: 1,
        b_lo: 2,
        b_hi: 2,
        b_den: 1,
    };
    let right_c = FoldCofactorIntervalParams {
        sigma_row: 1,
        d_lo: 1,
        d_hi: 1,
        d_den: 1,
        a_lo: -1,
        a_hi: -1,
        a_den: 1,
        b_lo: 7,
        b_hi: 8,
        b_den: 2,
    };
    let seam_ok = SeamFoldParams {
        center_abs: [0, 0, 0, 0],
        center_den: 1,
        radii: [1, 1, 1, 1],
        rad_den: 16,
        left_lip_rows: left_lip,
        right_lip_rows: right_lip,
        lip_den: 24,
        left_cofactor: left_c,
        right_cofactor: right_c,
    };
    assert_eq!(
        verify_seam_fold_certificate(seam_ok),
        Ok(FoldOrientation::Birth)
    );
    // Mixed-pivot parity mismatch MUST fail closed with Domain!
    let mut seam_mixed_pivot = seam_ok;
    seam_mixed_pivot.right_cofactor.sigma_row = -1;
    assert_eq!(
        verify_seam_fold_certificate(seam_mixed_pivot),
        Err(WallCertError::Domain)
    );
    // z |z| - mu counterexample: opposite curvatures (left b = -2, right b = +2) MUST fail!
    let mut seam_z_abs_z = seam_ok;
    seam_z_abs_z.left_cofactor.b_lo = -2;
    seam_z_abs_z.left_cofactor.b_hi = -2;
    assert_eq!(
        verify_seam_fold_certificate(seam_z_abs_z),
        Err(WallCertError::MarginFailed)
    );
    // Entrywise max across pieces: if left and right are each contractive separately on row 2
    // (16/24 < 1) yet their entrywise max [16, 16, 0, 0]/24 has row sum 32/24 > 1, MUST fail!
    let mut seam_cross_lip = seam_ok;
    seam_cross_lip.left_lip_rows = [[0, 0, 0, 0], [0, 0, 0, 0], [16, 0, 0, 0], [0, 0, 0, 0]];
    seam_cross_lip.right_lip_rows = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 16, 0, 0], [0, 0, 0, 0]];
    assert_eq!(
        verify_seam_fold_certificate(seam_cross_lip),
        Err(WallCertError::MarginFailed)
    );

    // 3. 100-slab alternating shear corridor: composable AffineCorridorFrame stays
    //    bounded by (2, 2) and ends at [[0, 1], [-1, -1]] with radii (1, 2) (vs Fibonacci > 5e20!).
    let upper = [[1_i64, 1], [0, 1]];
    let lower = [[1_i64, 0], [-1, 1]];
    let mut frame =
        AffineCorridorFrame::from_i64([[1, 0], [0, 1]], 1).expect("unit initial affine frame");
    for slab in 0..100 {
        let step = if slab % 2 == 0 { upper } else { lower };
        frame = verify_affine_corridor_step(AffineCorridorStepParams {
            frame,
            step,
            step_den: 1,
            cap_num: [2, 2],
            cap_den: 1,
        })
        .expect("100 alternating shear slabs stay inside radius cap (2, 2)");
        assert_eq!(frame.common_den, [1, 0, 0, 0]);
    }
    let expected_end =
        AffineCorridorFrame::from_i64([[0, 1], [-1, -1]], 1).expect("expected end frame");
    assert_eq!(frame, expected_end);
    // Extreme 2^127 SignedI256 regression (reduces common factor 2^126 cleanly to den = 1!):
    // frame = step = [[i64::MIN, i64::MIN], [i64::MIN, 0]], den = 2^63 => exact product [[2, 1], [1, 1]] / 1.
    let extreme_mat = [[i64::MIN, i64::MIN], [i64::MIN, 0]];
    let extreme_in =
        AffineCorridorFrame::from_i64(extreme_mat, 1_u64 << 63).expect("valid wide initial frame");
    let extreme_res = verify_affine_corridor_step(AffineCorridorStepParams {
        frame: extreme_in,
        step: extreme_mat,
        step_den: 1_u64 << 63,
        cap_num: [3, 2],
        cap_den: 1,
    })
    .expect("exact 2^127 numerator product reduces and certifies cleanly in U512/SignedI256");
    assert_eq!(
        extreme_res,
        AffineCorridorFrame::from_i64([[2, 1], [1, 1]], 1).expect("reduced [[2,1],[1,1]]/1")
    );
    // Two-step rational-denominator continuation regression (irreducible common_den = 2^64 > u64::MAX!):
    // Step 1: diag(1, 2^32) / 2^32 applied to itself -> diag(1, 2^64) / 2^64 (gcd = 1, cap [1, 1] passes).
    // Step 2: continue with identity step directly on the returned wide AffineCorridorFrame!
    let d32 = 1_u64 << 32;
    let diag_d32 = [[1_i64, 0], [0, d32 as i64]];
    let wide_in = AffineCorridorFrame::from_i64(diag_d32, d32).expect("valid diag(1, 2^32)/2^32");
    let wide_step1 = verify_affine_corridor_step(AffineCorridorStepParams {
        frame: wide_in,
        step: diag_d32,
        step_den: d32,
        cap_num: [1, 1],
        cap_den: 1,
    })
    .expect("step 1 returns irreducible common_den = 2^64 > u64::MAX");
    assert_eq!(wide_step1.common_den, [0, 1, 0, 0]);
    let wide_step2 = verify_affine_corridor_step(AffineCorridorStepParams {
        frame: wide_step1,
        step: [[1, 0], [0, 1]],
        step_den: 1,
        cap_num: [1, 1],
        cap_den: 1,
    })
    .expect("step 2 continues seamlessly from common_den = 2^64 frame");
    assert_eq!(wide_step2, wide_step1);
    // 100-step alternating rational chain (diag(8/9, 1) and diag(9/8, 1)):
    // Without GCD reduction, step 83 would overflow 256 bits (9 * 72^41); with GCD reduction,
    // all 100 steps alternate cleanly between diag(8, 9)/9 and identity!
    let mut rat_frame =
        AffineCorridorFrame::from_i64([[1, 0], [0, 1]], 1).expect("unit initial frame");
    for k in 0..100 {
        let (step, den) = if k % 2 == 0 {
            ([[8_i64, 0], [0, 9]], 9_u64)
        } else {
            ([[9_i64, 0], [0, 8]], 8_u64)
        };
        rat_frame = verify_affine_corridor_step(AffineCorridorStepParams {
            frame: rat_frame,
            step,
            step_den: den,
            cap_num: [1, 1],
            cap_den: 1,
        })
        .expect("GCD reduction keeps alternating 8/9 and 9/8 chain bounded past step 83");
    }
    assert_eq!(
        rat_frame,
        AffineCorridorFrame::from_i64([[1, 0], [0, 1]], 1).expect("returns to exact identity")
    );
    // Intermediate cancellation regression (2*A > 2^256 - 1 cancels with -A back into SignedI256!):
    // A = 2^255, frame = [[A, 0], [A, 1]] / A, step = [[2, -1], [1, 0]] => [[A, -1], [A, 0]] / A (gcd = 1)!
    let a_255 = SignedI256::new(false, [0, 0, 0, 1_u64 << 63]);
    let cancel_in = AffineCorridorFrame {
        entries: [
            [a_255, SignedI256::from_i64(0)],
            [a_255, SignedI256::from_i64(1)],
        ],
        common_den: [0, 0, 0, 1_u64 << 63],
    };
    let cancel_out = verify_affine_corridor_step(AffineCorridorStepParams {
        frame: cancel_in,
        step: [[2, -1], [1, 0]],
        step_den: 1,
        cap_num: [2, 2],
        cap_den: 1,
    })
    .expect("wide 512-bit dot-product accumulation cancels 2*2^255 - 2^255 = 2^255 cleanly");
    assert_eq!(cancel_out.entries[0][0], a_255);
    assert_eq!(cancel_out.entries[0][1], SignedI256::from_i64(-1));
    assert_eq!(cancel_out.entries[1][0], a_255);
    assert_eq!(cancel_out.entries[1][1], SignedI256::from_i64(0));
    // Typed Overflow when reduced irreducible denominator exceeds U256 width (gcd(1, 2^256) == 1).
    let overflow_frame = AffineCorridorFrame {
        entries: [
            [SignedI256::from_i64(1), SignedI256::from_i64(0)],
            [SignedI256::from_i64(0), SignedI256::from_i64(1)],
        ],
        common_den: [0, 0, 0, 1_u64 << 63],
    };
    assert_eq!(
        verify_affine_corridor_step(AffineCorridorStepParams {
            frame: overflow_frame,
            step: [[1, 0], [0, 1]],
            step_den: 2,
            cap_num: [1, 1],
            cap_den: 1,
        }),
        Err(WallCertError::Overflow)
    );

    // 4. Resistive winding exclusion:
    //    Unit torus (period_y=1, period_z=1): initial (11, 8) > terminal slope cap 1/1 -> Ok.
    verify_winding_exclusion(WindingExclusionParams {
        winding_p: 11,
        winding_q: 8,
        period_y: 1,
        period_z: 1,
        slope_cap_num: 1,
        slope_cap_den: 1,
    })
    .expect("|11/8| > 1 on unit torus certifies winding loss");
    //    Anisotropic torus (period_y=1, period_z=2): winding (1, 1) has exact slope 1/2,
    //    so slope_cap = 1/2 MUST fail closed (line exists!).
    assert_eq!(
        verify_winding_exclusion(WindingExclusionParams {
            winding_p: 1,
            winding_q: 1,
            period_y: 1,
            period_z: 2,
            slope_cap_num: 1,
            slope_cap_den: 2,
        }),
        Err(WallCertError::MarginFailed)
    );
    //    Tighter slope_cap = 49/100 < 1/2 excludes winding (1, 1) on (1, 2) torus.
    verify_winding_exclusion(WindingExclusionParams {
        winding_p: 1,
        winding_q: 1,
        period_y: 1,
        period_z: 2,
        slope_cap_num: 49,
        slope_cap_den: 100,
    })
    .expect("49/100 < 1/2 excludes winding (1, 1) on (period_y=1, period_z=2) torus");

    // 5. Smooth-data O(S) Whitney helicity ledger upper cap (accepts cap >= theorem_bound):
    //    |Omega|=1, S=1, B=1, U=1, U2=1, B2=1, E2=1 => theorem bound = (1/4)*(8 + 16 + 3) = 27/4!
    let hel_eq = WhitneySmoothHelicityParams {
        h_num: 27,
        h_den: 4,
        omega_num: 1,
        s_num: 1,
        geom_den: 1,
        b_num: 1,
        u_num: 1,
        field_den: 1,
        u2_num: 1,
        b2_num: 1,
        e2_num: 1,
        deriv_den: 1,
    };
    verify_whitney_smooth_helicity_ledger_bound(hel_eq).expect("exact cap 27/4 == 27/4 passes");
    let mut hel_loose = hel_eq;
    hel_loose.h_num = 28;
    verify_whitney_smooth_helicity_ledger_bound(hel_loose).expect("looser cap 28/4 >= 27/4 passes");
    let mut hel_tight = hel_eq;
    hel_tight.h_num = 26;
    assert_eq!(
        verify_whitney_smooth_helicity_ledger_bound(hel_tight),
        Err(WallCertError::MarginFailed)
    );
    let mut hel_zero = hel_eq;
    hel_zero.h_num = 0;
    assert_eq!(
        verify_whitney_smooth_helicity_ledger_bound(hel_zero),
        Err(WallCertError::MarginFailed)
    );

    // 6. Consistency lower-bound floors (accepts eps <= floor, rejects eps > floor):
    //    Emergent homogeneity N=8, w=2 => M=6, 2M-1=11, exact floor = 11/56 * |tau|.
    //    Test weaker claim (10/56 -> Ok), exact equality (11/56 -> Ok), and overstated (12/56 -> MarginFailed)!
    verify_yee_slab_consistency_floor(YeeConsistencyFloorParams {
        regime: YeeFloorRegime::EmergentHomogeneityBandwidth {
            cells_n: 8,
            half_bandwidth_w: 2,
        },
        tau_num: 1,
        tau_den: 1,
        eps_num: 10,
        eps_den: 56,
    })
    .expect("weaker lower-bound claim 10/56 <= 11/56 passes");
    verify_yee_slab_consistency_floor(YeeConsistencyFloorParams {
        regime: YeeFloorRegime::EmergentHomogeneityBandwidth {
            cells_n: 8,
            half_bandwidth_w: 2,
        },
        tau_num: 1,
        tau_den: 1,
        eps_num: 11,
        eps_den: 56,
    })
    .expect("exact emergent-homogeneity floor 11/56 passes");
    assert_eq!(
        verify_yee_slab_consistency_floor(YeeConsistencyFloorParams {
            regime: YeeFloorRegime::EmergentHomogeneityBandwidth {
                cells_n: 8,
                half_bandwidth_w: 2,
            },
            tau_num: 1,
            tau_den: 1,
            eps_num: 12,
            eps_den: 56,
        }),
        Err(WallCertError::MarginFailed)
    );
    verify_yee_slab_consistency_floor(YeeConsistencyFloorParams {
        regime: YeeFloorRegime::ExceptionalWallLayers {
            cells_n: 7,
            wall_layers_m: 2,
        },
        tau_num: 1,
        tau_den: 1,
        eps_num: 1,
        eps_den: 3,
    })
    .expect("odd N=7, m=2 certifies lower bound 1/(m+1) = 1/3");
    assert_eq!(
        verify_yee_slab_consistency_floor(YeeConsistencyFloorParams {
            regime: YeeFloorRegime::ExceptionalWallLayers {
                cells_n: 7,
                wall_layers_m: 2,
            },
            tau_num: 1,
            tau_den: 1,
            eps_num: 2,
            eps_den: 5,
        }),
        Err(WallCertError::MarginFailed)
    );
    // Q_1(t) nonnegative cone: N=8 => t_max = 6 / (2*(16-1)) = 1/5; N=5 => t_max = 3 / (2*(6-1)) = 3/10.
    verify_q1_nonneg_cone(8, -1, 5).expect("N=8 boundary t = -1/5 passes");
    verify_q1_nonneg_cone(8, -1, 10).expect("N=8 witness t = -1/10 passes");
    assert_eq!(
        verify_q1_nonneg_cone(8, -21, 100),
        Err(WallCertError::MarginFailed)
    );
    verify_q1_nonneg_cone(5, -3, 10).expect("odd N=5 boundary t = -3/10 passes");
    assert_eq!(
        verify_q1_nonneg_cone(5, -31, 100),
        Err(WallCertError::MarginFailed)
    );

    // 7. Exact integral-circulation primal-dual witness:
    //    4-cell cycle 0 -> 1 -> 2 -> 3 -> 0 with weights (10, 5, -2, 3), flow = (+1, +1, +1, +1):
    //    primal = 10 + 5 - 2 + 3 = 16; optimal dual potential p = (0, 0, -2, 0) gives reduced costs
    //    (10 + 0 - 0, 5 + 0 - (-2), -2 + (-2) - 0, 3 + 0 - 0)? Wait: p = (0, 0, 2, 0) gives:
    //    e0: 10 + 0 - 0 = 10, e1: 5 + 0 - 2 = 3, e2: -2 + 2 - 0 = 0, e3: 3 + 0 - 0 = 3 => sum = 16!
    //    Strong duality primal_obj == dual_upper == 16 certifies global optimality!
    let faces = [
        CirculationFace {
            flow: 1,
            weight: 10,
            from_cell: Some(0),
            to_cell: Some(1),
        },
        CirculationFace {
            flow: 1,
            weight: 5,
            from_cell: Some(1),
            to_cell: Some(2),
        },
        CirculationFace {
            flow: 1,
            weight: -2,
            from_cell: Some(2),
            to_cell: Some(3),
        },
        CirculationFace {
            flow: 1,
            weight: 3,
            from_cell: Some(3),
            to_cell: Some(0),
        },
    ];
    let dual_opt = [0_i128, 0, 2, 0];
    let circ = verify_circulation_weak_duality(&dual_opt, &faces)
        .expect("exact solenoidal cycle attains strong duality primal == dual == 16");
    assert_eq!(circ.primal_obj, 16);
    assert_eq!(circ.dual_upper, 16);

    // Non-solenoidal flow fails closed with DivergenceFailed.
    let mut bad_faces = faces;
    bad_faces[0].flow = 0;
    assert_eq!(
        verify_circulation_weak_duality(&dual_opt, &bad_faces),
        Err(WallCertError::DivergenceFailed)
    );
    // Disconnected exterior-to-exterior face fails closed with Domain.
    let detached = [CirculationFace {
        flow: 1,
        weight: 10,
        from_cell: None,
        to_cell: None,
    }];
    assert_eq!(
        verify_circulation_weak_duality(&dual_opt, &detached),
        Err(WallCertError::Domain)
    );
}

#[test]
fn high_order_c2_splines_moments_cardinality_and_seams() {
    let kinds = [
        (HighOrderSplineKind::B5, 2_u32, 3_usize),
        (HighOrderSplineKind::B7, 2, 3),
        (HighOrderSplineKind::B7a, 2, 3),
        (HighOrderSplineKind::B9Unit, 2, 3),
        (HighOrderSplineKind::B9Dyadic, 2, 3),
        (HighOrderSplineKind::C6, 3, 5),
    ];
    for (kind, moment_deg, min_cells) in kinds {
        // Below minimum cell count fails closed.
        assert_eq!(
            eval_1d_high_order_c2_spline_exact(kind, 0, min_cells - 1, 1, 2),
            Err(WallCertError::Domain)
        );
        for n_cells in min_cells..=(min_cells + 3) {
            let mut prev_right: Option<HighOrderSplineEval1D> = None;
            for cell in 0..n_cells {
                // Exact polynomial moment reproduction at multiple rational sample points.
                for (t_num, t_den) in [(0_u64, 1_u64), (1, 4), (1, 2), (3, 5), (1, 1)] {
                    let ev = eval_1d_high_order_c2_spline_exact(kind, cell, n_cells, t_num, t_den)
                        .expect("high-order C^2 spline evaluation succeeds");
                    for p in 0..=moment_deg {
                        let mut lhs = 0_i128;
                        for j in 0..ev.node_len {
                            let node = (ev.first_node + j) as i128;
                            lhs += node.pow(p) * ev.node_num[j];
                        }
                        let x_num = (cell as i128) * (t_den as i128) + (t_num as i128);
                        let den_pow = (t_den as i128).pow(p);
                        assert_eq!(
                            lhs * den_pow,
                            x_num.pow(p) * ev.common_den,
                            "moment p={p} failed for {kind:?} cell={cell}/{n_cells} t={t_num}/{t_den}"
                        );
                    }
                }
                // Cardinality at t = 0 and t = 1.
                let left = eval_1d_high_order_c2_spline_exact(kind, cell, n_cells, 0, 1)
                    .expect("left endpoint");
                let right = eval_1d_high_order_c2_spline_exact(kind, cell, n_cells, 1, 1)
                    .expect("right endpoint");
                for j in 0..left.node_len {
                    let expected = if left.first_node + j == cell {
                        left.common_den
                    } else {
                        0
                    };
                    assert_eq!(left.node_num[j], expected);
                }
                for j in 0..right.node_len {
                    let expected = if right.first_node + j == cell + 1 {
                        right.common_den
                    } else {
                        0
                    };
                    assert_eq!(right.node_num[j], expected);
                }
                // Global C^2 seam continuity across adjacent cells (phi, dphi, psi, dpsi).
                if let Some(prev) = prev_right {
                    for g in 0..=n_cells {
                        let p_val = |ev: &HighOrderSplineEval1D, arr: &[i128; 6]| -> i128 {
                            if g >= ev.first_node && g < ev.first_node + ev.node_len {
                                arr[g - ev.first_node]
                            } else {
                                0
                            }
                        };
                        assert_eq!(
                            p_val(&prev, &prev.node_num) * left.common_den,
                            p_val(&left, &left.node_num) * prev.common_den
                        );
                        assert_eq!(
                            p_val(&prev, &prev.dnode_num) * left.common_den,
                            p_val(&left, &left.dnode_num) * prev.common_den
                        );
                    }
                    for g in 0..n_cells {
                        let e_val = |ev: &HighOrderSplineEval1D, arr: &[i128; 5]| -> i128 {
                            if g >= ev.first_node && g < ev.first_node + ev.edge_len {
                                arr[g - ev.first_node]
                            } else {
                                0
                            }
                        };
                        assert_eq!(
                            e_val(&prev, &prev.edge_num) * left.common_den,
                            e_val(&left, &left.edge_num) * prev.common_den
                        );
                        assert_eq!(
                            e_val(&prev, &prev.dedge_num) * left.common_den,
                            e_val(&left, &left.dedge_num) * prev.common_den
                        );
                    }
                }
                prev_right = Some(right);
            }
        }
    }

    // Domain rejections.
    assert_eq!(
        eval_1d_high_order_c2_spline_exact(HighOrderSplineKind::B9Dyadic, 1, 4, 0, 0),
        Err(WallCertError::Domain)
    );
    assert_eq!(
        eval_1d_high_order_c2_spline_exact(
            HighOrderSplineKind::B9Dyadic,
            1,
            4,
            1,
            MAX_HIGH_ORDER_SPLINE_DEN + 1
        ),
        Err(WallCertError::Domain)
    );
    assert_eq!(
        eval_1d_high_order_c2_spline_exact(HighOrderSplineKind::B9Unit, 1, 4, 5, 4),
        Err(WallCertError::Domain)
    );
}

#[test]
fn trace_free_envelopes_and_parity_rigidity() {
    // Sharp trace-free corner attainment: diag(m, -m, 0) + full off-diagonal m.
    let m = 10_i64;
    let sharp = [[m, m, -m], [m, -m, m], [-m, m, 0]];
    let env = verify_trace_free_3x3_jacobian_envelope(sharp, 10, 30)
        .expect("sharp trace-free Jacobian satisfies exact envelopes");
    assert_eq!(env.diag_l1, 20);
    assert_eq!(env.diag_frob_sq, 200);
    assert_eq!(env.total_l1, 80);
    assert_eq!(env.frob_sq, 800);
    assert_eq!(env.max_row_l1, 30);

    // Nonzero trace fails closed with DivergenceFailed.
    let bad_trace = [[10, 0, 0], [0, 10, 0], [0, 0, -19]];
    assert_eq!(
        verify_trace_free_3x3_jacobian_envelope(bad_trace, 20, 20),
        Err(WallCertError::DivergenceFailed)
    );
    // Entry cap or row cap violation fails closed with MarginFailed.
    assert_eq!(
        verify_trace_free_3x3_jacobian_envelope(sharp, 9, 30),
        Err(WallCertError::MarginFailed)
    );
    assert_eq!(
        verify_trace_free_3x3_jacobian_envelope(sharp, 10, 29),
        Err(WallCertError::MarginFailed)
    );

    // Regression (P2): zero matrix with entry_cap = u64::MAX and row_cap = 0 must succeed
    // without false Overflow on saturating upper-bound products.
    let zero_env = verify_trace_free_3x3_jacobian_envelope([[0; 3]; 3], u64::MAX, 0)
        .expect("zero matrix with u64::MAX entry cap succeeds");
    assert_eq!(zero_env.total_l1, 0);
    assert_eq!(zero_env.frob_sq, 0);

    // Even-degree parity rigidity vs degree-9 escape classification.
    assert_eq!(
        classify_width4_c2_parity_perturbation(0, 11, 0, 0),
        Width4ParityClass::SymmetricDegLe8FloorOver37Thirds
    );
    assert_eq!(
        classify_width4_c2_parity_perturbation(0, 4, 0, 5),
        Width4ParityClass::SymmetricDeg9Sub12Capable
    );
    assert_eq!(
        classify_width4_c2_parity_perturbation(1, 11, 0, 0),
        Width4ParityClass::AsymmetricModePresent
    );
    assert_eq!(
        classify_width4_c2_parity_perturbation(0, 11, -2, 5),
        Width4ParityClass::AsymmetricModePresent
    );
}

#[test]
fn collocated_sbp_box_contracts_maxwell_traction_and_stability() {
    // SBP 2/1 and SBP 4/2 1D operator contracts + universal cokernel counts.
    for n in [2_usize, 4, 8] {
        let s = verify_sbp_1d_operator_contract(SbpBoxOrder::Sbp21, n).expect("SBP 2/1 contract");
        assert_eq!((s.row_l1_num, s.row_l1_den), (2, 1));
        assert_eq!((s.row_m1_num, s.row_m1_den), (1, 1));
        assert_eq!((s.cokernel_dim_1d, s.checkerboard_min_dim_3d), (2, 8));
    }
    for n in [8_usize, 9, 12] {
        let s = verify_sbp_1d_operator_contract(SbpBoxOrder::Sbp42, n).expect("SBP 4/2 contract");
        assert_eq!((s.weight_scale, s.q_scale), (48, 96));
        assert_eq!((s.row_l1_num, s.row_l1_den), (59, 17));
        assert_eq!((s.row_m1_num, s.row_m1_den), (42, 17));
        assert_eq!((s.cokernel_dim_1d, s.checkerboard_min_dim_3d), (2, 8));
    }
    assert_eq!(
        verify_sbp_1d_operator_contract(SbpBoxOrder::Sbp21, 1),
        Err(WallCertError::Domain)
    );
    assert_eq!(
        verify_sbp_1d_operator_contract(SbpBoxOrder::Sbp42, 7),
        Err(WallCertError::Domain)
    );

    // Exact pointwise two-point Maxwell stress identity.
    let f = verify_sbp_two_point_maxwell_pointwise([3, -5, 7], [2, -1, 4], [-3, 6, 1], [5, 2, -8])
        .expect("exact two-point Maxwell stress holds");
    assert_ne!(f, [0, 0, 0]);

    // Conducting-wall normal-only traction: b[axis] == 0 yields tangential traction 0 and
    // doubled normal pressure -(|b_t|^2); nonzero b[axis] fails closed.
    let p_norm = verify_sbp_normal_only_wall_traction([0, -3, 4], 0).expect("wall traction");
    assert_eq!(p_norm, -25);
    assert_eq!(
        verify_sbp_normal_only_wall_traction([1, -3, 4], 0),
        Err(WallCertError::DivergenceFailed)
    );
    assert_eq!(
        verify_sbp_normal_only_wall_traction([0, -3, 4], 3),
        Err(WallCertError::Domain)
    );

    // Polarized O(h + dt^2) stability constant: (63/17) * (1 + 2 + 3) + 4/2 = 378/17 + 2 = 412/17.
    let stab_ok = SbpPolarizedStabilityParams {
        order: SbpBoxOrder::Sbp42,
        drift_lipschitz_num: [17, 34, 51],
        curl_h_max_num: 68,
        cap_num: 412,
        scale_den: 17,
    };
    verify_sbp_polarized_stability_constant(stab_ok).expect("tight SBP 4/2 stability cap passes");
    let mut stab_bad = stab_ok;
    stab_bad.cap_num = 411;
    assert_eq!(
        verify_sbp_polarized_stability_constant(stab_bad),
        Err(WallCertError::MarginFailed)
    );
}
