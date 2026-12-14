use proptest::prelude::*;

use super::*;

// ---------------------------------------------------------------------------
// &: SBP 4/2 factorization, stabilization, stretched transfer
// ---------------------------------------------------------------------------

#[test]
fn sbp42_factorization_and_noslip_cokernel_certified_across_sizes() {
    for n in [8_usize, 9, 12, 16, 32, 64] {
        let summary = verify_sbp_42_factorization_contract(n).expect("valid SBP 4/2 size");
        assert_eq!(summary.intervals, n);
        assert_eq!(summary.slip_cokernel_dim, 8);
        assert_eq!(summary.strong_noslip_cube_cokernel_dim, 12 * n + 4);
    }
    assert_eq!(
        verify_sbp_42_factorization_contract(7),
        Err(HybridCertError::Domain)
    );
    assert_eq!(
        verify_sbp_42_factorization_contract(MAX_SBP_FACTOR_INTERVALS + 1),
        Err(HybridCertError::Domain)
    );
}

#[test]
fn pressure_stabilization_rejects_reversed_signs_and_certifies_mac_lower_bound() {
    // Unit cube L_max = 1, tau = 1: s_lo <= min(1, 2/5) = 2/5, s_hi >= 13.
    // All-ratio MAC theorem guarantees beta_MAC >= (1 + 1^2)^{-1/2} = 1/sqrt(2) (~0.7071).
    // On a 2x2x2 unit box (h = 1/2), the 1D MAC Laplacian nonzero eigenvalue is 2 / h^2 = 8,
    // so 3D mean-zero pressure modes have mu = 8*k (k = 1, 2, 3) and squared inf-sup
    // 8*k / (1 + 8*k) >= 8/9 > 1/2 = 1 / (1 + L_max^2).
    let mac_2x2x2_min_sq_num = 8_u64;
    let mac_2x2x2_min_sq_den = 9_u64;
    assert!(mac_2x2x2_min_sq_num * 2 > mac_2x2x2_min_sq_den);

    let valid = PressureStabilizationParams {
        continuity_sign: ContinuitySign::PlusPenalty,
        stiffness_order: StiffnessDiffOrder::NarrowMinusWide,
        tau_num: 1,
        tau_den: 1,
        l_max_num: 1,
        l_max_den: 1,
        schur_lo_num: 2,
        schur_lo_den: 5,
        schur_hi_num: 13,
        schur_hi_den: 1,
        mac_beta_lower_num: 7,
        mac_beta_lower_den: 10,
    };
    assert_eq!(
        verify_pressure_stabilization_and_mac_contract(valid),
        Ok(())
    );
    // Verify 7/10 is strictly below the 2x2x2 exact inf-sup sqrt(8/9): (7/10)^2 = 49/100 < 8/9.
    assert!(49 * mac_2x2x2_min_sq_den < 100 * mac_2x2x2_min_sq_num);

    // Reversed continuity sign injects +p^T K p energy -> must fail closed.
    let mut bad_cont = valid;
    bad_cont.continuity_sign = ContinuitySign::MinusPenalty;
    assert_eq!(
        verify_pressure_stabilization_and_mac_contract(bad_cont),
        Err(HybridCertError::SignViolation)
    );

    // Reversed stiffness difference (wide minus narrow) -> must fail closed.
    let mut bad_stiff = valid;
    bad_stiff.stiffness_order = StiffnessDiffOrder::WideMinusNarrow;
    assert_eq!(
        verify_pressure_stabilization_and_mac_contract(bad_stiff),
        Err(HybridCertError::SignViolation)
    );

    // Claimed certified lower bound 71/100 exceeds the universal floor 1/sqrt(2) -> rejected.
    let mut bad_mac = valid;
    bad_mac.mac_beta_lower_num = 71;
    bad_mac.mac_beta_lower_den = 100;
    assert_eq!(
        verify_pressure_stabilization_and_mac_contract(bad_mac),
        Err(HybridCertError::MarginFailed)
    );

    // Claimed Schur lower bound > 2/5 fails.
    let mut bad_schur = valid;
    bad_schur.schur_lo_num = 41;
    bad_schur.schur_lo_den = 100;
    assert_eq!(
        verify_pressure_stabilization_and_mac_contract(bad_schur),
        Err(HybridCertError::MarginFailed)
    );

    // Assembled 3x3x3 unit-cube (h = 1/3, tau = 1) exact integer check of the 2/1 stabilized
    // Schur bracket on mean-zero pressures vs constant nullspace and unscaled R_N blowup.
    // 1D modes phi_k = c_k * cos(k*pi*i/3) have exact rational eigenvalues on n = 3:
    let modes: [[i64; 4]; 4] = [[1, 1, 1, 1], [2, 1, -1, -2], [2, -1, -1, 2], [1, -1, 1, -1]];
    let w6: [i64; 4] = [1, 2, 2, 1]; // 6 * W = diag(1, 2, 2, 1) since h = 1/3.
    let mut ell = [0_i64; 4];
    let mut mu = [(0_i64, 1_i64); 4];
    let mut r_unscaled = [(0_i64, 1_i64); 4];
    for (k, p) in modes.iter().enumerate() {
        let m_w6: i64 = (0..4).map(|i| w6[i] * p[i] * p[i]).sum();
        let an_q: i64 = (0..3).map(|i| (p[i + 1] - p[i]).pow(2)).sum::<i64>() * 3;
        // (p^T A_n p) / (p^T W p) = 6 * an_q / m_w6 (exact integer 4*y_k/h^2 in {0, 9, 27, 36}).
        assert_eq!((6 * an_q) % m_w6, 0);
        ell[k] = (6 * an_q) / m_w6;
        // G^T W_int G quadratic form: (1/3) * sum_{i=1,2} ((p[i+1]-p[i-1]) / (2/3))^2 = (3/4)*sum.
        let g_sq: i64 = (p[2] - p[0]).pow(2) + (p[3] - p[1]).pow(2);
        // (p^T G^T W_int G p) / (p^T W p) = (18 * g_sq) / (4 * m_w6) = (9 * g_sq) / (2 * m_w6).
        mu[k] = (9 * g_sq, 2 * m_w6);
        r_unscaled[k] = (ell[k] * mu[k].1 - mu[k].0, mu[k].1);
        assert!(r_unscaled[k].0 >= 0);
    }
    // Constant mode (0,0,0) lies in nullspace with eigenvalue 0.
    assert_eq!((ell[0], mu[0].0, r_unscaled[0].0), (0, 0, 0));
    // Unscaled R_N on 1D checkerboard (3,0,0) gives 36 > 13 (and 108 > 13 on (3,3,3)).
    assert_eq!(r_unscaled[3].0, 36 * r_unscaled[3].1);
    // Every mean-zero mode (kx,ky,kz) != (0,0,0) with tau*h^2-scaled K (h^2 = 1/9) lies in [2/5, 13].
    for kx in 0..4 {
        for ky in 0..4 {
            for kz in 0..4 {
                if (kx, ky, kz) == (0, 0, 0) {
                    continue;
                }
                let e_tot = (1 + ell[kx] + ell[ky] + ell[kz]) as i128;
                // Common denominator 2*m_w6 divides 24 for all modes; scale both parts by 24*9.
                let mu_24: i128 = [kx, ky, kz]
                    .iter()
                    .map(|&k| (mu[k].0 as i128) * 24 / (mu[k].1 as i128))
                    .sum();
                let r_scaled_216: i128 = [kx, ky, kz]
                    .iter()
                    .map(|&k| (r_unscaled[k].0 as i128) * 24 / (r_unscaled[k].1 as i128))
                    .sum();
                // s = mu_24 / (24 * e_tot) + r_scaled_216 / 216 = (9*mu_24 + e_tot*r_scaled_216) / (216*e_tot).
                let s_num = 9 * mu_24 + e_tot * r_scaled_216;
                let s_den = 216 * e_tot;
                assert!(5 * s_num >= 2 * s_den && s_num <= 13 * s_den);
            }
        }
    }
}

#[test]
fn stretched_hybrid_transfer_catches_11_6_and_nonnegative_impossibility_witnesses() {
    // 1. Uniform grid: zero distortion, no impossibility flags.
    let uniform = [3_u64; 6];
    let rec_u = verify_stretched_hybrid_transfer_contract(&uniform).expect("uniform valid");
    assert_eq!(rec_u.widths(), &uniform);
    assert!(rec_u.audit().is_uniform);
    assert!(!rec_u.audit().has_affine_shear_distortion);
    assert_eq!(
        rec_u.audit().min_shear_deriv_num,
        rec_u.audit().min_shear_deriv_den
    );
    assert_eq!(
        rec_u.audit().max_shear_deriv_num,
        rec_u.audit().max_shear_deriv_den
    );
    assert!(!rec_u.audit().nearest_neighbor_any_mass_impossible);
    assert!(
        !rec_u
            .audit()
            .arbitrary_bandwidth_wall_local_any_mass_impossible
    );
    assert!(!rec_u.audit().arbitrary_bandwidth_canonical_mass_impossible);

    // 2. repeated [1, 2, 4]*4: exact shear derivative 11/6 at node 4 (and 2/3 at node 2).
    let baseline_rep = [1_u64, 2, 4, 1, 2, 4, 1, 2, 4, 1, 2, 4];
    let rec_rep =
        verify_stretched_hybrid_transfer_contract(&baseline_rep).expect("baseline_trap mesh valid");
    let a = rec_rep.audit();
    assert!(!a.is_uniform);
    assert!(a.has_affine_shear_distortion);
    assert_eq!(a.max_shear_deriv_num * 6, a.max_shear_deriv_den * 11);
    assert_eq!(a.min_shear_deriv_num * 3, a.min_shear_deriv_den * 2);
    assert!(a.nearest_neighbor_any_mass_impossible);
    assert!(!a.arbitrary_bandwidth_wall_local_any_mass_impossible);
    assert!(!a.arbitrary_bandwidth_canonical_mass_impossible);

    // 3. geometric mesh [1, 2, 4, 8, 16]: D(I_vol x) = (r^2 + 1) / (2 r) = 5/4 everywhere.
    let geom = [1_u64, 2, 4, 8, 16];
    let rec_g = verify_stretched_hybrid_transfer_contract(&geom).expect("geom valid");
    assert!(rec_g.audit().has_affine_shear_distortion);
    assert_eq!(
        rec_g.audit().min_shear_deriv_num * 4,
        rec_g.audit().min_shear_deriv_den * 5
    );
    assert_eq!(
        rec_g.audit().max_shear_deriv_num * 4,
        rec_g.audit().max_shear_deriv_den * 5
    );

    // 4. Regression test for [3, 1, 3, 1, 3]: a wider nonnegative wall-local affine-exact
    //    transfer exists (row 1 couples cell 0 and cell 2, non-nearest-neighbor!), so the audit
    //    must flag ONLY nearest-neighbor impossibility and NOT arbitrary-bandwidth impossibility.
    let widths_31313 = [3_u64, 1, 3, 1, 3];
    let m4: [[u64; 5]; 6] = [
        [6, 0, 0, 0, 0],
        [5, 0, 3, 0, 0],
        [1, 4, 3, 0, 0],
        [0, 0, 3, 4, 1],
        [0, 0, 3, 0, 5],
        [0, 0, 0, 0, 6],
    ];
    let two_d = [3_u64, 4, 4, 4, 4, 3];
    let nodes = [0_u64, 3, 4, 7, 8, 11];
    let two_centers = [3_u64, 7, 11, 15, 19];
    for i in 0..6 {
        let row_sum: u64 = m4[i].iter().sum();
        assert_eq!(row_sum, 2 * two_d[i]);
        if (1..=4).contains(&i) {
            let weighted_two_c: u64 = (0..5).map(|k| m4[i][k] * two_centers[k]).sum();
            assert_eq!(weighted_two_c, 2 * row_sum * nodes[i]);
        }
    }
    for k in 0..5 {
        let col_sum: u64 = (0..6).map(|i| m4[i][k]).sum();
        assert_eq!(col_sum, 4 * widths_31313[k]);
    }
    let rec_31313 =
        verify_stretched_hybrid_transfer_contract(&widths_31313).expect("3-1-3-1-3 valid");
    assert!(rec_31313.audit().nearest_neighbor_any_mass_impossible);
    assert!(
        !rec_31313
            .audit()
            .arbitrary_bandwidth_wall_local_any_mass_impossible
    );
    assert!(
        !rec_31313
            .audit()
            .arbitrary_bandwidth_canonical_mass_impossible
    );

    // 5. 3-cell and 5-cell global impossibility witnesses:
    //    - [1, 2, 1]: wall-local arbitrary bandwidth impossible (4 > 2), unrestricted canonical open.
    let rec_121 = verify_stretched_hybrid_transfer_contract(&[1, 2, 1]).expect("1-2-1 valid");
    assert!(rec_121.audit().nearest_neighbor_any_mass_impossible);
    assert!(
        rec_121
            .audit()
            .arbitrary_bandwidth_wall_local_any_mass_impossible
    );
    assert!(
        !rec_121
            .audit()
            .arbitrary_bandwidth_canonical_mass_impossible
    );

    //    - [1, 3, 1]: even unrestricted canonical mass is impossible (5/3 < 3) UNDER interior
    //      affine exactness. Verify explicitly that I_vol on [1, 3, 1] satisfies I_vol(1) = 1
    //      and I_vol^T d = [1, 3, 1] by sacrificing interior affine exactness ((I_vol c)_1 = 2 != 1).
    let ivol4: [[u64; 3]; 4] = [[4, 0, 0], [1, 3, 0], [0, 3, 1], [0, 0, 4]];
    let two_d_131 = [1_u64, 4, 4, 1];
    let two_c_131 = [1_u64, 5, 9];
    for row in ivol4 {
        assert_eq!(row.iter().sum::<u64>(), 4);
    }
    for (k, &hk) in [1_u64, 3, 1].iter().enumerate() {
        let adj: u64 = (0..4).map(|i| ivol4[i][k] * two_d_131[i]).sum();
        assert_eq!(adj, 8 * hk); // 4 * (2 * d^T I_vol)_k == 8 * h_k
    }
    // Interior node 1 sits at x_1 = 1 (8 * x_1 = 8), but 8 * (I_vol c)_1 = 1*1 + 3*5 = 16 != 8.
    let eight_ivol_c1: u64 = (0..3).map(|k| ivol4[1][k] * two_c_131[k]).sum();
    assert_eq!(eight_ivol_c1, 16);
    assert_ne!(eight_ivol_c1, 8);
    let rec_131 = verify_stretched_hybrid_transfer_contract(&[1, 3, 1]).expect("1-3-1 valid");
    assert!(rec_131.audit().nearest_neighbor_any_mass_impossible);
    assert!(
        rec_131
            .audit()
            .arbitrary_bandwidth_wall_local_any_mass_impossible
    );
    assert!(
        rec_131
            .audit()
            .arbitrary_bandwidth_canonical_mass_impossible
    );

    //    - [1, 1, 5, 1, 1]: 5-cell witness impossible for ANY bandwidth (25 > 12, 17/5 < 5).
    let rec_11511 =
        verify_stretched_hybrid_transfer_contract(&[1, 1, 5, 1, 1]).expect("1-1-5-1-1 valid");
    assert!(rec_11511.audit().nearest_neighbor_any_mass_impossible);
    assert!(
        rec_11511
            .audit()
            .arbitrary_bandwidth_wall_local_any_mass_impossible
    );
    assert!(
        rec_11511
            .audit()
            .arbitrary_bandwidth_canonical_mass_impossible
    );

    //    - [1, 1, 4, 1, 1]: 5-cell witness where wall-local arbitrary bandwidth is impossible
    //      (16 > 12) while unrestricted canonical mass stays open (1 + 12/4 = 4 <= 4).
    let rec_11411 =
        verify_stretched_hybrid_transfer_contract(&[1, 1, 4, 1, 1]).expect("1-1-4-1-1 valid");
    assert!(rec_11411.audit().nearest_neighbor_any_mass_impossible);
    assert!(
        rec_11411
            .audit()
            .arbitrary_bandwidth_wall_local_any_mass_impossible
    );
    assert!(
        !rec_11411
            .audit()
            .arbitrary_bandwidth_canonical_mass_impossible
    );

    // Domain rejection checks.
    assert_eq!(
        verify_stretched_hybrid_transfer_contract(&[1, 2]),
        Err(HybridCertError::Domain)
    );
    assert_eq!(
        verify_stretched_hybrid_transfer_contract(&[1, 0, 1]),
        Err(HybridCertError::Domain)
    );
    assert_eq!(
        verify_stretched_hybrid_transfer_contract(&[1, MAX_STRETCHED_WIDTH + 1, 1]),
        Err(HybridCertError::Domain)
    );
}

// ---------------------------------------------------------------------------
// &: 2T shock trapping & sharp subcritical breakdown
// ---------------------------------------------------------------------------

#[test]
fn two_slab_entropy_trap_certifies_6_5_and_5_4_extension() {
    // baseline: 1 < s <= 6/5, rho = 9/16, I/m^2 < 12/37, A <= 5/2.
    let baseline_trap = TwoSlabTrapParams {
        s_num: 6,
        s_den: 5,
        rho_num: 9,
        rho_den: 16,
        i_cap_num: 12,
        i_cap_den: 37,
        a_mat_num: 5,
        a_mat_den: 2,
    };
    let s_baseline = verify_two_slab_entropy_trap(baseline_trap).expect("6/5 trap valid");
    // X_lo = 37/40, X_hi = 43/40.
    assert_eq!(s_baseline.x_lo_num * 40, s_baseline.x_lo_den * 37);
    assert_eq!(s_baseline.x_hi_num * 40, s_baseline.x_hi_den * 43);

    // strict extension: 1 < s <= 5/4, rho = 33/64, I/m^2 < 319/1000, A <= 5/2.
    let extended_trap = TwoSlabTrapParams {
        s_num: 5,
        s_den: 4,
        rho_num: 33,
        rho_den: 64,
        i_cap_num: 319,
        i_cap_den: 1000,
        a_mat_num: 5,
        a_mat_den: 2,
    };
    assert!(verify_two_slab_entropy_trap(extended_trap).is_ok());

    // failure at strictly subcritical s = 63/50: fails for every symmetric rho > 1/2.
    for rho_num in [501_u64, 502, 505, 515, 550] {
        let fail_63_50 = TwoSlabTrapParams {
            s_num: 63,
            s_den: 50,
            rho_num,
            rho_den: 1000,
            i_cap_num: 319,
            i_cap_den: 1000,
            a_mat_num: 5,
            a_mat_den: 2,
        };
        assert_eq!(
            verify_two_slab_entropy_trap(fail_63_50),
            Err(HybridCertError::MarginFailed)
        );
    }
}

#[test]
fn subcritical_two_slab_regime_classifier_matches_exact_landmarks() {
    use SubcriticalTrapRegime::*;
    let landmarks = [
        (6_u64, 5_u64, CertifiedAllBlendAllRangeTrapped),
        (5, 4, CertifiedAllBlendAllRangeTrapped),
        (1255, 1000, UnclassifiedByFixedThresholds),
        (63, 50, ExchangeVsSonicDisjointCertified),
        (631, 500, FlatEntropyCeilingSonicCollapse),
        (101, 80, FlatEntropyCeilingSonicCollapse),
        (19, 15, DownstreamSonicOrSupercritical),
        (3, 2, DownstreamSonicOrSupercritical),
    ];
    for (a_num, a_den) in [(5_u64, 2_u64), (1, 1)] {
        for (s_num, s_den, expected) in landmarks {
            assert_eq!(
                classify_subcritical_two_slab_regime(s_num, s_den, a_num, a_den),
                Ok(expected)
            );
        }
    }
    // Small coupling (A = 1/100 at s = 63/50) and large coupling (A = 3 at s = 5/4) fall outside
    // fixed thresholds, yet caller-supplied boxes still certify trapping directly.
    for (s_n, s_d, rho_n, rho_d, a_n, a_d) in [
        (63_u64, 50_u64, 5001_u64, 10_000_u64, 1_u64, 100_u64),
        (5, 4, 33, 64, 3, 1),
    ] {
        assert_eq!(
            classify_subcritical_two_slab_regime(s_n, s_d, a_n, a_d),
            Ok(UnclassifiedByFixedThresholds)
        );
        assert!(
            verify_two_slab_entropy_trap(TwoSlabTrapParams {
                s_num: s_n,
                s_den: s_d,
                rho_num: rho_n,
                rho_den: rho_d,
                i_cap_num: 319,
                i_cap_den: 1000,
                a_mat_num: a_n,
                a_mat_den: a_d,
            })
            .is_ok()
        );
    }
    // Flat-ceiling sonic collapse at s = 101/80 is material-independent (holds even at A = 1/100).
    assert_eq!(
        classify_subcritical_two_slab_regime(101, 80, 1, 100),
        Ok(FlatEntropyCeilingSonicCollapse)
    );
    for (s_n, s_d, a_n, a_d) in [
        (1, 1, 5, 2),
        (5, 4, 0, 1),
        (5, 4, 1, MAX_SHOCK_RATIO_DEN + 1),
    ] {
        assert_eq!(
            classify_subcritical_two_slab_regime(s_n, s_d, a_n, a_d),
            Err(HybridCertError::Domain)
        );
    }
}

#[test]
fn collapse_high_mach_and_transonic_escape_face_verified() {
    use CollapseHighMachVerdict::*;
    // Long-range, short-range, open window, and scale-invariance regressions (2^62/2^63, 2^61/2^63).
    let mach_cases = [
        (3, 67, 1, 3, ExcludedLongRange),
        (1, 4, 1, 1_u64 << 55, ExcludedShortRange),
        (3, 67, 1, 10, IntermediateWindowOpen),
        (
            1_u64 << 62,
            1_u64 << 63,
            1_u64 << 62,
            1_u64 << 63,
            IntermediateWindowOpen,
        ),
        (1_u64 << 61, 1_u64 << 63, 2, 1_u64 << 56, ExcludedShortRange),
    ];
    for (a_num, a_den, lambda_num, lambda_den, expected) in mach_cases {
        assert_eq!(
            verify_collapse_high_mach_exclusion(CollapseHighMachParams {
                s_num: 6,
                s_den: 1,
                a_num,
                a_den,
                lambda_num,
                lambda_den,
            }),
            Ok(expected)
        );
    }

    // exit face at u = 3/4 (512-box cone), boundary failure at T = 39/160, and
    // signed extremes (i64::MIN / u64::MAX) verifying zero i128 underflow and exact cancellation.
    let exit_cases = [
        (7, 32, -111, 12_000, 1, 200, Ok(())),
        (
            39,
            160,
            -111,
            12_000,
            1,
            200,
            Err(HybridCertError::MarginFailed),
        ),
        (7, 32, i64::MIN, u64::MAX, i64::MIN, u64::MAX, Ok(())),
        (7, 32, i64::MIN, u64::MAX, i64::MAX, u64::MAX, Ok(())),
        (
            7,
            32,
            -i64::MAX,
            u64::MAX,
            i64::MAX,
            u64::MAX,
            Err(HybridCertError::MarginFailed),
        ),
    ];
    for (t_num, t_den, q_num, q_den, p_num, p_den, expected) in exit_cases {
        assert_eq!(
            verify_transonic_escape_exit(TransonicEscapeExitParams {
                t_num,
                t_den,
                q_num,
                q_den,
                p_num,
                p_den,
            }),
            expected
        );
    }
}

// ---------------------------------------------------------------------------
// &: Extremal splines, wall minimax, C^2-flux floor
// ---------------------------------------------------------------------------

#[test]
fn splines_verify_cardinality_c2_seams_and_quadratic_reproduction() {
    let kinds = [
        ExtremalSplineKind::B9DyadicMinimax5,
        ExtremalSplineKind::B9DyadicMinimax7,
        ExtremalSplineKind::B9TunedMinimax5,
        ExtremalSplineKind::B11Minimax5,
        ExtremalSplineKind::B15Minimax5,
        ExtremalSplineKind::C2FluxDeg13,
    ];
    let n_cells = 5_usize;
    for kind in kinds {
        for cell in 0..n_cells {
            for t_num in [0_u64, 1, 3, 8, 13, 16] {
                let ev = eval_1d_extremal_spline_exact(kind, cell, n_cells, t_num, 16)
                    .expect("valid spline evaluation");
                assert_eq!(
                    ev.c2_flux_seam_matched,
                    matches!(kind, ExtremalSplineKind::C2FluxDeg13)
                );
                // Check exact linear and quadratic nodal reproduction:
                // sum_j phi_j(t) * (first_node + j)^k == (cell + t)^k for k = 1, 2.
                let x_num = (cell as i128) * 16 + (t_num as i128);
                let mut lin = 0_i128;
                let mut quad = 0_i128;
                for j in 0..4 {
                    let node = (ev.first_node + j) as i128;
                    lin += ev.node_num[j] * node;
                    quad += ev.node_num[j] * node * node;
                }
                assert_eq!(lin * 16, ev.common_den * x_num);
                assert_eq!(quad * 256, ev.common_den * x_num * x_num);
            }
        }
        // Check exact C^2 nodal continuity (0th, 1st, AND 2nd derivatives) across every seam
        // (left wall-bulk, bulk-bulk, and reflected right bulk-wall), plus exact C^3 nodal /
        // C^2 flux continuity (3rd derivatives) for C2FluxDeg13.
        for seam in 1..n_cells {
            let left = eval_1d_extremal_spline_exact(kind, seam - 1, n_cells, 1, 1)
                .expect("left seam eval");
            let right =
                eval_1d_extremal_spline_exact(kind, seam, n_cells, 0, 1).expect("right seam eval");
            for g in 0..=n_cells {
                let sample = |ev: &ExtremalSplineEval1D, arr: &[i128; 4]| -> i128 {
                    if g >= ev.first_node && g < ev.first_node + 4 {
                        arr[g - ev.first_node]
                    } else {
                        0
                    }
                };
                assert_eq!(
                    sample(&left, &left.node_num) * right.common_den,
                    sample(&right, &right.node_num) * left.common_den
                );
                assert_eq!(
                    sample(&left, &left.dnode_num) * right.common_den,
                    sample(&right, &right.dnode_num) * left.common_den
                );
                assert_eq!(
                    sample(&left, &left.d2node_num) * right.common_den,
                    sample(&right, &right.d2node_num) * left.common_den
                );
                if matches!(kind, ExtremalSplineKind::C2FluxDeg13) {
                    assert_eq!(
                        sample(&left, &left.d3node_num) * right.common_den,
                        sample(&right, &right.d3node_num) * left.common_den
                    );
                    assert_eq!(sample(&left, &left.d3node_num), 0);
                    assert_eq!(sample(&right, &right.d3node_num), 0);
                }
            }
        }
    }
    // Variant-specific exact rational fingerprints distinguishing all 6 bulk/wall tables at t = 1/2.
    let fingerprints = [
        (
            ExtremalSplineKind::B9DyadicMinimax5,
            5_i128,
            32_i128,
            13_i128,
            32_i128,
        ),
        (ExtremalSplineKind::B9DyadicMinimax7, 5, 32, 831, 2048),
        (ExtremalSplineKind::B9TunedMinimax5, 81, 512, 13, 32),
        (ExtremalSplineKind::B11Minimax5, 9, 64, 13, 32),
        (ExtremalSplineKind::B15Minimax5, 73, 512, 13, 32),
        (ExtremalSplineKind::C2FluxDeg13, 5, 32, 101, 256),
    ];
    for (kind, bd_n, bd_d, wn_n, wn_d) in fingerprints {
        let bulk = eval_1d_extremal_spline_exact(kind, 2, 5, 1, 2).expect("bulk half eval");
        let wall = eval_1d_extremal_spline_exact(kind, 0, 5, 1, 2).expect("wall half eval");
        assert_eq!(bulk.dnode_num[0] * bd_d, bd_n * bulk.common_den);
        assert_eq!(wall.node_num[0] * wn_d, wn_n * wall.common_den);
    }
    let b9_bulk = eval_1d_extremal_spline_exact(ExtremalSplineKind::B9DyadicMinimax5, 2, 5, 0, 1)
        .expect("bulk eval");
    assert!(
        !b9_bulk.c2_flux_seam_matched && b9_bulk.common_den == 4 && b9_bulk.d3node_num[3] == -90
    );
    assert_eq!(
        eval_1d_extremal_spline_exact(ExtremalSplineKind::B9DyadicMinimax5, 0, 2, 0, 1),
        Err(HybridCertError::Domain)
    );
    assert_eq!(
        eval_1d_extremal_spline_exact(
            ExtremalSplineKind::B15Minimax5,
            1,
            5,
            1,
            MAX_EXTREMAL_SPLINE_DEN + 1
        ),
        Err(HybridCertError::Domain)
    );
}

#[test]
fn wall_jet_minimax_identifies_t_over_4_as_unique_optimum() {
    // minimax wall P(t) = t/4: p0 = 0, p1 = 1/4 -> ||psi0||_1 = 3/2, ||dpsi0||_1 = 1, v'_Alt = 0.
    let opt = verify_wall_jet_minimax_contract(0, 1, 1, 4).expect("minimax wall valid");
    assert!(opt.is_unique_minimax_optimum);
    assert_eq!(2 * opt.psi0_l1_scaled, 3 * opt.scale);
    assert_eq!(opt.dpsi0_l1_scaled, opt.scale);
    assert_eq!(opt.alt_deriv_scaled, 0);

    // Legacy B5 wall P = 0: p0 = 0, p1 = 0 -> ||dpsi0||_1 = 2 (double the minimax optimum!).
    let b5 = verify_wall_jet_minimax_contract(0, 1, 0, 1).expect("B5 wall valid");
    assert!(!b5.is_unique_minimax_optimum);
    assert_eq!(2 * b5.psi0_l1_scaled, 3 * b5.scale);
    assert_eq!(b5.dpsi0_l1_scaled, 2 * b5.scale);
    assert_eq!(b5.alt_deriv_scaled, 2 * b5.scale);

    // Explicit wall-jet domain-cap boundaries.
    assert!(verify_wall_jet_minimax_contract(MAX_WALL_JET_NUM_ABS, MAX_WALL_JET_DEN, 0, 1).is_ok());
    assert_eq!(
        verify_wall_jet_minimax_contract(0, MAX_WALL_JET_DEN + 1, 0, 1),
        Err(HybridCertError::Domain)
    );
    assert_eq!(
        verify_wall_jet_minimax_contract(MAX_WALL_JET_NUM_ABS + 1, 1, 0, 1),
        Err(HybridCertError::Domain)
    );
}

#[test]
fn single_piece_c2_flux_deg10_floor_holds_across_all_regimes() {
    use SinglePieceC2WitnessPoint::*;
    // Isolate all three witness branches (including eta1 = 331/27 where dw14 = 0 so
    // only MidThreeSixteenthsQuarter certifies > 342/25) plus boundary crossing regimes.
    let cases = [
        (-1000, 1, Some(MidQuarterHalf)),
        (-20, 1, Some(MidQuarterHalf)),
        (-3, 2, None),
        (0, 1, Some(MidQuarterQuarter)),
        (1, 2, None),
        (5, 4, None),
        (13, 10, None),
        (2, 1, None),
        (12, 1, None),
        (331, 27, Some(MidThreeSixteenthsQuarter)),
        (14, 1, None),
        (1000, 1, None),
    ];
    for (num, den, expected_pt) in cases {
        let w = verify_single_piece_c2_flux_deg10_floor(num, den)
            .expect("every eta1 exceeds 342/25 = 13.68");
        assert_eq!((w.floor_num, w.floor_den), (342, 25));
        if let Some(pt) = expected_pt {
            assert_eq!(w.witness_point, pt);
        }
    }
    assert!(
        verify_single_piece_c2_flux_deg10_floor(MAX_C2_FLOOR_NUM_ABS, MAX_C2_FLOOR_DEN).is_ok()
    );
    for (n, d) in [(0, MAX_C2_FLOOR_DEN + 1), (MAX_C2_FLOOR_NUM_ABS + 1, 1)] {
        assert_eq!(
            verify_single_piece_c2_flux_deg10_floor(n, d),
            Err(HybridCertError::Domain)
        );
    }
}

#[test]
fn elementary_degree_free_bulk_floor_verified() {
    let at_min = verify_degree_free_elementary_bulk_floor(3, 2).expect("W = 3/2 attains 585/64");
    assert_eq!(at_min.universal_floor_num, 585);
    assert_eq!(at_min.universal_floor_den, 64);
    assert!(!at_min.exceeds_fixed_b5_cutoff);

    let at_two = verify_degree_free_elementary_bulk_floor(2, 1).expect("W = 2 attains 65/6");
    assert!(at_two.exceeds_fixed_b5_cutoff);

    assert_eq!(
        verify_degree_free_elementary_bulk_floor(1, 1),
        Err(HybridCertError::Domain)
    );
}

// ---------------------------------------------------------------------------
// Property-based invariant tests (proptest)
// ---------------------------------------------------------------------------

proptest! {
    #[test]
    fn prop_wall_jet_minimax_never_beats_universal_lower_bounds(
        p0_num in -500_i64..=500,
        p0_den in 1_u64..=64,
        p1_num in -500_i64..=500,
        p1_den in 1_u64..=64,
    ) {
        let summary = verify_wall_jet_minimax_contract(p0_num, p0_den, p1_num, p1_den)
            .expect("all bounded wall jets satisfy bounds");
        prop_assert!(2 * summary.psi0_l1_scaled >= 3 * summary.scale);
        prop_assert!(summary.dpsi0_l1_scaled >= summary.scale);
        // Unique attainment of ||dpsi0||_1 == 1 iff 6 p0 - 2 p1 == -1/2.
        let hits_dpsi_min = summary.dpsi0_l1_scaled == summary.scale;
        let q0_is_minus_half = summary.alt_deriv_scaled == 0;
        prop_assert_eq!(hits_dpsi_min, q0_is_minus_half);
    }

    #[test]
    fn prop_single_piece_c2_flux_deg10_always_exceeds_342_over_25(
        e1_num in -10_000_i64..=10_000,
        e1_den in 1_u64..=256,
    ) {
        let w = verify_single_piece_c2_flux_deg10_floor(e1_num, e1_den)
            .expect("guarantees > 342/25 for every rational eta1");
        prop_assert_eq!((w.floor_num, w.floor_den), (342, 25));
    }

    #[test]
    fn prop_elementary_bulk_floor_holds_for_all_w_gt_1(
        w_den in 1_u64..=10_000,
        excess in 1_u64..=50_000,
    ) {
        let w_num = w_den + excess;
        let s = verify_degree_free_elementary_bulk_floor(w_num, w_den)
            .expect("every W > 1 satisfies (65/48) W^3/(W-1) >= 585/64");
        prop_assert_eq!(s.exceeds_fixed_b5_cutoff, w_num >= 2 * w_den);
    }

    #[test]
    fn prop_stretched_transfer_audit_consistent_on_arbitrary_grids(
        widths in prop::collection::vec(1_u64..=100, 3..=16),
    ) {
        let rec = verify_stretched_hybrid_transfer_contract(&widths)
            .expect("any positive bounded width grid is auditable");
        let a = rec.audit();
        let expected_sum: u64 = widths.iter().sum();
        prop_assert_eq!(a.total_length, expected_sum);
        prop_assert!(
            (a.min_shear_deriv_num as u128) * (a.max_shear_deriv_den as u128)
                <= (a.max_shear_deriv_num as u128) * (a.min_shear_deriv_den as u128)
        );
        if a.is_uniform {
            prop_assert!(!a.has_affine_shear_distortion);
            prop_assert!(!a.nearest_neighbor_any_mass_impossible);
            prop_assert!(!a.arbitrary_bandwidth_wall_local_any_mass_impossible);
            prop_assert!(!a.arbitrary_bandwidth_canonical_mass_impossible);
        }
        if a.arbitrary_bandwidth_canonical_mass_impossible {
            prop_assert!(a.arbitrary_bandwidth_wall_local_any_mass_impossible);
        }
        if a.arbitrary_bandwidth_wall_local_any_mass_impossible {
            prop_assert!(a.nearest_neighbor_any_mass_impossible);
        }
    }
}
