use proptest::prelude::*;

use crate::exact_limbs::{u256_le, u256_lt, u512_from_u64, u512_lt};

use super::*;

#[test]
fn sharp_kyp_dominates_linear_m_and_enforces_endpoint_floor() {
    // At m = 100, rho = 1399/1000, delta = 1/30 (< 1/24):
    // sharp ceiling refutes feasibility while the coarser linear-m ceiling fails to refute it.
    let audit = verify_sharp_kyp_bandwidth_ceiling(SharpKypBandwidthParams {
        block_dim: 100,
        w_num: 1000,
        v_num: 1399,
        delta_num: 1,
        delta_den: 30,
    })
    .expect("valid sharp KYP parameters");
    assert!(!audit.finite_freq_ratio_cap_refuted);
    assert!(audit.sharp_ceiling_refuted);
    assert!(!audit.linear_m_ceiling_refuted);
    assert!(audit.sharp_strictly_tighter_than_linear_m);
    assert!(audit.endpoint_floor_below_1_24);

    // At the limiting endpoint 5 * V = 7 * W, sharp ceiling reduces to delta >= 1/24 independently of m.
    let at_floor = verify_sharp_kyp_bandwidth_ceiling(SharpKypBandwidthParams {
        block_dim: 500,
        w_num: 5,
        v_num: 7,
        delta_num: 1,
        delta_den: 24,
    })
    .expect("endpoint delta = 1/24");
    assert!(at_floor.finite_freq_ratio_cap_refuted);
    assert!(!at_floor.sharp_ceiling_refuted);
    assert!(!at_floor.endpoint_floor_below_1_24);
    assert_eq!(at_floor.sharp_rhs, Some(at_floor.sharp_lhs));

    let below_floor = verify_sharp_kyp_bandwidth_ceiling(SharpKypBandwidthParams {
        block_dim: 500,
        w_num: 5,
        v_num: 7,
        delta_num: 1,
        delta_den: 25,
    })
    .expect("endpoint delta = 1/25");
    assert!(below_floor.sharp_ceiling_refuted);
    assert!(below_floor.endpoint_floor_below_1_24);

    // Beyond 7/5, sharp_rhs is None and ratio-cap refutes, while linear_m_ceiling_refuted reflects
    // the exact linear-m inequality (5292 <= 113568, so false here).
    let beyond = verify_sharp_kyp_bandwidth_ceiling(SharpKypBandwidthParams {
        block_dim: 4,
        w_num: 5,
        v_num: 8,
        delta_num: 7,
        delta_den: 12,
    })
    .expect("beyond 7/5");
    assert!(beyond.finite_freq_ratio_cap_refuted);
    assert!(beyond.sharp_ceiling_refuted);
    assert!(!beyond.linear_m_ceiling_refuted);
    assert_eq!(beyond.sharp_rhs, None);

    // Domain rejects delta > 7/12 (gamma(S) < 0) and V < W.
    assert_eq!(
        verify_sharp_kyp_bandwidth_ceiling(SharpKypBandwidthParams {
            block_dim: 2,
            w_num: 1,
            v_num: 1,
            delta_num: 8,
            delta_den: 12,
        }),
        Err(SharpBandwidthIrrationalSteinError::Domain)
    );
    assert_eq!(
        verify_sharp_kyp_bandwidth_ceiling(SharpKypBandwidthParams {
            block_dim: 2,
            w_num: 5,
            v_num: 4,
            delta_num: 1,
            delta_den: 12,
        }),
        Err(SharpBandwidthIrrationalSteinError::Domain)
    );
}

#[test]
fn kappa_free_diagonal_damping_and_commutant_edge_counterexample() {
    // 3-regular graph, c = 1, eta = 1/5: 4/625 + 4*4/25 = 404/625 <= 3 -> refuted for all kappa(P).
    let refuted = verify_kappa_free_diagonal_damping(KappaFreeDiagonalDampingParams {
        eta_num: 1,
        eta_den: 5,
        c_num: 1,
        c_den: 1,
        min_deg: 3,
    })
    .expect("valid damping params");
    assert!(refuted.diagonal_damping_refuted_for_all_kappa);
    assert!(refuted.eta_below_half);

    // eta = 1/2 is never refuted for any degree.
    let half = verify_kappa_free_diagonal_damping(KappaFreeDiagonalDampingParams {
        eta_num: 1,
        eta_den: 2,
        c_num: 0,
        c_den: 1,
        min_deg: 100,
    })
    .expect("eta = 1/2");
    assert!(!half.diagonal_damping_refuted_for_all_kappa);
    assert!(!half.eta_below_half);

    // Exact boundary counterexample H = [[3, -1], [-1, 3]], Z = H^{-1}:
    // c = 2, deg_i = deg_j = 1, r = 1/3 -> r^2 (c + d_i)(c + d_j) = 1 (edge killed: (H Z)_{0,1} = 0).
    let killed = verify_commutant_edge_survival(CommutantEdgeSurvivalParams {
        r_num: 1,
        r_den: 3,
        c_num: 2,
        c_den: 1,
        deg_i: 1,
        deg_j: 1,
    })
    .expect("H = [[3,-1],[-1,3]] boundary");
    assert!(!killed.commutant_edge_survives);
    assert!(!killed.frobenius_edge_survives);
    assert_eq!(killed.commutant_lhs, killed.threshold_rhs);

    // Commutant survival strictly sharper than Frobenius survival:
    // r = 32/100, c = 2, deg_i = deg_j = 1:
    //   commutant: (32/100)^2 * 9 = 9216/10000 < 1 (survives)
    //   frobenius: (32/100)^2 * 10 = 10240/10000 > 1 (fails).
    let sharper = verify_commutant_edge_survival(CommutantEdgeSurvivalParams {
        r_num: 32,
        r_den: 100,
        c_num: 2,
        c_den: 1,
        deg_i: 1,
        deg_j: 1,
    })
    .expect("commutant beats frobenius");
    assert!(sharper.commutant_edge_survives);
    assert!(!sharper.frobenius_edge_survives);
}

#[test]
fn constant_frame_rotated_hyperbolic_swap_and_irrational_cubic_floor() {
    // 3-4-5 orthogonal frame R = (1/5)[[3, -4], [4, 3]],
    // T_+ = (1/50)[[52, 36], [36, 73]] = R diag(2, 1/2) R^T.
    // With w_cur = [5, 1] and w_next = [1, 3], R-frame eigenvalues of N_cur - T_+^T N_next T_+
    // are (5 - 4) = 1 > 0 and (1 - 3/4) = 1/4 > 0.
    let step = verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
        frame_hat: [[3, -4], [4, 3]],
        frame_den: 5,
        prop_hat: [[52, 36], [36, 73]],
        prop_den: 50,
        w_cur: [5, 1],
        q_cur: 1,
        s_cur: 1,
        w_next: [1, 3],
        q_next: 1,
        s_next: 1,
    })
    .expect("3-4-5 rotated hyperbolic swap contraction step");
    assert_eq!(step.frame_det, 25);
    assert!(step.frame_is_orthogonal);
    assert!(step.residual_00 > 0);
    assert!(step.residual_11 > 0);

    // Strictly contracting T = I / 1001 exercises prop_den above MAX_FRAME_ENTRY (up to MAX_FRAME_SCALE).
    let step_1001 = verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
        frame_hat: [[1, 0], [0, 1]],
        frame_den: 1,
        prop_hat: [[1, 0], [0, 1]],
        prop_den: 1_001,
        w_cur: [1, 1],
        q_cur: 1,
        s_cur: 1,
        w_next: [1, 1],
        q_next: 1,
        s_next: 1,
    })
    .expect("T = I / 1001 must be accepted up to MAX_FRAME_SCALE");
    assert_eq!(step_1001.residual_00, 1_002_000);
    assert_eq!(step_1001.residual_11, 1_002_000);
    assert_eq!(step_1001.residual_01, 0);

    // Unequal phase scales: q_cur/s_cur = 3/2, q_next/s_next = 4/3 with identity frame,
    // propagator, and unit weights give cleared residual (3*3 - 2*4) * I = I.
    let step_scales_ok = verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
        frame_hat: [[1, 0], [0, 1]],
        frame_den: 1,
        prop_hat: [[1, 0], [0, 1]],
        prop_den: 1,
        w_cur: [1, 1],
        q_cur: 3,
        s_cur: 2,
        w_next: [1, 1],
        q_next: 4,
        s_next: 3,
    })
    .expect("strictly decreasing phase scale 3/2 -> 4/3 must pass");
    assert_eq!(step_scales_ok.residual_00, 1);
    assert_eq!(step_scales_ok.residual_01, 0);
    assert_eq!(step_scales_ok.residual_11, 1);

    // Reversing the phase scales (4/3 -> 3/2) makes the residual negative definite and fails.
    assert_eq!(
        verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
            frame_hat: [[1, 0], [0, 1]],
            frame_den: 1,
            prop_hat: [[1, 0], [0, 1]],
            prop_den: 1,
            w_cur: [1, 1],
            q_cur: 4,
            s_cur: 3,
            w_next: [1, 1],
            q_next: 3,
            s_next: 2,
        }),
        Err(SharpBandwidthIrrationalSteinError::CertificateFailed)
    );

    // Nonsymmetric propagator orientation check: with identity frame, unit scales, and
    // N = diag(1, 2), T = [[0, 1], [0, 0]] gives T^T N T = diag(0, 1) and residual I (pass),
    // whereas T^T = [[0, 0], [1, 0]] gives (T^T)^T N T^T = diag(2, 0) and fails.
    let nonsym_ok = verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
        frame_hat: [[1, 0], [0, 1]],
        frame_den: 1,
        prop_hat: [[0, 1], [0, 0]],
        prop_den: 1,
        w_cur: [1, 2],
        q_cur: 1,
        s_cur: 1,
        w_next: [1, 2],
        q_next: 1,
        s_next: 1,
    })
    .expect("T = [[0, 1], [0, 0]] with N = diag(1, 2) contracts to identity residual");
    assert_eq!(nonsym_ok.residual_00, 1);
    assert_eq!(nonsym_ok.residual_01, 0);
    assert_eq!(nonsym_ok.residual_11, 1);

    assert_eq!(
        verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
            frame_hat: [[1, 0], [0, 1]],
            frame_den: 1,
            prop_hat: [[0, 0], [1, 0]],
            prop_den: 1,
            w_cur: [1, 2],
            q_cur: 1,
            s_cur: 1,
            w_next: [1, 2],
            q_next: 1,
            s_next: 1,
        }),
        Err(SharpBandwidthIrrationalSteinError::CertificateFailed)
    );

    // Non-contracting step (w_cur = [4, 1], w_next = [1, 4] gives exact zero residual) is rejected.
    assert_eq!(
        verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
            frame_hat: [[3, -4], [4, 3]],
            frame_den: 5,
            prop_hat: [[52, 36], [36, 73]],
            prop_den: 50,
            w_cur: [4, 1],
            q_cur: 1,
            s_cur: 1,
            w_next: [1, 4],
            q_next: 1,
            s_next: 1,
        }),
        Err(SharpBandwidthIrrationalSteinError::CertificateFailed)
    );

    // Positive-diagonal zero-determinant residual [[1, -1], [-1, 1]] must fail the determinant guard.
    assert_eq!(
        verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
            frame_hat: [[1, 0], [0, 1]],
            frame_den: 1,
            prop_hat: [[1, 1], [0, 0]],
            prop_den: 1,
            w_cur: [2, 2],
            q_cur: 1,
            s_cur: 1,
            w_next: [1, 1],
            q_next: 1,
            s_next: 1,
        }),
        Err(SharpBandwidthIrrationalSteinError::CertificateFailed)
    );

    // Singular frame rejected as Domain.
    assert_eq!(
        verify_constant_frame_periodic_stein_step(ConstantFrameSteinStepParams {
            frame_hat: [[1, 2], [2, 4]],
            frame_den: 1,
            prop_hat: [[1, 0], [0, 1]],
            prop_den: 2,
            w_cur: [1, 1],
            q_cur: 1,
            s_cur: 1,
            w_next: [1, 1],
            q_next: 1,
            s_next: 1,
        }),
        Err(SharpBandwidthIrrationalSteinError::Domain)
    );

    // Irrational-frame cubic height floor via exact Lucas numbers L_{8k}:
    // k = 1 -> L_8 = 47, 320 * 1^6 = 320 >= 47 (not refuted).
    let k1 = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
        half_period_k: 1,
        height_h: 1,
    })
    .expect("k = 1");
    assert_eq!(k1.lucas_l_8k, u512_from_u64(47));
    assert!(!k1.height_unconditionally_refuted);

    // k = 2 -> L_16 = 2207: H = 1 (320 < 2207) refuted; H = 2 (20480 >= 2207) not refuted.
    let k2_h1 = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
        half_period_k: 2,
        height_h: 1,
    })
    .expect("k = 2, H = 1");
    assert_eq!(k2_h1.lucas_l_8k, u512_from_u64(2207));
    assert!(k2_h1.height_unconditionally_refuted);

    let k2_h2 = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
        half_period_k: 2,
        height_h: 2,
    })
    .expect("k = 2, H = 2");
    assert!(!k2_h2.height_unconditionally_refuted);

    // k = 3 -> L_24 = 103682: H = 2 (20480 < 103682) refuted; H = 3 (233280 >= 103682) not refuted.
    let k3_h2 = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
        half_period_k: 3,
        height_h: 2,
    })
    .expect("k = 3, H = 2");
    assert_eq!(k3_h2.lucas_l_8k, u512_from_u64(103_682));
    assert!(k3_h2.height_unconditionally_refuted);

    // Maximum supported half-period k = 90 and full u64::MAX height both succeed without overflow.
    let k90 = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
        half_period_k: MAX_IRRATIONAL_STEIN_HALF_PERIOD,
        height_h: 1_000_000,
    })
    .expect("k = 90 fits cleanly in U512");
    assert!(k90.height_unconditionally_refuted);
    let k90_max_h = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
        half_period_k: MAX_IRRATIONAL_STEIN_HALF_PERIOD,
        height_h: u64::MAX,
    })
    .expect("k = 90 with u64::MAX height fits cleanly in U512");
    assert!(k90_max_h.height_unconditionally_refuted);
    // At k = 70, 320 * (u64::MAX)^6 has 393 bits while L_560 has 389 bits, so the full U512
    // comparison must NOT refute (guarding against low-limb truncation).
    let k70_max_h = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
        half_period_k: 70,
        height_h: u64::MAX,
    })
    .expect("k = 70 with u64::MAX height fits cleanly in U512");
    assert!(!k70_max_h.height_unconditionally_refuted);
    let k1_max_h = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
        half_period_k: 1,
        height_h: u64::MAX,
    })
    .expect("k = 1 with u64::MAX height fits cleanly in U512");
    assert!(!k1_max_h.height_unconditionally_refuted);
    assert_eq!(
        verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
            half_period_k: MAX_IRRATIONAL_STEIN_HALF_PERIOD + 1,
            height_h: 1,
        }),
        Err(SharpBandwidthIrrationalSteinError::Domain)
    );
}

#[test]
fn combes_thomas_yee_slab_strip_edges() {
    // Exact canonical boundary u = 1/40, tau = 1/40 -> 10(u + u^2) = 41/160.
    let exact = verify_combes_thomas_yee_slab_margin(CombesThomasYeeSlabParams {
        eta_num: 1,
        eta_den: 1,
        h_num: 1,
        h_den: 1,
        r_num: 1,
        r_den: 1,
        k_num: 1,
        k_den: 1,
        tau_num: 1,
        tau_den: 40,
    })
    .expect("exact 1/40 boundary");
    assert!(exact.tau_le_one);
    assert!(exact.within_canonical_strip_1_40);
    assert!(exact.perturbation_within_41_160);
    assert!(exact.perturbation_below_half);

    // Slightly wider u = 1/39 fails the 41/160 canonical strip yet stays strictly below 1/2.
    let mild = verify_combes_thomas_yee_slab_margin(CombesThomasYeeSlabParams {
        eta_num: 1,
        eta_den: 1,
        h_num: 1,
        h_den: 1,
        r_num: 1,
        r_den: 1,
        k_num: 1,
        k_den: 1,
        tau_num: 1,
        tau_den: 39,
    })
    .expect("u = 1/39");
    assert!(!mild.within_canonical_strip_1_40);
    assert!(!mild.perturbation_within_41_160);
    assert!(mild.perturbation_below_half);

    // tau > 1 invalidates the Combes-Thomas exponential strip even when 40 u <= 1.
    let tau_gt_one = verify_combes_thomas_yee_slab_margin(CombesThomasYeeSlabParams {
        eta_num: 100,
        eta_den: 1,
        h_num: 1,
        h_den: 1,
        r_num: 1,
        r_den: 1,
        k_num: 1,
        k_den: 1,
        tau_num: 3,
        tau_den: 2,
    })
    .expect("tau = 3/2");
    assert!(!tau_gt_one.tau_le_one);
    assert!(!tau_gt_one.within_canonical_strip_1_40);
    assert!(!tau_gt_one.perturbation_within_41_160);
    assert!(!tau_gt_one.perturbation_below_half);

    // Directional sign regression on a nonsymmetric 5-layer matrix A = I + (E_{1,3} + E_{3,5}) / 5
    // (0-indexed E_{0,2} + E_{2,4}), with a_0 = 4/5, tau = 1, and u = 1/40:
    // A^{-1} = I - (E_{1,3} + E_{3,5}) / 5 + E_{1,5} / 25, so |(A^{-1})_{5,1}| = 0 while
    // |(A^{-1})_{1,5}| = 1/25 = 0.04.
    let dir_audit = verify_combes_thomas_yee_slab_margin(CombesThomasYeeSlabParams {
        eta_num: 40,
        eta_den: 1,
        h_num: 1,
        h_den: 1,
        r_num: 1,
        r_den: 1,
        k_num: 1,
        k_den: 1,
        tau_num: 1,
        tau_den: 1,
    })
    .expect("tau = 1, u = 1/40");
    assert!(dir_audit.within_canonical_strip_1_40);
    let a0 = 0.8_f64;
    let pert_budget = (41.0 / 160.0) * a0;
    let inv_decay_bound = (160.0 / (119.0 * a0)) * (-4.0_f64).exp();
    // Increasing weight W_{+1} satisfies ||W_{+1} A W_{+1}^{-1} - A||_2 = (1 - e^{-2})/5 <= budget
    // and bounds (5, 1) (which is 0), NOT (1, 5) (which is 0.04 > inv_decay_bound).
    let pert_plus = (1.0 - (-2.0_f64).exp()) / 5.0;
    let pert_minus = ((2.0_f64).exp() - 1.0) / 5.0;
    assert!(pert_plus <= pert_budget);
    assert!(0.0 <= inv_decay_bound);
    assert!(0.04 > inv_decay_bound);
    // Decreasing weight W_{-1} violates the perturbation premise, explaining why (1, 5) is not bounded.
    assert!(pert_minus > pert_budget);
}

proptest! {
    #[test]
    fn prop_sharp_kyp_never_weaker_than_linear_m(
        m in 1u32..500,
        w in 1u64..10_000,
        v_delta in 0u64..4_000,
        delta_den in 12u64..10_000,
        delta_num_frac in 0u64..10_000,
    ) {
        let v = w + v_delta;
        let max_dn = (7 * delta_den) / 12;
        let delta_num = if max_dn == 0 { 0 } else { delta_num_frac % (max_dn + 1) };
        let audit = verify_sharp_kyp_bandwidth_ceiling(SharpKypBandwidthParams {
            block_dim: m,
            w_num: w,
            v_num: v,
            delta_num,
            delta_den,
        }).unwrap();
        if audit.linear_m_ceiling_refuted {
            prop_assert!(audit.sharp_ceiling_refuted);
        }
        if let Some(srhs) = audit.sharp_rhs {
            prop_assert!(u256_le(srhs, audit.linear_m_rhs));
            if m >= 2 && v > w && delta_num > 0 {
                prop_assert!(u256_lt(srhs, audit.linear_m_rhs));
            }
        }
    }

    #[test]
    fn prop_frobenius_implies_commutant_edge_survival(
        r_num in 0u64..5_000,
        r_den in 1u64..5_000,
        c_num in 0u64..5_000,
        c_den in 1u64..5_000,
        deg_i in 1u64..500,
        deg_j in 1u64..500,
    ) {
        let audit = verify_commutant_edge_survival(CommutantEdgeSurvivalParams {
            r_num,
            r_den,
            c_num,
            c_den,
            deg_i,
            deg_j,
        }).unwrap();
        prop_assert!(u256_le(audit.commutant_lhs, audit.frobenius_lhs));
        if audit.frobenius_edge_survives {
            prop_assert!(audit.commutant_edge_survives);
        }
    }

    #[test]
    fn prop_kappa_free_damping_monotone_in_min_deg(
        eta_num in 1u64..5_000,
        eta_den in 1u64..5_000,
        c_num in 0u64..5_000,
        c_den in 1u64..5_000,
        d1 in 1u64..500,
        d_extra in 0u64..500,
    ) {
        let a1 = verify_kappa_free_diagonal_damping(KappaFreeDiagonalDampingParams {
            eta_num,
            eta_den,
            c_num,
            c_den,
            min_deg: d1,
        }).unwrap();
        let a2 = verify_kappa_free_diagonal_damping(KappaFreeDiagonalDampingParams {
            eta_num,
            eta_den,
            c_num,
            c_den,
            min_deg: d1 + d_extra,
        }).unwrap();
        if a1.diagonal_damping_refuted_for_all_kappa {
            prop_assert!(a1.eta_below_half);
            prop_assert!(a2.diagonal_damping_refuted_for_all_kappa);
        }
    }

    #[test]
    fn prop_irrational_stein_lucas_strictly_increasing_in_k(
        k in 1u32..MAX_IRRATIONAL_STEIN_HALF_PERIOD,
        h in 1u64..100_000,
    ) {
        let a1 = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
            half_period_k: k,
            height_h: h,
        }).unwrap();
        let a2 = verify_irrational_stein_cubic_height_floor(IrrationalSteinCubicHeightParams {
            half_period_k: k + 1,
            height_h: h,
        }).unwrap();
        prop_assert!(u512_lt(a1.lucas_l_8k, a2.lucas_l_8k));
        if a1.height_unconditionally_refuted {
            prop_assert!(a2.height_unconditionally_refuted);
        }
    }

    #[test]
    fn prop_combes_thomas_strip_implication_chain(
        eta_num in 1u64..2_000,
        eta_den in 1u64..2_000,
        h_num in 1u64..2_000,
        h_den in 1u64..2_000,
        r_num in 1u64..2_000,
        r_den in 1u64..2_000,
        k_num in 1u64..2_000,
        k_den in 1u64..2_000,
        tau_num in 1u64..2_000,
        tau_den in 1u64..2_000,
    ) {
        let audit = verify_combes_thomas_yee_slab_margin(CombesThomasYeeSlabParams {
            eta_num,
            eta_den,
            h_num,
            h_den,
            r_num,
            r_den,
            k_num,
            k_den,
            tau_num,
            tau_den,
        }).unwrap();
        if audit.within_canonical_strip_1_40 {
            prop_assert!(audit.perturbation_within_41_160);
        }
        if audit.perturbation_within_41_160 {
            prop_assert!(audit.perturbation_below_half);
        }
    }
}
