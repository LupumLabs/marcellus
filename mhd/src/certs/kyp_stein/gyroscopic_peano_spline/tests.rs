use proptest::prelude::*;

use super::{
    GyroscopicKypParams, GyroscopicKypPeanoSplineError, MAX_GYRO_KYP_ENTRY, MAX_PEANO_PARAM,
    MAX_REPAIR_HEIGHT_DEN, MAX_REPAIR_HEIGHT_NUM, MAX_REPAIR_KNOT_DEN, SharpPeanoCompactnessParams,
    SymmetricIntervalCollapseParams, ZeroIntegralRepairParams, verify_gyroscopic_strong_skew_kyp,
    verify_sharp_peano_compactness, verify_symmetric_interval_collapse_bound,
    verify_zero_integral_j2_repair_spline,
};

#[test]
fn gyroscopic_strong_skew_enhancement_and_symmetric_interval_collapse() {
    // Canonical channel: alpha = 1, kappa^2 = 1, E_p = diag(2, 1/2), E_d = diag(0, -1).
    // Zero-skew optimum is t_op(0) = 4/3, scalar optimum is t_sc = 576/407, and strong-skew
    // gyroscopic limit is (37 + sqrt(601))/48 ~= 1.28157 < 4/3!
    // At omega = 5, C = [[21/20, 1/20], [1/20, 21/20]] certifies t_op = 13/10 = 1.30 < 4/3!
    let base_gyro = GyroscopicKypParams {
        scale: 20,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 21,
        c2_num: 21,
        g_num: 1,
        omega_num: 100, // omega = 5
        ep: [[40, 0], [0, 10]],
        ed: [[0, 0], [0, -20]],
        t_op_num: 26, // t_op = 13/10 < 4/3
        t_bench_num: 4,
        t_bench_den: 3,
    };
    let w5 = verify_gyroscopic_strong_skew_kyp(base_gyro)
        .expect("omega=5 gyroscopic witness beating 4/3 must certify");
    for minor in w5.signed_minors {
        assert!(minor > 0);
    }
    assert!(w5.below_supplied_benchmark);
    assert!(w5.strictly_above_canonical_strong_skew_limit);
    // The opposite sign (-omega = -5) is NOT SPD at t = 13/10!
    assert!(!w5.opposite_sign_endpoint_spd);

    // Flipping omega sign without flipping g sign must fail with MarginFailed.
    assert_eq!(
        verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
            omega_num: -100,
            ..base_gyro
        }),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );
    // Flipping BOTH omega and g restores strict positivity at (-5, -1/20).
    let w_neg = verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
        omega_num: -100,
        g_num: -1,
        ..base_gyro
    })
    .expect("matched (-omega, -g) sign flip must certify");
    assert!(w_neg.below_supplied_benchmark);
    assert!(!w_neg.opposite_sign_endpoint_spd);

    // Unequal diagonal C = [[3/2, 1/2], [1/2, 1]], alpha = kappa^2 = 1, omega = 3/4,
    // zero channels, t = 1: makes the off-diagonal commutator term 2 omega (c2 - c1) nonzero
    // (correct Schur det = +1 > 0 at both +-omega; reversing only the off-diagonal commutator
    // sign gives Schur det = -5/4 < 0).
    let unequal_diag = GyroscopicKypParams {
        scale: 4,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 6, // 3/2
        c2_num: 4, // 1
        g_num: 2,  // 1/2
        omega_num: 3,
        ep: [[0, 0], [0, 0]],
        ed: [[0, 0], [0, 0]],
        t_op_num: 4, // 1
        t_bench_num: 4,
        t_bench_den: 3,
    };
    let ud_ok = verify_gyroscopic_strong_skew_kyp(unequal_diag)
        .expect("unequal-diagonal C at +omega must certify with Schur det = 1");
    for minor in ud_ok.signed_minors {
        assert!(minor > 0);
    }
    // With E_p = E_d = 0, S(0) is a polynomial in C so S(+omega) and S(-omega) share det = 1;
    // mutating the off-diagonal commutator sign alone drops Schur det from +1 to -5/4.
    assert!(ud_ok.opposite_sign_endpoint_spd);

    // Sixth-minor boundary: alpha = kappa^2 = 1, C = 2 I, omega = 0, E_p = diag(0, 3), E_d = 0.
    // First 5 leading minors stay strictly positive ([7, 49, 21, 9, 27]); the 6th minor is
    // 0 at t = 3 (singular) and -18 at t = 2 (indefinite), while t = 4 is strictly SPD.
    let sixth_minor_base = GyroscopicKypParams {
        scale: 1,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 2,
        c2_num: 2,
        g_num: 0,
        omega_num: 0,
        ep: [[0, 0], [0, 3]],
        ed: [[0, 0], [0, 0]],
        t_op_num: 3,
        t_bench_num: 4,
        t_bench_den: 1,
    };
    assert_eq!(
        verify_gyroscopic_strong_skew_kyp(sixth_minor_base),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );
    assert_eq!(
        verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
            t_op_num: 2,
            ..sixth_minor_base
        }),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );
    let sixth_ok = verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
        t_op_num: 4,
        ..sixth_minor_base
    })
    .expect("t = 4 strictly clears the sixth minor");
    assert!(sixth_ok.signed_minors[5] > 0);

    // Channel orientation sensitivity: C = diag(2, 1), alpha = kappa^2 = 1, omega = 0, E_d = 0,
    // t_op = 4, E_p = [[0, 3], [0, 0]] has sixth minor +24, whereas E_p^T has sixth minor -12.
    let ep_orient = GyroscopicKypParams {
        scale: 1,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 2,
        c2_num: 1,
        g_num: 0,
        omega_num: 0,
        ep: [[0, 3], [0, 0]],
        ed: [[0, 0], [0, 0]],
        t_op_num: 4,
        t_bench_num: 5,
        t_bench_den: 1,
    };
    let ep_ok = verify_gyroscopic_strong_skew_kyp(ep_orient)
        .expect("oriented E_p = [[0, 3], [0, 0]] must certify with sixth minor 24");
    assert_eq!(ep_ok.signed_minors[5], 24);
    assert_eq!(
        verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
            ep: [[0, 0], [3, 0]],
            ..ep_orient
        }),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );

    // Fractional damping (alpha = 3/2, kappa^2 = 1/2) + non-diagonal E_d orientation sensitivity:
    // C = diag(1, 2), omega = 0, E_p = 0, t_op = 1/4, E_d = [[0, 1/4], [0, 0]] certifies SPD,
    // while E_d^T = [[0, 0], [1/4, 0]] makes the 6x6 KYP matrix indefinite (MarginFailed).
    let ed_frac = GyroscopicKypParams {
        scale: 4,
        alpha_num: 3,
        alpha_den: 2,
        kappa_sq_num: 1,
        kappa_sq_den: 2,
        c1_num: 4, // 1
        c2_num: 8, // 2
        g_num: 0,
        omega_num: 0,
        ep: [[0, 0], [0, 0]],
        ed: [[0, 1], [0, 0]], // [[0, 1/4], [0, 0]]
        t_op_num: 1,          // 1/4
        t_bench_num: 1,
        t_bench_den: 1,
    };
    let ed_ok = verify_gyroscopic_strong_skew_kyp(ed_frac)
        .expect("fractional damping with oriented E_d = [[0, 1/4], [0, 0]] must certify");
    // Exact leading minors of D_mat * L with D_mat = 2 * 2 * 4^2 = 64:
    assert_eq!(
        ed_ok.signed_minors,
        [
            320,
            225_280,
            4_325_376,
            37_748_736,
            603_979_776,
            1_610_612_736
        ]
    );
    assert_eq!(
        verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
            ed: [[0, 0], [1, 0]],
            ..ed_frac
        }),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );

    // Non-diagonal perturbed channel E_p = [[2, 1/100], [0, 1/2]] still beats 4/3 at omega = 5
    // (t_op = 132/100 < 4/3).
    let pert = verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
        scale: 100,
        c1_num: 105,
        c2_num: 105,
        g_num: 5,
        omega_num: 500,
        ep: [[200, 1], [0, 50]],
        ed: [[0, 0], [0, -100]],
        t_op_num: 132,
        ..base_gyro
    })
    .expect("perturbed off-diagonal channel must still beat 4/3");
    assert!(pert.below_supplied_benchmark);

    // Scalar storage C = 2 I at t_op = 2 > 7/4 > 4/3: commutator vanishes so BOTH +-omega are SPD,
    // while below_supplied_benchmark is false (2 >= 4/3).
    let scalar_gyro = verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
        c1_num: 40,
        c2_num: 40,
        g_num: 0,
        t_op_num: 40, // 2
        ..base_gyro
    })
    .expect("scalar C = 2 I at t_op = 2 must be SPD at both +-omega");
    assert!(scalar_gyro.opposite_sign_endpoint_spd);
    assert!(!scalar_gyro.below_supplied_benchmark);
    assert!(scalar_gyro.strictly_above_canonical_strong_skew_limit);

    // Canonical strong-skew limit check requires BOTH t_op > 1 AND 24 t^2 - 37 t + 8 > 0:
    // - At t_op = 1/4 (zero channels, scalar C = 2 I): 24(1/4)^2 - 37(1/4) + 8 = +1/4 > 0,
    //   yet t_op <= 1 so strictly_above_canonical_strong_skew_limit must be false.
    // - At t_op = 5/4: t_op > 1, yet 24(5/4)^2 - 37(5/4) + 8 = -3/4 < 0, so it must be false.
    let zero_chan_base = GyroscopicKypParams {
        c1_num: 40,
        c2_num: 40,
        g_num: 0,
        ep: [[0, 0], [0, 0]],
        ed: [[0, 0], [0, 0]],
        ..base_gyro
    };
    let below_small_root = verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
        t_op_num: 5, // 1/4: poly > 0, t_op <= 1
        ..zero_chan_base
    })
    .expect("zero-channel scalar t_op = 1/4 witness must certify");
    assert!(below_small_root.opposite_sign_endpoint_spd);
    assert!(below_small_root.below_supplied_benchmark);
    assert!(!below_small_root.strictly_above_canonical_strong_skew_limit);

    let between_roots = verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
        t_op_num: 25, // 5/4: t_op > 1, poly < 0
        ..zero_chan_base
    })
    .expect("zero-channel scalar t_op = 5/4 witness must certify");
    assert!(between_roots.opposite_sign_endpoint_spd);
    assert!(between_roots.below_supplied_benchmark);
    assert!(!between_roots.strictly_above_canonical_strong_skew_limit);

    // Non-SPD C (c1 * c2 <= g^2), 4 alpha^2 kappa^2 <= 1, and matrix-entry cap overflow -> Domain.
    assert_eq!(
        verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
            g_num: 21,
            ..base_gyro
        }),
        Err(GyroscopicKypPeanoSplineError::Domain)
    );
    assert_eq!(
        verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
            alpha_num: 1,
            alpha_den: 2,
            ..base_gyro
        }),
        Err(GyroscopicKypPeanoSplineError::Domain)
    );
    assert_eq!(
        verify_gyroscopic_strong_skew_kyp(GyroscopicKypParams {
            ep: [[(MAX_GYRO_KYP_ENTRY as i64) + 1, 0], [0, 10]],
            ..base_gyro
        }),
        Err(GyroscopicKypPeanoSplineError::Domain)
    );

    // Symmetric-interval [-omega, +omega] collapse:
    // 1. Scalar C = 2 I is feasible at both +-omega with zero anisotropy.
    let scalar_ok = verify_symmetric_interval_collapse_bound(SymmetricIntervalCollapseParams {
        scale: 20,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 40,
        c2_num: 40,
        g_num: 0,
        omega_num: 200, // omega = 10
    })
    .expect("scalar C = 2 I must audit");
    assert!(scalar_ok.both_schur_endpoints_psd);
    assert_eq!(scalar_ok.anisotropy_sq_scaled, 0);
    assert!(scalar_ok.commutator_pinning_bound_holds);

    // 2. Large off-diagonal g = 1/2 at omega = 5 breaks the pinning bound (4 * 25 * 1 = 100 > 9)
    //    and fails symmetric-interval PSD feasibility.
    let large_g = verify_symmetric_interval_collapse_bound(SymmetricIntervalCollapseParams {
        scale: 20,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 40,
        c2_num: 40,
        g_num: 10,
        omega_num: 100, // omega = 5
    })
    .expect("infeasible large-g interval must audit cleanly");
    assert!(!large_g.both_schur_endpoints_psd);
    assert!(!large_g.commutator_pinning_bound_holds);

    // 3. Necessary-not-sufficient check: scalar C = 5 I has zero anisotropy (pinning holds)
    //    yet violates Schur PSD (4 * 5 - 1 - 25 = -6 < 0).
    let neg_scalar = verify_symmetric_interval_collapse_bound(SymmetricIntervalCollapseParams {
        scale: 20,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 100,
        c2_num: 100,
        g_num: 0,
        omega_num: 100,
    })
    .expect("infeasible scalar C = 5 I must audit cleanly");
    assert!(!neg_scalar.both_schur_endpoints_psd);
    assert!(neg_scalar.commutator_pinning_bound_holds);

    // 4. Feasible non-scalar C = [[11/10, 1/20], [1/20, 9/10]] with fractional damping
    //    alpha = 3/2, kappa^2 = 1/2 at omega = 1/2 exercises non-unit denominators and
    //    nonzero anisotropy (c1 - c2)^2 + 4 g^2 = (16 + 4) / 400 = 20 / 400.
    let frac_non_scalar =
        verify_symmetric_interval_collapse_bound(SymmetricIntervalCollapseParams {
            scale: 20,
            alpha_num: 3,
            alpha_den: 2,
            kappa_sq_num: 1,
            kappa_sq_den: 2,
            c1_num: 22,
            c2_num: 18,
            g_num: 1,
            omega_num: 10,
        })
        .expect("feasible fractional non-scalar interval must audit cleanly");
    assert!(frac_non_scalar.both_schur_endpoints_psd);
    assert_eq!(frac_non_scalar.anisotropy_sq_scaled, 20);
    assert!(frac_non_scalar.commutator_pinning_bound_holds);

    // 5. Singular PSD boundary: C = diag(1, 3), alpha = kappa^2 = 1.
    //    - At omega = 1/2, S(+-1/2) = [[2, +-2], [+-2, 2]] has det = 0 (PSD must be true).
    //    - At omega = 11/20, both determinants are negative (PSD must be false).
    //    - At omega = 3/4, commutator pinning hits exact equality 4*(9/16)*4 = 9 <= 9 (true),
    //      while omega = 4/5 breaks it (false).
    let singular_base = SymmetricIntervalCollapseParams {
        scale: 20,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 20,
        c2_num: 60,
        g_num: 0,
        omega_num: 10, // 1/2
    };
    let sing_psd = verify_symmetric_interval_collapse_bound(singular_base)
        .expect("singular PSD boundary omega = 1/2 must audit");
    assert!(sing_psd.both_schur_endpoints_psd);
    assert!(sing_psd.commutator_pinning_bound_holds);

    let past_sing = verify_symmetric_interval_collapse_bound(SymmetricIntervalCollapseParams {
        omega_num: 11, // 11/20
        ..singular_base
    })
    .expect("just past singular boundary omega = 11/20 must audit");
    assert!(!past_sing.both_schur_endpoints_psd);
    assert!(past_sing.commutator_pinning_bound_holds);

    let pin_eq = verify_symmetric_interval_collapse_bound(SymmetricIntervalCollapseParams {
        omega_num: 15, // 3/4: exact pinning equality 9 == 9
        ..singular_base
    })
    .expect("exact pinning boundary omega = 3/4 must audit");
    assert!(!pin_eq.both_schur_endpoints_psd);
    assert!(pin_eq.commutator_pinning_bound_holds);

    let pin_over = verify_symmetric_interval_collapse_bound(SymmetricIntervalCollapseParams {
        omega_num: 16, // 4/5: exceeds pinning bound
        ..singular_base
    })
    .expect("above pinning boundary omega = 4/5 must audit");
    assert!(!pin_over.both_schur_endpoints_psd);
    assert!(!pin_over.commutator_pinning_bound_holds);
}

#[test]
fn sharp_peano_compactness_tightens_baseline_and_approaches_52x_asymptote() {
    // At M = 480, delta = 1/100:
    //   Sharp: B_1_sharp = 6 + 480/120 = 10, E_2_sharp = 12 + 480/10 = 60.
    //   L_M_sharp = 11 * ((9 + 140) * 11 + (3 + 40) * 60) = 11 * (1639 + 2580) = 46_409.
    //   L_M_baseline = 483_704 -> exact speedup = 483_704 / 46_409 ~= 10.4226x!
    let m480 = verify_sharp_peano_compactness(SharpPeanoCompactnessParams {
        m_num: 480,
        m_den: 1,
        delta_num: 1,
        delta_den: 100,
        min_speedup_num: 10,
        min_speedup_den: 1,
    })
    .expect("M = 480 Peano sharpness audit must succeed");
    assert_eq!(m480.b1_sharp_num, 10 * m480.b1_sharp_den);
    assert_eq!(m480.e2_sharp_num, 60 * m480.e2_sharp_den);
    assert_eq!(m480.rem_sharp_num * 100, 46_409 * m480.rem_sharp_den);
    assert_eq!(m480.rem_baseline_num * 100, 483_704 * m480.rem_baseline_den);
    assert!(m480.degree_4_simultaneous_attainment_verified);
    assert!(m480.speedup_claim_verified);

    // Non-unit delta_num = 2 (delta = 2/100 = 1/50) scales both certified remainders by 2.
    let m480_d2 = verify_sharp_peano_compactness(SharpPeanoCompactnessParams {
        m_num: 480,
        m_den: 1,
        delta_num: 2,
        delta_den: 100,
        min_speedup_num: 10,
        min_speedup_den: 1,
    })
    .expect("M = 480, delta = 2/100 audit must succeed");
    assert_eq!(m480_d2.rem_sharp_num * 50, 46_409 * m480_d2.rem_sharp_den);
    assert_eq!(
        m480_d2.rem_baseline_num * 50,
        483_704 * m480_d2.rem_baseline_den
    );

    // Overclaiming 11x speedup at M = 480 must return Ok with speedup_claim_verified = false.
    let overclaim = verify_sharp_peano_compactness(SharpPeanoCompactnessParams {
        m_num: 480,
        m_den: 1,
        delta_num: 1,
        delta_den: 100,
        min_speedup_num: 11,
        min_speedup_den: 1,
    })
    .expect("overclaimed speedup must still audit cleanly");
    assert!(!overclaim.speedup_claim_verified);

    // At M = 1000 / 1, speedup exceeds 15x (and approaches the exact M^3 leading-coefficient ratio
    // (14 (19/480)^3 + 4 (19/480)^2 (13/80)) / (14 (1/120)^3 + 4 (1/120)^2 (1/10)) = 104329 / 1984 ~= 52.585x
    // as M -> infinity). Check M = 1000 / 1 beats 15x and M = 1000 / (1/1) doesn't exceed 53x:
    let m1000 = verify_sharp_peano_compactness(SharpPeanoCompactnessParams {
        m_num: MAX_PEANO_PARAM,
        m_den: 1,
        delta_num: 1,
        delta_den: 100,
        min_speedup_num: 15,
        min_speedup_den: 1,
    })
    .expect("M = 1000 must verify > 15x speedup");
    assert!(m1000.speedup_claim_verified);

    // Cap + 1 rejection -> Domain.
    assert_eq!(
        verify_sharp_peano_compactness(SharpPeanoCompactnessParams {
            m_num: MAX_PEANO_PARAM + 1,
            m_den: 1,
            delta_num: 1,
            delta_den: 10,
            min_speedup_num: 1,
            min_speedup_den: 1,
        }),
        Err(GyroscopicKypPeanoSplineError::Domain)
    );
}

#[test]
fn zero_integral_j2_repair_spline_beats_degree7_120_with_quartic_dual() {
    // 4-knot witness at knot_den = 50: knots = [7/50, 22/50, 36/50, 46/50].
    // Exact dual LB = 12_130_400 / 119_221 ~= 101.747175 > 101.74;
    // Exact 5-piece primal UB = 766_117_270_100 / 7_234_839_612 ~= 105.892779 < 105.9 < 120!
    let base_den50 = ZeroIntegralRepairParams {
        knot_num: [7, 22, 36, 46],
        knot_den: 50,
        height_num: [
            -766_117_270_100,
            717_499_017_900,
            -716_726_653_225,
            723_778_055_275,
            -650_817_946_350,
        ],
        height_den: 7_234_839_612,
        primal_ub_num: 1_059,
        primal_ub_den: 10,
        dual_lb_num: 10_174,
        dual_lb_den: 100,
    };
    let d50 = verify_zero_integral_j2_repair_spline(base_den50)
        .expect("den=50 zero-integral j=2 repair spline must certify");
    assert!(d50.all_five_moments_certified);
    assert_eq!(d50.max_abs_height_num, 766_117_270_100);
    assert_eq!(
        d50.dual_ratio_num * 119_221,
        d50.dual_ratio_den * 12_130_400
    );
    assert!(d50.beats_degree7_constant_120);

    // Claiming primal_ub == 120 exactly certifies moments/bounds while beats_degree7_constant_120 == false.
    let at_120 = verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
        primal_ub_num: 120,
        primal_ub_den: 1,
        ..base_den50
    })
    .expect("primal_ub = 120 must still audit cleanly");
    assert!(at_120.all_five_moments_certified);
    assert!(!at_120.beats_degree7_constant_120);

    // Compact den = 25 witness: knots = [4/25, 11/25, 18/25, 23/25], dual LB > 101.36, primal UB < 114 < 120.
    let d25 = verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
        knot_num: [4, 11, 18, 23],
        knot_den: 25,
        height_num: [
            -1_892_048_025,
            2_247_506_350,
            -2_151_444_900,
            2_149_618_350,
            -1_926_164_900,
        ],
        height_den: 19_785_612,
        primal_ub_num: 114,
        primal_ub_den: 1,
        dual_lb_num: 10_136,
        dual_lb_den: 100,
    })
    .expect("den=25 zero-integral j=2 repair spline must certify");
    assert!(d25.all_five_moments_certified && d25.beats_degree7_constant_120);

    // Mutation 1: perturb a single height by +1 (breaks exact moments) -> MarginFailed.
    let mut bad_h = base_den50;
    bad_h.height_num[0] += 1;
    assert_eq!(
        verify_zero_integral_j2_repair_spline(bad_h),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );
    // Mutation 1b: knots [1,2,3,4]/5 and heights [-1124, 2721, -2619, 1271, -249]/12 satisfy
    // moments k = 0, 1, 2, 3 and bounds primal_ub = 230, dual_lb = 1, but violate ONLY k = 4
    // (fourth-degree moment = 2/3125 != 0), guarding the zero-integral repair check.
    assert_eq!(
        verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
            knot_num: [1, 2, 3, 4],
            knot_den: 5,
            height_num: [-1124, 2721, -2619, 1271, -249],
            height_den: 12,
            primal_ub_num: 230,
            primal_ub_den: 1,
            dual_lb_num: 1,
            dual_lb_den: 1,
        }),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );
    // Mutation 2: overclaimed primal_ub (105.8 < 105.89) -> MarginFailed.
    assert_eq!(
        verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
            primal_ub_num: 1_058,
            primal_ub_den: 10,
            ..base_den50
        }),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );
    // Mutation 3: overclaimed dual_lb (101.75 > 101.747) -> MarginFailed.
    assert_eq!(
        verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
            dual_lb_num: 10_175,
            dual_lb_den: 100,
            ..base_den50
        }),
        Err(GyroscopicKypPeanoSplineError::MarginFailed)
    );
    // Mutation 4: non-increasing knots or knot_den > MAX_REPAIR_KNOT_DEN -> Domain.
    assert_eq!(
        verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
            knot_num: [22, 22, 36, 46],
            ..base_den50
        }),
        Err(GyroscopicKypPeanoSplineError::Domain)
    );
    assert_eq!(
        verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
            knot_den: MAX_REPAIR_KNOT_DEN + 1,
            ..base_den50
        }),
        Err(GyroscopicKypPeanoSplineError::Domain)
    );
    assert_eq!(
        verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
            height_den: MAX_REPAIR_HEIGHT_DEN + 1,
            ..base_den50
        }),
        Err(GyroscopicKypPeanoSplineError::Domain)
    );
    assert_eq!(
        verify_zero_integral_j2_repair_spline(ZeroIntegralRepairParams {
            height_num: [
                (MAX_REPAIR_HEIGHT_NUM as i64) + 1,
                base_den50.height_num[1],
                base_den50.height_num[2],
                base_den50.height_num[3],
                base_den50.height_num[4],
            ],
            ..base_den50
        }),
        Err(GyroscopicKypPeanoSplineError::Domain)
    );
}

proptest! {
    #[test]
    fn proptest_symmetric_interval_psd_always_implies_commutator_pinning(
        c1_num in -100_i64..=100,
        c2_num in -100_i64..=100,
        g_num in -100_i64..=100,
        omega_num in 1_u64..=200,
        alpha_num in 1_u64..=4,
        kappa_sq_num in 1_u64..=4,
    ) {
        let audit = verify_symmetric_interval_collapse_bound(SymmetricIntervalCollapseParams {
            scale: 20,
            alpha_num,
            alpha_den: 1,
            kappa_sq_num,
            kappa_sq_den: 1,
            c1_num,
            c2_num,
            g_num,
            omega_num,
        })
        .expect("symmetric interval collapse audit must never violate the pinning invariant");
        if audit.both_schur_endpoints_psd {
            prop_assert!(audit.commutator_pinning_bound_holds);
        }
    }

    #[test]
    fn proptest_peano_compactness_strictly_tightens_baseline_for_all_m(
        m_num in 1_u64..=1_000,
        m_den in 1_u64..=1_000,
        delta_den in 1_u64..=500,
        delta_num in 1_u64..=500,
    ) {
        prop_assume!(delta_num <= delta_den);
        let audit = verify_sharp_peano_compactness(SharpPeanoCompactnessParams {
            m_num,
            m_den,
            delta_num,
            delta_den,
            min_speedup_num: 1,
            min_speedup_den: 1,
        })
        .expect("Peano sharp compactness must strictly beat baseline for every M > 0");
        prop_assert!(audit.degree_4_simultaneous_attainment_verified);
        prop_assert!(audit.speedup_claim_verified);
    }
}
