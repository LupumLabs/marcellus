use proptest::prelude::*;

use crate::certs::kyp_stein::universal_rms_corner::{
    DyadicRescaledPeriod5Stein2Params, MAX_DYADIC_JUMP, MAX_KYP_BLOCK_DIM, MAX_KYP_SCALE,
    ParabolicCornerOctreeFortinParams, SkewEigenweightParams, SonicAndBoxMask12Params, SymMat2,
    UniversalRmsKypCornerSteinError, UniversalRmsKypParams, verify_dyadic_rescaled_period5_stein2,
    verify_parabolic_corner_and_sharpened_octree_fortin, verify_skew_eigenweight_kyp_refutation,
    verify_sonic_monotone_and_box_mask12, verify_universal_rms_kyp_barrier,
};

fn record_mask12_params() -> SonicAndBoxMask12Params {
    SonicAndBoxMask12Params {
        k_num: 1,
        k_den: 1,
        t_num: 1,
        t_den: 2,
        w_peak_num: 3,
        w_peak_den: 2,
        mask_nums: [150_863_929, 1_407, -29_831, 102_027, -3_000_563, 5_536_319],
        mask_dens: [30_030_000, 250, 1_000, 200, 1_000, 1_000],
    }
}

fn hyperbolic_swap_period5_params(base_exp: u32) -> DyadicRescaledPeriod5Stein2Params {
    // k = 2 (p = 5) anisotropic hyperbolic-swap cycle:
    // T_0 = T_1 = diag(2, 1/2) = (1/2) diag(4, 1)
    // T_2 = T_3 = diag(1/2, 2) = (1/2) diag(1, 4)
    // T_4 = [[0, 1/2], [-1/2, 0]] = (1/2) [[0, 1], [-1, 0]]
    // Coordinate-diagonal dyadic exponents e_j = (base + e0_j, base + e1_j):
    //   j=0: (2, 2), j=1: (1, 3), j=2: (0, 4), j=3: (1, 3), j=4: (2, 2)
    // 4-bit integer mantissas M_j = (9 - j) * I_2!
    DyadicRescaledPeriod5Stein2Params {
        prop_nums: [
            [[4, 0], [0, 1]],
            [[4, 0], [0, 1]],
            [[1, 0], [0, 4]],
            [[1, 0], [0, 4]],
            [[0, 1], [-1, 0]],
        ],
        prop_dens: [2, 2, 2, 2, 2],
        dyadic_exps: [
            [base_exp + 2, base_exp + 2],
            [base_exp + 1, base_exp + 3],
            [base_exp, base_exp + 4],
            [base_exp + 1, base_exp + 3],
            [base_exp + 2, base_exp + 2],
        ],
        mantissas: [
            SymMat2 {
                m00: 9,
                m01: 0,
                m11: 9,
            },
            SymMat2 {
                m00: 8,
                m01: 0,
                m11: 8,
            },
            SymMat2 {
                m00: 7,
                m01: 0,
                m11: 7,
            },
            SymMat2 {
                m00: 6,
                m01: 0,
                m11: 6,
            },
            SymMat2 {
                m00: 5,
                m01: 0,
                m11: 5,
            },
        ],
    }
}

#[test]
fn universal_rms_kyp_exact_onset_and_ratio_boundaries() {
    // Canonical m = 2, ||M||_F^2 = 2 (sigma_1 = sigma_2 = 1 => ||M||_F^2 / m = 1):
    // Single-freq onset: 128 * W^2 <= 147 => refuted at W = 1, passes onset at W = 11/10 (128 * 121 = 15488 > 14700).
    let at_w1 = verify_universal_rms_kyp_barrier(UniversalRmsKypParams {
        block_dim: 2,
        m_frob_sq_num: 2,
        q_m: 1,
        w_num: 1,
        v_num: 1,
        q_w: 1,
        t_num: 5,
        t_den: 4,
    })
    .expect("valid domain");
    assert!(at_w1.single_freq_onset_refuted);
    assert!(!at_w1.ratio_cap_refuted);
    // Equal probes (V == W) do not assert the strictly two-frequency (V > W) barrier.
    assert!(!at_w1.two_freq_barrier_refuted);
    assert_eq!(at_w1.single_freq_lhs, 256);
    assert_eq!(at_w1.threshold_rhs, 294);

    // Ratio V / W = 7 / 5 is unconditionally refuted regardless of large W!
    let at_ratio_7_5 = verify_universal_rms_kyp_barrier(UniversalRmsKypParams {
        block_dim: 8,
        m_frob_sq_num: 80_000,
        q_m: 1,
        w_num: 500,
        v_num: 700,
        q_w: 1,
        t_num: 133,
        t_den: 100,
    })
    .expect("valid domain");
    assert!(!at_ratio_7_5.single_freq_onset_refuted);
    assert!(at_ratio_7_5.ratio_cap_refuted);
    assert!(at_ratio_7_5.two_freq_barrier_refuted);

    // Unequal singular values (1, 1/2) => ||M||_F^2 = 5/4, m = 2 => RMS^2 = 5/8.
    // At W = 11/10, V = 13/10 (rho = 13/11 < 7/5):
    //   64 * (5/8) * (121/100) * (13/11) * (7 - 65/11) = 40 * (121/100) * (13/11) * (12/11) = 62.4 <= 147 -> refuted!
    let unequal = verify_universal_rms_kyp_barrier(UniversalRmsKypParams {
        block_dim: 2,
        m_frob_sq_num: 5,
        q_m: 2,
        w_num: 11,
        v_num: 13,
        q_w: 10,
        t_num: 6,
        t_den: 5,
    })
    .expect("valid domain");
    assert!(unequal.single_freq_onset_refuted);
    assert!(!unequal.ratio_cap_refuted);
    assert!(unequal.two_freq_barrier_refuted);

    // Reject t >= 4/3 or t <= 1 or v < w or block_dim = 0.
    assert_eq!(
        verify_universal_rms_kyp_barrier(UniversalRmsKypParams {
            block_dim: 2,
            m_frob_sq_num: 2,
            q_m: 1,
            w_num: 1,
            v_num: 1,
            q_w: 1,
            t_num: 4,
            t_den: 3,
        }),
        Err(UniversalRmsKypCornerSteinError::Domain)
    );
    assert_eq!(
        verify_universal_rms_kyp_barrier(UniversalRmsKypParams {
            block_dim: 0,
            m_frob_sq_num: 2,
            q_m: 1,
            w_num: 1,
            v_num: 1,
            q_w: 1,
            t_num: 5,
            t_den: 4,
        }),
        Err(UniversalRmsKypCornerSteinError::Domain)
    );
    assert_eq!(
        verify_universal_rms_kyp_barrier(UniversalRmsKypParams {
            block_dim: MAX_KYP_BLOCK_DIM + 1,
            m_frob_sq_num: 2,
            q_m: 1,
            w_num: 1,
            v_num: 1,
            q_w: 1,
            t_num: 5,
            t_den: 4,
        }),
        Err(UniversalRmsKypCornerSteinError::Domain)
    );
}

#[test]
fn skew_eigenweight_refutes_seven_twelfths_and_rejects_tampering() {
    // S = [[0, -a, -1, 0], [a, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]] with a = 7/12?
    // Even cleaner: exact integer S with upper-block eigenmode having weight >= 7/12!
    // Take S_hat = [[0, -5, -12, 0], [5, 0, 0, -12], [12, 0, 0, 0], [0, 12, 0, 0]], q_s = 12:
    // Complex eigenvector v = (a + i b): let a = [4, 0, 0, 3], b = [0, 4, -3, 0] -> check S_hat a:
    //   row 0: 0, row 1: 5*4 - 12*3 = -16, row 2: 12*4 = 48, row 3: 0?
    // Solve (i lam) [u1, u2] = [-i a u1 - s u2, s u1]:
    //   lam u1 = -a u1 + i s u2? No, S = [[0, -a, -s, 0], [a, 0, 0, -s], [s, 0, 0, 0], [0, s, 0, 0]]:
    //   Try a = [c, 0, 0, d], b = [0, c, -d, 0]:
    //     S a = [0, a*c - s*d, s*c, 0] = -lam * [0, c, -d, 0] => a*c - s*d = -lam*c, s*c = lam*d!
    //     Take c = 4, d = 3, s = 3, lam = 4 => s*c = 12 = lam*d!
    //     Then a*4 - 9 = -16 => a = -7/4! Multiply by 4: s_hat = 12, a_hat = -7, lam_num = 16, q_s = 4!
    //     Check S_hat * a:
    //       row 0: 0
    //       row 1: (-7)*4 - 12*3 = -28 - 36 = -64 = -16 * 4 = -lam_hat * b[1]!
    //       row 2: 12*4 = 48 = -16 * (-3) = -lam_hat * b[2]!
    //       row 3: 0!
    //     Check S_hat * b:
    //       row 0: 7*4 - 12*(-3) = 28 + 36 = 64 = 16 * 4 = lam_hat * a[0]!
    //       row 1: 0
    //       row 2: 0
    //       row 3: 12*4 = 48 = 16 * 3 = lam_hat * a[3]!
    //     Weight: upper = 4^2 + 4^2 = 32, total = 32 + 18 = 50 -> 12 * 32 = 384 >= 7 * 50 = 350! REFUTED!
    let s_hat = [
        [0, 7, -12, 0],
        [-7, 0, 0, -12],
        [12, 0, 0, 0],
        [0, 12, 0, 0],
    ];
    let witness = SkewEigenweightParams {
        s_hat,
        q_s: 4,
        eig_a: [4, 0, 0, 3],
        eig_b: [0, 4, -3, 0],
        lam_num: 4,
        lam_den: 1,
    };
    let audit = verify_skew_eigenweight_kyp_refutation(witness).expect("exact eigenpair");
    assert_eq!(audit.upper_energy, 32);
    assert_eq!(audit.total_energy, 50);
    assert!(audit.all_omega_kyp_refuted);

    // Tamper eigenvalue -> CertificateFailed.
    let mut bad_lam = witness;
    bad_lam.lam_num = 5;
    assert_eq!(
        verify_skew_eigenweight_kyp_refutation(bad_lam),
        Err(UniversalRmsKypCornerSteinError::CertificateFailed)
    );

    // Non-skew matrix -> Domain.
    let mut bad_skew = witness;
    bad_skew.s_hat[0][0] = 1;
    assert_eq!(
        verify_skew_eigenweight_kyp_refutation(bad_skew),
        Err(UniversalRmsKypCornerSteinError::Domain)
    );

    // Zero eigenvector -> Domain.
    let mut zero_v = witness;
    zero_v.eig_a = [0; 4];
    zero_v.eig_b = [0; 4];
    assert_eq!(
        verify_skew_eigenweight_kyp_refutation(zero_v),
        Err(UniversalRmsKypCornerSteinError::Domain)
    );
}

#[test]
fn parabolic_corner_and_sharpened_octree_fortin_certifies_under_140() {
    // 3D hierarchical corner: c = 1/2, b = 1/4 = c^2, a = 1/16 = b^2.
    // Sharpened octree Fortin at crude C_R = 10, C_A = 4:
    //   10 + sqrt(536 * 16 + 67 * 121) = 10 + sqrt(16683) = 139.16 < 140 < 150!
    let audit =
        verify_parabolic_corner_and_sharpened_octree_fortin(ParabolicCornerOctreeFortinParams {
            a_num: 1,
            b_num: 4,
            c_num: 8,
            corner_den: 16,
            c_r_num: 10,
            c_a_num: 4,
            cap_num: 140,
            fortin_den: 1,
        })
        .expect("valid params");
    assert!(audit.parabolic_2d_and_extruded_3d_certified);
    assert!(audit.hierarchical_3d_certified);
    assert_eq!(audit.sharpened_radicand_scaled, 16_683);
    assert_eq!(audit.cap_margin_sq_scaled, 16_900);
    assert!(audit.sharpened_fortin_under_cap);
    assert!(audit.sharpened_fortin_under_150);

    // Tighter cap 139 fails since 129^2 = 16641 < 16683.
    let tight =
        verify_parabolic_corner_and_sharpened_octree_fortin(ParabolicCornerOctreeFortinParams {
            a_num: 1,
            b_num: 4,
            c_num: 8,
            corner_den: 16,
            c_r_num: 10,
            c_a_num: 4,
            cap_num: 139,
            fortin_den: 1,
        })
        .expect("valid params");
    assert!(!tight.sharpened_fortin_under_cap);
    assert!(tight.sharpened_fortin_under_150);

    // Violate parabolic scaling (a = 2/16 > (1/4)^2 = 1/16).
    let non_parabolic =
        verify_parabolic_corner_and_sharpened_octree_fortin(ParabolicCornerOctreeFortinParams {
            a_num: 2,
            b_num: 4,
            c_num: 8,
            corner_den: 16,
            c_r_num: 10,
            c_a_num: 4,
            cap_num: 140,
            fortin_den: 1,
        })
        .expect("valid params");
    assert!(!non_parabolic.parabolic_2d_and_extruded_3d_certified);
    assert!(!non_parabolic.hierarchical_3d_certified);

    // Exact inclusive equality boundary: 536 * 3^2 + 67 * 14^2 = 4824 + 13132 = 17956 = 134^2.
    let exact_eq =
        verify_parabolic_corner_and_sharpened_octree_fortin(ParabolicCornerOctreeFortinParams {
            a_num: 1,
            b_num: 4,
            c_num: 8,
            corner_den: 16,
            c_r_num: 0,
            c_a_num: 3,
            cap_num: 134,
            fortin_den: 14,
        })
        .expect("exact Fortin cap equality");
    assert_eq!(exact_eq.sharpened_radicand_scaled, 17_956);
    assert_eq!(exact_eq.cap_margin_sq_scaled, 17_956);
    assert!(exact_eq.sharpened_fortin_under_cap);
    assert!(exact_eq.sharpened_fortin_under_150);

    let below_eq =
        verify_parabolic_corner_and_sharpened_octree_fortin(ParabolicCornerOctreeFortinParams {
            a_num: 1,
            b_num: 4,
            c_num: 8,
            corner_den: 16,
            c_r_num: 0,
            c_a_num: 3,
            cap_num: 133,
            fortin_den: 14,
        })
        .expect("one unit below Fortin cap equality");
    assert!(!below_eq.sharpened_fortin_under_cap);
}

#[test]
fn sonic_monotone_box_coercivity_and_record_mask12_exact() {
    let audit =
        verify_sonic_monotone_and_box_mask12(record_mask12_params()).expect("record mask12 exact");
    assert!(audit.sonic_deriv_numerator > 0);
    // At W = 3/2, coercivity surplus vanishes identically: 5 * (2*3 - 3*2)^2 * (3 + 6) = 0.
    assert_eq!(audit.box_coercivity_surplus_num, 0);
    assert!(audit.mask12_unit_integral_exact);

    // Regression: large coprime denominators within MAX_MASK12_DEN (2^26, 3^16, 5^11) whose
    // common denominator exceeds 10^24 must be accepted by exact U256 arithmetic:
    //   402653183/(6*2^26) + 5/(30*2^26) = 1, and each remaining pair cancels identically.
    let mut wide_den = record_mask12_params();
    wide_den.mask_nums = [402_653_183, 5, 2, -9, 3, -13];
    wide_den.mask_dens = [
        67_108_864, 67_108_864, 43_046_721, 43_046_721, 48_828_125, 48_828_125,
    ];
    let wide_audit =
        verify_sonic_monotone_and_box_mask12(wide_den).expect("wide coprime denominators pass");
    assert!(wide_audit.mask12_unit_integral_exact);

    // Away from W = 3/2 (e.g. W = 2), surplus is strictly positive.
    let mut w2 = record_mask12_params();
    w2.w_peak_num = 2;
    w2.w_peak_den = 1;
    let audit_w2 = verify_sonic_monotone_and_box_mask12(w2).expect("valid at W = 2");
    assert_eq!(audit_w2.box_coercivity_surplus_num, 25);

    // Tamper any mask coefficient by 1 -> CertificateFailed.
    let mut tampered = record_mask12_params();
    tampered.mask_nums[0] += 1;
    assert_eq!(
        verify_sonic_monotone_and_box_mask12(tampered),
        Err(UniversalRmsKypCornerSteinError::CertificateFailed)
    );

    // Reject W <= 1 or t >= 1 -> Domain.
    let mut bad_w = record_mask12_params();
    bad_w.w_peak_num = 2;
    bad_w.w_peak_den = 2;
    assert_eq!(
        verify_sonic_monotone_and_box_mask12(bad_w),
        Err(UniversalRmsKypCornerSteinError::Domain)
    );
}

#[test]
fn dyadic_rescaled_period5_verifies_hyperbolic_swap_at_huge_exponent_offset() {
    // Works identically at base_exp = 0 AND base_exp = 1_000_000_000 (representing 4^{1e9} scale!)
    let base_zero = verify_dyadic_rescaled_period5_stein2(hyperbolic_swap_period5_params(0))
        .expect("hyperbolic-swap period-5 dyadic certificate passes");
    let base_billion =
        verify_dyadic_rescaled_period5_stein2(hyperbolic_swap_period5_params(1_000_000_000))
            .expect("scale-free local verification passes at 1e9 exponent offset");

    assert_eq!(base_zero.mantissa_dets, base_billion.mantissa_dets);
    assert_eq!(base_zero.residual_dets, base_billion.residual_dets);
    assert_eq!(base_zero.max_anisotropy_exp_gap, 4);
    assert_eq!(base_zero.max_active_jump, 1);

    // Tamper mantissa ordering (M_1 = 9 I >= M_0 = 9 I -> zero residual at phase 0) -> CertificateFailed.
    let mut bad_m = hyperbolic_swap_period5_params(0);
    bad_m.mantissas[1].m00 = 9;
    bad_m.mantissas[1].m11 = 9;
    assert_eq!(
        verify_dyadic_rescaled_period5_stein2(bad_m),
        Err(UniversalRmsKypCornerSteinError::CertificateFailed)
    );

    // Non-SPD mantissa (m01 = 9 with m00 = m11 = 9 -> det = 0) -> CertificateFailed.
    let mut non_spd = hyperbolic_swap_period5_params(0);
    non_spd.mantissas[0].m01 = 9;
    assert_eq!(
        verify_dyadic_rescaled_period5_stein2(non_spd),
        Err(UniversalRmsKypCornerSteinError::CertificateFailed)
    );

    // Active exponent jump > MAX_DYADIC_JUMP -> Domain.
    let mut huge_jump = hyperbolic_swap_period5_params(0);
    huge_jump.dyadic_exps[1][0] += MAX_DYADIC_JUMP + 2;
    assert_eq!(
        verify_dyadic_rescaled_period5_stein2(huge_jump),
        Err(UniversalRmsKypCornerSteinError::Domain)
    );
}

proptest! {
    #[test]
    fn prop_universal_rms_kyp_monotonic_in_m_frob(
        block_dim in 1u32..=64,
        mf_lo in 0u64..=50_000,
        delta in 0u64..=50_000,
        q_m in 1u32..=100,
        w_num in 1u32..=500,
        v_delta in 0u32..=500,
        q_w in 1u32..=100,
    ) {
        let v_num = w_num + v_delta;
        prop_assume!(v_num <= MAX_KYP_SCALE);
        let lo = verify_universal_rms_kyp_barrier(UniversalRmsKypParams {
            block_dim,
            m_frob_sq_num: mf_lo,
            q_m,
            w_num,
            v_num,
            q_w,
            t_num: 6,
            t_den: 5,
        }).unwrap();
        let hi = verify_universal_rms_kyp_barrier(UniversalRmsKypParams {
            block_dim,
            m_frob_sq_num: mf_lo + delta,
            q_m,
            w_num,
            v_num,
            q_w,
            t_num: 6,
            t_den: 5,
        }).unwrap();
        // Increasing ||M||_F^2 can only relax refutation (if hi is refuted, lo must also be refuted).
        if hi.single_freq_onset_refuted {
            prop_assert!(lo.single_freq_onset_refuted);
        }
        if hi.two_freq_barrier_refuted {
            prop_assert!(lo.two_freq_barrier_refuted);
        }
    }

    #[test]
    fn prop_dyadic_rescaled_stein_shift_invariant(
        shift0 in 0u32..=100_000_000,
    ) {
        let a = verify_dyadic_rescaled_period5_stein2(hyperbolic_swap_period5_params(0)).unwrap();
        let b = verify_dyadic_rescaled_period5_stein2(hyperbolic_swap_period5_params(shift0)).unwrap();
        prop_assert_eq!(a, b);
    }

    #[test]
    fn prop_sonic_and_box_coercivity_always_positive_surplus(
        k_num in 1u64..=10_000,
        k_den in 1u64..=10_000,
        t_den in 2u64..=10_000,
        t_frac in 1u64..=9_999,
        w_den in 1u64..=1_000,
        w_extra in 1u64..=5_000,
    ) {
        let t_num = (t_frac % (t_den - 1)).max(1);
        let w_num = w_den + w_extra;
        let mut params = record_mask12_params();
        params.k_num = k_num;
        params.k_den = k_den;
        params.t_num = t_num;
        params.t_den = t_den;
        params.w_peak_num = w_num;
        params.w_peak_den = w_den;
        let audit = verify_sonic_monotone_and_box_mask12(params).unwrap();
        prop_assert!(audit.sonic_deriv_numerator > 0);
        prop_assert!(audit.mask12_unit_integral_exact);
        // Surplus vanishes iff 2 * w_num == 3 * w_den.
        prop_assert_eq!(audit.box_coercivity_surplus_num == 0, 2 * w_num == 3 * w_den);
    }
}
