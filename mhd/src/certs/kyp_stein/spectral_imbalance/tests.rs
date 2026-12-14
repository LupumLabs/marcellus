use proptest::prelude::*;

use super::{
    GeneralPeriod4SddSteinParams, MAX_DIAG_METRIC_ENTRY, MAX_KYP_IMBALANCE_PARAM, MAX_SCHUR_ENTRY,
    MAX_SCHUR_SCALE, MAX_STEIN_A_ENTRY, MAX_STEIN_DEN, MAX_STEIN_N_ENTRY, Mat4,
    RescaledSchurSpd4Params, SparseNonnormalDiagMetricParams, SpectralImbalanceKypParams,
    SpectralImbalanceKypSteinError, verify_general_period4_sdd_stein, verify_rescaled_schur_spd4,
    verify_sparse_nonnormal_diagonal_metric, verify_spectral_imbalance_kyp_refutation,
};

/// Build an exact Bareiss rescaled-Schur witness (`s1 = 1, s2 = m[0][0], s3 = b3[0][0]`) for any
/// symmetric `4 x 4` integer matrix whose leading principal minors are strictly positive and fit
/// within `MAX_SCHUR_ENTRY`.
fn bareiss_schur_witness(m: Mat4) -> Option<RescaledSchurSpd4Params> {
    let p0 = m[0][0] as i128;
    if p0 <= 0 {
        return None;
    }
    let mut b3 = [[0i64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let v = p0 * (m[i + 1][j + 1] as i128) - (m[i + 1][0] as i128) * (m[j + 1][0] as i128);
            if v.abs() > MAX_SCHUR_ENTRY as i128 {
                return None;
            }
            b3[i][j] = v as i64;
        }
    }
    let p1 = b3[0][0] as i128;
    if p1 <= 0 || p0 > MAX_SCHUR_SCALE as i128 {
        return None;
    }
    let mut b2 = [[0i64; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            let num =
                p1 * (b3[i + 1][j + 1] as i128) - (b3[i + 1][0] as i128) * (b3[j + 1][0] as i128);
            if num % p0 != 0 {
                return None;
            }
            let v = num / p0;
            if v.abs() > MAX_SCHUR_ENTRY as i128 {
                return None;
            }
            b2[i][j] = v as i64;
        }
    }
    let p2 = b2[0][0] as i128;
    if p2 <= 0 || p1 > MAX_SCHUR_SCALE as i128 {
        return None;
    }
    let num1 = p2 * (b2[1][1] as i128) - (b2[1][0] as i128) * (b2[1][0] as i128);
    if num1 % p1 != 0 {
        return None;
    }
    let b1 = num1 / p1;
    if b1 <= 0 || b1 > MAX_SCHUR_ENTRY as i128 {
        return None;
    }
    Some(RescaledSchurSpd4Params {
        m,
        s1: 1,
        b3,
        s2: p0 as i64,
        b2,
        s3: p1 as i64,
        b1: b1 as i64,
    })
}

fn irreducible_period4_d8_witness() -> GeneralPeriod4SddSteinParams {
    let a_mats: [Mat4; 4] = [
        [[5, 8, 0, 0], [0, 5, 8, 0], [0, 0, 5, 8], [0, 0, 0, 5]],
        [[5, 0, 0, 0], [2, 5, 0, 0], [0, 2, 5, 0], [0, 0, 2, 5]],
        [[0, 5, 6, 0], [0, 0, 5, 6], [0, 0, 0, 5], [5, 0, 0, 0]],
        [[5, 0, 0, 1], [1, 5, 0, 0], [0, 1, 5, 0], [0, 0, 1, 5]],
    ];
    let n0 = RescaledSchurSpd4Params {
        m: [[4, 4, 2, 2], [4, 10, 7, 6], [2, 7, 15, 12], [2, 6, 12, 20]],
        s1: 4,
        b3: [[6, 5, 4], [5, 14, 11], [4, 11, 19]],
        s2: 1,
        b2: [[59, 46], [46, 98]],
        s3: 6,
        b1: 611,
    };
    let n1 = RescaledSchurSpd4Params {
        m: [[5, 1, 2, 2], [1, 5, 3, 2], [2, 3, 9, 5], [2, 2, 5, 8]],
        s1: 1,
        b3: [[24, 13, 8], [13, 41, 21], [8, 21, 36]],
        s2: 5,
        b2: [[163, 80], [80, 160]],
        s3: 24,
        b1: 820,
    };
    let n2 = RescaledSchurSpd4Params {
        m: [[6, 1, 2, 4], [1, 4, 3, 2], [2, 3, 10, 7], [4, 2, 7, 14]],
        s1: 1,
        b3: [[23, 16, 8], [16, 56, 34], [8, 34, 68]],
        s2: 6,
        b2: [[172, 109], [109, 250]],
        s3: 23,
        b1: 1353,
    };
    let n3 = RescaledSchurSpd4Params {
        m: [[4, 2, 1, 2], [2, 7, 5, 4], [1, 5, 10, 6], [2, 4, 6, 10]],
        s1: 1,
        b3: [[24, 18, 12], [18, 39, 22], [12, 22, 36]],
        s2: 4,
        b2: [[153, 78], [78, 180]],
        s3: 24,
        b1: 894,
    };
    GeneralPeriod4SddSteinParams {
        dens: [8, 8, 8, 8],
        a_mats,
        n_metrics: [n0, n1, n2, n3],
    }
}

#[test]
fn spectral_imbalance_phase_transition_brackets_seven_twelfths_and_147_128() {
    // Sharpness witness below p_+ = 7/12: a = 3/10, b = 0, sigma = 1 => 35 * (9/100) = 315/100 < 4.
    let below = SpectralImbalanceKypParams {
        a_num: 3,
        a_den: 10,
        b_num: 0,
        b_den: 1,
        det_q_sign: 1,
        sigma_num: 1,
        sigma_den: 1,
        t_num: 1333,
        t_den: 1000,
        w_num: 107,
        w_den: 100,
    };
    let audit_below = verify_spectral_imbalance_kyp_refutation(below).expect("valid below witness");
    assert!(audit_below.below_four_thirds);
    assert!(!audit_below.imbalance_meets_seven_twelfths);
    assert!(!audit_below.imbalance_strictly_above_seven_twelfths);
    assert!(!audit_below.all_omega_kyp_refuted);
    assert!(!audit_below.canonical_single_freq_onset_above_147_128);
    assert_eq!(audit_below.imbalance_margin_num, -85);

    // Just above 2 / sqrt(35) ~ 0.33806: a = 339 / 1000, b = 0, sigma = 1 => strictly refuted.
    let above = SpectralImbalanceKypParams {
        a_num: 339,
        a_den: 1000,
        w_num: 108,
        w_den: 100,
        ..below
    };
    let audit_above = verify_spectral_imbalance_kyp_refutation(above).expect("valid above witness");
    assert!(audit_above.below_four_thirds);
    assert!(audit_above.imbalance_meets_seven_twelfths);
    assert!(audit_above.imbalance_strictly_above_seven_twelfths);
    assert!(audit_above.all_omega_kyp_refuted);
    assert!(audit_above.canonical_single_freq_onset_above_147_128);
    assert!(audit_above.imbalance_margin_num > 0);

    // Flipping det(Q) from +1 to -1 converts a = b = 1 from balanced (0) to imbalanced (2).
    let balanced = SpectralImbalanceKypParams {
        a_num: 1,
        a_den: 1,
        b_num: 1,
        b_den: 1,
        det_q_sign: 1,
        ..below
    };
    let imbalanced = SpectralImbalanceKypParams {
        det_q_sign: -1,
        ..balanced
    };
    assert!(
        !verify_spectral_imbalance_kyp_refutation(balanced)
            .expect("balanced")
            .all_omega_kyp_refuted
    );
    assert!(
        verify_spectral_imbalance_kyp_refutation(imbalanced)
            .expect("imbalanced")
            .all_omega_kyp_refuted
    );

    // At t = 4/3, below_four_thirds is false so all_omega_kyp_refuted is false.
    let at_boundary_t = SpectralImbalanceKypParams {
        t_num: 4,
        t_den: 3,
        ..above
    };
    let audit_t = verify_spectral_imbalance_kyp_refutation(at_boundary_t).expect("t = 4/3");
    assert!(!audit_t.below_four_thirds);
    assert!(audit_t.imbalance_meets_seven_twelfths);
    assert!(!audit_t.all_omega_kyp_refuted);
}

#[test]
fn spectral_imbalance_rejects_invalid_domain() {
    let base = SpectralImbalanceKypParams {
        a_num: 1,
        a_den: 1,
        b_num: 0,
        b_den: 1,
        det_q_sign: 1,
        sigma_num: 1,
        sigma_den: 1,
        t_num: 1,
        t_den: 1,
        w_num: 1,
        w_den: 1,
    };
    assert_eq!(
        verify_spectral_imbalance_kyp_refutation(SpectralImbalanceKypParams {
            det_q_sign: 0,
            ..base
        }),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    assert_eq!(
        verify_spectral_imbalance_kyp_refutation(SpectralImbalanceKypParams {
            sigma_num: 0,
            ..base
        }),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    assert_eq!(
        verify_spectral_imbalance_kyp_refutation(SpectralImbalanceKypParams {
            a_den: MAX_KYP_IMBALANCE_PARAM + 1,
            ..base
        }),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    assert_eq!(
        verify_spectral_imbalance_kyp_refutation(SpectralImbalanceKypParams {
            a_num: -(MAX_KYP_IMBALANCE_PARAM as i64) - 1,
            ..base
        }),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
}

#[test]
fn rescaled_schur_spd4_accepts_compressed_witness_and_rejects_tampering() {
    let witness = irreducible_period4_d8_witness().n_metrics[0];
    let audit = verify_rescaled_schur_spd4(witness).expect("valid rescaled Schur witness");
    assert!(audit.strict_spd_certified);
    assert_eq!(audit.min_pivot, 4);
    assert_eq!(audit.total_scale_product, 24);

    // Perturb an entry of b3 -> CertificateFailed.
    let mut bad_b3 = witness;
    bad_b3.b3[1][1] += 1;
    assert_eq!(
        verify_rescaled_schur_spd4(bad_b3),
        Err(SpectralImbalanceKypSteinError::CertificateFailed)
    );

    // Perturb s3 -> CertificateFailed.
    let mut bad_s3 = witness;
    bad_s3.s3 += 1;
    assert_eq!(
        verify_rescaled_schur_spd4(bad_s3),
        Err(SpectralImbalanceKypSteinError::CertificateFailed)
    );

    // Break symmetry of m -> Domain.
    let mut asym = witness;
    asym.m[0][1] += 1;
    assert_eq!(
        verify_rescaled_schur_spd4(asym),
        Err(SpectralImbalanceKypSteinError::Domain)
    );

    // Non-positive pivot or excessive scale -> Domain.
    let mut zero_b1 = witness;
    zero_b1.b1 = 0;
    assert_eq!(
        verify_rescaled_schur_spd4(zero_b1),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    let mut huge_s1 = witness;
    huge_s1.s1 = MAX_SCHUR_SCALE + 1;
    assert_eq!(
        verify_rescaled_schur_spd4(huge_s1),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
}

#[test]
fn general_period4_sdd_stein_certifies_genuinely_irreducible_d8_benchmark() {
    let params = irreducible_period4_d8_witness();
    let audit =
        verify_general_period4_sdd_stein(params).expect("valid irreducible period-4 witness");
    assert!(audit.strict_contraction_certified);
    assert_eq!(audit.min_metric_pivot, 4);
    assert!(audit.min_residual_sdd_margin >= 6);
    assert!(audit.any_phase_nonnormal);
    assert!(audit.monodromy_nonnormal);
    assert!(audit.monodromy_offdiag_l1 > 0);

    // Shrinking a phase denominator below 8 breaks strict contraction -> CertificateFailed.
    let mut too_small_den = params;
    too_small_den.dens[0] = 6;
    assert_eq!(
        verify_general_period4_sdd_stein(too_small_den),
        Err(SpectralImbalanceKypSteinError::CertificateFailed)
    );

    // Exceeding caps -> Domain.
    let mut huge_den = params;
    huge_den.dens[3] = MAX_STEIN_DEN + 1;
    assert_eq!(
        verify_general_period4_sdd_stein(huge_den),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    let mut huge_a = params;
    huge_a.a_mats[0][0][0] = MAX_STEIN_A_ENTRY + 1;
    assert_eq!(
        verify_general_period4_sdd_stein(huge_a),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    let mut huge_n = params;
    huge_n.n_metrics[0].m[0][0] = MAX_STEIN_N_ENTRY + 1;
    assert_eq!(
        verify_general_period4_sdd_stein(huge_n),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    let mut bad_metric_schur = params;
    bad_metric_schur.n_metrics[2].b1 += 1;
    assert_eq!(
        verify_general_period4_sdd_stein(bad_metric_schur),
        Err(SpectralImbalanceKypSteinError::CertificateFailed)
    );
    let mut asym_metric = params;
    asym_metric.n_metrics[1].m[0][1] += 1;
    assert_eq!(
        verify_general_period4_sdd_stein(asym_metric),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
}

#[test]
fn general_period4_sdd_stein_uses_each_phase_denominator_independently() {
    let id4: Mat4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
    let id_schur = RescaledSchurSpd4Params {
        m: id4,
        s1: 1,
        b3: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        s2: 1,
        b2: [[1, 0], [0, 1]],
        s3: 1,
        b1: 1,
    };
    let scale_id = |k: i64| -> Mat4 { [[k, 0, 0, 0], [0, k, 0, 0], [0, 0, k, 0], [0, 0, 0, k]] };
    // R_j = (d_j^2 - (j + 1)^2) I_4 -> margins 4-1=3, 9-4=5, 16-9=7, 25-16=9 => min margin 3.
    let params = GeneralPeriod4SddSteinParams {
        dens: [2, 3, 4, 5],
        a_mats: [scale_id(1), scale_id(2), scale_id(3), scale_id(4)],
        n_metrics: [id_schur, id_schur, id_schur, id_schur],
    };
    let audit = verify_general_period4_sdd_stein(params).expect("heterogeneous dens accepted");
    assert!(audit.strict_contraction_certified);
    assert_eq!(audit.min_residual_sdd_margin, 3);
    assert_eq!(audit.monodromy_trace, 96);
    assert_eq!(audit.monodromy_offdiag_l1, 0);
    assert!(!audit.any_phase_nonnormal);
    assert!(!audit.monodromy_nonnormal);

    // Lowering any later phase denominator to its corresponding numerator breaks contraction.
    for phase in 1..4 {
        let mut noncontracting = params;
        noncontracting.dens[phase] = (phase + 1) as i64;
        assert_eq!(
            verify_general_period4_sdd_stein(noncontracting),
            Err(SpectralImbalanceKypSteinError::CertificateFailed)
        );
    }
}

#[test]
fn sparse_nonnormal_diagonal_metric_certifies_p_skew_and_bloch_dichotomy() {
    // D = diag(1, 2, 4, 8), P = D^2 = diag(1, 4, 16, 64), S_hat = D^{-1} S D with
    // S = [[0, 2, 0, 0], [-2, 0, 2, 0], [0, -2, 0, 2], [0, 0, -2, 0]].
    let params = SparseNonnormalDiagMetricParams {
        s_hat: [[0, 4, 0, 0], [-1, 0, 4, 0], [0, -1, 0, 4], [0, 0, -1, 0]],
        p_diag: [1, 4, 16, 64],
        bloch_a_num: 3,
        bloch_a_den: 2,
        bloch_s_num: -5,
        bloch_s_den: 4,
    };
    let audit =
        verify_sparse_nonnormal_diagonal_metric(params).expect("valid sparse nonnormal metric");
    assert!(audit.p_skew_certified);
    assert!(audit.s_hat_nonnormal);
    assert_eq!(audit.min_p_diag, 1);
    assert_eq!(audit.max_p_diag, 64);
    assert!(audit.bloch_antisymmetric_part_nonzero);
    // (3 * 4)^2 + (-5 * 2)^2 = 144 + 100 = 244.
    assert_eq!(audit.bloch_inverse_denom_num, 244);

    // Pure scalar Bloch case (a != 0, s = 0) is invertible with zero antisymmetric part.
    let pure_scalar = SparseNonnormalDiagMetricParams {
        bloch_s_num: 0,
        ..params
    };
    let audit_scalar =
        verify_sparse_nonnormal_diagonal_metric(pure_scalar).expect("pure scalar bloch");
    assert!(!audit_scalar.bloch_antisymmetric_part_nonzero);
    assert_eq!(audit_scalar.bloch_inverse_denom_num, 144);

    // Pure skew Bloch case (a = 0, s != 0) is singular on u in R^3 -> Domain error.
    let pure_skew = SparseNonnormalDiagMetricParams {
        bloch_a_num: 0,
        ..params
    };
    assert_eq!(
        verify_sparse_nonnormal_diagonal_metric(pure_skew),
        Err(SpectralImbalanceKypSteinError::Domain)
    );

    // Breaking P-skew-symmetry -> CertificateFailed.
    let mut bad_skew = params;
    bad_skew.s_hat[0][1] = 3;
    assert_eq!(
        verify_sparse_nonnormal_diagonal_metric(bad_skew),
        Err(SpectralImbalanceKypSteinError::CertificateFailed)
    );

    // Nonzero diagonal of S_hat -> CertificateFailed.
    let mut bad_diag = params;
    bad_diag.s_hat[2][2] = 1;
    assert_eq!(
        verify_sparse_nonnormal_diagonal_metric(bad_diag),
        Err(SpectralImbalanceKypSteinError::CertificateFailed)
    );

    // Degenerate Bloch (a = 0, s = 0) or non-positive p_diag -> Domain.
    assert_eq!(
        verify_sparse_nonnormal_diagonal_metric(SparseNonnormalDiagMetricParams {
            bloch_a_num: 0,
            bloch_s_num: 0,
            ..params
        }),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    assert_eq!(
        verify_sparse_nonnormal_diagonal_metric(SparseNonnormalDiagMetricParams {
            p_diag: [0, 4, 16, 64],
            ..params
        }),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
    assert_eq!(
        verify_sparse_nonnormal_diagonal_metric(SparseNonnormalDiagMetricParams {
            p_diag: [MAX_DIAG_METRIC_ENTRY + 1, 4, 16, 64],
            ..params
        }),
        Err(SpectralImbalanceKypSteinError::Domain)
    );
}

proptest! {
    #[test]
    fn prop_spectral_imbalance_sign_symmetries(
        a_num in -1000i64..=1000i64,
        a_den in 1u64..=1000u64,
        b_num in -1000i64..=1000i64,
        b_den in 1u64..=1000u64,
        det_pos in any::<bool>(),
        sigma_num in 1u64..=1000u64,
        sigma_den in 1u64..=1000u64,
        t_num in 1u64..=1000u64,
        t_den in 1u64..=1000u64,
        w_num in 1u64..=1000u64,
        w_den in 1u64..=1000u64,
    ) {
        let det_q_sign = if det_pos { 1 } else { -1 };
        let p = SpectralImbalanceKypParams {
            a_num,
            a_den,
            b_num,
            b_den,
            det_q_sign,
            sigma_num,
            sigma_den,
            t_num,
            t_den,
            w_num,
            w_den,
        };
        let a1 = verify_spectral_imbalance_kyp_refutation(p).expect("valid random params");
        prop_assert_eq!(
            a1.all_omega_kyp_refuted,
            a1.below_four_thirds && a1.imbalance_meets_seven_twelfths
        );
        prop_assert_eq!(a1.imbalance_meets_seven_twelfths, a1.imbalance_margin_num >= 0);
        prop_assert_eq!(
            a1.imbalance_strictly_above_seven_twelfths,
            a1.imbalance_margin_num > 0
        );

        // Negating both (a, b) preserves the imbalance margin identically.
        let p_neg = SpectralImbalanceKypParams {
            a_num: -a_num,
            b_num: -b_num,
            ..p
        };
        let a_neg = verify_spectral_imbalance_kyp_refutation(p_neg).expect("negated params");
        prop_assert_eq!(a1.imbalance_margin_num, a_neg.imbalance_margin_num);

        // Flipping (b, det_q_sign) simultaneously preserves a - b * det(Q).
        let p_flip = SpectralImbalanceKypParams {
            b_num: -b_num,
            det_q_sign: -det_q_sign,
            ..p
        };
        let a_flip = verify_spectral_imbalance_kyp_refutation(p_flip).expect("flipped params");
        prop_assert_eq!(a1.imbalance_margin_num, a_flip.imbalance_margin_num);
    }

    #[test]
    fn prop_rescaled_schur_accepts_sdd_spd_and_rejects_perturbation(
        o01 in -3i64..=3i64,
        o02 in -3i64..=3i64,
        o03 in -3i64..=3i64,
        o12 in -3i64..=3i64,
        o13 in -3i64..=3i64,
        o23 in -3i64..=3i64,
        d0_pad in 1i64..=5i64,
        d1_pad in 1i64..=5i64,
        d2_pad in 1i64..=5i64,
        d3_pad in 1i64..=5i64,
    ) {
        let d0 = o01.abs() + o02.abs() + o03.abs() + d0_pad;
        let d1 = o01.abs() + o12.abs() + o13.abs() + d1_pad;
        let d2 = o02.abs() + o12.abs() + o23.abs() + d2_pad;
        let d3 = o03.abs() + o13.abs() + o23.abs() + d3_pad;
        let m: Mat4 = [
            [d0, o01, o02, o03],
            [o01, d1, o12, o13],
            [o02, o12, d2, o23],
            [o03, o13, o23, d3],
        ];
        let witness = bareiss_schur_witness(m).expect("small SDD matrix has Bareiss witness");
        let audit = verify_rescaled_schur_spd4(witness).expect("Bareiss witness accepted");
        prop_assert!(audit.strict_spd_certified);
        prop_assert!(audit.min_pivot >= 1);

        let mut bad = witness;
        bad.b1 += 1;
        prop_assert_eq!(
            verify_rescaled_schur_spd4(bad),
            Err(SpectralImbalanceKypSteinError::CertificateFailed)
        );
    }

    #[test]
    fn prop_general_period4_sdd_stein_metric_scaling_invariance(scale in 1i64..=5i64) {
        let mut p = irreducible_period4_d8_witness();
        let base_audit = verify_general_period4_sdd_stein(p).expect("base witness");
        for w in &mut p.n_metrics {
            for r in &mut w.m {
                for x in r {
                    *x *= scale;
                }
            }
            for r in &mut w.b3 {
                for x in r {
                    *x *= scale;
                }
            }
            w.s1 *= scale;
            // s1' * b3' = scale^2 * s1 * b3 = (scale * p0) * (scale * m_tail) - (scale * c)^2!
            for r in &mut w.b2 {
                for x in r {
                    *x *= scale;
                }
            }
            w.s2 *= scale;
            w.b1 *= scale;
            w.s3 *= scale;
        }
        let scaled_audit = verify_general_period4_sdd_stein(p).expect("scaled witness");
        prop_assert_eq!(
            scaled_audit.min_residual_sdd_margin,
            base_audit.min_residual_sdd_margin * (scale as i128)
        );
        prop_assert_eq!(scaled_audit.monodromy_trace, base_audit.monodromy_trace);
        prop_assert_eq!(scaled_audit.monodromy_offdiag_l1, base_audit.monodromy_offdiag_l1);
    }

    #[test]
    fn prop_sparse_nonnormal_diagonal_metric_roundtrip(
        p0 in 1i64..=20i64,
        p1 in 1i64..=20i64,
        p2 in 1i64..=20i64,
        p3 in 1i64..=20i64,
        k01 in -10i64..=10i64,
        k02 in -10i64..=10i64,
        k03 in -10i64..=10i64,
        k12 in -10i64..=10i64,
        k13 in -10i64..=10i64,
        k23 in -10i64..=10i64,
    ) {
        // Construct S_hat[i][j] = k_{ij} * p_j and S_hat[j][i] = -k_{ij} * p_i so
        // p_i * S_hat[i][j] + S_hat[j][i] * p_j = k_{ij} * p_i * p_j - k_{ij} * p_i * p_j = 0!
        let s_hat: Mat4 = [
            [0, k01 * p1, k02 * p2, k03 * p3],
            [-k01 * p0, 0, k12 * p2, k13 * p3],
            [-k02 * p0, -k12 * p1, 0, k23 * p3],
            [-k03 * p0, -k13 * p1, -k23 * p2, 0],
        ];
        let params = SparseNonnormalDiagMetricParams {
            s_hat,
            p_diag: [p0, p1, p2, p3],
            bloch_a_num: 1,
            bloch_a_den: 1,
            bloch_s_num: 2,
            bloch_s_den: 1,
        };
        let audit = verify_sparse_nonnormal_diagonal_metric(params).expect("valid P-skew family");
        prop_assert!(audit.p_skew_certified);
        prop_assert!(audit.min_p_diag <= audit.max_p_diag);

        let mut bad = params;
        bad.s_hat[0][1] += 1;
        prop_assert_eq!(
            verify_sparse_nonnormal_diagonal_metric(bad),
            Err(SpectralImbalanceKypSteinError::CertificateFailed)
        );
    }
}

#[test]
fn extreme_cap_boundaries_remain_overflow_free() {
    let cap_u = MAX_KYP_IMBALANCE_PARAM;
    let cap_i = cap_u as i64;
    let extreme_kyp = SpectralImbalanceKypParams {
        a_num: cap_i,
        a_den: cap_u,
        b_num: -cap_i,
        b_den: cap_u,
        det_q_sign: 1,
        sigma_num: cap_u,
        sigma_den: cap_u,
        t_num: cap_u,
        t_den: cap_u,
        w_num: cap_u,
        w_den: cap_u,
    };
    let kyp_audit = verify_spectral_imbalance_kyp_refutation(extreme_kyp).expect("cap KYP");
    assert!(kyp_audit.all_omega_kyp_refuted);
    assert!(!kyp_audit.canonical_single_freq_onset_above_147_128);

    // Diagonal matrix at MAX_SCHUR_ENTRY with MAX_SCHUR_SCALE rescaling stays overflow-free.
    let c = MAX_SCHUR_ENTRY;
    let extreme_schur = RescaledSchurSpd4Params {
        m: [[c, 0, 0, 0], [0, c, 0, 0], [0, 0, c, 0], [0, 0, 0, c]],
        s1: MAX_SCHUR_SCALE,
        b3: [[c, 0, 0], [0, c, 0], [0, 0, c]],
        s2: MAX_SCHUR_SCALE,
        b2: [[c, 0], [0, c]],
        s3: MAX_SCHUR_SCALE,
        b1: c,
    };
    let schur_audit = verify_rescaled_schur_spd4(extreme_schur).expect("cap Schur");
    assert!(schur_audit.strict_spd_certified);
    assert_eq!(schur_audit.min_pivot, c);

    // Normal skew-symmetric matrix at MAX_DIAG_METRIC_ENTRY reports s_hat_nonnormal == false.
    let d = MAX_DIAG_METRIC_ENTRY;
    let extreme_diag = SparseNonnormalDiagMetricParams {
        s_hat: [[0, d, 0, 0], [-d, 0, 0, 0], [0, 0, 0, d], [0, 0, -d, 0]],
        p_diag: [d, d, d, d],
        bloch_a_num: d,
        bloch_a_den: d as u64,
        bloch_s_num: -d,
        bloch_s_den: d as u64,
    };
    let diag_audit = verify_sparse_nonnormal_diagonal_metric(extreme_diag).expect("cap diag");
    assert!(diag_audit.p_skew_certified);
    assert!(!diag_audit.s_hat_nonnormal);
    assert_eq!(diag_audit.min_p_diag, d);
    assert_eq!(diag_audit.max_p_diag, d);
}
