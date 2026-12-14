use super::{
    ComplexInterval, ENDPOINT_CAP, Interval, ONE_F44, RepairError, WoodburyCertificateInput,
    kernel::{
        ceil_sqrt_u128_checked, column_matrix_gram_norm_upper_f44, floor_sqrt_u128, u256_from_u128,
    },
    verify_bloch_block_inverse, verify_dense_two_sided_woodbury_repair, verify_perturbation_tube,
    verify_quantized_basis_shift, verify_two_sided_woodbury_certificate,
};

fn f44_from_rational_floor(num: i128, den: i128) -> i64 {
    assert!(den > 0);
    let scaled = num * (ONE_F44 as i128);
    let q = scaled.div_euclid(den);
    i64::try_from(q).expect("fits in i64")
}

#[test]
fn interval_invariants_sqrt_and_exact_reciprocal_checks() {
    // Inverted or uncapped intervals cannot be constructed.
    assert_eq!(Interval::new(1, 0), None);
    assert_eq!(Interval::new(-ENDPOINT_CAP - 1, 0), None);
    assert_eq!(Interval::new(0, ENDPOINT_CAP + 1), None);

    // Outward half handles negative odd endpoints accurately:
    // [-3, -3] / 2 = [-1.5, -1.5] -> [-2, -1]; [3, 3] / 2 -> [1, 2].
    let neg3 = Interval::point(-3).expect("valid");
    assert_eq!(neg3.half().lo(), -2);
    assert_eq!(neg3.half().hi(), -1);
    let pos3 = Interval::point(3).expect("valid");
    assert_eq!(pos3.half().lo(), 1);
    assert_eq!(pos3.half().hi(), 2);

    // Full 128-bit floor/ceil sqrt tests (far past tier1_blueprint's 2^105 cap).
    assert_eq!(floor_sqrt_u128(0), 0);
    assert_eq!(ceil_sqrt_u128_checked(0), Some(0));
    let big_root = (1_u64 << 63) + 12345;
    let big_sq = (big_root as u128) * (big_root as u128);
    assert_eq!(floor_sqrt_u128(big_sq), big_root);
    assert_eq!(ceil_sqrt_u128_checked(big_sq), Some(big_root));
    assert_eq!(floor_sqrt_u128(big_sq + 1), big_root);
    assert_eq!(ceil_sqrt_u128_checked(big_sq + 1), Some(big_root + 1));
    assert_eq!(floor_sqrt_u128(u128::MAX), u64::MAX);
    assert_eq!(ceil_sqrt_u128_checked(u128::MAX), None);

    // Outward sqrt of 2 in F44 encloses sqrt(2) * 2^44.
    let two = Interval::from_int(2).expect("2");
    let rt2 = two.checked_sqrt().expect("sqrt(2)");
    assert!(rt2.lo() < rt2.hi());
    let sq = rt2.checked_mul(rt2).expect("rt2^2");
    assert!(sq.lo() <= two.lo() && two.hi() <= sq.hi());
    assert_eq!(
        Interval::new(-1, 4).expect("valid").checked_sqrt(),
        Err(super::RepairReject::NegativeSqrt)
    );

    // Exact reciprocal check: [1, 4] has reciprocal range [1/4, 1].
    let one_four = Interval::new(ONE_F44, 4 * ONE_F44).expect("[1, 4]");
    let exact_inv = Interval::new(ONE_F44 / 4, ONE_F44).expect("[1/4, 1]");
    let too_narrow = Interval::point(ONE_F44 / 2).expect("[1/2, 1/2]");
    let touch_zero_pos = Interval::new(0, ONE_F44).expect("[0, 1]");
    let cross_zero = Interval::new(-ONE_F44, ONE_F44).expect("[-1, 1]");
    let touch_zero_neg = Interval::new(-ONE_F44, 0).expect("[-1, 0]");
    assert!(one_four.verify_reciprocal(exact_inv));
    // Valid enclosures that touch or cross zero must be accepted for both divisor signs.
    assert!(one_four.verify_reciprocal(touch_zero_pos));
    assert!(one_four.verify_reciprocal(cross_zero));
    assert!(one_four.neg().verify_reciprocal(exact_inv.neg()));
    assert!(one_four.neg().verify_reciprocal(touch_zero_neg));
    assert!(one_four.neg().verify_reciprocal(cross_zero));
    // Soundness check: [1, 4] * [1/2, 1/2] = [1/2, 2] contains 1, yet 1/2 does NOT enclose [1/4, 1]!
    assert!(!one_four.verify_reciprocal(too_narrow));
    assert!(!one_four.verify_reciprocal(Interval::new(0, ONE_F44 - 1).expect("misses 1")));
    assert!(
        !one_four
            .neg()
            .verify_reciprocal(Interval::new(-ONE_F44 + 1, 0).expect("misses -1"))
    );
    // Zero-crossing divisor always rejected.
    assert!(!cross_zero.verify_reciprocal(Interval::ONE));

    // ComplexInterval F88 exactness before F44 cap:
    // 1. (272 + 96i)^2 = 64768 + 52224i fits inside ENDPOINT_CAP = 65536 * ONE_F44 even though
    //    272^2 = 73984 exceeds the cap before subtracting 96^2 = 9216.
    let z_large = ComplexInterval::new(
        Interval::from_int(272).expect("272"),
        Interval::from_int(96).expect("96"),
    );
    assert_eq!(
        z_large.checked_mul(z_large),
        Some(ComplexInterval::new(
            Interval::from_int(64_768).expect("64768"),
            Interval::from_int(52_224).expect("52224"),
        ))
    );
    // 2. z = (256 * ONE_F44 - 2) + (2^27 - 1)i has exact F88 |z|^2 = 2^104 - 2^28 + 5,
    //    whose outward F44 enclosure is [ENDPOINT_CAP - 1, ENDPOINT_CAP] (fits the cap).
    let z_cap_edge = ComplexInterval::new(
        Interval::point(256 * ONE_F44 - 2).expect("256 - 2q"),
        Interval::point((1_i64 << 27) - 1).expect("2^27 - 1"),
    );
    assert_eq!(
        z_cap_edge.checked_abs_sq(),
        Some(Interval::new(ENDPOINT_CAP - 1, ENDPOINT_CAP).expect("cap edge"))
    );
}

#[test]
fn quantized_basis_shift_and_n16_n32_woodbury_certificates_accept_and_reject_mutations() {
    // exact quantized basis shift (beta = 102, delta_u = 2^-10, sym_ideal = 3179/2048):
    //   sym_b_lower = 3179/2048 - 102 * 2049 / 2^20 = 1_418_650 / 1_048_576 > 1.0!
    let delta_u = ONE_F44 >> 10;
    let beta = 102 * ONE_F44;
    let sym_ideal = (3179 * ONE_F44) / 2048;
    let shift_rec = verify_quantized_basis_shift(delta_u, beta, sym_ideal)
        .expect("quantized basis shift preserves Sym(B) > I");
    assert_eq!(shift_rec.assumed_delta_u_f44(), delta_u);
    assert_eq!(shift_rec.assumed_beta_f44(), beta);
    assert_eq!(shift_rec.assumed_sym_ideal_lower_f44(), sym_ideal);
    assert_eq!(shift_rec.summary().u_norm_upper_f44, ONE_F44 + delta_u);
    assert!(shift_rec.summary().sym_b_lower_f44 > ONE_F44);

    // h1_n16 exact JSON receipt numbers (verified independently by verify_h1):
    //   gamma = 3/64, m = 1, beta = 102, u = 1025/1024,
    //   Y_norm = 222_205_716_138, Z_norm = 242_709_354_107, T_norm = 14_381_478_264_613_223,
    //   Y_res = 3_925_602, Z_res = 1_865_307, coarse_defect = 1_349_332.
    let h1_n16 = WoodburyCertificateInput {
        m_lower_f44: ONE_F44,
        beta_f44: 102 * ONE_F44,
        u_norm_f44: ONE_F44 + (ONE_F44 >> 10),
        y_norm_f44: 222_205_716_138,
        z_norm_f44: 242_709_354_107,
        t_norm_f44: 14_381_478_264_613_223,
        y_residual_f44: 3_925_602,
        z_residual_f44: 1_865_307,
        coarse_defect_f44: 1_349_332,
        gamma_lower_f44: (3 * ONE_F44) / 64,
    };
    let rec = verify_two_sided_woodbury_certificate(h1_n16)
        .expect("h1_n16 certificate accepted at gamma = 3/64");
    assert_eq!(rec.summary().gamma_lower_f44, (3 * ONE_F44) / 64);

    // Exact bound for h1_n16 is ~0.06325 (accepts 4/64 = 0.0625, rejects 5/64 = 0.078125).
    assert!(
        verify_two_sided_woodbury_certificate(WoodburyCertificateInput {
            gamma_lower_f44: (4 * ONE_F44) / 64,
            ..h1_n16
        })
        .is_ok()
    );
    // Mutation 1: Overstated gamma = 5/64 > 0.06325 rejected cleanly (BoundFailed).
    assert_eq!(
        verify_two_sided_woodbury_certificate(WoodburyCertificateInput {
            gamma_lower_f44: (5 * ONE_F44) / 64,
            ..h1_n16
        }),
        Err(RepairError::BoundFailed)
    );
    // Mutation 2: Blown-up Y residual collapsing contraction margin (MarginFailed).
    assert_eq!(
        verify_two_sided_woodbury_certificate(WoodburyCertificateInput {
            y_residual_f44: ONE_F44 / 1000,
            ..h1_n16
        }),
        Err(RepairError::MarginFailed)
    );
    // Mutation 3: Coarse defect >= 1.0 rejected (MarginFailed).
    assert_eq!(
        verify_two_sided_woodbury_certificate(WoodburyCertificateInput {
            coarse_defect_f44: ONE_F44,
            ..h1_n16
        }),
        Err(RepairError::MarginFailed)
    );
    // Mutation 4: Nonpositive m_lower rejected (Cap).
    assert_eq!(
        verify_two_sided_woodbury_certificate(WoodburyCertificateInput {
            m_lower_f44: 0,
            ..h1_n16
        }),
        Err(RepairError::Cap)
    );
    // Mutation 5: Non-unit m_lower = 2.0 shrinks 1/m + e/m, tightening the bound from ~0.06325
    // to ~0.06596: 33/512 (~0.06445) fails at m = 1.0 yet passes cleanly at m = 2.0.
    let gamma_mid = (33 * ONE_F44) / 512;
    assert_eq!(
        verify_two_sided_woodbury_certificate(WoodburyCertificateInput {
            gamma_lower_f44: gamma_mid,
            ..h1_n16
        }),
        Err(RepairError::BoundFailed)
    );
    assert!(
        verify_two_sided_woodbury_certificate(WoodburyCertificateInput {
            m_lower_f44: 2 * ONE_F44,
            gamma_lower_f44: gamma_mid,
            ..h1_n16
        })
        .is_ok()
    );

    // Exact F176 margin regression (zero rounding loss):
    // In raw F44 units, m = 2, d = S - 1, u = r_t = e_y = e_z = gamma = 1, y = z = 0:
    // - With beta = S + 1: exact margin is 2 S^2 - S - 1 > 0 (would be erased by rounding F88).
    // - With beta = 1: exact margin is 2 S^2 - 1 (exact in 2^-176 units).
    let s = ONE_F44 as u128;
    let exact_edge = WoodburyCertificateInput {
        m_lower_f44: 2,
        beta_f44: ONE_F44 + 1,
        u_norm_f44: 1,
        y_norm_f44: 0,
        z_norm_f44: 0,
        t_norm_f44: 1,
        y_residual_f44: 1,
        z_residual_f44: 1,
        coarse_defect_f44: ONE_F44 - 1,
        gamma_lower_f44: 1,
    };
    let rec_edge = verify_two_sided_woodbury_certificate(exact_edge)
        .expect("positive exact F176 margin must not be erased by intermediate rounding");
    assert_eq!(
        rec_edge.summary().cleared_margin_f176,
        u256_from_u128(2 * s * s - s - 1)
    );
    let rec_beta1 = verify_two_sided_woodbury_certificate(WoodburyCertificateInput {
        beta_f44: 1,
        ..exact_edge
    })
    .expect("exact F176 margin at beta = 1");
    assert_eq!(
        rec_beta1.summary().cleared_margin_f176,
        u256_from_u128(2 * s * s - 1)
    );
}

#[test]
fn dense_end_to_end_indefinite_nonnormal_rank1_woodbury_certifies_and_rejects_mutations() {
    // Exact Lean witness from AccretiveRepairWoodbury.lean:
    //   A_tilde = [[-1, 4], [-4, 1]] (indefinite Sym(A) = diag(-1, 1)!),
    //   beta = 2, U = [[1], [0]] -> B = A_tilde + 2 U U^T = [[1, 4], [-4, 1]] (1-accretive!),
    //   B^-1 U = [1/17, 4/17]^T, B^-T U = [1/17, -4/17]^T,
    //   F = 1 - 2 * (1/17) = 15/17 -> T = 17/15.
    //   True ||A^-1||_2 <= 1 + 2 * (1/sqrt(17))^2 * (17/15) = 1 + 2/15 = 17/15 => sigma_min >= 15/17 ~ 0.8823.
    let a_tilde = [-ONE_F44, 4 * ONE_F44, -4 * ONE_F44, ONE_F44];
    let u_cols = [ONE_F44, 0];
    let y_cols = [
        f44_from_rational_floor(1, 17),
        f44_from_rational_floor(4, 17),
    ];
    let z_cols = [
        f44_from_rational_floor(1, 17),
        f44_from_rational_floor(-4, 17),
    ];
    let t_cols = [f44_from_rational_floor(17, 15)];
    let beta = 2 * ONE_F44;
    let m_lower = ONE_F44;
    // Target gamma = 7/8 = 0.875 < 15/17 ~ 0.88235!
    let gamma_target = (7 * ONE_F44) / 8;

    let rec = verify_dense_two_sided_woodbury_repair(
        2,
        1,
        &a_tilde,
        &u_cols,
        &y_cols,
        &z_cols,
        &t_cols,
        beta,
        m_lower,
        gamma_target,
    )
    .expect("indefinite nonnormal 2x2 dense Woodbury witness certifies at gamma = 7/8");
    assert_eq!(rec.dim(), 2);
    assert_eq!(rec.rank(), 1);
    assert_eq!(rec.summary().u_norm_f44, ONE_F44);
    assert_eq!(rec.summary().cert.gamma_lower_f44, gamma_target);
    assert_eq!(rec.summary().y_residual_f44, 5);
    assert_eq!(rec.summary().z_residual_f44, 4);
    assert_eq!(rec.summary().coarse_defect_f44, 3);

    // Nonintegral sub-F44 outward rounding test (q = 2^-44):
    // A = T = 1, beta = q, U = Y = 1/2, Z = 1/2 + q, m = 1, gamma = 1/2.
    // Exact |R_Y| = q/8 -> ceil 1; |R_Z| = (9/8)q + q^2/4 -> ceil 2; |E_F| = q/4 -> ceil 1.
    let s_one = [ONE_F44];
    let s_half = [ONE_F44 / 2];
    let s_half_q = [ONE_F44 / 2 + 1];
    let rec_nonint = verify_dense_two_sided_woodbury_repair(
        1,
        1,
        &s_one,
        &s_half,
        &s_half,
        &s_half_q,
        &s_one,
        1,
        ONE_F44,
        ONE_F44 / 2,
    )
    .expect("nonintegral sub-F44 witness rounds all three Frobenius bounds outward");
    assert_eq!(rec_nonint.summary().y_residual_f44, 1);
    assert_eq!(rec_nonint.summary().z_residual_f44, 2);
    assert_eq!(rec_nonint.summary().coarse_defect_f44, 1);

    // Mutation A: Overstated gamma = 1.0 > 15/17 fails BoundFailed.
    assert_eq!(
        verify_dense_two_sided_woodbury_repair(
            2, 1, &a_tilde, &u_cols, &y_cols, &z_cols, &t_cols, beta, m_lower, ONE_F44,
        ),
        Err(RepairError::BoundFailed)
    );
    // Mutation B: Corrupted Z witness (violating B^T Z = U) inflates e_z -> fails BoundFailed.
    let bad_z = [0, 0];
    assert_eq!(
        verify_dense_two_sided_woodbury_repair(
            2,
            1,
            &a_tilde,
            &u_cols,
            &y_cols,
            &bad_z,
            &t_cols,
            beta,
            m_lower,
            gamma_target,
        ),
        Err(RepairError::BoundFailed)
    );
    // Mutation C: Zero coarse inverse T = 0 gives defect ||I - 0|| = 1 -> MarginFailed.
    assert_eq!(
        verify_dense_two_sided_woodbury_repair(
            2,
            1,
            &a_tilde,
            &u_cols,
            &y_cols,
            &z_cols,
            &[0],
            beta,
            m_lower,
            gamma_target,
        ),
        Err(RepairError::MarginFailed)
    );
    // Mutation D: Corrupted Y witness breaks both e_y and coarse defect -> MarginFailed.
    let bad_y = [ONE_F44, ONE_F44];
    assert_eq!(
        verify_dense_two_sided_woodbury_repair(
            2,
            1,
            &a_tilde,
            &u_cols,
            &bad_y,
            &z_cols,
            &t_cols,
            beta,
            m_lower,
            gamma_target,
        ),
        Err(RepairError::MarginFailed)
    );
}

#[test]
fn dense_rank2_nonsymmetric_woodbury_exercises_multicolumn_and_transpose_orientation() {
    // 3x3 indefinite nonnormal A_tilde = [[-1, 1, 2], [0, -1, 1], [-2, -1, 1]],
    // rank = 2, beta = 2, U = [[1, 0], [0, 1], [0, 0]] => B = [[1, 1, 2], [0, 1, 1], [-2, -1, 1]].
    // Sym(B) has eigenvalues {1/2, 1, 3/2}, so m_lower = 1/2 (non-unit accretivity!).
    // Exact dyadic solves (e_y = 0, e_z = 0):
    //   Y = (1/4) * [[2, -3], [-2, 5], [2, -1]],  Z = (1/4) * [[2, -2], [-3, 5], [-1, -1]],
    //   F = (1/4) * [[0, 6], [4, -6]] (non-symmetric!),  T = [[1, 1], [2/3, 0]] (non-symmetric!).
    let q = ONE_F44 / 4;
    let a_tilde = [
        -ONE_F44,
        ONE_F44,
        2 * ONE_F44,
        0,
        -ONE_F44,
        ONE_F44,
        -2 * ONE_F44,
        -ONE_F44,
        ONE_F44,
    ];
    // Column-major 3x2 matrices: [col0(r0, r1, r2), col1(r0, r1, r2)].
    let u_cols = [ONE_F44, 0, 0, 0, ONE_F44, 0];
    let y_cols = [2 * q, -2 * q, 2 * q, -3 * q, 5 * q, -q];
    let z_cols = [2 * q, -3 * q, -q, -2 * q, 5 * q, -q];
    // Column-major 2x2 T = [[1, 1], [2/3, 0]] => [T(0,0), T(1,0), T(0,1), T(1,1)].
    let two_thirds = f44_from_rational_floor(2, 3);
    let t_cols = [ONE_F44, two_thirds, ONE_F44, 0];
    let beta = 2 * ONE_F44;
    let m_lower = ONE_F44 / 2;
    let gamma = ONE_F44 / 16;

    let rec = verify_dense_two_sided_woodbury_repair(
        3, 2, &a_tilde, &u_cols, &y_cols, &z_cols, &t_cols, beta, m_lower, gamma,
    )
    .expect("3x3 rank-2 non-symmetric Woodbury witness certifies");
    assert_eq!(rec.assumed_m_lower_f44(), m_lower);
    assert_eq!(rec.beta_f44(), beta);
    assert_eq!(rec.summary().y_residual_f44, 0);
    assert_eq!(rec.summary().z_residual_f44, 0);
    assert!(rec.summary().coarse_defect_f44 <= 32);

    // Transposing non-symmetric T yields ||I - T^T F||_F = sqrt(11/18) ~ 0.782 < 1,
    // inflating the Woodbury denominator and rejecting gamma = 1/16 with BoundFailed.
    let t_transposed = [ONE_F44, ONE_F44, two_thirds, 0];
    assert_eq!(
        verify_dense_two_sided_woodbury_repair(
            3,
            2,
            &a_tilde,
            &u_cols,
            &y_cols,
            &z_cols,
            &t_transposed,
            beta,
            m_lower,
            gamma,
        ),
        Err(RepairError::BoundFailed)
    );

    // Performance/reuse regression at dim = rank = 32 (A = I, U = Y = Z = 0, T = I):
    // O(dim^2 * rank + dim * rank^2 + rank^3) completes instantaneously without redundant dot products.
    let d32 = 32_usize;
    let mut eye32 = vec![0_i64; d32 * d32];
    for idx in 0..d32 {
        eye32[idx * d32 + idx] = ONE_F44;
    }
    let zero32 = vec![0_i64; d32 * d32];
    let rec32 = verify_dense_two_sided_woodbury_repair(
        d32, d32, &eye32, &zero32, &zero32, &zero32, &eye32, 0, ONE_F44, ONE_F44,
    )
    .expect("32x32 rank-32 trivial repair verifies cleanly");
    assert_eq!(rec32.assumed_m_lower_f44(), ONE_F44);
    assert_eq!(rec32.summary().cert.gamma_lower_f44, ONE_F44);

    // Zero-weight witness with large U = Y = Z = [512]: 512^2 = 2^18 > 2^16 = ENDPOINT_CAP / ONE_F44,
    // so computing unused U^T Y or U^T Z when beta == 0 would spuriously overflow.
    // With beta == 0 skipped, B = A_tilde = [1], R_Y = R_Z = 0, E_F = I - T = 0, certifying gamma = 1.
    let s512 = [512 * ONE_F44];
    let s1 = [ONE_F44];
    let rec_zero_beta = verify_dense_two_sided_woodbury_repair(
        1, 1, &s1, &s512, &s512, &s512, &s1, 0, ONE_F44, ONE_F44,
    )
    .expect("beta == 0 witness skips unused U^T Y / U^T Z and certifies gamma = 1");
    assert_eq!(rec_zero_beta.beta_f44(), 0);
    assert_eq!(rec_zero_beta.summary().y_residual_f44, 0);
    assert_eq!(rec_zero_beta.summary().z_residual_f44, 0);
    assert_eq!(rec_zero_beta.summary().coarse_defect_f44, 0);
    assert_eq!(
        verify_dense_two_sided_woodbury_repair(
            1,
            1,
            &s1,
            &s512,
            &s512,
            &s512,
            &s1,
            0,
            ONE_F44,
            ONE_F44 + 1,
        ),
        Err(RepairError::BoundFailed)
    );

    // Nonzero tiny-beta counterpart: A_tilde = T = 1, U = Y = Z = 512, beta = 2^-44 (raw 1),
    // m_lower = 1. Unweighted U^T Y = 512^2 exceeds ENDPOINT_CAP / ONE_F44, but after beta scaling
    // the exact residuals are 2^-17 and coarse defect is 2^-26, certifying gamma = 1/2.
    let rec_tiny_beta = verify_dense_two_sided_woodbury_repair(
        1,
        1,
        &s1,
        &s512,
        &s512,
        &s512,
        &s1,
        1,
        ONE_F44,
        ONE_F44 / 2,
    )
    .expect("tiny beta = 2^-44 witness carries wide U^T Y through beta scaling cleanly");
    assert_eq!(rec_tiny_beta.beta_f44(), 1);
    assert_eq!(rec_tiny_beta.summary().y_residual_f44, ONE_F44 >> 17);
    assert_eq!(rec_tiny_beta.summary().z_residual_f44, ONE_F44 >> 17);
    assert_eq!(rec_tiny_beta.summary().coarse_defect_f44, ONE_F44 >> 26);

    // Sub-F44 exactness boundary (q = 2^-44): A_tilde = 2 - q, U = 1/2, Y = Z = 1/4, beta = 4q,
    // T = 2, m = 2, gamma = 1. Exact beta U^T Y = q/2 cancels in both R_Y = R_Z = 0 and gives
    // exact coarse defect 1 - q, satisfying the Woodbury inequality at exact equality.
    let a_sub = [2 * ONE_F44 - 1];
    let u_half = [ONE_F44 / 2];
    let y_qtr = [ONE_F44 / 4];
    let t_two = [2 * ONE_F44];
    let rec_sub_f44 = verify_dense_two_sided_woodbury_repair(
        1,
        1,
        &a_sub,
        &u_half,
        &y_qtr,
        &y_qtr,
        &t_two,
        4,
        2 * ONE_F44,
        ONE_F44,
    )
    .expect("exact I256 F176 accumulation preserves sub-F44 beta U^T Y and certifies gamma = 1");
    assert_eq!(rec_sub_f44.summary().y_residual_f44, 0);
    assert_eq!(rec_sub_f44.summary().z_residual_f44, 0);
    assert_eq!(rec_sub_f44.summary().coarse_defect_f44, ONE_F44 - 1);
    assert_eq!(rec_sub_f44.a_tilde_row_major(), &a_sub[..]);
    assert_eq!(rec_sub_f44.u_cols(), &u_half[..]);
    assert_eq!(
        verify_dense_two_sided_woodbury_repair(
            1,
            1,
            &a_sub,
            &u_half,
            &y_qtr,
            &y_qtr,
            &t_two,
            4,
            2 * ONE_F44,
            ONE_F44 + 1,
        ),
        Err(RepairError::BoundFailed)
    );

    // Receipt subject binding: A_tilde = [0] and A_tilde = [1] with beta = 0, U = Y = Z = [0],
    // T = [1], m = gamma = 1 produce distinct receipts bound to their exact A_tilde and U slices,
    // and cleared_margin_f176 equals ONE_F44 * (ONE_F44 - 0) * 2^88 = 2^176.
    let s0 = [0_i64];
    let rec_a0 =
        verify_dense_two_sided_woodbury_repair(1, 1, &s0, &s0, &s0, &s0, &s1, 0, ONE_F44, ONE_F44)
            .expect("A_tilde = [0] conditional check accepts on trivial zero witness");
    let rec_a1 =
        verify_dense_two_sided_woodbury_repair(1, 1, &s1, &s0, &s0, &s0, &s1, 0, ONE_F44, ONE_F44)
            .expect("A_tilde = [1] conditional check accepts on trivial zero witness");
    assert_ne!(rec_a0, rec_a1);
    assert_eq!(rec_a0.a_tilde_row_major(), &s0[..]);
    assert_eq!(rec_a1.a_tilde_row_major(), &s1[..]);
    assert_eq!(rec_a1.u_cols(), &s0[..]);
    assert_eq!(
        rec_a1.summary().cert.cleared_margin_f176,
        [0, 0, 1_u64 << 48, 0]
    );
}

#[test]
fn bloch_12x12_complex_block_and_perturbation_tube_certify_and_reject_mutations() {
    // Construct a genuinely nonnormal 12x12 complex Bloch block B = diag(d_k) + upper-bidiagonal
    // skew/complex coupling, with exact dyadic inverse P = B^-1 (via block-2x2 Jordan/complex blocks):
    // Six 2x2 nonnormal complex blocks [[2 + i, 1], [0, 2 - i]] -> det = 5,
    // inverse = (1/5) * [[2 - i, -1], [0, 2 + i]].
    let dim = 12_usize;
    let mut b = vec![ComplexInterval::ZERO; dim * dim];
    let mut p = vec![ComplexInterval::ZERO; dim * dim];
    let inv5 = Interval::new(
        f44_from_rational_floor(1, 5),
        f44_from_rational_floor(1, 5) + 1,
    )
    .expect("1/5");
    let two_p_i = ComplexInterval::new(Interval::from_int(2).expect("2"), Interval::ONE);
    let two_m_i = two_p_i.conj();
    let inv5_c = ComplexInterval::new(inv5, Interval::ZERO);
    let p00 = two_m_i.checked_mul(inv5_c).expect("p00");
    let p01 = ComplexInterval::new(inv5.neg(), Interval::ZERO);
    let p11 = two_p_i.checked_mul(inv5_c).expect("p11");

    for blk in 0..6 {
        let i0 = 2 * blk;
        let i1 = i0 + 1;
        b[i0 * dim + i0] = two_p_i;
        b[i0 * dim + i1] = ComplexInterval::ONE;
        b[i1 * dim + i1] = two_m_i;

        p[i0 * dim + i0] = p00;
        p[i0 * dim + i1] = p01;
        p[i1 * dim + i1] = p11;
    }

    // L1 norm of each 2x2 inverse block row/col is (|2| + |1| + |1|) / 5 = 4/5 = 0.8,
    // so Schur bound certifies sigma_min(B) >= 5/4 = 1.25 (use gamma = 6/5 = 1.2 < 1.25).
    let theta_max = ONE_F44 >> 10;
    let gamma_0 = (6 * ONE_F44) / 5;
    let rec = verify_bloch_block_inverse(dim, &b, &p, theta_max, gamma_0)
        .expect("12x12 nonnormal complex Bloch block certifies at gamma = 6/5");
    assert_eq!(rec.summary().dim, 12);
    assert!(rec.summary().defect_f44 <= 32);

    // Perturbation tube check: [6/5 - 1/10, 3 + 1/10] = [11/10, 31/10].
    let tube = verify_perturbation_tube(gamma_0, 3 * ONE_F44, ONE_F44 / 10)
        .expect("perturbation tube positive");
    assert_eq!(tube.tube_gamma_f44, gamma_0 - ONE_F44 / 10);
    assert_eq!(tube.tube_beta_f44, 3 * ONE_F44 + ONE_F44 / 10);

    // Mutation 1: Overstated gamma = 2.0 > 1.25 fails BoundFailed.
    assert_eq!(
        verify_bloch_block_inverse(dim, &b, &p, theta_max, 2 * ONE_F44),
        Err(RepairError::BoundFailed)
    );
    // Mutation 2: Zero inverse block fails DefectExceeded.
    let zero_p = vec![ComplexInterval::ZERO; dim * dim];
    assert_eq!(
        verify_bloch_block_inverse(dim, &b, &zero_p, theta_max, gamma_0),
        Err(RepairError::DefectExceeded)
    );
    // Mutation 3: Perturbation delta >= gamma_0 fails TubeFailed.
    assert_eq!(
        verify_perturbation_tube(gamma_0, 3 * ONE_F44, gamma_0),
        Err(RepairError::TubeFailed)
    );
    // Mutation 4: Asymmetric Bloch defect norms (one <= theta_max = 1/2, the other = 9/8 > 1/2):
    // P = I_3, I_3 - B has first row [3/8, 3/8, 3/8] (||E||_1 = 3/8, ||E||_inf = 9/8),
    // and its transpose (||E||_inf = 3/8, ||E||_1 = 9/8). Both must fail DefectExceeded.
    let e38 = ComplexInterval::new(
        Interval::point((3 * ONE_F44) / 8).expect("3/8"),
        Interval::ZERO,
    );
    let e58 = ComplexInterval::new(
        Interval::point((5 * ONE_F44) / 8).expect("5/8"),
        Interval::ZERO,
    );
    let eye3 = [
        ComplexInterval::ONE,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ONE,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ONE,
    ];
    // B_row = I - [[3/8, 3/8, 3/8], [0, 0, 0], [0, 0, 0]] => [[5/8, -3/8, -3/8], [0, 1, 0], [0, 0, 1]].
    let b_row = [
        e58,
        e38.neg(),
        e38.neg(),
        ComplexInterval::ZERO,
        ComplexInterval::ONE,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ONE,
    ];
    let b_col = [
        e58,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        e38.neg(),
        ComplexInterval::ONE,
        ComplexInterval::ZERO,
        e38.neg(),
        ComplexInterval::ZERO,
        ComplexInterval::ONE,
    ];
    assert_eq!(
        verify_bloch_block_inverse(3, &b_row, &eye3, ONE_F44 / 2, (5 * ONE_F44) / 8),
        Err(RepairError::DefectExceeded)
    );
    assert_eq!(
        verify_bloch_block_inverse(3, &b_col, &eye3, ONE_F44 / 2, (5 * ONE_F44) / 8),
        Err(RepairError::DefectExceeded)
    );

    // Mutation 4b: Sharp defect-in-bound test: scalar B = [1/2], P = [1], theta_max = 1/2.
    // Measured defect theta = |1 - 1/2| = 1/2 <= theta_max, ||P|| = 1, so (1 - theta) / ||P|| = 1/2:
    // accepts at gamma = 1/2 and rejects one F44 unit above (1/2 + 2^-44) with BoundFailed.
    let half_c = [ComplexInterval::new(
        Interval::point(ONE_F44 / 2).expect("1/2"),
        Interval::ZERO,
    )];
    let one_c = [ComplexInterval::ONE];
    let rec_scalar = verify_bloch_block_inverse(1, &half_c, &one_c, ONE_F44 / 2, ONE_F44 / 2)
        .expect("scalar B=[1/2], P=[1] certifies exact boundary gamma = 1/2");
    assert_eq!(rec_scalar.summary().defect_f44, ONE_F44 / 2);
    assert_eq!(
        verify_bloch_block_inverse(1, &half_c, &one_c, ONE_F44 / 2, ONE_F44 / 2 + 1),
        Err(RepairError::BoundFailed)
    );

    // Mutation 4c: Asymmetric P norm substitution guard (zero defect):
    // P = [[1, 1, 1], [0, 1/2, 0], [0, 0, 1/2]], B = P^-1 = [[1, -2, -2], [0, 2, 0], [0, 0, 2]].
    // ||P||_1 = 3/2, ||P||_inf = 3, so sqrt(||P||_1 * ||P||_inf) = 3/sqrt(2) -> 1/norm = sqrt(2)/3 ~ 0.4714.
    // Using the smaller norm squared (9/4) would falsely certify gamma = 5/8 = 0.625 > 1/sqrt(3) >= sigma_min(B).
    // Testing both (B, P) and (B^T, P^T) catches substituting either ||P||_1 or ||P||_inf for the other.
    let c_half = ComplexInterval::new(Interval::point(ONE_F44 / 2).expect("1/2"), Interval::ZERO);
    let c_two = ComplexInterval::new(Interval::from_int(2).expect("2"), Interval::ZERO);
    let c_neg_two = c_two.neg();
    let p_asym = [
        ComplexInterval::ONE,
        ComplexInterval::ONE,
        ComplexInterval::ONE,
        ComplexInterval::ZERO,
        c_half,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        c_half,
    ];
    let b_asym = [
        ComplexInterval::ONE,
        c_neg_two,
        c_neg_two,
        ComplexInterval::ZERO,
        c_two,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        c_two,
    ];
    let p_asym_t = [
        ComplexInterval::ONE,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        ComplexInterval::ONE,
        c_half,
        ComplexInterval::ZERO,
        ComplexInterval::ONE,
        ComplexInterval::ZERO,
        c_half,
    ];
    let b_asym_t = [
        ComplexInterval::ONE,
        ComplexInterval::ZERO,
        ComplexInterval::ZERO,
        c_neg_two,
        c_two,
        ComplexInterval::ZERO,
        c_neg_two,
        ComplexInterval::ZERO,
        c_two,
    ];
    let gamma_5_8 = (5 * ONE_F44) / 8;
    let gamma_7_16 = (7 * ONE_F44) / 16;
    assert_eq!(
        verify_bloch_block_inverse(3, &b_asym, &p_asym, 0, gamma_5_8),
        Err(RepairError::BoundFailed)
    );
    assert_eq!(
        verify_bloch_block_inverse(3, &b_asym_t, &p_asym_t, 0, gamma_5_8),
        Err(RepairError::BoundFailed)
    );
    let rec_asym = verify_bloch_block_inverse(3, &b_asym, &p_asym, 0, gamma_7_16)
        .expect("exact inverse pair accepts below Schur bound 1 / sqrt(9/2)");
    let rec_asym_t = verify_bloch_block_inverse(3, &b_asym_t, &p_asym_t, 0, gamma_7_16)
        .expect("transposed exact inverse pair accepts below Schur bound 1 / sqrt(9/2)");
    assert_eq!(rec_asym.summary().defect_f44, 0);
    assert_eq!(rec_asym_t.summary().defect_f44, 0);

    // Mutation 4d: Large intermediate cancellation in P B = I:
    // B = [[512, 511], [513, 512]], P = [[512, -511], [-513, 512]] => det = 1, P B = I exactly.
    // Individual products 512^2 = 2^18 > 2^16 exceed ENDPOINT_CAP / ONE_F44, so exact F88 i128
    // accumulation is required to certify theta_max = 0 and gamma = 1/2048 (||P||_1 = ||P||_inf = 1025).
    let c512 = ComplexInterval::new(Interval::from_int(512).expect("512"), Interval::ZERO);
    let c511 = ComplexInterval::new(Interval::from_int(511).expect("511"), Interval::ZERO);
    let c513 = ComplexInterval::new(Interval::from_int(513).expect("513"), Interval::ZERO);
    let b_cancel = [c512, c511, c513, c512];
    let p_cancel = [c512, c511.neg(), c513.neg(), c512];
    let rec_cancel = verify_bloch_block_inverse(2, &b_cancel, &p_cancel, 0, ONE_F44 >> 11)
        .expect("large cancelling exact inverse pair certifies at theta_max = 0, gamma = 1/2048");
    assert_eq!(rec_cancel.summary().defect_f44, 0);
    assert_eq!(
        rec_cancel.summary().p_row_norm_f44,
        1025_u128 * (ONE_F44 as u128)
    );
    assert_eq!(
        rec_cancel.summary().p_col_norm_f44,
        1025_u128 * (ONE_F44 as u128)
    );
    assert_eq!(
        verify_bloch_block_inverse(2, &b_cancel, &p_cancel, 0, ONE_F44 >> 10),
        Err(RepairError::BoundFailed)
    );

    // Mutation 4e: Exact F88 row-sum defect accumulation without per-entry F44 rounding:
    // q = 2^-44, P = I / 2, B = [[2 + q, q], [0, 2]] => I - P B = [[-q/2, -q/2], [0, 0]].
    // Exact row-0 defect sum is q/2 + q/2 = q, so theta_max = q and gamma = 1 certify cleanly.
    let c_two_plus_q = ComplexInterval::new(
        Interval::point(2 * ONE_F44 + 1).expect("2 + q"),
        Interval::ZERO,
    );
    let c_q = ComplexInterval::new(Interval::point(1).expect("q"), Interval::ZERO);
    let b_sub_f44 = [c_two_plus_q, c_q, ComplexInterval::ZERO, c_two];
    let p_half_eye = [c_half, ComplexInterval::ZERO, ComplexInterval::ZERO, c_half];
    let rec_sub_bloch = verify_bloch_block_inverse(2, &b_sub_f44, &p_half_eye, 1, ONE_F44).expect(
        "exact F88 defect row sum of two q/2 entries certifies at theta_max = q, gamma = 1",
    );
    assert_eq!(rec_sub_bloch.summary().defect_f44, 1);
    assert_eq!(
        verify_bloch_block_inverse(2, &b_sub_f44, &p_half_eye, 0, ONE_F44),
        Err(RepairError::DefectExceeded)
    );

    // Mutation 4f: Interval-valued Bloch block containing a singular matrix:
    // B = [[0, 2]] has invertible midpoint 1 (P = [1]), but 0 in B gives defect |1 - [0, 2]| = 1.
    let b_singular_enclosure = [ComplexInterval::new(
        Interval::new(0, 2 * ONE_F44).expect("[0, 2]"),
        Interval::ZERO,
    )];
    assert_eq!(
        verify_bloch_block_inverse(1, &b_singular_enclosure, &one_c, ONE_F44 - 1, ONE_F44 / 2),
        Err(RepairError::DefectExceeded)
    );

    // Mutation 5: Gram norm helper exact off-diagonal test plus shape, cap, and MAX_GRAM_OPS checks.
    // 1 x 2 row matrix [1, -1] has M^T M = [[1, -1], [-1, 1]], Gram row sum 2 -> ceil(sqrt(2)*2^44).
    assert_eq!(
        column_matrix_gram_norm_upper_f44(1, 2, &[ONE_F44, -ONE_F44]),
        Ok(24_879_108_095_804)
    );
    assert_eq!(
        column_matrix_gram_norm_upper_f44(0, 1, &[]),
        Err(super::RepairReject::Shape)
    );
    assert_eq!(
        column_matrix_gram_norm_upper_f44(1, 1, &[ENDPOINT_CAP + 1]),
        Err(super::RepairReject::Cap)
    );
    // 1 x 4097 => rows * cols^2 = 16_785_409 > MAX_GRAM_OPS (16_777_216), rejected in O(1).
    let wide_zeros = vec![0_i64; 4097];
    assert_eq!(
        column_matrix_gram_norm_upper_f44(1, 4097, &wide_zeros),
        Err(super::RepairReject::Shape)
    );
    assert_eq!(u256_from_u128(1)[0], 1);
}
