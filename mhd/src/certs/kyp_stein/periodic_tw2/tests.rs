use proptest::prelude::*;

use super::*;

fn canonical_stein_witness() -> PeriodicTransientSteinParams {
    PeriodicTransientSteinParams {
        d_t: 6,
        d_p: 1_320,
        a_mats: [
            [[4, 6, 1], [0, 4, 0], [0, 0, 3]],
            [[10, 6, 7], [-6, -2, -6], [0, 0, 3]],
        ],
        n_mats: [
            [[3348, 5454, 3348], [5454, 12123, 5454], [3348, 5454, 5108]],
            [[4563, 2457, 4563], [2457, 3699, 2457], [4563, 2457, 6323]],
        ],
        r_mat: [[1, 1, 1], [1, 2, 1], [1, 1, 2]],
        u_mat: [[1, 1, 1], [0, 1, 0], [0, 0, 1]],
        dual_vecs: [[-1, 2, 0], [-3, 1, 0]],
        dual_v: [[1, -1], [0, 1], [0, 0]],
        dual_scale: 140,
        lo_shift: 440,
        hi_shift: 21_120,
    }
}

fn canonical_tw2_witness(k_num: u64, k_den: u64) -> Treewidth2CollapseParams {
    Treewidth2CollapseParams {
        w4: [[1, 1, 1, 1], [0, 0, 0, 1], [1, 2, 1, 1], [1, 1, 0, 0]],
        w4_inv: [[1, 0, -1, 1], [-1, 0, 1, 0], [1, -1, 0, -1], [0, 1, 0, 0]],
        k_num,
        k_den,
    }
}

fn compact_kyp_witness() -> AsymmetricKypBandParams {
    // [4, 16/3], C = (1/384)[[448, 17], [17, 448]], t = 1333/1000, scale = 144_000, margin = 1
    AsymmetricKypBandParams {
        c_den: 384,
        c1_num: 448,
        c2_num: 448,
        g_num: 17,
        t_num: 1333,
        t_den: 1000,
        omega_den: 3,
        omega1_num: 12,
        omega2_num: 16,
        c_mul: 375,
        t_mul: 144,
        gyro1_mul: 3000,
        gyro2_mul: 4000,
        margin_shift: 1,
    }
}

#[test]
fn periodic_transient_stein_passes_and_rejects_mutations() {
    let witness = canonical_stein_witness();
    let audit = verify_periodic_transient_stein(witness).expect("witness must pass");
    assert_eq!(audit.metric_minors[0], [3348, 10_841_688, 19_081_370_880]);
    assert_eq!(audit.metric_minors[1], [4563, 10_841_688, 19_081_370_880]);
    assert_eq!(audit.row0_gershgorin_margin, -1);
    assert_eq!(audit.transient_col_norm_sq, [52, 136]);
    assert!(audit.varying_nonnormal_verified);
    assert!(audit.no_common_metric_dual_verified);

    // Mutation 1: perturb metric entry
    let mut bad = witness;
    bad.n_mats[0][0][0] += 1;
    assert_eq!(
        verify_periodic_transient_stein(bad),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );

    // Mutation 2: perturb propagator entry
    let mut bad = witness;
    bad.a_mats[1][0][0] += 1;
    assert_eq!(
        verify_periodic_transient_stein(bad),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );

    // Mutation 3: perturb dual vector
    let mut bad = witness;
    bad.dual_vecs[0][0] += 1;
    assert_eq!(
        verify_periodic_transient_stein(bad),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );

    // Mutation 4: violate entry cap (including i64::MIN guard) and matrix symmetry (Domain).
    let mut bad = witness;
    bad.n_mats[0][0][0] = i64::MIN;
    assert_eq!(
        verify_periodic_transient_stein(bad),
        Err(PeriodicSteinKypTw2Error::Domain)
    );

    let mut asym_r = witness;
    asym_r.r_mat[1][0] = 2;
    assert_eq!(
        verify_periodic_transient_stein(asym_r),
        Err(PeriodicSteinKypTw2Error::Domain)
    );

    let mut asym_n = witness;
    asym_n.n_mats[0][1][0] += 1;
    assert_eq!(
        verify_periodic_transient_stein(asym_n),
        Err(PeriodicSteinKypTw2Error::Domain)
    );

    // Mutation 5: rank-1 dual surplus V = [[1, 0], [0, 0], [0, 0]] satisfies the algebraic dual
    // identity with surplus diag(5, 0, 0) but must be rejected because rank(V) < 2.
    let rank1_dual = PeriodicTransientSteinParams {
        d_t: 2,
        d_p: 4,
        a_mats: [
            [[3, 3, 0], [0, 0, 0], [0, 0, 0]],
            [[2, 0, 0], [-2, 0, 0], [0, 0, 0]],
        ],
        n_mats: [
            [[22, 22, 4], [22, 26, 4], [4, 4, 8]],
            [[8, 4, 4], [4, 8, 4], [4, 4, 8]],
        ],
        r_mat: witness.r_mat,
        u_mat: witness.u_mat,
        dual_vecs: [[1, 0, 0], [0, 0, 0]],
        dual_v: [[1, 0], [0, 0], [0, 0]],
        dual_scale: 5,
        lo_shift: 1,
        hi_shift: 64,
    };
    assert_eq!(
        verify_periodic_transient_stein(rank1_dual),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );
}

#[test]
fn unimodular_tw2_total_collapse_passes_and_separates_threshold() {
    let at_threshold = verify_treewidth2_total_collapse_d4(canonical_tw2_witness(24, 1))
        .expect("canonical W_4 must pass");
    assert_eq!(at_threshold.min_utu_entry, 1);
    assert_eq!(at_threshold.min_vtv_entry, 1);
    assert_eq!(at_threshold.max_col_sq_norm, 6);
    assert_eq!(at_threshold.collapse_threshold, 24);
    assert!(at_threshold.total_tw2_infeasibility_certified);

    let below_threshold = verify_treewidth2_total_collapse_d4(canonical_tw2_witness(239, 10))
        .expect("below threshold still verifies matrix structure");
    assert!(!below_threshold.total_tw2_infeasibility_certified);

    // Mutation: break W_4 inverse
    let mut bad = canonical_tw2_witness(24, 1);
    bad.w4_inv[0][0] = 2;
    assert_eq!(
        verify_treewidth2_total_collapse_d4(bad),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );

    // Non-canonical unimodular W_4' = E * W_4 (row 1 += row 0) has max_j ||w_j||_2^2 = 7,
    // yielding collapse_threshold = 28 != 24 and min(U^T U) = 2.
    let noncanonical = Treewidth2CollapseParams {
        w4: [[1, 1, 1, 1], [1, 1, 1, 2], [1, 2, 1, 1], [1, 1, 0, 0]],
        w4_inv: [[1, 0, -1, 1], [-1, 0, 1, 0], [2, -1, 0, -1], [-1, 1, 0, 0]],
        k_num: 28,
        k_den: 1,
    };
    let noncanon_at =
        verify_treewidth2_total_collapse_d4(noncanonical).expect("non-canonical W_4' must pass");
    assert_eq!(noncanon_at.min_utu_entry, 2);
    assert_eq!(noncanon_at.min_vtv_entry, 1);
    assert_eq!(noncanon_at.max_col_sq_norm, 7);
    assert_eq!(noncanon_at.collapse_threshold, 28);
    assert!(noncanon_at.total_tw2_infeasibility_certified);

    let mut noncanon_below = noncanonical;
    noncanon_below.k_num = 27;
    let noncanon_below_audit = verify_treewidth2_total_collapse_d4(noncanon_below)
        .expect("below non-canonical threshold still verifies structure");
    assert_eq!(noncanon_below_audit.collapse_threshold, 28);
    assert!(!noncanon_below_audit.total_tw2_infeasibility_certified);

    // Unimodular W_bad_v (row 2 -= row 0 + row 1) preserves U^T U >= 1 (min 1) while breaking
    // V^T V >= 1 (min -1 at (1, 3), where (W^T W)_{1, 3} = 0 is a treewidth-2 feasible metric).
    let bad_v_gram = Treewidth2CollapseParams {
        w4: [[1, 1, 1, 1], [0, 0, 0, 1], [0, 1, 0, -1], [1, 1, 0, 0]],
        w4_inv: [[0, -1, -1, 1], [0, 1, 1, 0], [1, -1, 0, -1], [0, 1, 0, 0]],
        k_num: 12,
        k_den: 1,
    };
    assert_eq!(
        verify_treewidth2_total_collapse_d4(bad_v_gram),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );

    // Swapping the two row blocks of W_bad_v (and column blocks of W_bad_v^{-1}) preserves
    // unimodularity and V^T V >= 1 while breaking U^T U >= 1 (min -1).
    let bad_u_gram = Treewidth2CollapseParams {
        w4: [[0, 1, 0, -1], [1, 1, 0, 0], [1, 1, 1, 1], [0, 0, 0, 1]],
        w4_inv: [[-1, 1, 0, -1], [1, 0, 0, 1], [0, -1, 1, -1], [0, 0, 0, 1]],
        k_num: 12,
        k_den: 1,
    };
    assert_eq!(
        verify_treewidth2_total_collapse_d4(bad_u_gram),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );
}

#[test]
fn compact_kyp_band_passes_and_rejects_gyroscopic_mutations() {
    let witness = compact_kyp_witness();
    let audit = verify_asymmetric_kyp_band_and_impossibility(witness)
        .expect("compact KYP band witness must pass");
    assert_eq!(audit.total_minors_checked, 126);
    assert!(audit.both_endpoints_psd);
    assert!(audit.strictly_beats_four_thirds);
    assert!(audit.strictly_below_seven_fifths_crossing);

    // Unequal-diagonal witness (c1_num = 438, c2_num = 439, g_num = 18) exercises the
    // frequency-dependent off-diagonal commutator term 2 * omega * (c2 - c1) != 0; reversing the
    // sign of that term makes the lower endpoint determinant negative.
    let mut unequal_diag = witness;
    unequal_diag.c1_num = 438;
    unequal_diag.c2_num = 439;
    unequal_diag.g_num = 18;
    let unequal_audit = verify_asymmetric_kyp_band_and_impossibility(unequal_diag)
        .expect("unequal-diagonal KYP band witness must pass domain");
    assert_eq!(unequal_audit.total_minors_checked, 126);
    assert!(unequal_audit.both_endpoints_psd);
    assert!(unequal_audit.strictly_beats_four_thirds);
    assert!(unequal_audit.strictly_below_seven_fifths_crossing);

    // Mutation 1: zero gyroscopic anisotropy (scalar C) fails PSD at t = 1333/1000
    let mut zero_aniso = witness;
    zero_aniso.g_num = 0;
    let audit_zero = verify_asymmetric_kyp_band_and_impossibility(zero_aniso)
        .expect("domain valid for scalar mutation");
    assert!(!audit_zero.both_endpoints_psd);

    // Mutation 2: wrong gyroscopic sign fails PSD
    let mut wrong_sign = witness;
    wrong_sign.g_num = -17;
    let audit_sign = verify_asymmetric_kyp_band_and_impossibility(wrong_sign)
        .expect("domain valid for sign mutation");
    assert!(!audit_sign.both_endpoints_psd);

    // Mutation 3: upper-only indefinite endpoint ([4, 11/2], ratio 11/8 < 7/5).
    // At omega_1 = 4 the endpoint is PD, while at omega_2 = 11/2 the full 6x6 determinant is < 0.
    let mut upper_only_bad = witness;
    upper_only_bad.omega_den = 2;
    upper_only_bad.omega1_num = 8;
    upper_only_bad.omega2_num = 11;
    upper_only_bad.gyro1_mul = 3000;
    upper_only_bad.gyro2_mul = 4125;
    let audit_upper_bad = verify_asymmetric_kyp_band_and_impossibility(upper_only_bad)
        .expect("domain valid for [4, 11/2]");
    assert!(!audit_upper_bad.both_endpoints_psd);
    assert!(audit_upper_bad.strictly_below_seven_fifths_crossing);

    // Mutation 4: lower-only indefinite endpoint ([39/10, 16/3], ratio 160/117 < 7/5).
    // At omega_1 = 39/10 the endpoint is indefinite, while at omega_2 = 16/3 it is PD.
    let mut lower_only_bad = witness;
    lower_only_bad.omega_den = 30;
    lower_only_bad.omega1_num = 117;
    lower_only_bad.omega2_num = 160;
    lower_only_bad.gyro1_mul = 2925;
    lower_only_bad.gyro2_mul = 4000;
    let audit_lower_bad = verify_asymmetric_kyp_band_and_impossibility(lower_only_bad)
        .expect("domain valid for [39/10, 16/3]");
    assert!(!audit_lower_bad.both_endpoints_psd);
    assert!(audit_lower_bad.strictly_below_seven_fifths_crossing);

    // Clearing-multiplier mismatch regressions: stale upper/lower gyro multipliers and mismatched
    // objective scale multiplier must all be rejected as Domain.
    let mut stale_upper_mul = upper_only_bad;
    stale_upper_mul.gyro2_mul = witness.gyro2_mul;
    assert_eq!(
        verify_asymmetric_kyp_band_and_impossibility(stale_upper_mul),
        Err(PeriodicSteinKypTw2Error::Domain)
    );

    let mut stale_lower_mul = lower_only_bad;
    stale_lower_mul.gyro1_mul = witness.gyro1_mul;
    assert_eq!(
        verify_asymmetric_kyp_band_and_impossibility(stale_lower_mul),
        Err(PeriodicSteinKypTw2Error::Domain)
    );

    let mut bad_t_mul = witness;
    bad_t_mul.t_mul += 1;
    assert_eq!(
        verify_asymmetric_kyp_band_and_impossibility(bad_t_mul),
        Err(PeriodicSteinKypTw2Error::Domain)
    );

    // Uniform-margin boundary regression: subtracting margin_shift from ALL six diagonal entries
    // keeps both endpoints PSD at shift 132 and makes the lower endpoint indefinite at shift 133.
    let mut margin_132 = witness;
    margin_132.margin_shift = 132;
    let audit_132 = verify_asymmetric_kyp_band_and_impossibility(margin_132)
        .expect("compact witness at margin_shift = 132 must pass domain");
    assert!(audit_132.both_endpoints_psd);

    let mut margin_133 = witness;
    margin_133.margin_shift = 133;
    let audit_133 = verify_asymmetric_kyp_band_and_impossibility(margin_133)
        .expect("compact witness at margin_shift = 133 must pass domain");
    assert!(!audit_133.both_endpoints_psd);

    // Singular rank-1 boundary test via internal U256 all-principal-minor checker:
    // G = [[-1, 1], [1, -1]] => A = -G = [[1, -1], [-1, 1]] embedded in 6x6 must be PSD,
    // while diag(0, -1, 0, ...) (leading-minor trap) must NOT be PSD!
    let mut rank1 = [[0_i64; 6]; 6];
    rank1[0][0] = 1;
    rank1[0][1] = -1;
    rank1[1][0] = -1;
    rank1[1][1] = 1;
    let (r1_psd, r1_cnt) =
        kernel::asymmetric_kyp_psd::verify_all_principal_minors_psd_u256(&rank1, 6)
            .expect("rank-1 singular matrix must verify cleanly");
    assert!(r1_psd);
    assert_eq!(r1_cnt, 63);

    let mut trap = [[0_i64; 6]; 6];
    trap[1][1] = -1;
    let (trap_psd, _) = kernel::asymmetric_kyp_psd::verify_all_principal_minors_psd_u256(&trap, 6)
        .expect("leading-minor trap must verify cleanly");
    assert!(!trap_psd);

    // Full 6x6 determinant-only indefiniteness test: M = 5 I_6 - J_6 (diagonal 4, off-diagonal -1)
    // has every proper k <= 5 principal minor >= 0 (PSD on all 62 proper submatrices) while
    // det(M) = -3125 < 0, isolating the full 6x6 cofactor determinant check.
    let mut full6_trap = [[-1_i64; 6]; 6];
    for (idx, row) in full6_trap.iter_mut().enumerate() {
        row[idx] = 4;
    }
    let (full6_psd, full6_cnt) =
        kernel::asymmetric_kyp_psd::verify_all_principal_minors_psd_u256(&full6_trap, 6)
            .expect("full 6x6 determinant trap must verify cleanly");
    assert!(!full6_psd);
    assert_eq!(full6_cnt, 63);

    // Intermediate-order singular indefinite traps (orders 2, 3, 4, 5): each has nonnegative
    // diagonal entries, all smaller principal minors >= 0, zero full 6x6 determinant, and a
    // strictly negative order-k principal minor, ensuring every order k in 1..=6 is sign-checked.
    let mut order2_trap = [[0_i64; 6]; 6];
    order2_trap[1][1] = 1;
    order2_trap[1][2] = 2;
    order2_trap[2][1] = 2;
    order2_trap[2][2] = 1;
    let (o2_psd, o2_cnt) =
        kernel::asymmetric_kyp_psd::verify_all_principal_minors_psd_u256(&order2_trap, 6)
            .expect("order-2 singular trap must verify cleanly");
    assert!(!o2_psd);
    assert_eq!(o2_cnt, 63);

    for order in 3..=5_usize {
        let mut trap_k = [[0_i64; 6]; 6];
        let diag = (order as i64) - 2;
        for (i, row) in trap_k.iter_mut().enumerate().take(order) {
            for (j, cell) in row.iter_mut().enumerate().take(order) {
                *cell = if i == j { diag } else { -1 };
            }
        }
        let (ok_psd, ok_cnt) =
            kernel::asymmetric_kyp_psd::verify_all_principal_minors_psd_u256(&trap_k, 6)
                .expect("intermediate-order singular trap must verify cleanly");
        assert!(!ok_psd);
        assert_eq!(ok_cnt, 63);
    }

    // Boundary test on shifted cleared endpoint entry cap |(scale * L - margin_shift * I)_{jk}| <= 2_000_000:
    // At C = [[101, -100], [-100, 101]] / 404, t = 405/404, omega_1 = omega_2 = 5000, scale = 404,
    // the (0, 0) entry of scale * L is 4 * 101 - 404 + 2 * 10_000 * (-100) = -2_000_000.
    // With margin_shift = 0 it sits right at the cap (Ok, both_endpoints_psd = false);
    // with margin_shift = 1 it reaches -2_000_001 and must be rejected as Domain.
    let cap_edge = AsymmetricKypBandParams {
        c_den: 404,
        c1_num: 101,
        c2_num: 101,
        g_num: -100,
        t_num: 405,
        t_den: 404,
        omega_den: 1,
        omega1_num: 5_000,
        omega2_num: 5_000,
        c_mul: 1,
        t_mul: 1,
        gyro1_mul: 10_000,
        gyro2_mul: 10_000,
        margin_shift: 0,
    };
    let cap_edge_audit = verify_asymmetric_kyp_band_and_impossibility(cap_edge)
        .expect("shifted entry -2_000_000 must sit inside the entry cap");
    assert!(!cap_edge_audit.both_endpoints_psd);

    let mut cap_over = cap_edge;
    cap_over.margin_shift = 1;
    assert_eq!(
        verify_asymmetric_kyp_band_and_impossibility(cap_over),
        Err(PeriodicSteinKypTw2Error::Domain)
    );
}

#[test]
fn finite_w_crossing_impossibility_dual_covers_small_overlap_and_large_w() {
    for &(wn, wd, small) in &[
        (1, 100, true),
        (1, 2, true),
        (1, 1, true),
        (1001, 1000, false),
        (2, 1, false),
        (10_000, 1, false),
    ] {
        let audit = verify_finite_w_crossing_impossibility_dual(CrossingImpossibilityParams {
            w_num: wn,
            w_den: wd,
        })
        .expect("impossibility holds for all positive W");
        assert_eq!(audit.used_small_w_branch, small);
        assert!(audit.finite_w_impossibility_certified);
    }

    assert_eq!(
        verify_finite_w_crossing_impossibility_dual(CrossingImpossibilityParams {
            w_num: 0,
            w_den: 1,
        }),
        Err(PeriodicSteinKypTw2Error::Domain)
    );
}

#[test]
fn descriptor_stokes_and_box_spline_witnesses_pass() {
    // Subcritical downstream witness (s = 6/5)
    let shock = verify_shock_descriptor_and_sonic(ShockDescriptorParams {
        k_pos: 1,
        u_pos: 7,
        a_pos: 1,
        l_pos: 1,
        big_a_pos: 1,
        d_val: 7,
        j_val: -1,
        e_val: -5,
        t_val: -10,
    })
    .expect("subcritical witness passes");
    assert!(!shock.real_part_fixed_sign);
    assert!(shock.imag_part_excludes_hopf);
    assert!(shock.sonic_cubic_signs_verified);
    assert!(shock.subcritical_four_brackets_verified);

    // Exact sonic fold s = 19/15 (D = 0): Re d(i omega) = -u t j (1 + l^2 omega^2) < 0 and
    // Im d(i omega) != 0 for omega != 0 both hold.
    let sonic = verify_shock_descriptor_and_sonic(ShockDescriptorParams {
        k_pos: 2,
        u_pos: 16,
        a_pos: 1,
        l_pos: 3,
        big_a_pos: 1,
        d_val: 0,
        j_val: -6,
        e_val: -1,
        t_val: -1,
    })
    .expect("sonic witness passes");
    assert!(sonic.real_part_fixed_sign);
    assert!(sonic.imag_part_excludes_hopf);
    assert!(sonic.sonic_cubic_signs_verified);
    assert!(sonic.subcritical_four_brackets_verified);

    // Real-part-only upstream shock case (D > 0, j > 0, t < 0 => u t j < 0):
    // real_part_fixed_sign holds while imag_part_excludes_hopf is false.
    let upstream = verify_shock_descriptor_and_sonic(ShockDescriptorParams {
        k_pos: 1,
        u_pos: 1,
        a_pos: 1,
        l_pos: 1,
        big_a_pos: 1,
        d_val: 1,
        j_val: 1,
        e_val: -1,
        t_val: -4,
    })
    .expect("upstream real-part-only witness passes");
    assert!(upstream.real_part_fixed_sign);
    assert!(!upstream.imag_part_excludes_hopf);

    // Neither no-Hopf condition satisfied (D > 0, j < 0, e = 0, t < 0 => u t j > 0): MarginFailed.
    assert_eq!(
        verify_shock_descriptor_and_sonic(ShockDescriptorParams {
            k_pos: 1,
            u_pos: 7,
            a_pos: 1,
            l_pos: 1,
            big_a_pos: 1,
            d_val: 7,
            j_val: -1,
            e_val: 0,
            t_val: -10,
        }),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );

    // (T2-G2) + uniform gamma = 0 Stokes witness
    let stokes = verify_stokes_thin_layer_dichotomy(StokesThinLayerParams {
        c0_num: 150,
        c0_den: 1,
        cb_num: 16,
        cb_den: 3,
        target_glob: 951,
        lmax_mk: 103,
    })
    .expect("Stokes thin-layer witness passes");
    assert!(stokes.twostage_target_met);
    assert!(stokes.lmax_mk_sylvester_positive);
    assert!(stokes.conforming_q4_q2_uniform_one_eighteenth_verified);

    // Sharpness check: lmax_mk = 102 fails 102 M_1 - K_1 > 0 (since lambda_max = 56 + 4 sqrt(133) ~ 102.13)
    let stokes_102 = verify_stokes_thin_layer_dichotomy(StokesThinLayerParams {
        c0_num: 150,
        c0_den: 1,
        cb_num: 16,
        cb_den: 3,
        target_glob: 951,
        lmax_mk: 102,
    })
    .expect("domain valid for lmax_mk = 102");
    assert!(!stokes_102.lmax_mk_sylvester_positive);
    assert!(!stokes_102.conforming_q4_q2_uniform_one_eighteenth_verified);

    // Boundary check 1: exact equality ((1 + 600) * 800 / 601)^2 + 600^2 = 1000^2 must fail strict `<`.
    let stokes_eq = verify_stokes_thin_layer_dichotomy(StokesThinLayerParams {
        c0_num: 800,
        c0_den: 601,
        cb_num: 600,
        cb_den: 1,
        target_glob: 1_000,
        lmax_mk: 103,
    })
    .expect("domain valid at exact Fortin equality");
    assert!(!stokes_eq.twostage_target_met);

    // Boundary check 2: lmax_mk = 108 passes Sylvester (108 M_1 - K_1 > 0) but exceeds the 1/18 ceiling.
    let stokes_108 = verify_stokes_thin_layer_dichotomy(StokesThinLayerParams {
        c0_num: 150,
        c0_den: 1,
        cb_num: 16,
        cb_den: 3,
        target_glob: 951,
        lmax_mk: 108,
    })
    .expect("domain valid for lmax_mk = 108");
    assert!(stokes_108.lmax_mk_sylvester_positive);
    assert!(!stokes_108.conforming_q4_q2_uniform_one_eighteenth_verified);

    // 5/64 non-convexity + 10 < 10583/1000 < 1323/125 bracket
    let canonical_spline = SplineNonconvexityParams {
        d_nc: 64,
        cap_p: 625,
        cap_m: 805,
        mid_val: 720,
        lo_num: 10_583,
        lo_den: 1_000,
        hi_num: 1_323,
        hi_den: 125,
    };
    let spline = verify_spline_nonconvexity_and_repair(canonical_spline)
        .expect("non-convexity witness passes");
    assert_eq!(spline.double_gap_num, 10); // 10 / 128 = 5 / 64
    assert!(spline.bracket_above_ten_strict);

    // Overstated midpoint (721/64 > 720/64) must be rejected.
    let mut overstated_mid = canonical_spline;
    overstated_mid.mid_val = 721;
    assert_eq!(
        verify_spline_nonconvexity_and_repair(overstated_mid),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );

    // Understated endpoint caps (624/64 < 625/64 or 804/64 < 805/64) must be rejected.
    let mut understated_cap_p = canonical_spline;
    understated_cap_p.cap_p = 624;
    assert_eq!(
        verify_spline_nonconvexity_and_repair(understated_cap_p),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );
    let mut understated_cap_m = canonical_spline;
    understated_cap_m.cap_m = 804;
    assert_eq!(
        verify_spline_nonconvexity_and_repair(understated_cap_m),
        Err(PeriodicSteinKypTw2Error::MarginFailed)
    );

    // Valid non-canonical midpoint lower bound (719/64 <= 720/64) yields certified lower-bound gap 4/64.
    let mut looser_mid = canonical_spline;
    looser_mid.mid_val = 719;
    let looser_mid_audit = verify_spline_nonconvexity_and_repair(looser_mid)
        .expect("looser valid midpoint lower bound must pass");
    assert_eq!(looser_mid_audit.double_gap_num, 8);
    assert!(looser_mid_audit.bracket_above_ten_strict);

    // Bracket exceeding the canonical lower witness (L_0 = 11 > 10583/1000) must not set flag.
    let mut overstated_bracket = canonical_spline;
    overstated_bracket.lo_num = 11;
    overstated_bracket.lo_den = 1;
    overstated_bracket.hi_num = 12;
    overstated_bracket.hi_den = 1;
    let overstated_audit = verify_spline_nonconvexity_and_repair(overstated_bracket)
        .expect("canonical non-convexity gap still holds");
    assert!(!overstated_audit.bracket_above_ten_strict);

    // Bracket understating the certified upper bound (U = 1001/100 < 1323/125) must not set flag.
    let mut understated_upper = canonical_spline;
    understated_upper.lo_num = 10_001;
    understated_upper.lo_den = 1_000;
    understated_upper.hi_num = 1_001;
    understated_upper.hi_den = 100;
    let understated_upper_audit = verify_spline_nonconvexity_and_repair(understated_upper)
        .expect("canonical non-convexity gap still holds");
    assert!(!understated_upper_audit.bracket_above_ten_strict);
}

proptest! {
    #[test]
    fn proptest_finite_w_crossing_impossibility_holds_for_all_valid_rationals(
        w_num in 1_u64..=MAX_CROSSING_W_PARAM,
        w_den in 1_u64..=MAX_CROSSING_W_PARAM,
    ) {
        let audit = verify_finite_w_crossing_impossibility_dual(CrossingImpossibilityParams {
            w_num,
            w_den,
        }).expect("SOS impossibility must hold for every positive rational W in range");
        prop_assert!(audit.finite_w_impossibility_certified);
        prop_assert_eq!(audit.used_small_w_branch, w_num <= w_den);
    }

    #[test]
    fn proptest_tw2_threshold_monotone_in_k(
        k_num in 0_u64..=MAX_TW2_K_PARAM,
        k_den in 1_u64..=MAX_TW2_K_PARAM,
    ) {
        let audit = verify_treewidth2_total_collapse_d4(canonical_tw2_witness(k_num, k_den))
            .expect("canonical W_4 always verifies");
        prop_assert_eq!(audit.collapse_threshold, 24);
        prop_assert_eq!(
            audit.total_tw2_infeasibility_certified,
            (k_num as u128) >= 24_u128 * (k_den as u128)
        );
    }
}
