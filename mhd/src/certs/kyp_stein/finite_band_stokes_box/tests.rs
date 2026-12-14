use proptest::prelude::*;

use super::{
    ConductingBoxPeanoRadiiParams, FiniteBandKypParams, FiniteBandKypStokesBoxError, Mat4,
    Period4GramSteinParams, StokesLayerCornerParams, verify_conducting_box_peano_and_shock_radii,
    verify_finite_band_kyp_barrier_and_dual, verify_period4_gram_anchored_stein,
    verify_stokes_layer_hanging_and_corner,
};

fn canonical_period4_stein_params() -> Period4GramSteinParams {
    let a0: Mat4 = [[1, 3, 0, 0], [0, 1, 3, 0], [0, 0, 1, 3], [0, 0, 0, 1]];
    let a0_inv: Mat4 = [[1, -3, 9, -27], [0, 1, -3, 9], [0, 0, 1, -3], [0, 0, 0, 1]];
    let u_mat: Mat4 = [[1, 2, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [0, 0, 0, 1]];
    let n0: Mat4 = [
        [1252, 4052, 1704, 144],
        [4052, 14360, 8104, 1452],
        [1704, 8104, 10244, 5152],
        [144, 1452, 5152, 6728],
    ];
    let n1: Mat4 = [
        [3988, 2204, 204, -36],
        [2204, 3224, 1276, 252],
        [204, 1276, 2264, 556],
        [-36, 252, 556, 1160],
    ];
    let n2: Mat4 = [
        [1_888_216, -627_460, 206_796, -62_532],
        [-627_460, 210_164, -68_516, 20_796],
        [206_796, -68_516, 23_192, -6_596],
        [-62_532, 20_796, -6_596, 2_600],
    ];
    let n3: Mat4 = [
        [568, 584, 204, -576],
        [584, 1604, 16, 972],
        [204, 16, 1544, -2324],
        [-576, 972, -2324, 8360],
    ];
    let b0_rest: [Mat4; 3] = [
        [[8, 40, 48, 0], [0, 8, 32, 24], [0, 0, 8, 32], [0, 0, 0, 8]],
        [
            [28, 92, 24, 0],
            [12, 52, 52, 12],
            [0, 12, 52, 52],
            [0, 0, 12, 40],
        ],
        [[2, 10, 12, 0], [0, 2, 8, 6], [0, 0, 2, 8], [0, 0, 0, 2]],
    ];
    let b1_rest: [Mat4; 3] = [
        [
            [56, 16, 0, 0],
            [24, 32, 8, 0],
            [0, 24, 32, 8],
            [0, 0, 24, 8],
        ],
        [[4, 8, 0, 0], [0, 4, 4, 0], [0, 0, 4, 4], [0, 0, 0, 4]],
        [[2, -2, 6, -18], [0, 2, -4, 12], [0, 0, 2, -4], [0, 0, 0, 2]],
    ];
    let b2_rest: [Mat4; 3] = [
        [
            [-40, 16, 0, 0],
            [48, -16, 8, 0],
            [-144, 48, -16, 8],
            [-216, 72, -24, 8],
        ],
        [
            [1096, -364, 120, -36],
            [-732, 244, -80, 24],
            [252, -84, 28, -8],
            [-108, 36, -12, 4],
        ],
        [
            [-10, 4, 0, 0],
            [12, -4, 2, 0],
            [-36, 12, -4, 2],
            [-54, 18, -6, 2],
        ],
    ];
    let b3_rest: [Mat4; 3] = [
        [
            [8, -8, 24, -72],
            [0, 8, -16, 48],
            [0, 0, 8, -16],
            [0, 0, 0, 8],
        ],
        [[4, 8, 0, 0], [0, 4, 4, 0], [0, 0, 4, 4], [0, 0, 0, 4]],
        [[14, 4, 0, 0], [6, 8, 2, 0], [0, 6, 8, 2], [0, 0, 6, 2]],
    ];
    Period4GramSteinParams {
        a0,
        a0_inv,
        u_mat,
        anchor_scale: 16,
        residual_scale: 1020,
        n0,
        n1,
        n2,
        n3,
        b0_rest,
        b1_rest,
        b2_rest,
        b3_rest,
    }
}

#[test]
fn finite_band_kyp_barrier_and_lifted_dual_exact_boundaries() {
    // W = 4, rho = 4/3 beats the dual barrier (64 * 16 * 4/3 * 1/3 = 4096/9 > 147),
    // and h = 1/5 satisfies 27/25 < 2 with exact curve values and t = 1333/1000 < 4/3.
    let audit = verify_finite_band_kyp_barrier_and_dual(FiniteBandKypParams {
        w_num: 4,
        w_den: 1,
        rho_num: 4,
        rho_den: 3,
        h_num: 1,
        h_den: 5,
        t_num: 1333,
        t_den: 1000,
    })
    .expect("canonical finite-band KYP params must verify");
    assert!(audit.strictly_beats_dual_barrier);
    assert!(audit.onset_w_beats_threshold);
    assert!(audit.objective_refuted_by_lifted_dual);
    assert_eq!(audit.w_curve_num, 152);
    assert_eq!(audit.w_curve_den, 120);
    assert_eq!(audit.v_curve_num, 35);
    assert_eq!(audit.v_curve_den, 24);
    assert_eq!(audit.lambda_num, 98);
    assert_eq!(audit.lambda_den, 175);
    assert_eq!(audit.gamma_num, 266 * 352);
    assert_eq!(audit.gamma_den, 28 * 625);

    // On the exact dual-barrier curve for h = 1/5: W = 19/15, V = 35/24, rho = 175/152.
    let on_curve = verify_finite_band_kyp_barrier_and_dual(FiniteBandKypParams {
        w_num: 19,
        w_den: 15,
        rho_num: 175,
        rho_den: 152,
        h_num: 1,
        h_den: 5,
        t_num: 4,
        t_den: 3,
    })
    .expect("exact barrier curve point must verify");
    assert!(!on_curve.strictly_beats_dual_barrier);
    assert!(on_curve.onset_w_beats_threshold);
    assert!(!on_curve.objective_refuted_by_lifted_dual);

    // Below onset W = 1 (128 <= 147) fails both onset and barrier.
    let sub_onset = verify_finite_band_kyp_barrier_and_dual(FiniteBandKypParams {
        w_num: 1,
        w_den: 1,
        rho_num: 6,
        rho_den: 5,
        h_num: 1,
        h_den: 4,
        t_num: 1,
        t_den: 1,
    })
    .expect("sub-onset point must verify");
    assert!(!sub_onset.strictly_beats_dual_barrier);
    assert!(!sub_onset.onset_w_beats_threshold);
    assert!(sub_onset.objective_refuted_by_lifted_dual);

    // Domain rejections: rho <= 1, rho >= 7/5, and 27 * h^2 >= 2.
    assert_eq!(
        verify_finite_band_kyp_barrier_and_dual(FiniteBandKypParams {
            w_num: 4,
            w_den: 1,
            rho_num: 7,
            rho_den: 5,
            h_num: 1,
            h_den: 5,
            t_num: 1,
            t_den: 1,
        }),
        Err(FiniteBandKypStokesBoxError::Domain)
    );
    assert_eq!(
        verify_finite_band_kyp_barrier_and_dual(FiniteBandKypParams {
            w_num: 4,
            w_den: 1,
            rho_num: 4,
            rho_den: 3,
            h_num: 3,
            h_den: 10,
            t_num: 1,
            t_den: 1,
        }),
        Err(FiniteBandKypStokesBoxError::Domain)
    );
}

#[test]
fn stokes_layer_hanging_face_and_corner_dichotomy() {
    // Isotropic corner ex = ey = 1/10 decays (<= (400/9)*(1/10) = 40/9 < 25/3).
    let iso = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
        m_num: 5,
        m_den: 3,
        d_num: 171,
        d_den: 1,
        bubble_num: 8,
        bubble_den: 3,
        layer_num: 10,
        layer_den: 1,
        min_beta_num: 3,
        min_beta_den: 118,
        hanging_eig_cap: 268,
        ex_num: 1,
        ex_den: 10,
        ey_num: 1,
        ey_den: 10,
        corner_cap_num: 40,
        corner_cap_den: 9,
    })
    .expect("canonical Stokes layer and isotropic corner must verify");
    assert!(iso.moment_mass_psd);
    assert!(iso.moment_stiffness_psd);
    assert!(iso.layer_energy_ceiling_certified);
    assert!(iso.two_stage_fortin_bound_met);
    assert!(iso.hanging_face_hadamard_capped);
    assert!(iso.corner_within_cap);
    assert!(!iso.corner_exceeds_parabolic_floor);

    // Large isotropic widths ex = ey = 1/2 give cornerUpper4(1/2, 1/2) = 200/9 > 25/3,
    // pinning down that `corner_exceeds_parabolic_floor` is strictly the scalar comparison > 25/3.
    let large_iso = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
        m_num: 5,
        m_den: 3,
        d_num: 171,
        d_den: 1,
        bubble_num: 8,
        bubble_den: 3,
        layer_num: 10,
        layer_den: 1,
        min_beta_num: 3,
        min_beta_den: 118,
        hanging_eig_cap: 268,
        ex_num: 1,
        ex_den: 2,
        ey_num: 1,
        ey_den: 2,
        corner_cap_num: 200,
        corner_cap_den: 9,
    })
    .expect("large isotropic corner ex = ey = 1/2 must verify");
    assert!(large_iso.corner_within_cap);
    assert!(large_iso.corner_exceeds_parabolic_floor);

    // Parabolic Hartmann-Shercliff corner (ex, ey) = (1/100, 1/10) strictly exceeds 25/3.
    let parabolic = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
        m_num: 5,
        m_den: 3,
        d_num: 171,
        d_den: 1,
        bubble_num: 8,
        bubble_den: 3,
        layer_num: 10,
        layer_den: 1,
        min_beta_num: 3,
        min_beta_den: 118,
        hanging_eig_cap: 267,
        ex_num: 1,
        ex_den: 100,
        ey_num: 1,
        ey_den: 10,
        corner_cap_num: 100,
        corner_cap_den: 1,
    })
    .expect("parabolic corner params must verify");
    assert!(!parabolic.hanging_face_hadamard_capped);
    assert!(parabolic.corner_within_cap);
    assert!(parabolic.corner_exceeds_parabolic_floor);

    // Trial values below the thresholds (m_bound = 16/10 < 5/3, d_bound = 170 < 90 + sqrt(6420))
    // fail Gram PSD, whereas the rational bound d_bound = 341/2 = 170.5 still satisfies it.
    let tight = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
        m_num: 16,
        m_den: 10,
        d_num: 170,
        d_den: 1,
        bubble_num: 8,
        bubble_den: 3,
        layer_num: 10,
        layer_den: 1,
        min_beta_num: 1,
        min_beta_den: 39,
        hanging_eig_cap: 268,
        ex_num: 1,
        ex_den: 4,
        ey_num: 1,
        ey_den: 4,
        corner_cap_num: 20,
        corner_cap_den: 1,
    })
    .expect("tightened check must return audit");
    assert!(!tight.moment_mass_psd);
    assert!(!tight.moment_stiffness_psd);
    assert!(!tight.layer_energy_ceiling_certified);
    assert!(!tight.two_stage_fortin_bound_met);

    let rational_stiffness = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
        m_num: 5,
        m_den: 3,
        d_num: 341,
        d_den: 2,
        bubble_num: 8,
        bubble_den: 3,
        layer_num: 10,
        layer_den: 1,
        min_beta_num: 3,
        min_beta_den: 118,
        hanging_eig_cap: 268,
        ex_num: 1,
        ex_den: 4,
        ey_num: 1,
        ey_den: 4,
        corner_cap_num: 20,
        corner_cap_den: 1,
    })
    .expect("rational d_bound = 341/2 must return audit");
    assert!(rational_stiffness.moment_stiffness_psd);

    // Valid Gram bounds (m = 5/3, d = 171) with too-small layer ceiling (9^2 = 81 < 880/9) must
    // fail `layer_energy_ceiling_certified`; exact cornerUpper4(1/4, 1/2) = 950/63 passes at
    // 950/63 and fails at 949/63.
    let corner_exact = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
        m_num: 5,
        m_den: 3,
        d_num: 171,
        d_den: 1,
        bubble_num: 8,
        bubble_den: 3,
        layer_num: 9,
        layer_den: 1,
        min_beta_num: 3,
        min_beta_den: 118,
        hanging_eig_cap: 268,
        ex_num: 1,
        ex_den: 4,
        ey_num: 1,
        ey_den: 2,
        corner_cap_num: 950,
        corner_cap_den: 63,
    })
    .expect("exact corner cap 950/63 must return audit");
    assert!(corner_exact.moment_mass_psd);
    assert!(corner_exact.moment_stiffness_psd);
    assert!(!corner_exact.layer_energy_ceiling_certified);
    assert!(corner_exact.corner_within_cap);

    let corner_below = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
        m_num: 5,
        m_den: 3,
        d_num: 171,
        d_den: 1,
        bubble_num: 8,
        bubble_den: 3,
        layer_num: 10,
        layer_den: 1,
        min_beta_num: 3,
        min_beta_den: 118,
        hanging_eig_cap: 268,
        ex_num: 1,
        ex_den: 4,
        ey_num: 1,
        ey_den: 2,
        corner_cap_num: 949,
        corner_cap_den: 63,
    })
    .expect("tightened corner cap 949/63 must return audit");
    assert!(!corner_below.corner_within_cap);

    // Domain rejections: ex > 1/2, and huge u64 numerators (1 << 63) must reject without overflow.
    assert_eq!(
        verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
            m_num: 5,
            m_den: 3,
            d_num: 171,
            d_den: 1,
            bubble_num: 8,
            bubble_den: 3,
            layer_num: 10,
            layer_den: 1,
            min_beta_num: 3,
            min_beta_den: 118,
            hanging_eig_cap: 268,
            ex_num: 3,
            ex_den: 5,
            ey_num: 1,
            ey_den: 4,
            corner_cap_num: 20,
            corner_cap_den: 1,
        }),
        Err(FiniteBandKypStokesBoxError::Domain)
    );
    assert_eq!(
        verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
            m_num: 5,
            m_den: 3,
            d_num: 171,
            d_den: 1,
            bubble_num: 8,
            bubble_den: 3,
            layer_num: 10,
            layer_den: 1,
            min_beta_num: 3,
            min_beta_den: 118,
            hanging_eig_cap: 268,
            ex_num: 1_u64 << 63,
            ex_den: 2,
            ey_num: 1,
            ey_den: 4,
            corner_cap_num: 20,
            corner_cap_den: 1,
        }),
        Err(FiniteBandKypStokesBoxError::Domain)
    );
    assert_eq!(
        verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
            m_num: 5,
            m_den: 3,
            d_num: 171,
            d_den: 1,
            bubble_num: 8,
            bubble_den: 3,
            layer_num: 10,
            layer_den: 1,
            min_beta_num: 3,
            min_beta_den: 118,
            hanging_eig_cap: 268,
            ex_num: 1,
            ex_den: 4,
            ey_num: 1_u64 << 63,
            ey_den: 2,
            corner_cap_num: 20,
            corner_cap_den: 1,
        }),
        Err(FiniteBandKypStokesBoxError::Domain)
    );
}

#[test]
fn period4_gram_anchored_stein_passes_and_rejects_mutations() {
    let canonical = canonical_period4_stein_params();
    let audit =
        verify_period4_gram_anchored_stein(canonical).expect("canonical period-4 witness passes");
    assert_eq!(audit.row0_gershgorin_margin, -1);
    assert!(audit.row0_non_diagonally_dominant);
    assert!(audit.constant_metric_refuted_by_rank2_dual);

    // Mutating A_0^{-1} fails the unimodular inverse check.
    let mut bad_inv = canonical;
    bad_inv.a0_inv[0][3] += 1;
    assert_eq!(
        verify_period4_gram_anchored_stein(bad_inv),
        Err(FiniteBandKypStokesBoxError::MarginFailed)
    );

    // Mutating a Gram factor fails the exact 4-block Gram anchor check.
    let mut bad_gram = canonical;
    bad_gram.b2_rest[1][0][0] += 1;
    assert_eq!(
        verify_period4_gram_anchored_stein(bad_gram),
        Err(FiniteBandKypStokesBoxError::MarginFailed)
    );

    // Mutating residual_scale fails the cyclic Stein residual equation.
    let mut bad_res = canonical;
    bad_res.residual_scale = 1021;
    assert_eq!(
        verify_period4_gram_anchored_stein(bad_res),
        Err(FiniteBandKypStokesBoxError::MarginFailed)
    );

    // Normal identity propagator A_0 = I_4 with N_j = I_4, anchor_scale = 1, residual_scale = 3
    // is a valid cyclic Stein certificate with `constant_metric_refuted_by_rank2_dual == false`.
    let id4: Mat4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
    let zero4: Mat4 = [[0; 4]; 4];
    let id_audit = verify_period4_gram_anchored_stein(Period4GramSteinParams {
        a0: id4,
        a0_inv: id4,
        u_mat: id4,
        anchor_scale: 1,
        residual_scale: 3,
        n0: id4,
        n1: id4,
        n2: id4,
        n3: id4,
        b0_rest: [zero4; 3],
        b1_rest: [zero4; 3],
        b2_rest: [zero4; 3],
        b3_rest: [zero4; 3],
    })
    .expect("normal identity cyclic Stein witness must verify");
    assert_eq!(id_audit.row0_gershgorin_margin, 1);
    assert!(!id_audit.row0_non_diagonally_dominant);
    assert!(!id_audit.constant_metric_refuted_by_rank2_dual);

    // Isolate the final phase 3 -> phase 0 Stein residual check: with A_0 = U = I_4,
    // anchor_scale = 1, residual_scale = 3, and extra Gram factors (1, 2, 4, 8) * I_4 giving
    // metrics (2, 5, 17, 65) * I_4, phases 0, 1, 2 each yield 4*N_j - N_{j+1} = 3*I_4 while
    // phase 3 yields 4*65 - 2 = 258 != 3 and must reject with MarginFailed.
    let scale_id = |k: i64| -> Mat4 { [[k, 0, 0, 0], [0, k, 0, 0], [0, 0, k, 0], [0, 0, 0, k]] };
    assert_eq!(
        verify_period4_gram_anchored_stein(Period4GramSteinParams {
            a0: id4,
            a0_inv: id4,
            u_mat: id4,
            anchor_scale: 1,
            residual_scale: 3,
            n0: scale_id(2),
            n1: scale_id(5),
            n2: scale_id(17),
            n3: scale_id(65),
            b0_rest: [scale_id(1), zero4, zero4],
            b1_rest: [scale_id(2), zero4, zero4],
            b2_rest: [scale_id(4), zero4, zero4],
            b3_rest: [scale_id(8), zero4, zero4],
        }),
        Err(FiniteBandKypStokesBoxError::MarginFailed)
    );

    // Breaking upper-triangular invertibility of U fails domain validation.
    let mut bad_u = canonical;
    bad_u.u_mat[2][2] = 0;
    assert_eq!(
        verify_period4_gram_anchored_stein(bad_u),
        Err(FiniteBandKypStokesBoxError::Domain)
    );
}

#[test]
fn conducting_box_peano_and_shock_radii_boundaries() {
    // Degree-10 conducting-box mask over mask_den = 38_500:
    // a1 = 98237/19250, a2 = 363/100, a3 = 249/10, a4 = -699/5, a5 = 201.
    let canonical = ConductingBoxPeanoRadiiParams {
        mask_num: [196_474, 139_755, 958_650, -5_382_300, 7_738_500],
        mask_den: 38_500,
        pt_num: 10_537,
        pt_den: 1_000,
        cap_num: 1_318,
        cap_den: 125,
        b_num: 1,
        b_den: 1,
        n_num: 4,
        n_den: 1,
        e_num: 1,
        e_den: 12,
        r_num: 1,
        r_den: 2,
        rad_den: 100,
        y0_num: 1,
        y1_num: 10,
        y2_num: 20,
        z0_num: 20,
        z1_num: 20,
        z2_num: 10,
        l_num: 1,
        l_den: 2,
        lam_num: 1,
        lam_den: 5,
    };
    let audit = verify_conducting_box_peano_and_shock_radii(canonical)
        .expect("canonical conducting-box, Peano, and shock radii params must verify");
    assert!(audit.mask_unit_integral_exact);
    assert!(audit.relaxed_cap_below_1318_125);
    assert!(audit.peano_curvature_distance_consistent);
    assert!(audit.shock_radii_contraction_certified);

    // Perturbing a mask coefficient breaks unit integral; pushing cap above 1318/125 or
    // tightening e_max below 1/12 or pushing lam above m / (4 d) flips each flag.
    let mut flipped = canonical;
    flipped.mask_num[0] += 1;
    flipped.cap_num = 1_319;
    flipped.e_den = 13;
    flipped.lam_num = 1;
    flipped.lam_den = 3;
    let audit_flip = verify_conducting_box_peano_and_shock_radii(flipped)
        .expect("flipped flags must still return audit");
    assert!(!audit_flip.mask_unit_integral_exact);
    assert!(!audit_flip.relaxed_cap_below_1318_125);
    assert!(!audit_flip.peano_curvature_distance_consistent);
    assert!(!audit_flip.shock_radii_contraction_certified);

    // Isolate the independent lam <= L guard: keep canonical lam = 1/5 <= 73/320 (margin threshold)
    // and tighten only L to 1/10, which must flip `shock_radii_contraction_certified` to false.
    let mut lam_above_l = canonical;
    lam_above_l.l_num = 1;
    lam_above_l.l_den = 10;
    let audit_above_l = verify_conducting_box_peano_and_shock_radii(lam_above_l)
        .expect("lam > L must still return audit");
    assert!(!audit_above_l.shock_radii_contraction_certified);

    // Domain rejection when 4 * b > N (invalid step h > 1/2).
    let mut bad_step = canonical;
    bad_step.n_num = 3;
    assert_eq!(
        verify_conducting_box_peano_and_shock_radii(bad_step),
        Err(FiniteBandKypStokesBoxError::Domain)
    );
}

proptest! {
    #[test]
    fn proptest_finite_band_kyp_curve_always_satisfies_exact_barrier_identity(
        h_num in 1_u64..=200,
        h_den in 800_u64..=2_000,
        t_num in 1_u64..=1_000,
        t_den in 1_u64..=1_000,
    ) {
        // h <= 200/800 = 1/4 => 27 * h^2 <= 27/16 < 2 always.
        let audit = verify_finite_band_kyp_barrier_and_dual(FiniteBandKypParams {
            w_num: 4,
            w_den: 1,
            rho_num: 4,
            rho_den: 3,
            h_num,
            h_den,
            t_num,
            t_den,
        }).expect("valid h in (0, 1/4] always verifies");
        prop_assert!(audit.lambda_num > 0 && audit.gamma_num > 0);
        prop_assert_eq!(audit.objective_refuted_by_lifted_dual, 3 * (t_num as u128) < 4 * (t_den as u128));
        // Exact dual-barrier identity derived directly from the returned endpoint fields
        // W(h) = w_curve_num / w_curve_den and V(h) = v_curve_num / v_curve_den, so
        // rho(h) = V(h) / W(h) = (v_n * w_d) / (v_d * w_n):
        // 64 * W(h)^2 * rho(h) * (7 - 5 * rho(h)) == 147.
        let w_n = audit.w_curve_num;
        let w_d = audit.w_curve_den;
        let v_n = audit.v_curve_num;
        let v_d = audit.v_curve_den;
        // Clear by w_d * v_d^2:
        // 64 * (w_n / w_d)^2 * (v_n * w_d) / (v_d * w_n) * (7 - 5 * (v_n * w_d) / (v_d * w_n))
        // = 64 * v_n * (7 * v_d * w_n - 5 * v_n * w_d) / (w_d * v_d^2) == 147.
        prop_assert!(7 * v_d * w_n > 5 * v_n * w_d);
        prop_assert_eq!(
            64 * v_n * (7 * v_d * w_n - 5 * v_n * w_d),
            147 * w_d * v_d * v_d
        );
    }

    #[test]
    fn proptest_parabolic_corner_always_exceeds_25_over_3_and_isotropic_is_bounded(
        eps_den in 2_u64..=16,
    ) {
        // Parabolic curve ex = 1 / eps_den^2, ey = 1 / eps_den always exceeds 25/3.
        let par = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
            m_num: 5,
            m_den: 3,
            d_num: 171,
            d_den: 1,
            bubble_num: 8,
            bubble_den: 3,
            layer_num: 10,
            layer_den: 1,
            min_beta_num: 3,
            min_beta_den: 118,
            hanging_eig_cap: 268,
            ex_num: 1,
            ex_den: eps_den * eps_den,
            ey_num: 1,
            ey_den: eps_den,
            corner_cap_num: 10_000,
            corner_cap_den: 1,
        }).expect("parabolic point in domain");
        prop_assert!(par.corner_exceeds_parabolic_floor);

        // Isotropic corner ex = ey = 1 / eps_den obeys cornerUpper4 <= (400 / 9) * (1 / eps_den).
        let iso = verify_stokes_layer_hanging_and_corner(StokesLayerCornerParams {
            m_num: 5,
            m_den: 3,
            d_num: 171,
            d_den: 1,
            bubble_num: 8,
            bubble_den: 3,
            layer_num: 10,
            layer_den: 1,
            min_beta_num: 3,
            min_beta_den: 118,
            hanging_eig_cap: 268,
            ex_num: 1,
            ex_den: eps_den,
            ey_num: 1,
            ey_den: eps_den,
            corner_cap_num: 400,
            corner_cap_den: 9 * eps_den,
        }).expect("isotropic point in domain");
        prop_assert!(iso.corner_within_cap);
    }
}
