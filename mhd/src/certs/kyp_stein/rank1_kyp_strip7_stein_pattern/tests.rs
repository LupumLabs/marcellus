use proptest::prelude::*;

use super::{
    CanonicalSteinCycleVerifier, CanonicalSteinOp, ExpanderSosDampingParams,
    MAX_EXPANDER_DAMPING_PARAM, MAX_EXPANDER_ETA_PARAM, MAX_RANK1_KYP_PARAM,
    MAX_STEIN_SCALAR_PARAM, MAX_YEE_STRIP_PARAM, QuadFieldSign, RANK1_KYP_COARSE_FLOOR_DEN,
    RANK1_KYP_COARSE_FLOOR_NUM, RANK1_KYP_CORNER_COARSE_DEN, RANK1_KYP_CORNER_COARSE_NUM,
    RANK1_KYP_CORNER_SHARP_DEN, RANK1_KYP_CORNER_SHARP_NUM, RANK1_KYP_SHARP_FLOOR_DEN,
    RANK1_KYP_SHARP_FLOOR_NUM, RANK1_KYP_WITNESS_UPPER_DEN, RANK1_KYP_WITNESS_UPPER_NUM,
    Rank1KypBracketCornerParams, Rank1KypStrip7SteinError, SteinSymbolicStep, SteinWordOp,
    YeeStrip7Params, quad_field_phi_sign_ab, quad_field_sqrt5_sign,
    verify_canonical_stein_cycle_slice, verify_generalized_stein_holonomy_word,
    verify_near_scalar_expander_damping_floor, verify_rank1_kyp_bracket_and_corner,
    verify_yee_strip7_and_strip12_margin,
};

#[test]
fn rank1_kyp_bracket_sharp_vs_coarse_and_spectral_boundaries() {
    // Exact 2499/16 coarse floor boundary: refuted by BOTH 2499/16 and 1323/8.
    let at_coarse = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: RANK1_KYP_COARSE_FLOOR_NUM,
        j_den: RANK1_KYP_COARSE_FLOOR_DEN,
        a_num: 1,
        a_den: 1,
        b_num: 1,
        b_den: 1,
        corner_rate_num: 1,
        corner_rate_den: 1,
    })
    .expect("coarse floor params valid");
    assert!(at_coarse.j_refuted_by_2499_16);
    assert!(at_coarse.j_refuted_by_1323_8);

    // At J = 1323/8 = 165.375: refuted by 1323/8 (strict theorem 1323/8 < J), NOT by 2499/16.
    let at_sharp = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: RANK1_KYP_SHARP_FLOOR_NUM,
        j_den: RANK1_KYP_SHARP_FLOOR_DEN,
        a_num: 1,
        a_den: 1,
        b_num: 1,
        b_den: 1,
        corner_rate_num: 3,
        corner_rate_den: 1,
    })
    .expect("sharp floor params valid");
    assert!(at_sharp.j_refuted_by_1323_8);
    assert!(!at_sharp.j_refuted_by_2499_16);
    assert!(!at_sharp.j_at_or_above_witness_upper);
    assert!(at_sharp.spectral_gap_satisfied);
    assert!(!at_sharp.corner_rate_below_coarse_2025_1024);
    assert!(at_sharp.corner_rate_below_sharp_442225_126144);

    // Just above 1323/8 (`13231 / 80`): no longer refuted.
    let above_sharp = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: 13_231,
        j_den: 80,
        a_num: -1,
        a_den: 2,
        b_num: 1,
        b_den: 1,
        corner_rate_num: RANK1_KYP_CORNER_SHARP_NUM,
        corner_rate_den: RANK1_KYP_CORNER_SHARP_DEN,
    })
    .expect("above sharp valid");
    assert!(!above_sharp.j_refuted_by_1323_8);
    // a = -1/2, b = 1 -> 35 * (3/4)^2 = 315/16 = 19.6875 > 2*(1/4 + 1) + 1 = 3.5 -> false.
    assert!(!above_sharp.spectral_gap_satisfied);
    // Exact equality at 442225/126144 is NOT strictly below.
    assert!(!above_sharp.corner_rate_below_sharp_442225_126144);

    // Tight spectral bracket around b = 0, a = 1/sqrt(5) = 0.447213595...
    let spec_in = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: 24_991,
        j_den: 160,
        a_num: 447,
        a_den: 1_000,
        b_num: 0,
        b_den: 1,
        corner_rate_num: RANK1_KYP_CORNER_SHARP_NUM - 1,
        corner_rate_den: RANK1_KYP_CORNER_SHARP_DEN,
    })
    .expect("tight spectral inside valid");
    assert!(!spec_in.j_refuted_by_2499_16);
    assert!(spec_in.j_refuted_by_1323_8);
    assert!(spec_in.spectral_gap_satisfied);
    assert!(spec_in.corner_rate_below_sharp_442225_126144);

    let spec_out = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: 24_991,
        j_den: 160,
        a_num: 448,
        a_den: 1_000,
        b_num: 0,
        b_den: 1,
        corner_rate_num: RANK1_KYP_CORNER_SHARP_NUM,
        corner_rate_den: RANK1_KYP_CORNER_SHARP_DEN,
    })
    .expect("tight spectral outside valid");
    assert!(!spec_out.spectral_gap_satisfied);
    assert!(!spec_out.corner_rate_below_sharp_442225_126144);

    // Pin exported threshold constants independently against exact decimal literals.
    assert_eq!(RANK1_KYP_WITNESS_UPPER_NUM, 35_866_978_249_191);
    assert_eq!(RANK1_KYP_WITNESS_UPPER_DEN, 156_250_000_000);

    // Exact reference threshold equality (`35866978249191 / 156250000000`) and 1-ulp below using
    // literal inputs independent of the module constants:
    let exact_witness = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: 35_866_978_249_191,
        j_den: 156_250_000_000,
        a_num: 0,
        a_den: 1,
        b_num: 0,
        b_den: 1,
        corner_rate_num: RANK1_KYP_CORNER_COARSE_NUM - 1,
        corner_rate_den: RANK1_KYP_CORNER_COARSE_DEN,
    })
    .expect("exact witness fraction valid");
    assert!(!exact_witness.j_refuted_by_1323_8);
    assert!(exact_witness.j_at_or_above_witness_upper);
    assert!(exact_witness.corner_rate_below_coarse_2025_1024);

    let one_below_witness = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: 35_866_978_249_190,
        j_den: 156_250_000_000,
        a_num: 0,
        a_den: 1,
        b_num: 0,
        b_den: 1,
        corner_rate_num: RANK1_KYP_CORNER_COARSE_NUM,
        corner_rate_den: RANK1_KYP_CORNER_COARSE_DEN,
    })
    .expect("1-below witness fraction valid");
    assert!(!one_below_witness.j_at_or_above_witness_upper);
    assert!(!one_below_witness.corner_rate_below_coarse_2025_1024);

    // Non-truncation U256 spectral test: with a = 999983/1000000 and b = 258386/999979, both
    // cleared products exceed u128::MAX; exact lhs > rhs (so spectral_gap_satisfied is false),
    // whereas truncating both products to 128 bits would invert the comparison.
    let wide_spec = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: 200,
        j_den: 1,
        a_num: 999_983,
        a_den: 1_000_000,
        b_num: 258_386,
        b_den: 999_979,
        corner_rate_num: 1,
        corner_rate_den: 1,
    })
    .expect("wide U256 spectral params valid");
    assert!(!wide_spec.spectral_gap_satisfied);
    assert_eq!(
        wide_spec.spectral_lhs,
        [
            11_437_468_825_325_003_251,
            12_135_594_902_344_062_187,
            89_565_645_157,
            0
        ]
    );
    assert_eq!(
        wide_spec.spectral_rhs,
        [
            4_353_248_601_142_730_752,
            14_094_162_852_781_343_580,
            9_207_650_353,
            0
        ]
    );

    // Full u64::MAX J comparison non-truncation test.
    let huge_j = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
        j_num: u64::MAX,
        j_den: 1,
        a_num: 0,
        a_den: 1,
        b_num: 0,
        b_den: 1,
        corner_rate_num: 0,
        corner_rate_den: 1,
    })
    .expect("u64::MAX J valid");
    assert!(!huge_j.j_refuted_by_1323_8);
    assert!(huge_j.j_at_or_above_witness_upper);
}

#[test]
fn expander_damping_8x_sharpening_benchmark_and_boundaries() {
    // Benchmark: c = 1, d = 3, kappa = 3/2, h_0 = 1/10, k = 1 -> separator needs n >= 480.
    // SOS floor = 1 / 1_313_280; Sylvester floor = 1 / 10_506_240 (exact 8x gap).
    let at_sos_exact = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: 1,
        c_den: 1,
        d: 3,
        kappa_num: 3,
        kappa_den: 2,
        h0_num: 1,
        h0_den: 10,
        n: 480,
        treewidth_k: 1,
        eta_num: 1,
        eta_den: 1_313_280,
    })
    .expect("exact SOS benchmark valid");
    assert!(at_sos_exact.near_scalar_margin_positive);
    assert!(at_sos_exact.separator_threshold_met);
    assert!(at_sos_exact.eta_at_or_below_sos_floor);
    assert!(!at_sos_exact.eta_refuted_by_sos_floor);
    assert!(!at_sos_exact.eta_refuted_by_sylvester_floor);
    assert_eq!(at_sos_exact.sos_lhs, at_sos_exact.sos_rhs);

    // Strictly below SOS floor (`1 / 1_313_281`) but above Sylvester floor (`1 / 10_506_240`).
    let between = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: 1,
        c_den: 1,
        d: 3,
        kappa_num: 3,
        kappa_den: 2,
        h0_num: 1,
        h0_den: 10,
        n: 480,
        treewidth_k: 1,
        eta_num: 1,
        eta_den: 1_313_281,
    })
    .expect("between floors valid");
    assert!(between.eta_refuted_by_sos_floor);
    assert!(!between.eta_refuted_by_sylvester_floor);

    // Exact equality at Sylvester floor (`1 / 10_506_240`): NOT strictly refuted by Sylvester,
    // still strictly refuted by SOS floor.
    let at_sylv_exact = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: 1,
        c_den: 1,
        d: 3,
        kappa_num: 3,
        kappa_den: 2,
        h0_num: 1,
        h0_den: 10,
        n: 480,
        treewidth_k: 1,
        eta_num: 1,
        eta_den: 10_506_240,
    })
    .expect("exact sylvester valid");
    assert!(at_sylv_exact.eta_refuted_by_sos_floor);
    assert!(!at_sylv_exact.eta_refuted_by_sylvester_floor);

    // Strictly below Sylvester floor (`1 / 10_506_241`).
    let below_sylv = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: 1,
        c_den: 1,
        d: 3,
        kappa_num: 3,
        kappa_den: 2,
        h0_num: 1,
        h0_den: 10,
        n: 480,
        treewidth_k: 1,
        eta_num: 1,
        eta_den: 10_506_241,
    })
    .expect("below sylvester valid");
    assert!(below_sylv.eta_refuted_by_sos_floor);
    assert!(below_sylv.eta_refuted_by_sylvester_floor);

    // Separator failure (`n = 479 < 480`) must disable refutation flags.
    let no_sep = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: 1,
        c_den: 1,
        d: 3,
        kappa_num: 3,
        kappa_den: 2,
        h0_num: 1,
        h0_den: 10,
        n: 479,
        treewidth_k: 1,
        eta_num: 1,
        eta_den: 20_000_000,
    })
    .expect("separator fail valid");
    assert!(no_sep.near_scalar_margin_positive);
    assert!(!no_sep.separator_threshold_met);
    assert!(!no_sep.eta_refuted_by_sos_floor);
    assert!(!no_sep.eta_refuted_by_sylvester_floor);

    // Near-scalar margin failure (`kappa = 2`, `(2-1)*(1+3) = 4 >= 2 + 1 = 3`).
    let bad_kappa = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: 1,
        c_den: 1,
        d: 3,
        kappa_num: 2,
        kappa_den: 1,
        h0_num: 1,
        h0_den: 10,
        n: 1_000,
        treewidth_k: 1,
        eta_num: 1,
        eta_den: 100_000_000,
    })
    .expect("margin fail valid");
    assert!(!bad_kappa.near_scalar_margin_positive);
    assert!(!bad_kappa.eta_refuted_by_sos_floor);

    // All-fractional exact SOS equality (every denominator != 1):
    // c = 3/2, d = 2, kappa = 5/4, h_0 = 2/5, n = 120, k = 2 ->
    // separator 120 * (2/5) = 48 == 8 * 2 * 3, q = 11/16, D = 739/3,
    // exact SOS floor = 363 / 5_912_000.
    let frac_sos_eq = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: 3,
        c_den: 2,
        d: 2,
        kappa_num: 5,
        kappa_den: 4,
        h0_num: 2,
        h0_den: 5,
        n: 120,
        treewidth_k: 2,
        eta_num: 363,
        eta_den: 5_912_000,
    })
    .expect("fractional SOS equality valid");
    assert!(frac_sos_eq.near_scalar_margin_positive);
    assert!(frac_sos_eq.separator_threshold_met);
    assert!(frac_sos_eq.eta_at_or_below_sos_floor);
    assert!(!frac_sos_eq.eta_refuted_by_sos_floor);
    assert_eq!(frac_sos_eq.sos_lhs, frac_sos_eq.sos_rhs);

    let frac_sos_lt = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: 3,
        c_den: 2,
        d: 2,
        kappa_num: 5,
        kappa_den: 4,
        h0_num: 2,
        h0_den: 5,
        n: 120,
        treewidth_k: 2,
        eta_num: 362,
        eta_den: 5_912_000,
    })
    .expect("fractional SOS strict valid");
    assert!(frac_sos_lt.eta_refuted_by_sos_floor);

    // Max-cap stress test verifying U256 headroom at the upper parameter caps.
    let stress = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
        c_num: MAX_EXPANDER_DAMPING_PARAM,
        c_den: MAX_EXPANDER_DAMPING_PARAM,
        d: MAX_EXPANDER_DAMPING_PARAM,
        kappa_num: MAX_EXPANDER_DAMPING_PARAM,
        kappa_den: MAX_EXPANDER_DAMPING_PARAM - 1,
        h0_num: MAX_EXPANDER_DAMPING_PARAM,
        h0_den: MAX_EXPANDER_DAMPING_PARAM,
        n: u64::MAX,
        treewidth_k: 1,
        eta_num: MAX_EXPANDER_ETA_PARAM,
        eta_den: MAX_EXPANDER_ETA_PARAM,
    })
    .expect("max cap stress must not overflow U256");
    assert!(!stress.eta_refuted_by_sos_floor);
}

#[test]
fn yee_strip7_vs_strip12_and_sqrt5_div_2_breakdown() {
    // At b = 1, h = 1, r = 14, tau = 1:
    // 7 * (1 + 1) * 1 = 14 <= 14 -> inside strip-7; 12 * 2 * 1 = 24 > 14 -> outside strip-12.
    let strip7_only = verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
        b_num: 1,
        b_den: 1,
        h_num: 1,
        h_den: 1,
        r_num: 14,
        r_den: 1,
        tau_num: 1,
        tau_den: 1,
        d_num: 1_118,
        d_den: 1_000,
    })
    .expect("strip7 only valid");
    assert!(strip7_only.tau_le_one);
    assert!(!strip7_only.tau_le_half);
    assert!(strip7_only.within_strip_7);
    assert!(!strip7_only.within_strip_12);
    // 1.118 < sqrt(5)/2 = 1.1180339887... -> breakdown true.
    assert!(strip7_only.d_below_breakdown_sqrt5_div_2);

    // Exact strip-12 equality (`b = 1, h = 1, r = 12, tau = 1/2`: 12*(1+1)*(1/2) = 12 == h*r)
    // vs just outside strip-12 (`r = 11`: 12 > 11, while 7*(1+1)*(1/2) = 7 <= 11).
    let at_strip12 = verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
        b_num: 1,
        b_den: 1,
        h_num: 1,
        h_den: 1,
        r_num: 12,
        r_den: 1,
        tau_num: 1,
        tau_den: 2,
        d_num: 7,
        d_den: 1,
    })
    .expect("exact strip12 valid");
    assert!(at_strip12.tau_le_one);
    assert!(at_strip12.tau_le_half);
    assert!(at_strip12.within_strip_12);
    assert!(at_strip12.within_strip_7);

    let just_outside_strip12 = verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
        b_num: 1,
        b_den: 1,
        h_num: 1,
        h_den: 1,
        r_num: 11,
        r_den: 1,
        tau_num: 1,
        tau_den: 2,
        d_num: 7,
        d_den: 1,
    })
    .expect("just outside strip12 valid");
    assert!(just_outside_strip12.tau_le_one);
    assert!(just_outside_strip12.tau_le_half);
    assert!(!just_outside_strip12.within_strip_12);
    assert!(just_outside_strip12.within_strip_7);

    // All-fractional exact strip-7 equality (b = 3/5, h = 4/7, r = 7/3 -> h r = 4/3):
    // 7 * (8/5) * (5/42) = 4/3 -> strip7_lhs == strip7_rhs == 5880.
    let frac_strip7_eq = verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
        b_num: 3,
        b_den: 5,
        h_num: 4,
        h_den: 7,
        r_num: 7,
        r_den: 3,
        tau_num: 5,
        tau_den: 42,
        d_num: 7,
        d_den: 1,
    })
    .expect("fractional strip7 equality valid");
    assert!(frac_strip7_eq.within_strip_7);
    assert!(!frac_strip7_eq.within_strip_12);
    assert_eq!(frac_strip7_eq.strip7_lhs, [5_880, 0, 0, 0]);
    assert_eq!(frac_strip7_eq.strip7_rhs, [5_880, 0, 0, 0]);

    let frac_strip7_out = verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
        b_num: 3,
        b_den: 5,
        h_num: 4,
        h_den: 7,
        r_num: 7,
        r_den: 3,
        tau_num: 5,
        tau_den: 41,
        d_num: 7,
        d_den: 1,
    })
    .expect("fractional strip7 outside valid");
    assert!(!frac_strip7_out.within_strip_7);
    assert!(!frac_strip7_out.within_strip_12);

    // At D = 1119/1000 > sqrt(5)/2 -> breakdown false; tau = 11/10 > 1 -> both strips false.
    let above_one = verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
        b_num: 0,
        b_den: 1,
        h_num: 100,
        h_den: 1,
        r_num: 100,
        r_den: 1,
        tau_num: 11,
        tau_den: 10,
        d_num: 1_119,
        d_den: 1_000,
    })
    .expect("tau > 1 valid");
    assert!(!above_one.tau_le_one);
    assert!(!above_one.within_strip_7);
    assert!(!above_one.within_strip_12);
    assert!(!above_one.d_below_breakdown_sqrt5_div_2);
}

#[test]
fn canonical_and_generalized_stein_streams_and_rejections() {
    // Canonical k = 2 explicit slice: E, E, E^-1, E^-1, J0/2.
    let ops = [
        CanonicalSteinOp::ForwardE,
        CanonicalSteinOp::ForwardE,
        CanonicalSteinOp::InverseE,
        CanonicalSteinOp::InverseE,
        CanonicalSteinOp::HalfSwapJ0,
    ];
    let audit = verify_canonical_stein_cycle_slice(2, &ops).expect("k = 2 canonical valid");
    assert_eq!(audit.k, 2);
    assert_eq!(audit.period, 5);
    assert_eq!(audit.initial_weight, 8);
    assert_eq!(audit.wraparound_residual_scalar, 2);

    // Truncated stream rejected.
    assert_eq!(
        verify_canonical_stein_cycle_slice(2, &ops[..4]),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    // Wrong op order rejected.
    let bad_order = [
        CanonicalSteinOp::ForwardE,
        CanonicalSteinOp::InverseE,
        CanonicalSteinOp::ForwardE,
        CanonicalSteinOp::InverseE,
        CanonicalSteinOp::HalfSwapJ0,
    ];
    assert_eq!(
        verify_canonical_stein_cycle_slice(2, &bad_order),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    // Extra trailing op rejected.
    let extra = [
        CanonicalSteinOp::ForwardE,
        CanonicalSteinOp::InverseE,
        CanonicalSteinOp::HalfSwapJ0,
        CanonicalSteinOp::ForwardE,
    ];
    assert_eq!(
        verify_canonical_stein_cycle_slice(1, &extra),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // Astronomical k = u64::MAX / 4 verified in O(1) via run-length streaming (non-truncation).
    let max_k = u64::MAX / 4;
    let mut big = CanonicalSteinCycleVerifier::new(max_k).expect("max_k valid");
    big.step_run(CanonicalSteinOp::ForwardE, max_k)
        .expect("forward run");
    big.step_run(CanonicalSteinOp::InverseE, max_k)
        .expect("inverse run");
    big.step_op(CanonicalSteinOp::HalfSwapJ0)
        .expect("half swap");
    let big_audit = big.finish().expect("max_k finish");
    assert_eq!(big_audit.k, max_k);
    assert_eq!(big_audit.period, 2 * max_k + 1);
    assert_eq!(big_audit.initial_weight, 4 * max_k);
    assert_eq!(big_audit.wraparound_residual_scalar, max_k);

    // k = u64::MAX / 4 + 1 must overflow cleanly rather than wrapping.
    assert_eq!(
        CanonicalSteinCycleVerifier::new(max_k + 1).map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::Overflow)
    );

    // Generalized holonomy word with TWO swaps: E -> Swap(1/2) -> E -> Swap(1/2)
    // Starting at q0 = 0: 0 -> 1 -> -1 -> 0 -> 0 (holonomy closed!).
    // Weights: a = [10, 9, 8, 7]: 10 > 9, 9 > (1/4)*8 = 2, 8 > 7, 7 > (1/4)*10 = 2.5.
    let word = [
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 10,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::SwapJ0 {
                rho_num: 1,
                rho_den: 2,
            },
            a_num: 9,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 8,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::SwapJ0 {
                rho_num: 1,
                rho_den: 2,
            },
            a_num: 7,
            a_den: 1,
        },
    ];
    let g_audit =
        verify_generalized_stein_holonomy_word(0, &word).expect("2-swap closed word valid");
    assert_eq!(g_audit.period, 4);
    assert_eq!(g_audit.max_abs_q, 1);
    assert_eq!(g_audit.swap_count, 2);

    // Non-zero initial exponent holonomy closure: ForwardE, ForwardE, SwapJ0(1/2) with weights
    // [5, 4, 3] maps q: -1 -> 0 -> 1 -> -1 (closes at q0 = -1, fails at q0 = 0).
    let nonzero_q0_word = [
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 5,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 4,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::SwapJ0 {
                rho_num: 1,
                rho_den: 2,
            },
            a_num: 3,
            a_den: 1,
        },
    ];
    let nz_audit =
        verify_generalized_stein_holonomy_word(-1, &nonzero_q0_word).expect("q0 = -1 closes");
    assert_eq!(nz_audit.q0, -1);
    assert_eq!(nz_audit.max_abs_q, 1);
    assert_eq!(nz_audit.swap_count, 1);
    assert_eq!(
        verify_generalized_stein_holonomy_word(0, &nonzero_q0_word),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // Non-closed holonomy word (q: 0 -> 1 -> 2 -> -2 != 0) rejected.
    let unclosed = [
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 10,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 9,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::SwapJ0 {
                rho_num: 1,
                rho_den: 2,
            },
            a_num: 8,
            a_den: 1,
        },
    ];
    assert_eq!(
        verify_generalized_stein_holonomy_word(0, &unclosed),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // All-fractional generalized word with non-unit denominators on a_j and rho = 2/3:
    // a = [9/4, 7/4, 11/10], SwapJ0(2/3) checks 11/10 > (4/9)*(9/4) = 1 (passes),
    // whereas a_2 = 1/1 hits exact equality 1 == (4/9)*(9/4) (rejected).
    let frac_word_ok = [
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 9,
            a_den: 4,
        },
        SteinSymbolicStep {
            op: SteinWordOp::InverseE,
            a_num: 7,
            a_den: 4,
        },
        SteinSymbolicStep {
            op: SteinWordOp::SwapJ0 {
                rho_num: 2,
                rho_den: 3,
            },
            a_num: 11,
            a_den: 10,
        },
    ];
    assert_eq!(
        verify_generalized_stein_holonomy_word(0, &frac_word_ok)
            .expect("fractional word valid")
            .period,
        3
    );
    let frac_word_eq = [
        frac_word_ok[0],
        frac_word_ok[1],
        SteinSymbolicStep {
            op: SteinWordOp::SwapJ0 {
                rho_num: 2,
                rho_den: 3,
            },
            a_num: 1,
            a_den: 1,
        },
    ];
    assert_eq!(
        verify_generalized_stein_holonomy_word(0, &frac_word_eq),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // Exact equality on swap contraction (`a_cur == rho^2 * a_next`) rejected.
    let equal_swap = [SteinSymbolicStep {
        op: SteinWordOp::SwapJ0 {
            rho_num: 1,
            rho_den: 1,
        },
        a_num: 5,
        a_den: 1,
    }];
    assert_eq!(
        verify_generalized_stein_holonomy_word(0, &equal_swap),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // Direct streaming fail-closed check: trailing op after HalfSwapJ0 poisons the verifier so
    // finish() ALSO fails with CertificateFailed even if the caller ignores the step error.
    let mut trailing = CanonicalSteinCycleVerifier::new(1).expect("k = 1 valid");
    trailing.step_op(CanonicalSteinOp::ForwardE).expect("fwd");
    trailing.step_op(CanonicalSteinOp::InverseE).expect("inv");
    trailing
        .step_op(CanonicalSteinOp::HalfSwapJ0)
        .expect("swap");
    assert_eq!(
        trailing
            .step_op(CanonicalSteinOp::ForwardE)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    assert_eq!(
        trailing.finish().map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // count == 0 domain rejection also poisons the verifier.
    let mut zero_run = CanonicalSteinCycleVerifier::new(5).expect("k = 5 valid");
    assert_eq!(
        zero_run
            .step_run(CanonicalSteinOp::ForwardE, 0)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::Domain)
    );
    assert_eq!(
        zero_run
            .step_run(CanonicalSteinOp::ForwardE, 5)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    assert_eq!(
        zero_run.finish().map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // Compressed-run boundary overruns: ForwardE exceeding k, InverseE exceeding remaining inverse
    // phases, and HalfSwapJ0 with count == 2 must all fail and poison the verifier.
    let mut fwd_overrun = CanonicalSteinCycleVerifier::new(3).expect("k = 3 valid");
    fwd_overrun
        .step_run(CanonicalSteinOp::ForwardE, 2)
        .expect("partial fwd");
    assert_eq!(
        fwd_overrun
            .step_run(CanonicalSteinOp::ForwardE, 2)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    assert_eq!(
        fwd_overrun
            .step_op(CanonicalSteinOp::ForwardE)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    assert_eq!(
        fwd_overrun.finish().map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    let mut inv_overrun = CanonicalSteinCycleVerifier::new(3).expect("k = 3 valid");
    inv_overrun
        .step_run(CanonicalSteinOp::ForwardE, 3)
        .expect("all fwd");
    inv_overrun
        .step_run(CanonicalSteinOp::InverseE, 2)
        .expect("partial inv");
    assert_eq!(
        inv_overrun
            .step_run(CanonicalSteinOp::InverseE, 2)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    assert_eq!(
        inv_overrun
            .step_op(CanonicalSteinOp::InverseE)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    assert_eq!(
        inv_overrun.finish().map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    let mut swap_count_two = CanonicalSteinCycleVerifier::new(2).expect("k = 2 valid");
    swap_count_two
        .step_run(CanonicalSteinOp::ForwardE, 2)
        .expect("fwd");
    swap_count_two
        .step_run(CanonicalSteinOp::InverseE, 2)
        .expect("inv");
    assert_eq!(
        swap_count_two
            .step_run(CanonicalSteinOp::HalfSwapJ0, 2)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    assert_eq!(
        swap_count_two
            .step_op(CanonicalSteinOp::HalfSwapJ0)
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );
    assert_eq!(
        swap_count_two
            .finish()
            .map_err(Rank1KypStrip7SteinError::from),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // Multi-chunk run-length streaming for k = 5 succeeds cleanly.
    let mut chunked = CanonicalSteinCycleVerifier::new(5).expect("k = 5 valid");
    chunked
        .step_run(CanonicalSteinOp::ForwardE, 2)
        .expect("chunk 1");
    chunked
        .step_run(CanonicalSteinOp::ForwardE, 3)
        .expect("chunk 2");
    chunked
        .step_run(CanonicalSteinOp::InverseE, 5)
        .expect("chunk 3");
    chunked
        .step_op(CanonicalSteinOp::HalfSwapJ0)
        .expect("final swap");
    assert_eq!(chunked.finish().expect("k = 5 finish").period, 11);

    // Equal ForwardE / InverseE weights rejected with CertificateFailed.
    let equal_fwd_inv = [
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 5,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::InverseE,
            a_num: 5,
            a_den: 1,
        },
    ];
    assert_eq!(
        verify_generalized_stein_holonomy_word(0, &equal_fwd_inv),
        Err(Rank1KypStrip7SteinError::CertificateFailed)
    );

    // q0 = i64::MAX + ForwardE and q0 = i64::MIN + InverseE overflow cleanly.
    let max_fwd = [
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 5,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::InverseE,
            a_num: 4,
            a_den: 1,
        },
    ];
    assert_eq!(
        verify_generalized_stein_holonomy_word(i64::MAX, &max_fwd),
        Err(Rank1KypStrip7SteinError::Overflow)
    );
    let min_inv = [
        SteinSymbolicStep {
            op: SteinWordOp::InverseE,
            a_num: 5,
            a_den: 1,
        },
        SteinSymbolicStep {
            op: SteinWordOp::ForwardE,
            a_num: 4,
            a_den: 1,
        },
    ];
    assert_eq!(
        verify_generalized_stein_holonomy_word(i64::MIN, &min_inv),
        Err(Rank1KypStrip7SteinError::Overflow)
    );

    // i64::MIN negation overflow inside SwapJ0 rejected cleanly with Overflow.
    let min_neg = [SteinSymbolicStep {
        op: SteinWordOp::SwapJ0 {
            rho_num: 1,
            rho_den: 2,
        },
        a_num: 5,
        a_den: 1,
    }];
    assert_eq!(
        verify_generalized_stein_holonomy_word(i64::MIN, &min_neg),
        Err(Rank1KypStrip7SteinError::Overflow)
    );
}

#[test]
fn quad_field_sqrt5_and_phi_exact_signs_including_extremes() {
    assert_eq!(quad_field_sqrt5_sign(0, 0), QuadFieldSign::Zero);
    // Fibonacci convergents to sqrt(5): 223606797749978969 / 10^17 < sqrt(5) < ...70 / 10^17.
    // Pell solutions u^2 - 5 v^2 = ±1: (9, 4) -> 81 - 80 = +1; (2, 1) -> 4 - 5 = -1.
    assert_eq!(quad_field_sqrt5_sign(9, -4), QuadFieldSign::Positive);
    assert_eq!(quad_field_sqrt5_sign(-9, 4), QuadFieldSign::Negative);
    assert_eq!(quad_field_sqrt5_sign(2, -1), QuadFieldSign::Negative);
    assert_eq!(quad_field_sqrt5_sign(-2, 1), QuadFieldSign::Positive);

    // Extreme i128::MIN / i128::MAX values must not overflow or panic.
    assert_eq!(
        quad_field_sqrt5_sign(i128::MAX, i128::MIN),
        QuadFieldSign::Negative
    );
    assert_eq!(
        quad_field_sqrt5_sign(i128::MIN, i128::MAX),
        QuadFieldSign::Positive
    );

    // phi = (1 + sqrt(5))/2 ≈ 1.6180339887: F_{n+1} - F_n * phi alternates sign.
    // 8 - 5 phi: 2*(8) - 5 = 11, 11^2 = 121 < 5*25 = 125 -> Negative.
    // 13 - 8 phi: 2*(13) - 8 = 18, 18^2 = 324 > 5*64 = 320 -> Positive.
    assert_eq!(quad_field_phi_sign_ab(8, -5), QuadFieldSign::Negative);
    assert_eq!(quad_field_phi_sign_ab(13, -8), QuadFieldSign::Positive);
    assert_eq!(
        quad_field_phi_sign_ab(i64::MAX, i64::MIN),
        QuadFieldSign::Negative
    );
}

#[test]
fn domain_rejections_enforced() {
    assert_eq!(
        verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
            j_num: 0,
            j_den: 1,
            a_num: 0,
            a_den: 1,
            b_num: 0,
            b_den: 1,
            corner_rate_num: 1,
            corner_rate_den: 1,
        }),
        Err(Rank1KypStrip7SteinError::Domain)
    );
    assert_eq!(
        verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
            j_num: 1,
            j_den: 1,
            a_num: i64::MIN,
            a_den: 1,
            b_num: 0,
            b_den: 1,
            corner_rate_num: 1,
            corner_rate_den: 1,
        }),
        Err(Rank1KypStrip7SteinError::Domain)
    );
    assert_eq!(
        verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
            j_num: 1,
            j_den: 1,
            a_num: MAX_RANK1_KYP_PARAM as i64 + 1,
            a_den: 1,
            b_num: 0,
            b_den: 1,
            corner_rate_num: 1,
            corner_rate_den: 1,
        }),
        Err(Rank1KypStrip7SteinError::Domain)
    );
    assert_eq!(
        verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
            c_num: 1,
            c_den: 1,
            d: 3,
            kappa_num: 1,
            kappa_den: 1,
            h0_num: 1,
            h0_den: 10,
            n: 480,
            treewidth_k: 1,
            eta_num: 1,
            eta_den: 1_000,
        }),
        Err(Rank1KypStrip7SteinError::Domain)
    );
    assert_eq!(
        verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
            b_num: 1,
            b_den: 1,
            h_num: 0,
            h_den: 1,
            r_num: 1,
            r_den: 1,
            tau_num: 1,
            tau_den: 2,
            d_num: 1,
            d_den: 1,
        }),
        Err(Rank1KypStrip7SteinError::Domain)
    );
    assert_eq!(
        verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
            b_num: MAX_YEE_STRIP_PARAM + 1,
            b_den: 1,
            h_num: 1,
            h_den: 1,
            r_num: 1,
            r_den: 1,
            tau_num: 1,
            tau_den: 2,
            d_num: 1,
            d_den: 1,
        }),
        Err(Rank1KypStrip7SteinError::Domain)
    );
    assert_eq!(
        verify_generalized_stein_holonomy_word(0, &[]),
        Err(Rank1KypStrip7SteinError::Domain)
    );
    assert_eq!(
        verify_generalized_stein_holonomy_word(
            0,
            &[SteinSymbolicStep {
                op: SteinWordOp::ForwardE,
                a_num: MAX_STEIN_SCALAR_PARAM + 1,
                a_den: 1,
            }]
        ),
        Err(Rank1KypStrip7SteinError::Domain)
    );
}

proptest! {
    #[test]
    fn sharp_rank1_floors_always_dominate_coarse_floors(
        j_num in 1_u64..1_000_000,
        j_den in 1_u64..10_000,
        c_num in 0_u64..1_000_000,
        c_den in 1_u64..100_000,
    ) {
        let audit = verify_rank1_kyp_bracket_and_corner(Rank1KypBracketCornerParams {
            j_num,
            j_den,
            a_num: 1,
            a_den: 1,
            b_num: 1,
            b_den: 1,
            corner_rate_num: c_num,
            corner_rate_den: c_den,
        }).expect("valid kyp params");
        if audit.j_refuted_by_2499_16 {
            prop_assert!(audit.j_refuted_by_1323_8);
        }
        if audit.j_refuted_by_1323_8 {
            prop_assert!(!audit.j_at_or_above_witness_upper);
        }
        if audit.corner_rate_below_coarse_2025_1024 {
            prop_assert!(audit.corner_rate_below_sharp_442225_126144);
        }
    }

    #[test]
    fn yee_strip12_always_implies_strip7(
        b_num in 0_u64..10_000,
        b_den in 1_u64..1_000,
        h_num in 1_u64..10_000,
        h_den in 1_u64..1_000,
        r_num in 1_u64..10_000,
        r_den in 1_u64..1_000,
        tau_num in 0_u64..2_000,
        tau_den in 1_u64..1_000,
    ) {
        let audit = verify_yee_strip7_and_strip12_margin(YeeStrip7Params {
            b_num,
            b_den,
            h_num,
            h_den,
            r_num,
            r_den,
            tau_num,
            tau_den,
            d_num: 7,
            d_den: 1,
        }).expect("valid yee params");
        if audit.within_strip_12 {
            prop_assert!(audit.within_strip_7);
        }
        if audit.within_strip_7 {
            prop_assert!(audit.tau_le_one);
        }
    }

    #[test]
    fn quad_field_sign_antisymmetry_and_nonzero_totality(
        u in -1_000_000_000_000_i128..1_000_000_000_000_i128,
        v in -1_000_000_000_000_i128..1_000_000_000_000_i128,
    ) {
        let s = quad_field_sqrt5_sign(u, v);
        let neg_s = quad_field_sqrt5_sign(-u, -v);
        match (s, neg_s) {
            (QuadFieldSign::Zero, QuadFieldSign::Zero) => prop_assert!(u == 0 && v == 0),
            (QuadFieldSign::Positive, QuadFieldSign::Negative)
            | (QuadFieldSign::Negative, QuadFieldSign::Positive) => prop_assert!(u != 0 || v != 0),
            _ => prop_assert!(false, "sign antisymmetry violated"),
        }
    }

    #[test]
    fn expander_sylvester_refutation_always_implies_sos_refutation(
        c_num in 1_u64..50,
        c_den in 1_u64..50,
        d in 1_u64..20,
        kd in 10_u64..500,
        k_inc in 1_u64..200,
        h0_num in 1_u64..50,
        h0_den in 1_u64..50,
        eta_num in 1_u64..100,
        eta_den in 1_u64..10_000_000,
    ) {
        let audit = verify_near_scalar_expander_damping_floor(ExpanderSosDampingParams {
            c_num,
            c_den,
            d,
            kappa_num: kd + k_inc,
            kappa_den: kd,
            h0_num,
            h0_den,
            n: 1_000_000,
            treewidth_k: 1,
            eta_num,
            eta_den,
        }).expect("valid expander params");
        if audit.eta_refuted_by_sylvester_floor {
            prop_assert!(audit.eta_refuted_by_sos_floor);
            prop_assert!(audit.eta_at_or_below_sos_floor);
        }
    }
}
