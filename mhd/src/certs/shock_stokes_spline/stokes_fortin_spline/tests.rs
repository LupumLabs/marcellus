use proptest::prelude::*;

use crate::certs::shock_stokes_spline::stokes_fortin_spline::{
    ConductingBoxFlowParams, MAX_FORTIN_PARAM, MAX_SHOCK_PARAM, MAX_SPLINE_INTERVAL_PARAM,
    ShockHopfParams, SplineIntervalExclusionParams, StokesFortinParams, StokesFortinSplineError,
    verify_conducting_box_circulation, verify_shock_dulac_and_hopf_exclusion,
    verify_spline_cubic_interval_exclusion, verify_stokes_fortin_sharpened,
};

const A_BASE: [i8; 4] = [-1, 1, 1, -1];
const M_FLOW2: [[i8; 3]; 3] = [[1, -1, 1], [-1, 1, -1], [1, -1, 1]];
const M_FLOW2_00: [[i8; 3]; 3] = [[-1, -1, 1], [-1, 1, -1], [1, -1, 1]];
const M_FLOW2_22: [[i8; 3]; 3] = [[1, -1, 1], [-1, 1, -1], [1, -1, -1]];
const M_FLOW2_PP: [[i8; 3]; 3] = [[-1, -1, 1], [-1, 1, -1], [1, -1, -1]];

const FLOW2: [i8; 300] = [
    0, 1, -1, 0, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 0, 1, 1, 0,
    -1, 1, 0, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, -1, -1, 0, 0, -1, 1, 1, 1, -1, 1,
    1, -1, 1, -1, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, -1, -1, 0, 1, -1, 0, 1, 1, 0, 0, 1, -1, 1, -1,
    -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 0, 0, -1, 1, 1, -1, -1, -1, 0, 1, -1, 1, 1,
    -1, 1, -1, -1, 1, 0, 0, 0, 1, 0, 0, -1, -1, 1, 1, -1, -1, -1, 0, -1, 0, -1, 1, -1, -1, -1, -1,
    -1, 0, 1, 1, -1, -1, 1, 1, 1, -1, -1, 0, 1, 1, -1, -1, 1, -1, 1, 1, -1, 0, 0, -1, 1, -1, 0, 1,
    -1, -1, 1, 1, -1, -1, 0, -1, 1, -1, 1, 0, 0, 1, -1, 1, 1, 0, 1, 1, 0, 0, 1, -1, 1, 1, 0, 1, 1,
    1, 0, 1, 0, -1, 1, -1, -1, 0, -1, 1, 0, 1, -1, -1, 0, -1, 1, 1, 1, 1, 0, -1, 0, -1, -1, -1, -1,
    1, 0, -1, 1, -1, 0, 1, -1, -1, 0, -1, 1, 1, 0, 1, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1, 1, 1, 1,
    1, 1, 1, -1, -1, 0, 1, 1, -1, -1, 0, -1, 1, -1, 1, 1, 1, 1, -1, 0, 0, 1, 1, -1, 0, -1, 0, -1,
    0, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 0, 1, -1, -1, -1, -1, 0, -1, 1, 1,
];

const FLOW2_STAR_00: [i8; 300] = [
    1, 0, 0, 1, 0, 1, 1, 1, -1, -1, 0, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 0, 0, 0, -1, 1, 1, 0,
    -1, -1, 1, -1, -1, 1, 0, 1, -1, 1, -1, 0, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1,
    1, -1, -1, 1, 0, 1, -1, 1, -1, -1, 0, 1, -1, 1, 0, -1, 0, 0, 1, -1, 1, 1, -1, 0, -1, 0, 1, 1,
    -1, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1, 0, -1, 0, 0, 1, -1, 0, 0, 0, -1, -1, 0, -1, -1, 0, -1, 0,
    -1, 0, -1, -1, 0, 0, -1, 0, -1, 1, -1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, -1, 1, 0, 0,
    1, 0, -1, 0, -1, 1, 1, -1, -1, -1, 1, 1, -1, 0, -1, 1, 1, -1, 0, -1, 1, 0, 1, 0, -1, 1, 0, -1,
    1, -1, 1, -1, 1, -1, -1, 0, 1, 0, 0, -1, 1, 1, -1, 0, -1, 1, 1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 1,
    0, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, -1, -1, 1, 1, 0, 0, -1, -1,
    -1, 0, 0, 0, 1, 0, -1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, -1, -1, -1, -1, 0, -1, -1, 0, 0, 0, 0,
    -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 0, -1, 1, -1, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 1,
    0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1,
];

const FLOW2_STAR_22: [i8; 300] = [
    1, 1, 0, 0, 0, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 0, 0, -1, -1, 1, 1, 0,
    -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, 1, -1, -1, 0, 0, -1, 1, 0, -1, 1, 1, 1, -1, -1, 1,
    1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 0, 0, -1, 1, 0, -1, 1, 1, 0, 0, -1, 1, -1, 1, -1,
    0, 0, 1, -1, 1, -1, 0, -1, 1, 1, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, -1, 1, -1, 0, -1,
    0, 0, -1, 0, 0, -1, -1, -1, 1, 0, 0, 1, 0, 1, -1, 1, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, -1, 1,
    0, -1, 0, -1, 1, 1, -1, -1, -1, 1, 1, 0, -1, -1, 1, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, -1, 1,
    0, 0, -1, 1, 0, 0, 0, 1, -1, -1, 0, 1, 1, 0, 0, -1, 1, 1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 1, 0, 0,
    0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 0, 0, -1, -1, -1, -1,
    0, -1, 0, -1, 0, 0, -1, 1, 0, -1, 0, 1, 0, 1, 1, 1, -1, -1, -1, -1, 0, -1, -1, 0, 0, 0, -1, -1,
    0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0,
    1, 0, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 1, 1, 1,
];

const FLOW2_STAR_STAR_PLUS: [i8; 300] = [
    1, 0, 0, 0, 0, 1, 1, 1, -1, -1, 0, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 0, 0, -1, -1, 1, 1, 0,
    -1, -1, 1, -1, -1, 1, 0, 1, -1, 1, -1, 0, 1, 1, -1, -1, 0, 0, -1, 1, 0, 0, 1, 1, 1, -1, -1, 1,
    -1, -1, 1, 0, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 0, 1, 1, -1, 0, -1, 1, 1, 1, -1,
    0, -1, 1, -1, 1, -1, 0, -1, 1, 1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 1, -1, 0, -1,
    0, 0, -1, 0, 0, -1, -1, -1, 1, -1, 0, 1, 0, 1, 1, 1, -1, 0, 1, 1, 1, -1, 0, 1, 0, 1, 1, 0, 1,
    0, -1, 0, -1, 1, 1, -1, -1, -1, 1, 1, 0, -1, -1, 1, 1, -1, 1, -1, 0, 1, 1, 0, -1, -1, 1, -1, 1,
    -1, 0, -1, 1, 0, -1, 0, 1, -1, -1, -1, 0, 1, 0, 0, -1, 1, 1, 1, -1, 0, 1, 1, 0, -1, 0, 1, 0, 0,
    0, 0, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, -1, -1, 1, 1, 0, 0, -1, -1, -1,
    -1, 0, 0, 1, 1, -1, 1, -1, 1, 0, -1, 1, 1, 0, 1, 1, 1, -1, -1, -1, -1, 0, -1, -1, 0, 0, 0, -1,
    -1, 0, 0, 1, -1, 1, 1, 1, 1, 0, -1, 0, -1, 1, -1, -1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1,
    1, 0, 0, 0, 1, 1, 1, -1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0,
];

#[test]
fn verifies_all_four_conducting_box_circulations_and_basis_contractions() {
    // 1. flow2: H(y, z) = w(y) * w(z) => 16 * H has only (w, w) entry 16.
    let a_flow2 = verify_conducting_box_circulation(&ConductingBoxFlowParams {
        flow: FLOW2,
        x_weights: A_BASE,
        interior_m: M_FLOW2,
    })
    .expect("flow2 must pass");
    assert_eq!(a_flow2.max_abs_capacity, 1);
    assert_eq!(a_flow2.x_basis_contraction, [4, 4, -4, 0]);
    assert_eq!(
        a_flow2.h_basis_matrix_times_16,
        [[0, 0, 0], [0, 0, 0], [0, 0, 16]]
    );

    // 2. flow2*00: 16 * H^{*00} = 14 w(y) w(z) + 4(1-y) w(z) + 4(1-z) w(y) - 8(1-y)(1-z)
    //    = [-8, 8, 4; 8, -8, -4; 4, -4, 14] in (1, t, w) basis.
    let a_00 = verify_conducting_box_circulation(&ConductingBoxFlowParams {
        flow: FLOW2_STAR_00,
        x_weights: A_BASE,
        interior_m: M_FLOW2_00,
    })
    .expect("flow2*00 must pass");
    assert_eq!(a_00.max_abs_capacity, 1);
    assert_eq!(a_00.x_basis_contraction, [4, 4, -4, 0]);
    assert_eq!(
        a_00.h_basis_matrix_times_16,
        [[-8, 8, 4], [8, -8, -4], [4, -4, 14]]
    );

    // 3. flow2*22: mirror y -> 1 - y, z -> 1 - z => 16 * H^{*22} = [0, 0, 0; 0, -8, 4; 0, 4, 14].
    let a_22 = verify_conducting_box_circulation(&ConductingBoxFlowParams {
        flow: FLOW2_STAR_22,
        x_weights: A_BASE,
        interior_m: M_FLOW2_22,
    })
    .expect("flow2*22 must pass");
    assert_eq!(a_22.max_abs_capacity, 1);
    assert_eq!(
        a_22.h_basis_matrix_times_16,
        [[0, 0, 0], [0, -8, 4], [0, 4, 14]]
    );

    // 4. flow2**+: 16 * H^{**+} = 4(3 w(y) w(z) + w(y) + w(z) - 1) - 16(1/2 - y)(1/2 - z)
    //    = [-8, 8, 4; 8, -16, 0; 4, 0, 12] in (1, t, w) basis.
    let a_pp = verify_conducting_box_circulation(&ConductingBoxFlowParams {
        flow: FLOW2_STAR_STAR_PLUS,
        x_weights: A_BASE,
        interior_m: M_FLOW2_PP,
    })
    .expect("flow2**+ must pass");
    assert_eq!(a_pp.max_abs_capacity, 1);
    assert_eq!(
        a_pp.h_basis_matrix_times_16,
        [[-8, 8, 4], [8, -16, 0], [4, 0, 12]]
    );
}

#[test]
fn rejects_mutated_conducting_box_circulations() {
    // Perturb a single face => nonzero divergence => MarginFailed.
    let mut bad_div = FLOW2;
    bad_div[0] = 1;
    assert_eq!(
        verify_conducting_box_circulation(&ConductingBoxFlowParams {
            flow: bad_div,
            x_weights: A_BASE,
            interior_m: M_FLOW2,
        }),
        Err(StokesFortinSplineError::MarginFailed)
    );

    // Out-of-capacity face entry (positive and negative) => Domain.
    let mut bad_cap = FLOW2;
    bad_cap[5] = 2;
    assert_eq!(
        verify_conducting_box_circulation(&ConductingBoxFlowParams {
            flow: bad_cap,
            x_weights: A_BASE,
            interior_m: M_FLOW2,
        }),
        Err(StokesFortinSplineError::Domain)
    );
    let mut bad_neg_cap = FLOW2;
    bad_neg_cap[5] = -2;
    assert_eq!(
        verify_conducting_box_circulation(&ConductingBoxFlowParams {
            flow: bad_neg_cap,
            x_weights: A_BASE,
            interior_m: M_FLOW2,
        }),
        Err(StokesFortinSplineError::Domain)
    );
    assert_eq!(
        verify_conducting_box_circulation(&ConductingBoxFlowParams {
            flow: FLOW2,
            x_weights: [2, 1, 1, -1],
            interior_m: M_FLOW2,
        }),
        Err(StokesFortinSplineError::Domain)
    );
    assert_eq!(
        verify_conducting_box_circulation(&ConductingBoxFlowParams {
            flow: FLOW2,
            x_weights: A_BASE,
            interior_m: [[-2, -1, 1], [-1, 1, -1], [1, -1, 1]],
        }),
        Err(StokesFortinSplineError::Domain)
    );

    // Valid zero-divergence flow2 checked against wrong M_FLOW2_00 => MarginFailed.
    assert_eq!(
        verify_conducting_box_circulation(&ConductingBoxFlowParams {
            flow: FLOW2,
            x_weights: A_BASE,
            interior_m: M_FLOW2_00,
        }),
        Err(StokesFortinSplineError::MarginFailed)
    );
}

#[test]
fn verifies_spline_cubic_interval_exclusions() {
    // 1. flow2 lower tail W in [101/100, 13/10] with lb = J_0 / 8 >= 71233 / 1_000_000:
    //    (exact J_0 / 8 = 583547158589938 / 8192000000000000 ~= 0.07123378).
    let lo_tail = verify_spline_cubic_interval_exclusion(SplineIntervalExclusionParams {
        w_lo_num: 101,
        w_hi_num: 130,
        w_den: 100,
        lb_num: 71_233,
        lb_den: 1_000_000,
    })
    .expect("lower tail W <= 13/10 must exclude");
    assert!(lo_tail.calculus_extremum_excluded);
    assert!(lo_tail.increasing_on_interval);

    // 2. flow2 upper tail W in [44/25, 10] with same lb = 71233 / 1_000_000:
    let hi_tail = verify_spline_cubic_interval_exclusion(SplineIntervalExclusionParams {
        w_lo_num: 176,
        w_hi_num: 1000,
        w_den: 100,
        lb_num: 71_233,
        lb_den: 1_000_000,
    })
    .expect("upper tail W >= 44/25 must exclude");
    assert!(hi_tail.calculus_extremum_excluded);
    assert!(hi_tail.decreasing_on_interval);

    // 3. Global peak threshold: lb > 2 / 27 excludes EVERY W > 1 unconditionally
    //    (e.g. lb = 74_100 / 1_000_000 > 2 / 27 ~= 0.074074).
    let global = verify_spline_cubic_interval_exclusion(SplineIntervalExclusionParams {
        w_lo_num: 130,
        w_hi_num: 176,
        w_den: 100,
        lb_num: 74_100,
        lb_den: 1_000_000,
    })
    .expect("lb > 2/27 must exclude entire [13/10, 44/25] interval");
    assert!(global.global_peak_below_one);
    assert!(global.calculus_extremum_excluded);

    // 4. Narrow sub-interval [101/100, 102/100] with lb = 7/100 < 2/27 exercises
    //    interval_box_excluded == true independently of global_peak_below_one (which is false).
    let box_only_non_global =
        verify_spline_cubic_interval_exclusion(SplineIntervalExclusionParams {
            w_lo_num: 101,
            w_hi_num: 102,
            w_den: 100,
            lb_num: 7,
            lb_den: 100,
        })
        .expect("non-global narrow box must pass");
    assert!(box_only_non_global.interval_box_excluded);
    assert!(!box_only_non_global.global_peak_below_one);

    // Exact global-peak equality boundary lb = 2/27 has global_peak_below_one == false (strict <).
    let exact_global_eq = verify_spline_cubic_interval_exclusion(SplineIntervalExclusionParams {
        w_lo_num: 101,
        w_hi_num: 102,
        w_den: 100,
        lb_num: 2,
        lb_den: 27,
    })
    .expect("box excludes [1.01, 1.02] at exact lb = 2/27");
    assert!(!exact_global_eq.global_peak_below_one);
    assert!(exact_global_eq.interval_box_excluded);

    // 5. flow2 alone at W in [13/10, 44/25] with lb = 71233 / 1_000_000 < 2 / 27
    //    MUST fail because flow2 alone peaks at ~1.0197 > 1 around W = 1.53!
    assert_eq!(
        verify_spline_cubic_interval_exclusion(SplineIntervalExclusionParams {
            w_lo_num: 130,
            w_hi_num: 176,
            w_den: 100,
            lb_num: 71_233,
            lb_den: 1_000_000,
        }),
        Err(StokesFortinSplineError::MarginFailed)
    );
}

#[test]
fn verifies_fortin_sharpening_and_rejects_boundary_counterexamples() {
    // Sharpened witness: gamma = 1/16, P_4 ceiling = 381, C_B = 981, C_F = 6_113_752,
    // b_0 = 1 / (36 * 10^18) giving 27,777x gain over 10^{-24}.
    let sharpened = StokesFortinParams {
        gamma_num: 1,
        gamma_den: 16,
        p4_ceiling_num: 381,
        p4_ceiling_den: 1,
        duran_cb: 981,
        fortin_c: 6_113_752,
        b0_num: 1,
        b0_den_mantissa: 36,
        b0_den_exp10: 18,
        min_b0_gain: 27_777,
        r_num: 5,
        r_den: 2,
        h_num: 1,
        h_den: 10,
    };
    let audit =
        verify_stokes_fortin_sharpened(sharpened).expect("sharpened Fortin witness must pass");
    assert_eq!(audit.bubble_minor1_scaled, 350);
    assert_eq!(audit.bubble_a11_scaled, 42);
    assert_eq!(audit.bubble_schur_scaled, 756);
    assert!(audit.p4_eigenvalue_ceiling_verified);
    assert!(audit.b0_lower_bound_verified);
    assert!(audit.b0_gain_claim_verified);
    assert_eq!((audit.schur_sharp_num, audit.schur_sharp_den), (31, 6));
    assert_eq!(
        (audit.wall_shear_trace_num, audit.wall_shear_trace_den),
        (200, 1)
    );

    // Claiming 27,778x gain exceeds 10^6 / 36 = 27777.77... => b0_gain_claim_verified = false.
    let mut tight_gain = sharpened;
    tight_gain.min_b0_gain = 27_778;
    let audit_tight = verify_stokes_fortin_sharpened(tight_gain).expect("still valid b0");
    assert!(!audit_tight.b0_gain_claim_verified);

    // Counterexample 1: gamma = 1/15 violates M_b - gamma * W > 0 (bubble_schur = -630 < 0),
    // and gamma = 1/10 (a11 = 0) / gamma = 1/6 (a00 = 0) fail the leading diagonal checks.
    let mut bad_gamma = sharpened;
    bad_gamma.gamma_den = 15;
    assert_eq!(
        verify_stokes_fortin_sharpened(bad_gamma),
        Err(StokesFortinSplineError::MarginFailed)
    );
    bad_gamma.gamma_den = 10;
    assert_eq!(
        verify_stokes_fortin_sharpened(bad_gamma),
        Err(StokesFortinSplineError::MarginFailed)
    );
    bad_gamma.gamma_den = 6;
    assert_eq!(
        verify_stokes_fortin_sharpened(bad_gamma),
        Err(StokesFortinSplineError::MarginFailed)
    );

    // Counterexample 2: P_4 ceiling 380 < 380.235 violates even-block determinant.
    let mut bad_p4 = sharpened;
    bad_p4.p4_ceiling_num = 380;
    assert_eq!(
        verify_stokes_fortin_sharpened(bad_p4),
        Err(StokesFortinSplineError::MarginFailed)
    );

    // Counterexample 3: overly optimistic b_0 = 1 / (35 * 10^18) fails (981 * 6_113_752)^2 < 35 * 10^18.
    let mut bad_b0 = sharpened;
    bad_b0.b0_den_mantissa = 35;
    assert_eq!(
        verify_stokes_fortin_sharpened(bad_b0),
        Err(StokesFortinSplineError::MarginFailed)
    );
}

#[test]
fn verifies_shock_dulac_and_transonic_plus_subcritical_hopf_exclusion() {
    // 1. Transonic branch: D > 0, j > 0, t < 0 (Re p(i omega) < 0).
    let transonic = verify_shock_dulac_and_hopf_exclusion(ShockHopfParams {
        a_onset_num: 7,
        a_onset_den: 100,
        x_num: 1,
        x_den: 4,
        scale: 100,
        d_num: 25,
        j_num: 10,
        e_num: 3,
        t_num: -15,
        s_num: 2,
        s_den: 1,
    })
    .expect("transonic shock branch must pass");
    assert!(transonic.in_s6_5_onset_bracket);
    assert!(transonic.dulac_pentagon_verified);
    assert!(transonic.transonic_re_hopf_excluded);
    assert!(!transonic.subcritical_im_hopf_excluded);
    assert!(!transonic.subcritical_s_below_nine_fifths);
    // H_U(1/4) = 1/4 + 1/12 - 7/96 = 25/96 => 12 * 16 * H_U(1/4) = 50.
    assert_eq!(transonic.upper_barrier_hu_scaled, 50);

    // 2. Second transonic branch: D < 0, j < 0, e >= 0, t < 0 (transonic passes, subcritical false)
    //    plus exact s = 9/5 boundary (subcritical_s_below_nine_fifths == false) and a_onset outside [1/20, 9/100].
    let transonic_neg = verify_shock_dulac_and_hopf_exclusion(ShockHopfParams {
        a_onset_num: 19,
        a_onset_den: 400, // 0.0475 < 1/20
        x_num: 0,
        x_den: 1,
        scale: 100,
        d_num: -25,
        j_num: -10,
        e_num: 0,
        t_num: -15,
        s_num: 9,
        s_den: 5, // exact boundary 9/5 -> not strictly below
    })
    .expect("second transonic branch (D < 0, j < 0) must pass");
    assert!(!transonic_neg.in_s6_5_onset_bracket);
    assert!(transonic_neg.transonic_re_hopf_excluded);
    assert!(!transonic_neg.subcritical_im_hopf_excluded);
    assert!(!transonic_neg.subcritical_s_below_nine_fifths);

    // 3. Subcritical branch: 1 < s = 6/5 < 9/5, D > 0, j < 0, e < 0, t < 0.
    //    Transonic Re p(i omega) check FAILS here (D > 0, j < 0), yet Im p(i omega) != 0 SUCCEEDS!
    let subcritical = verify_shock_dulac_and_hopf_exclusion(ShockHopfParams {
        a_onset_num: 1,
        a_onset_den: 20,
        x_num: 0,
        x_den: 1,
        scale: 100,
        d_num: 25,
        j_num: -10,
        e_num: -4,
        t_num: -15,
        s_num: 6,
        s_den: 5,
    })
    .expect("subcritical Im p(i omega) != 0 branch must pass");
    assert!(subcritical.in_s6_5_onset_bracket);
    assert!(!subcritical.transonic_re_hopf_excluded);
    assert!(subcritical.subcritical_im_hopf_excluded);
    assert!(subcritical.subcritical_s_below_nine_fifths);

    // 3. Mixed sign failure (D > 0, j < 0, e >= 0): neither Hopf exclusion holds => MarginFailed.
    assert_eq!(
        verify_shock_dulac_and_hopf_exclusion(ShockHopfParams {
            a_onset_num: 1,
            a_onset_den: 20,
            x_num: 0,
            x_den: 1,
            scale: 100,
            d_num: 25,
            j_num: -10,
            e_num: 1,
            t_num: -15,
            s_num: 6,
            s_den: 5,
        }),
        Err(StokesFortinSplineError::MarginFailed)
    );

    // 4. Domain error on non-negative t_num or s <= 1:
    assert_eq!(
        verify_shock_dulac_and_hopf_exclusion(ShockHopfParams {
            a_onset_num: 1,
            a_onset_den: 20,
            x_num: 0,
            x_den: 1,
            scale: 100,
            d_num: 25,
            j_num: 10,
            e_num: -1,
            t_num: 0,
            s_num: 6,
            s_den: 5,
        }),
        Err(StokesFortinSplineError::Domain)
    );
}

proptest! {
    #[test]
    fn prop_cubic_interval_exclusion_domain_and_global_threshold(
        w_den in 1_u64..=10_000,
        lo_offset in 1_u64..=10_000,
        width in 0_u64..=10_000,
        lb_num in 1_u64..=1_000_000,
        lb_den in 1_u64..=1_000_000,
    ) {
        let w_lo_num = w_den + lo_offset;
        let w_hi_num = w_lo_num + width;
        let params = SplineIntervalExclusionParams {
            w_lo_num,
            w_hi_num,
            w_den,
            lb_num,
            lb_den,
        };
        let res = verify_spline_cubic_interval_exclusion(params);
        if (w_hi_num as u128) > 10_u128 * (w_den as u128) {
            prop_assert_eq!(res, Err(StokesFortinSplineError::Domain));
        } else if 2_u128 * (lb_den as u128) < 27_u128 * (lb_num as u128) {
            let audit = res.expect("lb > 2/27 must exclude every valid interval");
            prop_assert!(audit.global_peak_below_one);
            prop_assert!(audit.calculus_extremum_excluded);
        } else if let Ok(audit) = res {
            prop_assert!(audit.interval_box_excluded || audit.calculus_extremum_excluded);
        }
    }

    #[test]
    fn prop_fortin_domain_caps_never_panic(
        gamma_num in 0_u64..=5,
        gamma_den in 0_u64..=40,
        p4_num in 375_u64..=610,
        r_num in 1_u64..=MAX_FORTIN_PARAM,
        r_den in 1_u64..=MAX_FORTIN_PARAM,
    ) {
        let res = verify_stokes_fortin_sharpened(StokesFortinParams {
            gamma_num,
            gamma_den,
            p4_ceiling_num: p4_num,
            p4_ceiling_den: 1,
            duran_cb: 981,
            fortin_c: 6_113_752,
            b0_num: 1,
            b0_den_mantissa: 36,
            b0_den_exp10: 18,
            min_b0_gain: 27_777,
            r_num,
            r_den,
            h_num: 1,
            h_den: 4,
        });
        if gamma_num == 0 || gamma_den == 0 {
            prop_assert_eq!(res, Err(StokesFortinSplineError::Domain));
        } else if gamma_num == 1 && gamma_den >= 16 && p4_num >= 381 {
            let audit = res.expect("gamma <= 1/16 and p4 >= 381 must pass");
            prop_assert!(audit.bubble_schur_scaled > 0);
            prop_assert!(audit.b0_gain_claim_verified);
        }
    }

    #[test]
    fn prop_shock_hopf_caps_never_panic(
        d_num in -100_i64..=100,
        j_num in -100_i64..=100,
        e_num in -100_i64..=100,
        s_num in 1_u64..=20,
        s_den in 1_u64..=10,
    ) {
        let params = ShockHopfParams {
            a_onset_num: 1,
            a_onset_den: 20,
            x_num: 1,
            x_den: 5,
            scale: MAX_SHOCK_PARAM,
            d_num,
            j_num,
            e_num,
            t_num: -1,
            s_num,
            s_den,
        };
        let res = verify_shock_dulac_and_hopf_exclusion(params);
        if s_num <= s_den {
            prop_assert_eq!(res, Err(StokesFortinSplineError::Domain));
        } else {
            let transonic = (d_num > 0 && j_num > 0) || (d_num < 0 && j_num < 0);
            let subcrit = j_num < 0 && e_num < 0;
            if transonic || subcrit {
                let audit = res.expect("at least one Hopf exclusion branch holds");
                prop_assert_eq!(audit.transonic_re_hopf_excluded, transonic);
                prop_assert_eq!(audit.subcritical_im_hopf_excluded, subcrit);
                prop_assert_eq!(audit.subcritical_s_below_nine_fifths, 5 * s_num < 9 * s_den);
            } else {
                prop_assert_eq!(res, Err(StokesFortinSplineError::MarginFailed));
            }
        }
    }
}

#[test]
fn rejects_domain_cap_exceedances_in_spline_and_fortin() {
    assert_eq!(
        verify_spline_cubic_interval_exclusion(SplineIntervalExclusionParams {
            w_lo_num: 2,
            w_hi_num: 3,
            w_den: MAX_SPLINE_INTERVAL_PARAM + 1,
            lb_num: 1,
            lb_den: 10,
        }),
        Err(StokesFortinSplineError::Domain)
    );
    assert_eq!(
        verify_stokes_fortin_sharpened(StokesFortinParams {
            gamma_num: 1,
            gamma_den: 16,
            p4_ceiling_num: 381,
            p4_ceiling_den: 1,
            duran_cb: 981,
            fortin_c: 6_113_752,
            b0_num: 1,
            b0_den_mantissa: 36,
            b0_den_exp10: 25,
            min_b0_gain: 27_777,
            r_num: 1,
            r_den: 1,
            h_num: 1,
            h_den: 1,
        }),
        Err(StokesFortinSplineError::Domain)
    );
}
