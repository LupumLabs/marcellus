use super::*;

#[test]
fn energy_enstrophy_mixed_dual_and_dwr_kernels_enforce_exact_bounds() {
    // 1. Coupled (L^2, H^1, H^2) small-H^1 viscous-absorption substep at G = 20:
    //    nu = 1/500 (~2097/2^20), C_2 = 260823/10^6, C_sigma = 105629/10^6.
    //    q_cap = 2 (R_1 = 2/2^20 << nu/(3 C_sigma) ~ 6618/2^20).
    let g = 20u32;
    let step_in = EnergyEnstrophySubstepInput {
        grid_shift: g,
        m_steps: 100,
        p_prev: 1,
        q_prev: 2,
        z_prev: 10,
        p_cap: 2,
        q_cap: 4,
        z_cap: 20,
        // Certified lower bound for nu = 1/500 = 2097.152 / 2^20 (must round DOWN, never UP).
        nu_scaled: 2_097,
        kmin_sq_num: 1,
        kmin_sq_den: 1,
        a_minus: 1_048_576,   // 1.0
        c1_strain: 1_210_792, // ~2/sqrt(3)
        s_v: 1_048_576,       // 1.0
        v2: 2_097_152,        // 2.0
        v3: 4_194_304,        // 4.0
        d0: 1,
        d1: 1,
        d2: 1,
        c2_num: 260_823,
        c2_den: 1_000_000,
        c_sigma_num: 105_629,
        c_sigma_den: 1_000_000,
        i2_cap: 100_000,
    };
    assert_eq!(check_energy_enstrophy_substep(&step_in), HomStatus::Ok);

    // Threshold regression for nu = 1/500: at q_cap = 6618, 3 * C_sigma * R_1 > 1/500.
    // The certified downward rounding nu_scaled = 2097 correctly rejects absorption,
    // whereas an unsound upward rounding (2098) would falsely accept.
    let mut threshold_case = step_in;
    threshold_case.m_steps = 10_000;
    threshold_case.q_cap = 6_618;
    threshold_case.i2_cap = 20_000_000;
    assert_eq!(
        check_energy_enstrophy_substep(&threshold_case),
        HomStatus::BracketFailed
    );
    threshold_case.nu_scaled = 2_098;
    assert_eq!(
        check_energy_enstrophy_substep(&threshold_case),
        HomStatus::Ok
    );

    // Violating small-H^1 absorption threshold (3 * C_sigma * R_1 >= nu) must refuse!
    let mut bad_h1 = step_in;
    bad_h1.q_cap = 7_000;
    assert_eq!(
        check_energy_enstrophy_substep(&bad_h1),
        HomStatus::BracketFailed
    );

    // Insufficient integrated H^2 dissipation witness must refuse!
    let mut bad_i2 = step_in;
    bad_i2.i2_cap = 0;
    assert_eq!(
        check_energy_enstrophy_substep(&bad_i2),
        HomStatus::BracketFailed
    );

    // Exact equality and one-unit-below regression for integrated H^2 dissipation
    // (exercises the non-unit c2_den multiplier directly): with grid_shift = 1,
    // m_steps = 1, nu_scaled = 2 (nu = 1), q_prev = q_cap = 2 (R_1 = 1), zero forcing,
    // and C_2 = 1/2, exact required i2_cap is 4 (accepts 4, rejects 3).
    let mut exact_i2 = EnergyEnstrophySubstepInput {
        grid_shift: 1,
        m_steps: 1,
        p_prev: 0,
        q_prev: 2,
        z_prev: 0,
        p_cap: 0,
        q_cap: 2,
        z_cap: 0,
        nu_scaled: 2,
        kmin_sq_num: 0,
        kmin_sq_den: 1,
        a_minus: 0,
        c1_strain: 0,
        s_v: 0,
        v2: 0,
        v3: 0,
        d0: 0,
        d1: 0,
        d2: 0,
        c2_num: 1,
        c2_den: 2,
        c_sigma_num: 0,
        c_sigma_den: 1,
        i2_cap: 4,
    };
    assert_eq!(check_energy_enstrophy_substep(&exact_i2), HomStatus::Ok);
    exact_i2.i2_cap = 3;
    assert_eq!(
        check_energy_enstrophy_substep(&exact_i2),
        HomStatus::BracketFailed
    );

    // 2. Mixed-norm terminal dual + min-form quadratic pressure (both Agmon and C_2 branches):
    let mix_in = MixedDualBoundInput {
        grid_shift: 10,
        r0: 1,
        r1: 1,
        r2: 100,
        alpha0: 0,
        alpha1: 100,
        alpha2: 1,
        dual_sq_num: 1,
        dual_sq_den: 100,
        e_lin: 11, // 11^2 * 100 = 12100 >= 1 * (100 * 1 + 1 * 10000) = 10100
        area_g_num: 1,
        area_g_den: 1,
        p_coeff_num: 1,
        p_coeff_den: 1,
        use_agmon_branch: true,
        e_p: 1, // 2 * 2^10 * 1 = 2048 >= 1 * 1 * (1 * 100) = 100
        e_tot: 12,
    };
    assert_eq!(check_mixed_dual_terminal_bound(&mix_in), HomStatus::Ok);

    // Tighter e_lin = 10 gives 10^2 * 100 = 10000 < 10100 -> BracketFailed!
    let mut bad_lin = mix_in;
    bad_lin.e_lin = 10;
    assert_eq!(
        check_mixed_dual_terminal_bound(&bad_lin),
        HomStatus::BracketFailed
    );

    // Multi-limb >256-bit pressure product regression (~444-bit product in U512):
    // grid_shift = 64, r1 = r2 = 2^95 + 2^34, all four pressure rational fields = 2^127 - 1.
    // Exact witness e_p = (r1 * r2) / 2^65 = 2^125 + 2^65 + 8; e_p - 1 must be refused.
    let r_wide = (1u128 << 95) + (1u128 << 34);
    let p_wide = (1u128 << 127) - 1;
    let ep_exact = (1u128 << 125) + (1u128 << 65) + 8;
    let wide_mix_agmon = MixedDualBoundInput {
        grid_shift: 64,
        r0: 0,
        r1: r_wide,
        r2: r_wide,
        alpha0: 0,
        alpha1: 0,
        alpha2: 0,
        dual_sq_num: 0,
        dual_sq_den: 1,
        e_lin: 0,
        area_g_num: p_wide,
        area_g_den: p_wide,
        p_coeff_num: p_wide,
        p_coeff_den: p_wide,
        use_agmon_branch: true,
        e_p: ep_exact,
        e_tot: ep_exact,
    };
    assert_eq!(
        check_mixed_dual_terminal_bound(&wide_mix_agmon),
        HomStatus::Ok
    );
    let wide_mix_agmon_tight = MixedDualBoundInput {
        e_p: ep_exact - 1,
        e_tot: ep_exact - 1,
        ..wide_mix_agmon
    };
    assert_eq!(
        check_mixed_dual_terminal_bound(&wide_mix_agmon_tight),
        HomStatus::BracketFailed
    );
    let wide_mix_r2 = MixedDualBoundInput {
        use_agmon_branch: false,
        ..wide_mix_agmon
    };
    assert_eq!(check_mixed_dual_terminal_bound(&wide_mix_r2), HomStatus::Ok);
    let wide_mix_r2_tight = MixedDualBoundInput {
        use_agmon_branch: false,
        e_p: ep_exact - 1,
        e_tot: ep_exact - 1,
        ..wide_mix_agmon
    };
    assert_eq!(
        check_mixed_dual_terminal_bound(&wide_mix_r2_tight),
        HomStatus::BracketFailed
    );

    // 3. Exact DWR signed margin check (forced TG negative traction margin < -5449/10000):
    let dwr_in = DwrSignedMarginInput {
        j_ref: i256_from_i64(-5_451),
        defect_correction: i256_from_i64(-2),
        e_adj: [1, 0, 0, 0],
        e_nl: [1, 0, 0, 0],
        e_term: [1, 0, 0, 0],
        e_p: [1, 0, 0, 0],
        target_margin: i256_from_i64(-5_449),
        require_upper: true,
    };
    assert_eq!(check_dwr_signed_margin(&dwr_in), HomStatus::Ok);
    let mut bad_dwr = dwr_in;
    bad_dwr.e_p = [2, 0, 0, 0];
    assert_eq!(check_dwr_signed_margin(&bad_dwr), HomStatus::BracketFailed);

    // Lower-bound direction (`require_upper: false`): corrected value = 1, remainder = 3 ->
    // lower bound is 1 - 3 = -2, so threshold -2 passes and threshold -1 fails.
    let dwr_lower_ok = DwrSignedMarginInput {
        j_ref: i256_from_i64(2),
        defect_correction: i256_from_i64(-1),
        e_adj: [1, 0, 0, 0],
        e_nl: [1, 0, 0, 0],
        e_term: [1, 0, 0, 0],
        e_p: [0, 0, 0, 0],
        target_margin: i256_from_i64(-2),
        require_upper: false,
    };
    assert_eq!(check_dwr_signed_margin(&dwr_lower_ok), HomStatus::Ok);
    let dwr_lower_fail = DwrSignedMarginInput {
        target_margin: i256_from_i64(-1),
        ..dwr_lower_ok
    };
    assert_eq!(
        check_dwr_signed_margin(&dwr_lower_fail),
        HomStatus::BracketFailed
    );
}
