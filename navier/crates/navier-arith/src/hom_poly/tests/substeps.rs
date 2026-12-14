use super::*;

#[test]
fn radii_polynomial_and_sobolev_barrier_substep_verifiers() {
    // Radii polynomial on grid 2^-20 (G = 20, scale = 1 << 20):
    // Y = 1/1024, Z1 = 1/2, Z2 = 1 => 4*Z2*Y = 4/1024 < (1 - 1/2)^2 = 1/4.
    // Witness r = 2*Y/(1 - Z1) = 4/1024 = 1/256.
    let g = 20u32;
    let one = 1u128 << g;
    let y = one >> 10;
    let z1 = one >> 1;
    let z2 = one;
    let r = one >> 8;
    assert_eq!(
        check_radii_polynomial_contraction(y, z1, z2, r, g),
        HomStatus::Ok
    );
    // Boundary Z1 + 2*Z2*r == 1 (r = 1/4) fails strict contraction.
    assert_eq!(
        check_radii_polynomial_contraction(y, z1, z2, one >> 2, g),
        HomStatus::BracketFailed
    );

    // Coupled Sobolev barrier substep (grid 2^-20, m = 512 => tau = 1/512):
    // Tightened cubic constant (6227 / 1000 * 500 = 3113500 / 1000) vs loose (9801 * 500 / 400 = 12251250 / 1000).
    // At z_cap ≈ 2^-5 (z_cap^3 = 2^-15), tau * tight_c3 * z_cap^3 ≈ 0.000186 while
    // tau * loose_c3 * z_cap^3 ≈ 0.000730, separating tightened (Ok) from loose (BracketFailed).
    let p_prev = one >> 14;
    let z_prev = one >> 5;
    let p_cap = p_prev + (one >> 16);
    let z_cap = z_prev + (one >> 11);
    // Witness s_cap >= sqrt(p_cap * z_cap): s_cap = (p_cap + z_cap)/2 safely upper-bounds AM >= GM.
    let s_cap = (p_cap + z_cap) / 2;
    let tight = SobolevSubstepInput {
        grid_shift: g,
        m_steps: 512,
        p_prev,
        z_prev,
        p_cap,
        z_cap,
        s_cap,
        s_v: one, // S_v = 1
        damping_0: 0,
        damping_2: 0,
        v2: one,
        v3: one,
        d0: one >> 16,
        d2: one >> 12,
        c3_num: 3_113_500,
        c3_den: 1_000,
    };
    assert_eq!(check_sobolev_barrier_substep(&tight), HomStatus::Ok);

    // Under the 3.93x looser conservative cubic constant (9801 * 500 / 400), the same
    // substep cap z_cap is rejected!
    let loose = SobolevSubstepInput {
        c3_num: 12_251_250,
        c3_den: 1_000,
        ..tight
    };
    assert_eq!(
        check_sobolev_barrier_substep(&loose),
        HomStatus::BracketFailed
    );

    // Under-stated sqrt witness `s_cap^2 < p_cap * z_cap` is rejected.
    let bad_sqrt = SobolevSubstepInput { s_cap: 1, ..tight };
    assert_eq!(
        check_sobolev_barrier_substep(&bad_sqrt),
        HomStatus::BracketFailed
    );
}

#[test]
fn continuation_substeps_reject_forced_decay_low_kmin_and_zero_h2_sqrt_coupling() {
    // 1. Forced-decay ODE counterexample: P'(t) = 1 - P(t), P(0) = 0, h = 1 (m = 1).
    //    Exact P(1) = 1 - exp(-1) > 0.632 > 0.5, so P_cap = 1/2 MUST be refused.
    let rejected_sob = SobolevSubstepInput {
        grid_shift: 1,
        m_steps: 1,
        p_prev: 0,
        z_prev: 0,
        p_cap: 1, // P_cap = 1/2 < 1 - exp(-1)
        z_cap: 100,
        s_cap: 10,
        s_v: 0,
        damping_0: 2, // D = 1
        damping_2: 2,
        v2: 0,
        v3: 0,
        d0: 2, // F = 1
        d2: 0,
        c3_num: 0,
        c3_den: 1,
    };
    assert_eq!(
        check_sobolev_barrier_substep(&rejected_sob),
        HomStatus::BracketFailed
    );

    let safe_sob = SobolevSubstepInput {
        p_cap: 2, // P_cap = 1 >= 1 - exp(-1)
        s_cap: 15,
        ..rejected_sob
    };
    assert_eq!(check_sobolev_barrier_substep(&safe_sob), HomStatus::Ok);

    // 2. Non-Lipschitz zero-H^2-cap counterexample in Sobolev checker:
    //    P(t) = 1, Z(t) = t^2 satisfies Z' + Z <= 3 sqrt(P Z) on [0, 1] from Z(0) = 0,
    //    so z_prev = z_cap = s_cap = 0 with p_cap > 0 and v2 > 0 MUST be refused.
    let zero_z_active_sqrt = SobolevSubstepInput {
        grid_shift: 1,
        m_steps: 1,
        p_prev: 2,
        z_prev: 0,
        p_cap: 2, // P = 1
        z_cap: 0, // Z_cap = 0
        s_cap: 0,
        s_v: 0,
        damping_0: 2,
        damping_2: 2,
        v2: 2, // V_2 = 1 > 0 makes 3*V_2*sqrt(P*Z) active!
        v3: 0,
        d0: 0,
        d2: 0,
        c3_num: 0,
        c3_den: 1,
    };
    assert_eq!(
        check_sobolev_barrier_substep(&zero_z_active_sqrt),
        HomStatus::BracketFailed
    );
    // When v2 == 0, the square-root coupling vanishes identically and z_cap = 0 is sound.
    let zero_z_inactive = SobolevSubstepInput {
        v2: 0,
        ..zero_z_active_sqrt
    };
    assert_eq!(
        check_sobolev_barrier_substep(&zero_z_inactive),
        HomStatus::Ok
    );

    // 3. Forced-decay counterexample on EnergyEnstrophySubstepInput at |k_min|^2 = 1.
    let rejected_ee = EnergyEnstrophySubstepInput {
        grid_shift: 1,
        m_steps: 1,
        p_prev: 0,
        q_prev: 0,
        z_prev: 0,
        p_cap: 1, // P_cap = 1/2 < 1 - exp(-1)
        q_cap: 1,
        z_cap: 1,
        nu_scaled: 2, // nu = 1
        kmin_sq_num: 1,
        kmin_sq_den: 1,
        a_minus: 0,
        c1_strain: 0,
        s_v: 0,
        v2: 0,
        v3: 0,
        d0: 2, // F = 1
        d1: 0,
        d2: 0,
        c2_num: 1,
        c2_den: 10,
        c_sigma_num: 1,
        c_sigma_den: 10,
        i2_cap: 100,
    };
    assert_eq!(
        check_energy_enstrophy_substep(&rejected_ee),
        HomStatus::BracketFailed
    );
    let safe_ee = EnergyEnstrophySubstepInput {
        p_cap: 2, // P_cap = 1 >= 1 - exp(-1)
        ..rejected_ee
    };
    assert_eq!(check_energy_enstrophy_substep(&safe_ee), HomStatus::Ok);

    // 4. Low-frequency forced-shear counterexample: nu = 1, |k_min| = 1/2 (|k_min|^2 = 1/4),
    //    a(0) = A = 1, forcing F = A/2 = 1/2 -> a' = 1/2 - a/4 > 0 immediately exceeds A = 1.
    //    Must be refused at kmin_sq = 1/4, while equilibrium forcing F = A/4 = 1/4 passes.
    let low_k_forced_shear = EnergyEnstrophySubstepInput {
        grid_shift: 2, // scale 4
        m_steps: 1,
        p_prev: 4, // A = 1
        q_prev: 2, // |k| A = 1/2
        z_prev: 1, // |k|^2 A = 1/4
        p_cap: 4,
        q_cap: 2,
        z_cap: 1,
        nu_scaled: 4, // nu = 1
        kmin_sq_num: 1,
        kmin_sq_den: 4, // |k_min|^2 = 1/4
        a_minus: 0,
        c1_strain: 0,
        s_v: 0,
        v2: 0,
        v3: 0,
        d0: 2, // F = A/2 = 1/2 > nu * |k|^2 * A = 1/4 -> MUST REFUSE
        d1: 0,
        d2: 0,
        c2_num: 1,
        c2_den: 100,
        c_sigma_num: 1,
        c_sigma_den: 100,
        i2_cap: 1000,
    };
    assert_eq!(
        check_energy_enstrophy_substep(&low_k_forced_shear),
        HomStatus::BracketFailed
    );
    let low_k_equilibrium = EnergyEnstrophySubstepInput {
        d0: 1, // F = A/4 = 1/4 == nu * |k|^2 * A -> Nagumo equilibrium passes
        ..low_k_forced_shear
    };
    assert_eq!(
        check_energy_enstrophy_substep(&low_k_equilibrium),
        HomStatus::Ok
    );

    // Arithmetic-only boundary regressions for the fractional-gap damping credit in the
    // H^1 and H^2 balances individually (not physical PDE certificates: C_2 = C_sigma = 0
    // isolates the linear damping arithmetic). With grid_shift = 2 (scale 4), nu = 1,
    // |k_min|^2 = 1/4, and equal prev/cap = 4 (R = 1), exact damping credit is 1/4
    // (1 grid unit): d = 1 passes, d = 2 fails.
    let frac_h1_ok = EnergyEnstrophySubstepInput {
        grid_shift: 2,
        m_steps: 1,
        p_prev: 0,
        q_prev: 4,
        z_prev: 0,
        p_cap: 0,
        q_cap: 4,
        z_cap: 0,
        nu_scaled: 4,
        kmin_sq_num: 1,
        kmin_sq_den: 4,
        a_minus: 0,
        c1_strain: 0,
        s_v: 0,
        v2: 0,
        v3: 0,
        d0: 0,
        d1: 1,
        d2: 0,
        c2_num: 0,
        c2_den: 1,
        c_sigma_num: 0,
        c_sigma_den: 1,
        i2_cap: 1000,
    };
    assert_eq!(check_energy_enstrophy_substep(&frac_h1_ok), HomStatus::Ok);
    let frac_h1_fail = EnergyEnstrophySubstepInput {
        d1: 2,
        ..frac_h1_ok
    };
    assert_eq!(
        check_energy_enstrophy_substep(&frac_h1_fail),
        HomStatus::BracketFailed
    );

    let frac_h2_ok = EnergyEnstrophySubstepInput {
        q_prev: 0,
        q_cap: 0,
        z_prev: 4,
        z_cap: 4,
        d1: 0,
        d2: 1,
        ..frac_h1_ok
    };
    assert_eq!(check_energy_enstrophy_substep(&frac_h2_ok), HomStatus::Ok);
    let frac_h2_fail = EnergyEnstrophySubstepInput {
        d2: 2,
        ..frac_h2_ok
    };
    assert_eq!(
        check_energy_enstrophy_substep(&frac_h2_fail),
        HomStatus::BracketFailed
    );
    let bad_kmin_den = EnergyEnstrophySubstepInput {
        kmin_sq_den: 0,
        ..low_k_equilibrium
    };
    assert_eq!(
        check_energy_enstrophy_substep(&bad_kmin_den),
        HomStatus::InvalidScale
    );
}
