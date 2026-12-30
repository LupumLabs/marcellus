use proptest::prelude::*;

use crate::certs::kyp_stein::critical_endpoint::{
    BranchedKypDualParams, CliqueSteinDampingParams, CriticalEndpointHallParams,
    CriticalEndpointKypSteinError, KypResidualBranch, MAX_CLIQUE_STEIN_PARAM,
    MAX_ENDPOINT_HALL_PARAM, MAX_KYP_DUAL_PARAM, verify_branched_kyp_dual_penalty,
    verify_clique_stein_and_rapid_damping, verify_critical_endpoint_riccati_and_hall,
};

#[test]
fn resolves_neg_semidef_counterexample_via_explicit_fast_branch() {
    // Negative-semidefinite counterexample: G = [[-1, 1], [1, -1]] <= 0 with R = 4.
    // On EntrywiseHalfOffDiagFallback, sharp positive-part penalty gives R * |g01| = 4 (vs naive L^1 = 16).
    // On ExplicitNegSemidefWitness, -G = [[1, -1], [-1, 1]] >= 0 yields EXACT penalty = 0!
    let base = BranchedKypDualParams {
        scale: 1,
        g00: -1,
        g01: 1,
        g10: 1,
        g11: -1,
        r_num: 4,
        r_den: 1,
        z_scalar_num: 3,
        z_scalar_den: 2,
        trace_cap_num: 2,
        trace_cap_den: 1,
        pen_budget_num: 0,
        pen_budget_den: 1,
        omega_num: 1,
        omega_den: 4,
        branch: KypResidualBranch::ExplicitNegSemidefWitness,
    };

    let fast = verify_branched_kyp_dual_penalty(base)
        .expect("explicit -G >= 0 branch must give zero penalty on G = [[-1,1],[1,-1]]");
    assert_eq!(
        fast.branch_used,
        KypResidualBranch::ExplicitNegSemidefWitness
    );
    assert_eq!(fast.penalty_num, 0);
    assert_eq!(fast.entrywise_l1_penalty_num, 16);
    assert!(fast.neg_g_is_psd);
    // At q = 1/4 < 1/2: t_hi(1/4) = 4 - (1/2)^2 / (9/8) = 4 - 2/9 = 34/9 = 68/18.
    assert!(fast.ray_strict_gain_regime);
    assert_eq!(fast.ray_t_hi_num * 9, 34 * fast.ray_t_hi_den);

    // Same G on EntrywiseHalfOffDiagFallback with pen_budget = 0 MUST fail (penalty is 4 > 0):
    let mut entrywise_zero = base;
    entrywise_zero.branch = KypResidualBranch::EntrywiseHalfOffDiagFallback;
    assert_eq!(
        verify_branched_kyp_dual_penalty(entrywise_zero),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );

    // With pen_budget = 4, EntrywiseHalfOffDiagFallback passes and strictly beats naive L^1 (4 < 16):
    let mut entrywise_ok = entrywise_zero;
    entrywise_ok.pen_budget_num = 4;
    let fallback = verify_branched_kyp_dual_penalty(entrywise_ok)
        .expect("sharp positive-part fallback must certify penalty 4");
    assert_eq!(fallback.penalty_num, 4);
    assert_eq!(fallback.penalty_den, 1);
    assert!(fallback.penalty_num < fallback.entrywise_l1_penalty_num);

    // At q = 1/2: canonical ray equality holds (ray_strict_gain_regime = false, t_hi = 4).
    let mut ray_eq = base;
    ray_eq.omega_num = 1;
    ray_eq.omega_den = 2;
    let audit_eq = verify_branched_kyp_dual_penalty(ray_eq).expect("ray boundary q = 1/2");
    assert!(!audit_eq.ray_strict_gain_regime);
    assert_eq!((audit_eq.ray_t_hi_num, audit_eq.ray_t_hi_den), (4, 1));
}

#[test]
fn enforces_track3a_z_scalar_and_symmetry_and_neg_semidef_witness_checks() {
    let base = BranchedKypDualParams {
        scale: 1,
        g00: -1,
        g01: 1,
        g10: 1,
        g11: -1,
        r_num: 4,
        r_den: 1,
        z_scalar_num: 5,
        z_scalar_den: 2,
        trace_cap_num: 2,
        trace_cap_den: 1,
        pen_budget_num: 0,
        pen_budget_den: 1,
        omega_num: 1,
        omega_den: 4,
        branch: KypResidualBranch::ExplicitNegSemidefWitness,
    };
    // z_scalar = 5/2 > trace_cap = 2 => MarginFailed (fixes track3a_check.cpp bug).
    assert_eq!(
        verify_branched_kyp_dual_penalty(base),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );

    // Asymmetric G => Domain.
    let mut asym = base;
    asym.z_scalar_num = 1;
    asym.g10 = -1;
    assert_eq!(
        verify_branched_kyp_dual_penalty(asym),
        Err(CriticalEndpointKypSteinError::Domain)
    );

    // Indefinite G = [[-1, 2], [2, -1]] on ExplicitNegSemidefWitness => MarginFailed,
    // and exact equality boundary z_scalar == trace_cap passes cleanly.
    let mut z_eq = base;
    z_eq.z_scalar_num = 4;
    z_eq.z_scalar_den = 2; // 4/2 == 2 == trace_cap
    assert!(verify_branched_kyp_dual_penalty(z_eq).is_ok());

    let mut indef = base;
    indef.z_scalar_num = 1;
    indef.g01 = 2;
    indef.g10 = 2;
    assert_eq!(
        verify_branched_kyp_dual_penalty(indef),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );

    // Positive diagonal entry G = [[1, 0], [0, -1]] on ExplicitNegSemidefWitness => MarginFailed,
    // while EntrywiseHalfOffDiagFallback yields exact penalty R * max(g00, 0) = 4.
    let mut pos_diag = base;
    pos_diag.z_scalar_num = 1;
    pos_diag.g00 = 1;
    pos_diag.g01 = 0;
    pos_diag.g10 = 0;
    assert_eq!(
        verify_branched_kyp_dual_penalty(pos_diag),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );
    pos_diag.branch = KypResidualBranch::EntrywiseHalfOffDiagFallback;
    pos_diag.pen_budget_num = 4;
    let pos_fb = verify_branched_kyp_dual_penalty(pos_diag)
        .expect("fallback must certify G = [[1, 0], [0, -1]] with penalty 4");
    assert!(!pos_fb.neg_g_is_psd);
    assert_eq!(pos_fb.penalty_num, 4);
}

#[test]
fn verifies_critical_endpoint_riccati_and_tangential_hall_inverse() {
    // 1. Exact benchmark at (2, 1/2, -2, 3): P = [[7/2, 1], [1, 2]] (scaled by 2: [[7, 2], [2, 4]]),
    //    eigenvalues {4, 3/2}, exact kappa(P) = 8/3 (yielding kappa(M_m) < 16/3).
    //    Treewidth-1 obstruction at K = 8: (64 + 1) / 16 = 65/16 = 4.0625.
    let bench = CriticalEndpointHallParams {
        m: 5,
        d_dim: 20, // exact boundary 4 * m == d_dim
        scale: 2,
        p00: 7,
        p01: 2,
        p10: 2,
        p11: 4,
        kappa_bound_num: 8,
        kappa_bound_den: 3,
        k_num: 8,
        k_den: 1,
        cond_num: 65,
        cond_den: 16,
        hall_den: 3,
        lam_num: 5,
        a_num: 4,
        c_num: -7,
    };
    let audit = verify_critical_endpoint_riccati_and_hall(bench)
        .expect("Riccati benchmark and tangential Hall must pass");
    assert_eq!(audit.riccati_det_scaled, 24);
    assert_eq!(audit.riccati_trace_scaled, 11);
    assert!(audit.kappa_p_bound_verified);
    assert!(audit.respects_treewidth1_obstruction);
    // hall_den^6 * lam * (lam^2 + a^2 * (a^2 + c^2)) at (5/3, 4/3, -7/3).
    assert_eq!(audit.hall_inverse_det_scaled, 18_975);
    assert!(audit.tangential_hall_block_diagonal_verified);

    // Tightening kappa_bound below exact 8/3 (e.g. 266/100) MUST fail:
    let mut too_tight = bench;
    too_tight.kappa_bound_num = 266;
    too_tight.kappa_bound_den = 100;
    assert_eq!(
        verify_critical_endpoint_riccati_and_hall(too_tight),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );

    // Conditioning claim below (K^2 + 1) / 16 (64/16 = 4 < 65/16) flags respects_treewidth1_obstruction = false:
    let mut bad_tw1 = bench;
    bad_tw1.cond_num = 4;
    bad_tw1.cond_den = 1;
    let tw1_audit = verify_critical_endpoint_riccati_and_hall(bad_tw1).expect("audit flags tw1");
    assert!(!tw1_audit.respects_treewidth1_obstruction);

    // 2. Double-tangency witness P_double = [[40, 4], [4, 4]] at (3, 1, -10, 12) (kappa ~= 11.355):
    let mut double_tan = bench;
    double_tan.scale = 1;
    double_tan.p00 = 40;
    double_tan.p01 = 4;
    double_tan.p10 = 4;
    double_tan.p11 = 4;
    double_tan.kappa_bound_num = 12;
    double_tan.kappa_bound_den = 1;
    let dt_audit = verify_critical_endpoint_riccati_and_hall(double_tan)
        .expect("P_double = [[40,4],[4,4]] must pass at kappa <= 12");
    assert_eq!(dt_audit.riccati_det_scaled, 144);

    // 3. Tight 4 * m <= d_dim guard (fixes track2_endpoint.cpp:50):
    //    d_dim = 19 satisfies old weak guard 4 * (5 - 1) = 16 < 19, yet MUST reject with Domain!
    let mut bad_dim = bench;
    bad_dim.d_dim = 19;
    assert_eq!(
        verify_critical_endpoint_riccati_and_hall(bad_dim),
        Err(CriticalEndpointKypSteinError::Domain)
    );

    // 4. Singular Riccati matrix det(P) = 4 * 4 - 4^2 = 0 MUST fail with MarginFailed.
    let mut sing_p = bench;
    sing_p.p00 = 4;
    sing_p.p01 = 4;
    sing_p.p10 = 4;
    sing_p.p11 = 4;
    assert_eq!(
        verify_critical_endpoint_riccati_and_hall(sing_p),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );
}

#[test]
fn verifies_non_dd_stein_and_period2_damping_and_fixes_fixed_verify_bugs() {
    // Non-DD strictly SPD 3 x 3 Stein witness (scaled by 10):
    // R = [[20, 11, 11], [11, 20, 2], [11, 2, 20]] / 10 -> row 0 Gershgorin margin = 20 - 11 - 11 = -2 < 0!
    // Minors: det1 = 20, det2 = 400 - 121 = 279, det3 = 20*(396) - 11*(220-22) + 11*(22-220) = 7920 - 4356 = 3564 > 0!
    let witness = CliqueSteinDampingParams {
        scale: 10,
        r_mat: [[20, 11, 11], [11, 20, 2], [11, 2, 20]],
        nu0_num: 1,
        nu0_den: 2,
        kmin_sq_num: 4,
        kmin_sq_den: 1,
        h_num: 1,
        h_den: 2, // nu0 * |k_min|^2 * h = 1/2 * 4 * 1/2 = 1 >= 1
        clique_w: [1, 2, 3, 5],
        clique_x: [7, -4, 9, -2],
        step_den: 100,
        a_step: 1,
        b_step: 2,
        x_num: 150, // x = 3/2 in [1/2, 4]
        m_even_num: 6869,
        m_even_den: 10_000, // alpha = 3 even N=8: 0.6869 < 0.71
        m_odd_num: 7881,
        m_odd_den: 10_000, // alpha = 3 odd N=9: 0.7881 > 0.74
    };
    let audit = verify_clique_stein_and_rapid_damping(witness)
        .expect("non-DD SPD Stein + period-2 damping witness must pass");
    assert_eq!(audit.stein_minors_scaled, [20, 279, 3564]);
    assert_eq!(audit.row0_gershgorin_margin_scaled, -2);
    assert!(audit.non_dd_spd_witness);
    assert!(audit.clique_cauchy_schwarz_verified);
    assert!(audit.two_step_contraction_verified);
    assert!(audit.period2_separation_verified);

    // Fix 1 of fixed_verify.cpp: asymmetric r_mat => Domain.
    let mut asym = witness;
    asym.r_mat[0][2] = 10;
    assert_eq!(
        verify_clique_stein_and_rapid_damping(asym),
        Err(CriticalEndpointKypSteinError::Domain)
    );

    // Fix 2 of fixed_verify.cpp: nu_0 * |k_min|^2 * h < 1 => MarginFailed.
    let mut low_nu = witness;
    low_nu.h_den = 3; // 1/2 * 4 * 1/3 = 2/3 < 1
    assert_eq!(
        verify_clique_stein_and_rapid_damping(low_nu),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );

    // Indefinite 3 x 3 matrix => MarginFailed, and singular det3 == 0 (det1 = 2, det2 = 3, det3 = 0)
    // MUST also reject with MarginFailed (guarding strict det3 > 0).
    let mut non_spd = witness;
    non_spd.r_mat[0][1] = 15;
    non_spd.r_mat[1][0] = 15;
    non_spd.r_mat[0][2] = 15;
    non_spd.r_mat[2][0] = 15;
    assert_eq!(
        verify_clique_stein_and_rapid_damping(non_spd),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );
    let mut sing_det3 = witness;
    sing_det3.r_mat = [[2, 1, 2], [1, 2, 1], [2, 1, 2]];
    assert_eq!(
        verify_clique_stein_and_rapid_damping(sing_det3),
        Err(CriticalEndpointKypSteinError::MarginFailed)
    );

    // Exact strict-threshold boundaries: row0 Gershgorin margin == 0 -> non_dd_spd_witness = false,
    // and m_even = 71/100 or m_odd = 74/100 -> period2_separation_verified = false.
    let mut dd_eq = witness;
    dd_eq.r_mat = [[22, 11, 11], [11, 22, 2], [11, 2, 22]];
    dd_eq.m_even_num = 71;
    dd_eq.m_even_den = 100;
    let dd_audit = verify_clique_stein_and_rapid_damping(dd_eq).expect("DD SPD witness must pass");
    assert_eq!(dd_audit.row0_gershgorin_margin_scaled, 0);
    assert!(!dd_audit.non_dd_spd_witness);
    assert!(!dd_audit.period2_separation_verified);

    let mut odd_eq = witness;
    odd_eq.m_odd_num = 74;
    odd_eq.m_odd_den = 100;
    let odd_audit =
        verify_clique_stein_and_rapid_damping(odd_eq).expect("exact odd boundary audits");
    assert!(!odd_audit.period2_separation_verified);
}

proptest! {
    #[test]
    fn prop_sharp_fallback_never_exceeds_entrywise_l1_and_matches_exact_bound(
        g00 in -1_000_i64..=1_000,
        g01 in -1_000_i64..=1_000,
        g11 in -1_000_i64..=1_000,
        r_num in 1_u64..=100,
        omega_num in 0_u64..=100,
        omega_den in 1_u64..=100,
    ) {
        let audit = verify_branched_kyp_dual_penalty(BranchedKypDualParams {
            scale: 1,
            g00,
            g01,
            g10: g01,
            g11,
            r_num,
            r_den: 1,
            z_scalar_num: 1,
            z_scalar_den: 1,
            trace_cap_num: 10,
            trace_cap_den: 1,
            pen_budget_num: MAX_KYP_DUAL_PARAM,
            pen_budget_den: 1,
            omega_num,
            omega_den,
            branch: KypResidualBranch::EntrywiseHalfOffDiagFallback,
        });
        if let Ok(a) = audit {
            prop_assert!(a.penalty_num <= a.entrywise_l1_penalty_num);
            prop_assert_eq!(a.ray_strict_gain_regime, 2 * omega_num < omega_den);
            if a.ray_strict_gain_regime {
                prop_assert!(a.ray_t_hi_num < 4 * a.ray_t_hi_den);
            } else {
                prop_assert_eq!((a.ray_t_hi_num, a.ray_t_hi_den), (4, 1));
            }
        }
    }

    #[test]
    fn prop_tangential_hall_inverse_and_parity_hold_for_all_valid_triples(
        lam_num in 1_u64..=500,
        a_num in -500_i64..=500,
        c_num in -500_i64..=500,
        hall_den in 1_u64..=500,
    ) {
        let audit = verify_critical_endpoint_riccati_and_hall(CriticalEndpointHallParams {
            m: 2,
            d_dim: 8,
            scale: 2,
            p00: 7,
            p01: 2,
            p10: 2,
            p11: 4,
            kappa_bound_num: 8,
            kappa_bound_den: 3,
            k_num: 4,
            k_den: 1,
            cond_num: 2,
            cond_den: 1,
            hall_den,
            lam_num,
            a_num,
            c_num,
        })
        .expect("exact 3x3 Hall inverse and c <-> -c cancellation hold algebraically for all valid triples");
        prop_assert!(audit.tangential_hall_block_diagonal_verified);
        prop_assert!(audit.hall_inverse_det_scaled > 0);
    }

    #[test]
    fn prop_clique_cauchy_schwarz_and_two_step_contraction_always_hold(
        w0 in 1_u64..=50,
        w1 in 1_u64..=50,
        w2 in 1_u64..=50,
        w3 in 1_u64..=50,
        x0 in -1_000_i64..=1_000,
        x1 in -1_000_i64..=1_000,
        x2 in -1_000_i64..=1_000,
        x3 in -1_000_i64..=1_000,
        a_step in 0_u64..=200,
        b_step in 0_u64..=200,
        x_num in 50_u64..=400,
    ) {
        let audit = verify_clique_stein_and_rapid_damping(CliqueSteinDampingParams {
            scale: 10,
            r_mat: [[20, 11, 11], [11, 20, 2], [11, 2, 20]],
            nu0_num: 1,
            nu0_den: 1,
            kmin_sq_num: 1,
            kmin_sq_den: 1,
            h_num: 1,
            h_den: 1,
            clique_w: [w0, w1, w2, w3],
            clique_x: [x0, x1, x2, x3],
            step_den: 100,
            a_step,
            b_step,
            x_num,
            m_even_num: 70,
            m_even_den: 100,
            m_odd_num: 75,
            m_odd_den: 100,
        })
        .expect("Cauchy-Schwarz and x - a x (4b + x) <= F(a,b,x) <= x + 4b hold universally on x in [1/2, 4]");
        prop_assert!(audit.clique_cauchy_schwarz_verified);
        prop_assert!(audit.two_step_contraction_verified);
    }
}

#[test]
fn rejects_domain_cap_exceedances_across_all_three_kernels() {
    assert_eq!(
        verify_branched_kyp_dual_penalty(BranchedKypDualParams {
            scale: MAX_KYP_DUAL_PARAM + 1,
            g00: 0,
            g01: 0,
            g10: 0,
            g11: 0,
            r_num: 1,
            r_den: 1,
            z_scalar_num: 1,
            z_scalar_den: 1,
            trace_cap_num: 1,
            trace_cap_den: 1,
            pen_budget_num: 0,
            pen_budget_den: 1,
            omega_num: 0,
            omega_den: 1,
            branch: KypResidualBranch::ExplicitNegSemidefWitness,
        }),
        Err(CriticalEndpointKypSteinError::Domain)
    );
    assert_eq!(
        verify_critical_endpoint_riccati_and_hall(CriticalEndpointHallParams {
            m: MAX_ENDPOINT_HALL_PARAM + 1,
            d_dim: 400_000,
            scale: 1,
            p00: 1,
            p01: 0,
            p10: 0,
            p11: 1,
            kappa_bound_num: 1,
            kappa_bound_den: 1,
            k_num: 1,
            k_den: 1,
            cond_num: 1,
            cond_den: 1,
            hall_den: 1,
            lam_num: 1,
            a_num: 0,
            c_num: 0,
        }),
        Err(CriticalEndpointKypSteinError::Domain)
    );
    assert_eq!(
        verify_clique_stein_and_rapid_damping(CliqueSteinDampingParams {
            scale: MAX_CLIQUE_STEIN_PARAM + 1,
            r_mat: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
            nu0_num: 1,
            nu0_den: 1,
            kmin_sq_num: 1,
            kmin_sq_den: 1,
            h_num: 1,
            h_den: 1,
            clique_w: [1, 1, 1, 1],
            clique_x: [0, 0, 0, 0],
            step_den: 1,
            a_step: 0,
            b_step: 0,
            x_num: 1,
            m_even_num: 0,
            m_even_den: 1,
            m_odd_num: 1,
            m_odd_den: 1,
        }),
        Err(CriticalEndpointKypSteinError::Domain)
    );
}
