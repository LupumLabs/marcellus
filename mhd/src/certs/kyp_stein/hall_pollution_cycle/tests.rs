use proptest::prelude::*;

use super::{
    AnticommutingNoGainParams, Chordal3x3Params, CommutatorKypGainParams, CommutingDampingParams,
    CommutingDampingVerdict, FactorRescalingParams, HallPollutionKypCycleError,
    JacobiInfiniteRegime, JacobiPollutionParams, JacobiRealization, JordanAccretivityParams,
    JordanRegime, MAX_CHORDAL_PARAM, MAX_CYCLE_PHASES, PeriodicCycleParams, PeriodicPhaseSpec,
    SparseCancellation2x2Params, StreamingMemoryParams, StreamingRepresentation,
    TwoPlaneHallParams, audit_periodic_streaming_memory, classify_commuting_damping_stability,
    verify_anticommuting_kyp_no_gain, verify_chordal_sum_of_cliques_3x3,
    verify_commutator_kyp_gain, verify_factor_rescaling_conditioning,
    verify_generalized_jordan_accretivity, verify_jacobi_pontryagin_pollution,
    verify_periodic_cycle_product_law, verify_sparse_cancellation_2x2,
    verify_two_plane_hall_schur_witness,
};

fn zero_phase() -> PeriodicPhaseSpec {
    PeriodicPhaseSpec {
        r_num: 1,
        r_den: 1,
        x_num: 0,
        y_num: 0,
        rho_den: 1,
    }
}

#[test]
fn jacobi_pollution_and_phase_transition() {
    // flagship: r = 2, b = 1/4 under the zero-free odd-solution realization
    // -> [w,w]_Q = -11/12, c_Q = 11/13, m_3 = 4/5.
    let audit = verify_jacobi_pontryagin_pollution(JacobiPollutionParams {
        r_num: 2,
        r_den: 1,
        b_num: 1,
        b_den: 4,
        realization: JacobiRealization::ZeroFreeOddSolutionDomain,
    })
    .expect("Jacobi flagship must verify");
    assert_eq!(audit.m3_num, 4);
    assert_eq!(audit.m3_den, 5);
    assert!(audit.n3_nonreal_bracket_certified);
    match audit.infinite_regime {
        JacobiInfiniteRegime::RealSpectrumCoerciveComplement { c_q_num, c_q_den } => {
            assert_eq!(c_q_num * 13, c_q_den * 11);
        }
        other => panic!("expected coercive complement, got {other:?}"),
    }

    // Same (r = 2, b = 1/4) under the competing parity-preserving zero-mode realization:
    // J_e^{-1} e_0 is undefined, so infinite S has a nonreal eigenvalue despite b^2 < 1 - 1/r^2,
    // while the finite N = 3 root bracket holds independently of the infinite realization.
    let zero_mode = verify_jacobi_pontryagin_pollution(JacobiPollutionParams {
        r_num: 2,
        r_den: 1,
        b_num: 1,
        b_den: 4,
        realization: JacobiRealization::ZeroModeDomain,
    })
    .expect("zero-mode realization must verify");
    assert_eq!(
        zero_mode.infinite_regime,
        JacobiInfiniteRegime::NonrealZeroModeRealization
    );
    assert!(zero_mode.n3_nonreal_bracket_certified);

    // exact neutral-kernel transition: r = 5/3 => 1 - 1/r^2 = 16/25 => b = 4/5.
    let trans = verify_jacobi_pontryagin_pollution(JacobiPollutionParams {
        r_num: 5,
        r_den: 3,
        b_num: 4,
        b_den: 5,
        realization: JacobiRealization::ZeroFreeOddSolutionDomain,
    })
    .expect("exact transition point must verify");
    assert_eq!(
        trans.infinite_regime,
        JacobiInfiniteRegime::NeutralKernelTransition
    );
    assert!(trans.n3_nonreal_bracket_certified);

    // past transition: r = 5/3, b = 9/10 > 4/5.
    let past = verify_jacobi_pontryagin_pollution(JacobiPollutionParams {
        r_num: 5,
        r_den: 3,
        b_num: 9,
        b_den: 10,
        realization: JacobiRealization::ZeroFreeOddSolutionDomain,
    })
    .expect("past transition point must verify");
    assert_eq!(
        past.infinite_regime,
        JacobiInfiniteRegime::PastCoerciveTransition
    );
    assert!(past.n3_nonreal_bracket_certified);

    // Domain rejection: r <= 1 must fail.
    assert_eq!(
        verify_jacobi_pontryagin_pollution(JacobiPollutionParams {
            r_num: 3,
            r_den: 3,
            b_num: 1,
            b_den: 4,
            realization: JacobiRealization::ZeroFreeOddSolutionDomain,
        }),
        Err(HallPollutionKypCycleError::Domain)
    );
}

#[test]
fn commuting_damping_stability_window() {
    // Section 7 witness: S = [[5, 2], [-2, 0]], R = diag(1, 5), nu = 1/10 -> growing mode
    // (0 < nu^2 = 1/100 < 19/180).
    let growing = classify_commuting_damping_stability(CommutingDampingParams {
        a_num: 5,
        a_den: 1,
        d_num: 0,
        d_den: 1,
        b_num: 2,
        b_den: 1,
        r1_num: 1,
        r1_den: 1,
        r2_num: 5,
        r2_den: 1,
        nu_num: 1,
        nu_den: 10,
    })
    .expect("damping destabilization witness must classify");
    assert_eq!(growing, CommutingDampingVerdict::GrowingModeDestabilized);

    // Same R = diag(1, 5) at nu = 1/3 -> nu^2 = 1/9 = 20/180 > 19/180 -> restabilized!
    let restab = classify_commuting_damping_stability(CommutingDampingParams {
        a_num: 5,
        a_den: 1,
        d_num: 0,
        d_den: 1,
        b_num: 2,
        b_den: 1,
        r1_num: 1,
        r1_den: 1,
        r2_num: 5,
        r2_den: 1,
        nu_num: 1,
        nu_den: 3,
    })
    .expect("high damping restabilization must classify");
    assert_eq!(restab, CommutingDampingVerdict::HighDampingRestabilized);

    // exact window boundary: t^2 = 4, so R = diag(1, 4) is uniformly stable for ALL nu > 0!
    let boundary_stable = classify_commuting_damping_stability(CommutingDampingParams {
        a_num: 5,
        a_den: 1,
        d_num: 0,
        d_den: 1,
        b_num: 2,
        b_den: 1,
        r1_num: 1,
        r1_den: 1,
        r2_num: 4,
        r2_den: 1,
        nu_num: 1,
        nu_den: 1000,
    })
    .expect("window boundary R = diag(1, 4) must be uniformly stable");
    assert_eq!(
        boundary_stable,
        CommutingDampingVerdict::UniformlyStableAllNu
    );

    // dual tail: R = diag(5, 1) (r2/r1 = 1/5 < 1/4 = t^{-2}) ALSO destabilizes!
    let dual_tail = classify_commuting_damping_stability(CommutingDampingParams {
        a_num: 5,
        a_den: 1,
        d_num: 0,
        d_den: 1,
        b_num: 2,
        b_den: 1,
        r1_num: 5,
        r1_den: 1,
        r2_num: 1,
        r2_den: 1,
        nu_num: 1,
        nu_den: 10,
    })
    .expect("dual tail R = diag(5, 1) must destabilize");
    assert_eq!(dual_tail, CommutingDampingVerdict::GrowingModeDestabilized);

    // Exact critical damping boundary: a - d = 8, b = 3, r1 = 1, r2 = 9, nu = 3/5
    // (nu^2 r1 r2 (r1 + r2)^2 = 324 == b^2 (r1 + r2)^2 - (a - d)^2 r1 r2 = 900 - 576).
    let crit = classify_commuting_damping_stability(CommutingDampingParams {
        a_num: 8,
        a_den: 1,
        d_num: 0,
        d_den: 1,
        b_num: 3,
        b_den: 1,
        r1_num: 1,
        r1_den: 1,
        r2_num: 9,
        r2_den: 1,
        nu_num: 3,
        nu_den: 5,
    })
    .expect("exact critical damping boundary must classify");
    assert_eq!(crit, CommutingDampingVerdict::CriticalDampingBoundary);
}

#[test]
fn chordal_counterexample_and_sum_of_cliques_psd() {
    // Section 2.3 path counterexample: diag = 1, off = 9/10 -> clique dets = 19/100 > 0,
    // yet zero-fill det = -31/50 < 0 (scaled by 10^3 = 1000 -> -620).
    let path_base = Chordal3x3Params {
        d0: 10,
        d1: 10,
        d2: 10,
        e01: 9,
        e12: 9,
        den: 10,
        has_clique_witness: false,
        z_den: 1,
        z1_00: 0,
        z1_01: 0,
        z1_11: 0,
        z2_11: 0,
        z2_12: 0,
        z2_22: 0,
    };
    let path_trap =
        verify_chordal_sum_of_cliques_3x3(path_base).expect("path counterexample must audit");
    assert!(path_trap.naive_clique_minors_positive && !path_trap.full_zero_fill_spd);
    assert_eq!(path_trap.det_scaled_num, -620);
    assert!(!path_trap.sum_of_cliques_certified);

    // Valid sum-of-cliques PSD decomposition: diag = 2, off = 1 -> Z1 = [[2,1],[1,1]], Z2 = [[1,1],[1,2]].
    let valid_base = Chordal3x3Params {
        d0: 2,
        d1: 2,
        d2: 2,
        e01: 1,
        e12: 1,
        den: 1,
        has_clique_witness: true,
        z_den: 1,
        z1_00: 2,
        z1_01: 1,
        z1_11: 1,
        z2_11: 1,
        z2_12: 1,
        z2_22: 2,
    };
    let valid_soc =
        verify_chordal_sum_of_cliques_3x3(valid_base).expect("valid sum-of-cliques must verify");
    assert!(valid_soc.full_zero_fill_spd && valid_soc.sum_of_cliques_certified);
    assert_eq!(valid_soc.det_scaled_num, 4);

    // Forged clique witness failing the assembly identity (z1_11 + z2_11 != d1).
    assert_eq!(
        verify_chordal_sum_of_cliques_3x3(Chordal3x3Params {
            z1_11: 2,
            ..valid_base
        }),
        Err(HallPollutionKypCycleError::MarginFailed)
    );
    // Exactly assembling indefinite clique witness on the path trap: Z1 = [[10,9],[9,5]]/10,
    // Z2 = [[5,9],[9,10]]/10 satisfy assembly exactly but both det = 50 - 81 < 0 -> MarginFailed.
    assert_eq!(
        verify_chordal_sum_of_cliques_3x3(Chordal3x3Params {
            has_clique_witness: true,
            z_den: 10,
            z1_00: 10,
            z1_01: 9,
            z1_11: 5,
            z2_11: 5,
            z2_12: 9,
            z2_22: 10,
            ..path_base
        }),
        Err(HallPollutionKypCycleError::MarginFailed)
    );
    // Exactly assembling witness with negative clique diagonal (z2_11 = -1) must also fail PSD.
    assert_eq!(
        verify_chordal_sum_of_cliques_3x3(Chordal3x3Params {
            z1_11: 3,
            z2_11: -1,
            ..valid_base
        }),
        Err(HallPollutionKypCycleError::MarginFailed)
    );
}

#[test]
fn factor_rescaling_cancellation_jordan_and_hall_schur() {
    // Factor rescaling B = 10, C = -1/10: r = 100 cancels exactly, r = 17 fails since 17 < (3 - 2 sqrt 2)*100 ≈ 17.157.
    let exact = verify_factor_rescaling_conditioning(FactorRescalingParams {
        t_num: 10,
        t_den: 1,
        r_num: 100,
        r_den: 1,
    })
    .expect("exact cancellation must verify");
    assert!(exact.metric_admissible);
    assert!(exact.exact_cancellation);

    let too_small = verify_factor_rescaling_conditioning(FactorRescalingParams {
        t_num: 10,
        t_den: 1,
        r_num: 17,
        r_den: 1,
    })
    .expect("below conditioning floor must classify");
    assert!(!too_small.metric_admissible);

    // Prop. 2.1 sparse cancellation at G = [[9, 6], [6, 9]] (eigenvalues 3 and 15).
    let base_cancel = SparseCancellation2x2Params {
        a_num: 1,
        a_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        g00: 9,
        g01: 6,
        g11: 9,
        g_den: 1,
        g_lo_num: 3,
        g_lo_den: 1,
        g_hi_num: 15,
        g_hi_den: 1,
    };
    let cancel = verify_sparse_cancellation_2x2(base_cancel)
        .expect("G = [[9,6],[6,9]] sparse cancellation must certify");
    assert_eq!(cancel.g_det_scaled, 45);
    assert!(cancel.enclosure_and_cancellation_certified);
    // Boundary check at MAX_CHORDAL_PARAM and MAX_CHORDAL_PARAM + 1.
    assert!(
        verify_sparse_cancellation_2x2(SparseCancellation2x2Params {
            a_num: MAX_CHORDAL_PARAM,
            ..base_cancel
        })
        .is_ok()
    );
    assert_eq!(
        verify_sparse_cancellation_2x2(SparseCancellation2x2Params {
            a_num: MAX_CHORDAL_PARAM + 1,
            ..base_cancel
        }),
        Err(HallPollutionKypCycleError::Domain)
    );

    // unequal-dissipation Jordan threshold gamma_c = a * alpha.
    // a = 2, alpha = 3 -> gamma_c = 6: gamma = 6 is bounded, gamma = 7 is exponential!
    let bounded = verify_generalized_jordan_accretivity(JordanAccretivityParams {
        a_num: 2,
        a_den: 1,
        alpha_num: 3,
        alpha_den: 1,
        gamma_num: 6,
        gamma_den: 1,
        m: 12,
    })
    .expect("critical gamma = a*alpha must remain bounded");
    assert_eq!(bounded.regime, JordanRegime::DimensionIndependentBounded);
    assert_eq!(bounded.final_tridiagonal_minor, 25);

    let exp = verify_generalized_jordan_accretivity(JordanAccretivityParams {
        a_num: 2,
        a_den: 1,
        alpha_num: 3,
        alpha_den: 1,
        gamma_num: 7,
        gamma_den: 1,
        m: 12,
    })
    .expect("supercritical gamma > a*alpha must certify exponential rate");
    assert_eq!(
        exp.regime,
        JordanRegime::ExponentialRate {
            ratio_num: 7,
            ratio_den: 6
        }
    );
    assert_eq!(exp.final_tridiagonal_minor, 25);

    // Prop. 2.3 two-plane Hall Schur witness at n = 24, nu = 1 / 576, (q1, q2) = (6, 0) (Q = 36 >= 32).
    let hall = verify_two_plane_hall_schur_witness(TwoPlaneHallParams {
        n: 24,
        nu_num: 1,
        nu_den: 576,
        q1: 6,
        q2: 0,
    })
    .expect("n = 24 Hall Schur high mode must verify");
    assert_eq!(hall.q_sq, 36);
    // In [-12, 12), |q1| >= 6 gives {-12..-6} U {6..11} = 13 rows => 13 * 24 = 312 >= 288 = n^2/2.
    assert_eq!(hall.high_mode_count, 312);
    assert!(hall.in_certified_lower_band);
    assert!(hall.all_normal_damping_in_unit_two);
    assert_eq!(hall.lower_bound_times_64, 24 * 36);
    assert_eq!(hall.upper_bound_times_8, 24 * 45);
    // Large denominator resistivity (no undocumented 1e9 cap; exact u128 products).
    let tiny_nu = verify_two_plane_hall_schur_witness(TwoPlaneHallParams {
        n: 24,
        nu_num: 1,
        nu_den: 1_000_000_001,
        q1: 6,
        q2: 0,
    })
    .expect("large nu_den must verify without artificial cap");
    assert!(tiny_nu.in_certified_lower_band);
    assert_eq!(
        verify_two_plane_hall_schur_witness(TwoPlaneHallParams {
            n: 24,
            nu_num: 0,
            nu_den: 1,
            q1: 0,
            q2: 0,
        }),
        Err(HallPollutionKypCycleError::Domain)
    );
}

#[test]
fn commutator_kyp_gain_and_anticommuting_no_gain() {
    // exact enclosure at |omega| <= 1/100:
    //   10000/7501 <= t_op <= 7/5 < 576/407 <= t_sc.
    let base_kyp = CommutatorKypGainParams {
        scale: 100,
        alpha_num: 1,
        alpha_den: 1,
        kappa_sq_num: 1,
        kappa_sq_den: 1,
        c1_num: 200,
        c2_num: 50,
        omega_num: 1,
        ep: [[200, 1], [0, 50]],
        ed: [[0, 0], [0, -100]],
        t_op_hi_num: 140,
        w1: 247,
        w2: 160,
        t_sc_lo_num: 576,
        t_sc_lo_den: 407,
        has_operator_dual: true,
        v_num: [-5000, 0, -10000, -100, 7501, 0],
        v_den: 7501,
        t_op_lo_num: 10_000,
        t_op_lo_den: 7501,
    };
    let cycle_audit = verify_commutator_kyp_gain(base_kyp).expect("KYP enclosure must certify");
    assert!(cycle_audit.strict_improvement_certified);
    assert!(cycle_audit.operator_dual_certified);
    assert_eq!(cycle_audit.plus_minors, cycle_audit.minus_minors);
    // Exact minor 6 of (10000 * L) = 59391/1000000 * 10000^6 = 59391 * 10^18.
    assert_eq!(cycle_audit.plus_minors[0], 70_000);
    assert_eq!(cycle_audit.plus_minors[5], 59_391_000_000_000_000_000_000);

    // Independent dual lower-bound rejection checks (leaving endpoint Sylvester checks passing):
    let mut bad_scalar_dual = base_kyp;
    bad_scalar_dual.t_sc_lo_num = 577;
    assert_eq!(
        verify_commutator_kyp_gain(bad_scalar_dual),
        Err(HallPollutionKypCycleError::MarginFailed)
    );
    let mut bad_op_dual = base_kyp;
    bad_op_dual.t_op_lo_num = 10_001;
    assert_eq!(
        verify_commutator_kyp_gain(bad_op_dual),
        Err(HallPollutionKypCycleError::MarginFailed)
    );

    // 10x wider skew interval |omega| <= 1/10 STILL beats 7/5 < 576/407!
    let mut wide_kyp = base_kyp;
    wide_kyp.omega_num = 10;
    wide_kyp.has_operator_dual = false;
    let wide_commutator_kyp = verify_commutator_kyp_gain(wide_kyp)
        .expect("|omega| <= 1/10 must still beat 7/5 < 576/407");
    assert!(wide_commutator_kyp.strict_improvement_certified);
    assert!(wide_commutator_kyp.plus_minors[5] > 0);

    // Zero skew half-width [0, 0] must also verify on the same fixture without operator dual.
    let mut zero_kyp = wide_kyp;
    zero_kyp.omega_num = 0;
    let zero_skew = verify_commutator_kyp_gain(zero_kyp)
        .expect("zero skew half-width [0, 0] must certify strict improvement");
    assert!(zero_skew.strict_improvement_certified);
    assert!(!zero_skew.operator_dual_certified);
    assert_eq!(zero_skew.plus_minors, zero_skew.minus_minors);
    assert!(zero_skew.plus_minors[5] > 0);

    // Breakdown at t = 7/5 (exact cutoff omega^2 < 1331/112000, |omega| < 0.109013):
    // at omega = 13/100 (0.13), det_6 < 0 -> MarginFailed.
    let mut broken_kyp = wide_kyp;
    broken_kyp.omega_num = 13;
    assert_eq!(
        verify_commutator_kyp_gain(broken_kyp),
        Err(HallPollutionKypCycleError::MarginFailed)
    );

    // Asymmetric endpoint checks: each test passes one skew sign and fails the opposite sign,
    // ensuring the verifier independently enforces SPD at BOTH +omega and -omega.
    for (c2_num, omega_num) in [(54_u64, 12_u64), (47_u64, 10_u64)] {
        let mut asym = wide_kyp;
        asym.c2_num = c2_num;
        asym.omega_num = omega_num;
        assert_eq!(
            verify_commutator_kyp_gain(asym),
            Err(HallPollutionKypCycleError::MarginFailed)
        );
    }

    // anticommuting no-gain counterexample: Ep = diag(1, -1), Ed = [[0, 1], [1, 0]].
    let nogain = verify_anticommuting_kyp_no_gain(AnticommutingNoGainParams {
        ep: [[1, 0], [0, -1]],
        ed: [[0, 1], [1, 0]],
    })
    .expect("anticommuting witness must audit");
    assert!(nogain.j_intertwining_holds);
    assert!(nogain.channels_noncommuting);

    // Negative test: the strict-gain fixture channels fail J-intertwining while still auditing Ok.
    let strict_gain_channels = verify_anticommuting_kyp_no_gain(AnticommutingNoGainParams {
        ep: [[200, 1], [0, 50]],
        ed: [[0, 0], [0, -100]],
    })
    .expect("strict-gain channels must audit cleanly");
    assert!(!strict_gain_channels.j_intertwining_holds);
    assert!(strict_gain_channels.channels_noncommuting);
}

#[test]
fn cycle_product_and_streaming_memory() {
    // negative-correlation 2-phase witness: rho_0 = -1/3, rho_1 = 3/4, r_0 = r_1 = 1 -> product = 7/2 > 1.
    let mut phases = [zero_phase(); MAX_CYCLE_PHASES];
    phases[0] = PeriodicPhaseSpec {
        r_num: 1,
        r_den: 1,
        x_num: -1,
        y_num: 0,
        rho_den: 3,
    };
    phases[1] = PeriodicPhaseSpec {
        r_num: 1,
        r_den: 1,
        x_num: 3,
        y_num: 0,
        rho_den: 4,
    };
    let neg_corr = verify_periodic_cycle_product_law(PeriodicCycleParams {
        phase_count: 2,
        phases,
    })
    .expect("negative correlation pair must audit");
    assert!(neg_corr.cycle_law_satisfied);
    assert!(neg_corr.has_negative_correlation_phase);
    assert!(!neg_corr.has_imaginary_penalty);

    // 3-phase check: appending r_2 = 2, rho_2 = 0 flips 7/2 > 1 to 7/2 < 4 (false).
    phases[2] = PeriodicPhaseSpec {
        r_num: 2,
        r_den: 1,
        x_num: 0,
        y_num: 0,
        rho_den: 1,
    };
    let three_phase = verify_periodic_cycle_product_law(PeriodicCycleParams {
        phase_count: 3,
        phases,
    })
    .expect("3-phase cycle must audit");
    assert!(!three_phase.cycle_law_satisfied);

    // Exact equality (1 == 1) must return cycle_law_satisfied = false (strict inequality required).
    let eq_case = verify_periodic_cycle_product_law(PeriodicCycleParams {
        phase_count: 1,
        phases: [zero_phase(); MAX_CYCLE_PHASES],
    })
    .expect("equality case must audit");
    assert!(!eq_case.cycle_law_satisfied);

    // extreme negative compensation: delta = 1/100 -> rho_0 = -99/100, rho_1 = 199/200!
    phases[0] = PeriodicPhaseSpec {
        r_num: 1,
        r_den: 1,
        x_num: -99,
        y_num: 0,
        rho_den: 100,
    };
    phases[1] = PeriodicPhaseSpec {
        r_num: 1,
        r_den: 1,
        x_num: 199,
        y_num: 0,
        rho_den: 200,
    };
    let extreme = verify_periodic_cycle_product_law(PeriodicCycleParams {
        phase_count: 2,
        phases,
    })
    .expect("extreme negative compensation must audit");
    assert!(extreme.cycle_law_satisfied);
    assert!(extreme.has_negative_correlation_phase);

    // imaginary-correlation penalty: real rho = (0, 1/2) gives product 1 * 3 = 3 > 2,
    // while adding imaginary y_1 = 3/4 (|rho_1|^2 = 13/16 < 1) drops factor to (3/16)/(1/4) = 3/4 < 2!
    phases[0] = PeriodicPhaseSpec {
        r_num: 1,
        r_den: 1,
        x_num: 0,
        y_num: 0,
        rho_den: 1,
    };
    phases[1] = PeriodicPhaseSpec {
        r_num: 3,
        r_den: 2, // r_1^2 = 9/4 = 2.25 < 3
        x_num: 2,
        y_num: 0,
        rho_den: 4,
    };
    let real_ok = verify_periodic_cycle_product_law(PeriodicCycleParams {
        phase_count: 2,
        phases,
    })
    .expect("real pair must audit");
    assert!(real_ok.cycle_law_satisfied);

    phases[1].y_num = 3; // y_1 = 3/4 -> (1 - 13/16)/(1 - 1/2)^2 = 3/4 < 9/4!
    let imag_fail = verify_periodic_cycle_product_law(PeriodicCycleParams {
        phase_count: 2,
        phases,
    })
    .expect("complex penalized pair must audit");
    assert!(!imag_fail.cycle_law_satisfied);
    assert!(imag_fail.has_imaginary_penalty);

    // exact 1 GiB memory accounting at d = 8192, M = 64:
    let dense = audit_periodic_streaming_memory(StreamingMemoryParams {
        dim: 8192,
        phases: 64,
        reserve_bytes: 0,
        representation: StreamingRepresentation::SingleDenseHermitian,
    })
    .expect("dense audit must succeed");
    assert_eq!(dense.payload_bytes, 1_073_872_896);
    assert!(!dense.fits_under_one_gib);

    let alt = audit_periodic_streaming_memory(StreamingMemoryParams {
        dim: 8192,
        phases: 64,
        reserve_bytes: 16 * 1024 * 1024,
        representation: StreamingRepresentation::AlternatingTwoPhaseStream,
    })
    .expect("alternating stream audit must succeed");
    assert_eq!(alt.live_interval_scalars, 49_152);
    assert_eq!(alt.payload_bytes, 1_572_864);
    assert_eq!(alt.total_bytes_with_reserve, 18_350_080);
    assert!(alt.fits_under_one_gib);

    let stream = |dim, phases, reserve_bytes, representation| {
        audit_periodic_streaming_memory(StreamingMemoryParams {
            dim,
            phases,
            reserve_bytes,
            representation,
        })
        .expect("streaming audit must succeed")
    };
    let shared = stream(
        8192,
        64,
        0,
        StreamingRepresentation::SharedCorrelatedSinglePhase,
    );
    assert_eq!(shared.live_interval_scalars, 40_960);
    assert_eq!(shared.payload_bytes, 1_310_720);
    assert!(shared.payload_bytes < alt.payload_bytes && shared.fits_under_one_gib);

    // Exact strict 1 GiB boundary: 1_073_741_823 passes, 1_073_741_824 fails.
    let below_cap = stream(
        1,
        1,
        1_073_741_791,
        StreamingRepresentation::SingleDenseHermitian,
    );
    assert_eq!(below_cap.total_bytes_with_reserve, 1_073_741_823);
    assert!(below_cap.fits_under_one_gib);
    let at_cap = stream(
        1,
        1,
        1_073_741_792,
        StreamingRepresentation::SingleDenseHermitian,
    );
    assert_eq!(at_cap.total_bytes_with_reserve, 1_073_741_824);
    assert!(!at_cap.fits_under_one_gib);

    // Distinct 12- vs. 13-interval/pair streaming across the strict 1 GiB boundary:
    let alt_edge = stream(
        2,
        2,
        1_073_741_424,
        StreamingRepresentation::AlternatingTwoPhaseStream,
    );
    assert_eq!(alt_edge.total_bytes_with_reserve, 1_073_741_808);
    assert!(alt_edge.fits_under_one_gib);
    let corr_edge = stream(
        2,
        2,
        1_073_741_424,
        StreamingRepresentation::CorrelatedTwoPhaseStream,
    );
    assert_eq!(corr_edge.total_bytes_with_reserve, 1_073_741_840);
    assert!(!corr_edge.fits_under_one_gib);

    // 3-phase wraparound accounting: reloading phase-0 fits, retaining phase-0 in reserve exceeds 1 GiB.
    let reload_ok = stream(
        2,
        3,
        1_073_741_376,
        StreamingRepresentation::CorrelatedTwoPhaseStream,
    );
    assert!(reload_ok.fits_under_one_gib && reload_ok.total_bytes_with_reserve == 1_073_741_792);
    let retain_fail = stream(
        2,
        3,
        1_073_741_472,
        StreamingRepresentation::CorrelatedTwoPhaseStream,
    );
    assert!(
        !retain_fail.fits_under_one_gib && retain_fail.total_bytes_with_reserve == 1_073_741_888
    );
    let band_reload = stream(
        2,
        3,
        1_073_741_664,
        StreamingRepresentation::BandedTwoPhase { half_bandwidth: 0 },
    );
    assert!(
        band_reload.fits_under_one_gib && band_reload.total_bytes_with_reserve == 1_073_741_792
    );
    let band_retain = stream(
        2,
        3,
        1_073_741_728,
        StreamingRepresentation::BandedTwoPhase { half_bandwidth: 0 },
    );
    assert!(
        !band_retain.fits_under_one_gib && band_retain.total_bytes_with_reserve == 1_073_741_856
    );
}

proptest! {
    #[test]
    fn proptest_jacobi_n3_pollution_holds_for_all_r_gt_1_and_b_gt_0(
        r_den in 1_u64..=200,
        r_extra in 1_u64..=200,
        b_num in 1_u64..=200,
        b_den in 1_u64..=200,
    ) {
        let r_num = r_den + r_extra;
        let audit = verify_jacobi_pontryagin_pollution(JacobiPollutionParams {
            r_num,
            r_den,
            b_num,
            b_den,
            realization: JacobiRealization::ZeroFreeOddSolutionDomain,
        }).expect("all valid (r > 1, b > 0) must certify permanent N=3 nonreal pollution");
        prop_assert!(audit.n3_nonreal_bracket_certified);
        prop_assert!(audit.m3_num < audit.m3_den);
        // Verify m_3 = r^2 / (r^2 + 1) > 1 - 1 / r^2 = (r^2 - 1) / r^2:
        let r2 = (r_num as u128) * (r_num as u128);
        let d2 = (r_den as u128) * (r_den as u128);
        prop_assert!((audit.m3_num as u128) * r2 > (audit.m3_den as u128) * (r2 - d2));
    }

    #[test]
    fn proptest_extreme_negative_compensation_always_passes(
        delta_den in 2_u64..=500,
    ) {
        // delta = 1 / delta_den -> rho_0 = -1 + delta = -(delta_den - 1) / delta_den,
        // rho_1 = 1 - delta / 2 = (2 * delta_den - 1) / (2 * delta_den).
        let mut phases = [zero_phase(); MAX_CYCLE_PHASES];
        phases[0] = PeriodicPhaseSpec {
            r_num: 1,
            r_den: 1,
            x_num: -((delta_den - 1) as i64),
            y_num: 0,
            rho_den: delta_den,
        };
        phases[1] = PeriodicPhaseSpec {
            r_num: 1,
            r_den: 1,
            x_num: (2 * delta_den - 1) as i64,
            y_num: 0,
            rho_den: 2 * delta_den,
        };
        let audit = verify_periodic_cycle_product_law(PeriodicCycleParams {
            phase_count: 2,
            phases,
        }).expect("compensation pair must always be valid");
        prop_assert!(audit.cycle_law_satisfied);
        prop_assert!(audit.has_negative_correlation_phase);
    }

    #[test]
    fn proptest_jordan_regime_monotone_in_gamma(
        a_num in 1_u64..=50,
        a_den in 1_u64..=50,
        alpha_num in 1_u64..=50,
        alpha_den in 1_u64..=50,
        m in 2_u32..=16,
    ) {
        // Check subcritical (<), critical (==), and supercritical (>) around gamma_c = a * alpha.
        let prod_n = a_num * alpha_num;
        let prod_d = a_den * alpha_den;
        if prod_n <= 500 && prod_d <= 500 {
            let sub = verify_generalized_jordan_accretivity(JordanAccretivityParams {
                a_num, a_den, alpha_num, alpha_den, gamma_num: prod_n, gamma_den: 2 * prod_d, m,
            }).expect("strictly subcritical point must verify");
            prop_assert_eq!(sub.regime, JordanRegime::DimensionIndependentBounded);
            let crit = verify_generalized_jordan_accretivity(JordanAccretivityParams {
                a_num, a_den, alpha_num, alpha_den, gamma_num: prod_n, gamma_den: prod_d, m,
            }).expect("critical point must verify");
            prop_assert_eq!(crit.regime, JordanRegime::DimensionIndependentBounded);
            prop_assert_eq!(crit.final_tridiagonal_minor, (2 * m + 1) as u64);
            let sup = verify_generalized_jordan_accretivity(JordanAccretivityParams {
                a_num, a_den, alpha_num, alpha_den, gamma_num: prod_n + 1, gamma_den: prod_d, m,
            }).expect("strictly supercritical point must verify");
            let is_exp = matches!(sup.regime, JordanRegime::ExponentialRate { .. });
            prop_assert!(is_exp);
        }
    }
}
