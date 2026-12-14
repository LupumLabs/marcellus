use super::*;
use proptest::prelude::*;

#[test]
fn pontryagin_raw_kernel_and_lattice_counts() {
    // exact raw-kernel counterexample: Q = diag(1, -1), S = [[0, 1], [-1, 0]],
    // d_+ = d_- = 0 yet lambda = +-i attains exact |b| = 1 radius.
    assert_eq!(
        verify_pontryagin_raw_kernel_band(PontryaginRawKernelParams {
            a_num: 0,
            a_den: 1,
            d_num: 0,
            d_den: 1,
            b_num: 1,
            b_den: 1,
        }),
        Ok(PontryaginBandVerdict::StrictNonRealPair {
            attains_b_radius: true,
        })
    );

    // diagonal-splitting counterexample: a = 3, d = 1, b = 2 has lambda = 2 +- i*sqrt(3),
    // strictly inside radius |b| = 2 yet still non-real despite a != d.
    assert_eq!(
        verify_pontryagin_raw_kernel_band(PontryaginRawKernelParams {
            a_num: 3,
            a_den: 1,
            d_num: 1,
            d_den: 1,
            b_num: 2,
            b_den: 1,
        }),
        Ok(PontryaginBandVerdict::StrictNonRealPair {
            attains_b_radius: false,
        })
    );

    // Exact boundary |a - d| = 2|b| -> repeated real root; |a - d| > 2|b| -> distinct real roots.
    assert_eq!(
        verify_pontryagin_raw_kernel_band(PontryaginRawKernelParams {
            a_num: 5,
            a_den: 1,
            d_num: 1,
            d_den: 1,
            b_num: 2,
            b_den: 1,
        }),
        Ok(PontryaginBandVerdict::RealRepeated)
    );
    assert_eq!(
        verify_pontryagin_raw_kernel_band(PontryaginRawKernelParams {
            a_num: 6,
            a_den: 1,
            d_num: 1,
            d_den: 1,
            b_num: 2,
            b_den: 1,
        }),
        Ok(PontryaginBandVerdict::RealDistinct)
    );

    // lattice negative-index counts: |kappa| = 1 -> 0 (positive Q on E_1^perp);
    // |kappa| = 2 -> 6 + 12 + 8 = 26.
    assert_eq!(count_negative_helicity_lattice_modes(1), Ok(0));
    assert_eq!(count_negative_helicity_lattice_modes(4), Ok(26));
    assert_eq!(
        count_negative_helicity_lattice_modes(0),
        Err(NoncommutingKypStorageError::Domain)
    );
    assert_eq!(
        count_negative_helicity_lattice_modes(MAX_KAPPA_SQ_MAX + 1),
        Err(NoncommutingKypStorageError::Domain)
    );
}

#[test]
fn parabolic_threshold_rotated_spd_iff_and_bipartite_cycles() {
    // Hurwitz-BC counterexample: a = alpha = 1, z = -1 + 3i has Re(z) = -1 < 0 yet
    // y^2 = 9 > 8 = 4(1 - (-1)), so no block-SPD metric exists.
    assert_eq!(
        classify_parabolic_block_spd_threshold(ParabolicMetricParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            x_num: -1,
            x_den: 1,
            y_num: 3,
            y_den: 1,
        }),
        Ok(ParabolicMetricVerdict::InfeasibleOutsideParabola {
            hurwitz_real_part_negative: true,
        })
    );

    // Exact parabola boundary: z = -1 + 2*sqrt(2) is irrational; rational boundary z = 0 + 2i
    // gives y^2 = 4 == 4 * 1 * (1 - 0).
    assert_eq!(
        classify_parabolic_block_spd_threshold(ParabolicMetricParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            x_num: 0,
            x_den: 1,
            y_num: 2,
            y_den: 1,
        }),
        Ok(ParabolicMetricVerdict::OnParabolaBoundary)
    );
    // Just inside: z = -1 + 2i has y^2 = 4 < 8.
    assert_eq!(
        classify_parabolic_block_spd_threshold(ParabolicMetricParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            x_num: -1,
            x_den: 1,
            y_num: 2,
            y_den: 1,
        }),
        Ok(ParabolicMetricVerdict::InsideParabola)
    );
    // M3 non-normal witness: z = mu^2 = (4/3 + 5i/3)^2 = -1 + (40/9)i (Re < 0, outside).
    assert_eq!(
        classify_parabolic_block_spd_threshold(ParabolicMetricParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            x_num: -1,
            x_den: 1,
            y_num: 40,
            y_den: 9,
        }),
        Ok(ParabolicMetricVerdict::InfeasibleOutsideParabola {
            hurwitz_real_part_negative: true,
        })
    );
    // Vertex boundary z = 1 + 0i (x = a*alpha, y = 0) vs z = 1 + i (outside).
    assert_eq!(
        classify_parabolic_block_spd_threshold(ParabolicMetricParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            x_num: 1,
            x_den: 1,
            y_num: 0,
            y_den: 1,
        }),
        Ok(ParabolicMetricVerdict::OnParabolaBoundary)
    );
    assert_eq!(
        classify_parabolic_block_spd_threshold(ParabolicMetricParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            x_num: 1,
            x_den: 1,
            y_num: 1,
            y_den: 1,
        }),
        Ok(ParabolicMetricVerdict::InfeasibleOutsideParabola {
            hurwitz_real_part_negative: false,
        })
    );

    // exact c^2 < 4 a alpha d iff at a = alpha = 1, d = 9:
    // c = 8 -> impossible; c = 6 -> exact boundary; c = 5 -> diagonal feasible!
    assert_eq!(
        audit_rotated_spd_diagonal_iff(RotatedSpdDiagonalParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            d_num: 9,
            d_den: 1,
            c_num: 8,
            c_den: 1,
        }),
        Ok(
            RotatedSpdDiagonalVerdict::DiagonalImpossibilityByRank2FarkasDual {
                exact_boundary: false,
            }
        )
    );
    assert_eq!(
        audit_rotated_spd_diagonal_iff(RotatedSpdDiagonalParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            d_num: 9,
            d_den: 1,
            c_num: 6,
            c_den: 1,
        }),
        Ok(
            RotatedSpdDiagonalVerdict::DiagonalImpossibilityByRank2FarkasDual {
                exact_boundary: true,
            }
        )
    );
    assert_eq!(
        audit_rotated_spd_diagonal_iff(RotatedSpdDiagonalParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            d_num: 9,
            d_den: 1,
            c_num: 5,
            c_den: 1,
        }),
        Ok(RotatedSpdDiagonalVerdict::DiagonalFeasibleByUniformWeight)
    );
    // Reject non-SPD G (|c| >= d).
    assert_eq!(
        audit_rotated_spd_diagonal_iff(RotatedSpdDiagonalParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            d_num: 9,
            d_den: 1,
            c_num: 9,
            c_den: 1,
        }),
        Err(NoncommutingKypStorageError::Domain)
    );

    // Bipartite diagonal-cancellation cycle consistency and spread floor.
    let ok_cycle = verify_bipartite_diagonal_cancellation_cycle(BipartiteCycleParams {
        nums: [4, 2, 1, 1],
        dens: [1, 1, 2, 4],
    })
    .expect("valid cycle");
    assert!(ok_cycle.cycle_consistent);
    assert_eq!((ok_cycle.max_spread_num, ok_cycle.max_spread_den), (4, 1));

    let bad_cycle = verify_bipartite_diagonal_cancellation_cycle(BipartiteCycleParams {
        nums: [4, 2, 1, 1],
        dens: [1, 1, 1, 4],
    })
    .expect("valid params");
    assert!(!bad_cycle.cycle_consistent);
    assert_eq!((bad_cycle.max_spread_num, bad_cycle.max_spread_den), (4, 1));
}

#[test]
fn noncommuting_kyp_and_operator_weight_commutator() {
    // exact noncommuting matrix-channel witness:
    // alpha = kappa = 1, E_p = [[1, 1/2], [0, 0]], E_d = [[0, -1/2], [1, 0]],
    // unique global optimum t* = 2 at c* = 1 with z = (1, 0), [A, B] != 0.
    let exact = verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
        alpha_num: 1,
        alpha_den: 1,
        kappa_num: 1,
        kappa_den: 1,
        e_scale: 2,
        e_p: [2, 1, 0, 0],
        e_d: [0, -1, 2, 0],
        c_num: 1,
        c_den: 1,
        t_lo_num: 2,
        t_lo_den: 1,
        t_hi_num: 2,
        t_hi_den: 1,
        z: [1, 0],
    })
    .expect("exact optimum 2 certified");
    assert!(exact.noncommuting);
    assert!(exact.vertex_inside_interval);
    assert!(exact.exact_optimum_attained);

    // Fractional-denominator rescaling regression test (s = 3/2):
    // alpha = 2/3, kappa = 3/2, c_rat = 3/2, E_p = [[1, 1/2], [0, 0]], E_d = [[0, -3/4], [3/2, 0]]
    // scales both N_E and Delta by 9/4, so exact optimum t* = 2 must still verify (and 201/100 reject).
    let frac_exact = verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
        alpha_num: 2,
        alpha_den: 3,
        kappa_num: 3,
        kappa_den: 2,
        e_scale: 4,
        e_p: [4, 2, 0, 0],
        e_d: [0, -3, 6, 0],
        c_num: 3,
        c_den: 2,
        t_lo_num: 2,
        t_lo_den: 1,
        t_hi_num: 2,
        t_hi_den: 1,
        z: [1, 0],
    })
    .expect("fractional-denominator exact optimum 2 certified");
    assert!(frac_exact.noncommuting);
    assert!(frac_exact.vertex_inside_interval);
    assert!(frac_exact.exact_optimum_attained);
    assert_eq!(
        verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
            alpha_num: 2,
            alpha_den: 3,
            kappa_num: 3,
            kappa_den: 2,
            e_scale: 4,
            e_p: [4, 2, 0, 0],
            e_d: [0, -3, 6, 0],
            c_num: 3,
            c_den: 2,
            t_lo_num: 201,
            t_lo_den: 100,
            t_hi_num: 210,
            t_hi_den: 100,
            z: [1, 0],
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );
    assert_eq!(
        verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
            alpha_num: 2,
            alpha_den: 3,
            kappa_num: 3,
            kappa_den: 2,
            e_scale: 4,
            e_p: [4, 2, 0, 0],
            e_d: [0, -3, 6, 0],
            c_num: 3,
            c_den: 2,
            t_lo_num: 190,
            t_lo_den: 100,
            t_hi_num: 199,
            t_hi_den: 100,
            z: [1, 0],
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );

    // Orthogonally rotated exact witness (Pythagorean rotation R = (1/5)[[3, 4], [-4, 3]]):
    // e_scale = 10, e_p = [2, 11, 0, 0], e_d = [4, -3, 6, 8], z = [3, 4] has nonzero off-diagonal
    // terms in both the rank-1 lower bound and upper 2 x 2 residual.
    let rot_exact = verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
        alpha_num: 1,
        alpha_den: 1,
        kappa_num: 1,
        kappa_den: 1,
        e_scale: 10,
        e_p: [2, 11, 0, 0],
        e_d: [4, -3, 6, 8],
        c_num: 1,
        c_den: 1,
        t_lo_num: 2,
        t_lo_den: 1,
        t_hi_num: 2,
        t_hi_den: 1,
        z: [3, 4],
    })
    .expect("rotated exact optimum 2 certified");
    assert!(rot_exact.noncommuting);
    assert!(rot_exact.vertex_inside_interval);
    assert!(rot_exact.exact_optimum_attained);
    // Flipping z to [3, -4] negates the 2 z_0 z_1 mixed terms and must reject the lower bound.
    assert_eq!(
        verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            e_scale: 10,
            e_p: [2, 11, 0, 0],
            e_d: [4, -3, 6, 8],
            c_num: 1,
            c_den: 1,
            t_lo_num: 2,
            t_lo_den: 1,
            t_hi_num: 2,
            t_hi_den: 1,
            z: [3, -4],
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );
    // Bracket [19/10, 199/100] leaves both residual diagonals strictly positive yet violates
    // 2 x 2 PSD via the off-diagonal determinant check.
    assert_eq!(
        verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            e_scale: 10,
            e_p: [2, 11, 0, 0],
            e_d: [4, -3, 6, 8],
            c_num: 1,
            c_den: 1,
            t_lo_num: 19,
            t_lo_den: 10,
            t_hi_num: 199,
            t_hi_den: 100,
            z: [3, 4],
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );

    // Boundary-attained vertex_inside_interval == false branch:
    // alpha = kappa = 1, E_p = 0, E_d = I_2 => N_E(c) = (4c - 1) I_2, minimum 4/3 at c = 1/2.
    // At t_lo = 1, vertex c_v = 2 - 4/(2*1) = 0 lies outside (c_-, c_+), so endpoint
    // nonnegativity alone certifies t_lo <= t_* <= 4/3 without invoking the discriminant gate.
    let outside_vertex = verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
        alpha_num: 1,
        alpha_den: 1,
        kappa_num: 1,
        kappa_den: 1,
        e_scale: 1,
        e_p: [0, 0, 0, 0],
        e_d: [1, 0, 0, 1],
        c_num: 1,
        c_den: 2,
        t_lo_num: 1,
        t_lo_den: 1,
        t_hi_num: 4,
        t_hi_den: 3,
        z: [1, 0],
    })
    .expect("outside-vertex lower bracket certified");
    assert!(!outside_vertex.noncommuting);
    assert!(!outside_vertex.vertex_inside_interval);
    assert!(!outside_vertex.exact_optimum_attained);

    // Reject an overstated lower bound t_lo = 201/100 > 2.
    assert_eq!(
        verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            e_scale: 2,
            e_p: [2, 1, 0, 0],
            e_d: [0, -1, 2, 0],
            c_num: 1,
            c_den: 1,
            t_lo_num: 201,
            t_lo_den: 100,
            t_hi_num: 210,
            t_hi_den: 100,
            z: [1, 0],
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );

    // Reject an understated upper bound t_hi = 199/100 < 2.
    assert_eq!(
        verify_noncommuting_kyp_rank1_bracket(NoncommutingKypParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            e_scale: 2,
            e_p: [2, 1, 0, 0],
            e_d: [0, -1, 2, 0],
            c_num: 1,
            c_den: 1,
            t_lo_num: 190,
            t_lo_den: 100,
            t_hi_num: 199,
            t_hi_den: 100,
            z: [1, 0],
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );

    // & operator-weight skew-commutator breakdown threshold:
    // alpha = kappa = 1, C = diag(2, 1/2) => exact threshold |omega| = 1/2.
    assert_eq!(
        classify_operator_weight_kyp_commutator(OperatorWeightKypParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            c1_num: 2,
            c1_den: 1,
            c2_num: 1,
            c2_den: 2,
            omega_num: 49,
            omega_den: 100,
        }),
        Ok(OperatorWeightKypVerdict::SpdAdmissible)
    );
    assert_eq!(
        classify_operator_weight_kyp_commutator(OperatorWeightKypParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            c1_num: 2,
            c1_den: 1,
            c2_num: 1,
            c2_den: 2,
            omega_num: 1,
            omega_den: 2,
        }),
        Ok(OperatorWeightKypVerdict::SingularBoundary)
    );
    assert_eq!(
        classify_operator_weight_kyp_commutator(OperatorWeightKypParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            c1_num: 2,
            c1_den: 1,
            c2_num: 1,
            c2_den: 2,
            omega_num: -51,
            omega_den: 100,
        }),
        Ok(OperatorWeightKypVerdict::IndefiniteBreakdown)
    );
}

#[test]
fn periodic_stein_correlation_floor_and_memory_budgets() {
    // (PS4): constant-phase T_unit = [[1/2, 1/2], [-1/2, -1/2]],
    // P = [[3/2, 1/2], [1/2, 3/2]], exact residual I (eps = 1 => non-strict equality, eps = 15/16 => strict).
    let unit_exact = verify_periodic_stein_two_phase(PeriodicSteinParams {
        t_scale: 2,
        t0: [1, 1, -1, -1],
        t1: [1, 1, -1, -1],
        p_scale: 2,
        p0_sym: [3, 1, 3],
        p1_sym: [3, 1, 3],
        eps_num: 1,
        eps_den: 1,
    })
    .expect("T_unit exact residual I passes eps = 1");
    assert!(!unit_exact.strict_margin_both_phases);

    // genuinely varying 2-phase cycle:
    // T_0 = [[0, 2], [0, 0]], T_1 = [[0, 0], [1/4, 0]],
    // P_0 = diag(1, 25/4), P_1 = diag(85/64, 1), eps = 7/8 < 15/16 => strict margin!
    let two_phase = verify_periodic_stein_two_phase(PeriodicSteinParams {
        t_scale: 4,
        t0: [0, 8, 0, 0],
        t1: [0, 0, 1, 0],
        p_scale: 64,
        p0_sym: [64, 0, 400],
        p1_sym: [85, 0, 64],
        eps_num: 7,
        eps_den: 8,
    })
    .expect("2-phase cycle certified at eps = 7/8");
    assert!(two_phase.strict_margin_both_phases);

    // Alternating-storage regression test:
    // Even with constant T0 = T1 = T_unit, a genuinely phase-varying pair P0 = 2 I (diagonal!)
    // and P1 = [[2, 1], [1, 2]] passes periodic Stein at eps = 1 (residuals [[1, -1], [-1, 1]]/2
    // and 0), whereas classifying P0 alone against the shared-storage P - T^T P T > 0 obstruction
    // sets blocked_by_nonpositive_offdiag = true.
    let alt_cycle = verify_periodic_stein_two_phase(PeriodicSteinParams {
        t_scale: 2,
        t0: [1, 1, -1, -1],
        t1: [1, 1, -1, -1],
        p_scale: 1,
        p0_sym: [2, 0, 2],
        p1_sym: [2, 1, 2],
        eps_num: 1,
        eps_den: 1,
    })
    .expect("alternating P0 = 2I, P1 = [[2,1],[1,2]] passes eps = 1");
    assert!(!alt_cycle.strict_margin_both_phases);
    let p0_shared = classify_sparse_graph_correlation_floor(SparseGraphCorrelationParams {
        r_num: 1,
        r_den: 1,
        a_num: 2,
        a_den: 1,
        b_num: 2,
        b_den: 1,
        c_num: 0,
        c_den: 1,
    })
    .expect("P0 = 2I valid SPD");
    assert!(p0_shared.blocked_by_nonpositive_offdiag);
    assert!(!p0_shared.principal_submatrix_admissible);

    // Reject eps = 1 > 15/16 on the 2-phase cycle.
    assert_eq!(
        verify_periodic_stein_two_phase(PeriodicSteinParams {
            t_scale: 4,
            t0: [0, 8, 0, 0],
            t1: [0, 0, 1, 0],
            p_scale: 64,
            p0_sym: [64, 0, 400],
            p1_sym: [85, 0, 64],
            eps_num: 1,
            eps_den: 1,
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );

    // Single-phase failure regressions: each phase PSD gate must reject independently.
    // Phase 0 passes (R_0 = 2I - I - I = 0) while Phase 1 fails (R_1 = I - 8I - I = -8I):
    assert_eq!(
        verify_periodic_stein_two_phase(PeriodicSteinParams {
            t_scale: 1,
            t0: [1, 0, 0, 1],
            t1: [2, 0, 0, 2],
            p_scale: 1,
            p0_sym: [2, 0, 2],
            p1_sym: [1, 0, 1],
            eps_num: 1,
            eps_den: 1,
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );
    // Mirror: Phase 0 fails (R_0 = -8I) while Phase 1 passes (R_1 = 0):
    assert_eq!(
        verify_periodic_stein_two_phase(PeriodicSteinParams {
            t_scale: 1,
            t0: [2, 0, 0, 2],
            t1: [1, 0, 0, 1],
            p_scale: 1,
            p0_sym: [1, 0, 1],
            p1_sym: [2, 0, 2],
            eps_num: 1,
            eps_den: 1,
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );
    // Off-diagonal PSD determinant failure with strictly positive diagonals:
    // T0 = T1 = 0, P0 = P1 = [[2, 1], [1, 2]], eps = 3/2 => R = [[1/2, 1], [1, 1/2]] (det = -3/4 < 0).
    assert_eq!(
        verify_periodic_stein_two_phase(PeriodicSteinParams {
            t_scale: 1,
            t0: [0, 0, 0, 0],
            t1: [0, 0, 0, 0],
            p_scale: 1,
            p0_sym: [2, 1, 2],
            p1_sym: [2, 1, 2],
            eps_num: 3,
            eps_den: 2,
        }),
        Err(NoncommutingKypStorageError::MarginFailed)
    );

    // generalized correlation floor:
    // At r = 1, c = 0 (PS5) AND c = -1/4 are both blocked; c = 1/2 (P = [[3/2, 1/2], [1/2, 3/2]]) passes.
    let ps5_zero = classify_sparse_graph_correlation_floor(SparseGraphCorrelationParams {
        r_num: 1,
        r_den: 1,
        a_num: 2,
        a_den: 1,
        b_num: 3,
        b_den: 1,
        c_num: 0,
        c_den: 1,
    })
    .expect("valid diagonal submatrix");
    assert!(!ps5_zero.principal_submatrix_admissible);
    assert!(!ps5_zero.meets_correlation_floor);
    assert!(ps5_zero.blocked_by_nonpositive_offdiag);

    let ps5_neg = classify_sparse_graph_correlation_floor(SparseGraphCorrelationParams {
        r_num: 1,
        r_den: 1,
        a_num: 2,
        a_den: 1,
        b_num: 3,
        b_den: 1,
        c_num: -1,
        c_den: 4,
    })
    .expect("valid negative off-diagonal SPD submatrix");
    assert!(!ps5_neg.principal_submatrix_admissible);
    assert!(!ps5_neg.meets_correlation_floor);
    assert!(ps5_neg.blocked_by_nonpositive_offdiag);

    let unit_ok = classify_sparse_graph_correlation_floor(SparseGraphCorrelationParams {
        r_num: 1,
        r_den: 1,
        a_num: 3,
        a_den: 2,
        b_num: 3,
        b_den: 2,
        c_num: 1,
        c_den: 2,
    })
    .expect("valid T_unit storage");
    assert!(unit_ok.principal_submatrix_admissible);
    assert!(unit_ok.meets_correlation_floor);
    assert!(!unit_ok.blocked_by_nonpositive_offdiag);

    // At r = 2, correlation floor is (4 - 1)/(4 + 1) = 3/5:
    // a = b = 1, c = 3/5 hits boundary (fails strict >); c = 31/50 passes!
    let r2_bd = classify_sparse_graph_correlation_floor(SparseGraphCorrelationParams {
        r_num: 2,
        r_den: 1,
        a_num: 1,
        a_den: 1,
        b_num: 1,
        b_den: 1,
        c_num: 3,
        c_den: 5,
    })
    .expect("valid SPD");
    assert!(!r2_bd.principal_submatrix_admissible);
    assert!(!r2_bd.meets_correlation_floor);

    let r2_ok = classify_sparse_graph_correlation_floor(SparseGraphCorrelationParams {
        r_num: 2,
        r_den: 1,
        a_num: 1,
        a_den: 1,
        b_num: 1,
        b_den: 1,
        c_num: 31,
        c_den: 50,
    })
    .expect("valid SPD");
    assert!(r2_ok.principal_submatrix_admissible);
    assert!(r2_ok.meets_correlation_floor);

    // Exact memory budgets at d = 1488 and d = 8192, M = 64, cap = 1 GiB.
    let one_gib = 1_073_741_824_u64;
    let band_1488 = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 1488,
        phases: 64,
        scheme: PeriodicMemoryScheme::Band {
            half_bandwidth: 32,
            transition_half_bandwidth: 16,
        },
        cap_bytes: one_gib,
    })
    .expect("band 1488");
    assert_eq!(band_1488.factor_scalars_per_phase, 48_576);
    assert_eq!(band_1488.all_phase_payload_bytes, 99_483_648);
    assert_eq!(band_1488.modeled_peak_bytes, 194_343_936);
    assert!(band_1488.fits_strictly_below_cap);

    let hyb_8192 = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 8192,
        phases: 64,
        scheme: PeriodicMemoryScheme::Hybrid {
            half_bandwidth: 16,
            update_rank: 32,
            transition_half_bandwidth: 16,
        },
        cap_bytes: one_gib,
    })
    .expect("hybrid 8192");
    assert_eq!(hyb_8192.factor_scalars_per_phase, 401_800);
    assert_eq!(hyb_8192.all_phase_payload_bytes, 822_886_400);
    assert_eq!(hyb_8192.modeled_peak_bytes, 957_984_000);
    assert!(hyb_8192.fits_strictly_below_cap);

    let hss_8192 = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 8192,
        phases: 64,
        scheme: PeriodicMemoryScheme::Hss {
            leaf_log2: 5,
            rank: 8,
        },
        cap_bytes: one_gib,
    })
    .expect("hss 8192");
    assert_eq!(hss_8192.factor_scalars_per_phase, 347_584);
    assert_eq!(hss_8192.all_phase_payload_bytes, 711_852_032);
    assert_eq!(hss_8192.modeled_peak_bytes, 827_645_952);
    assert!(hss_8192.fits_strictly_below_cap);

    let dense_8192 = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 8192,
        phases: 64,
        scheme: PeriodicMemoryScheme::DensePacked,
        cap_bytes: one_gib,
    })
    .expect("dense 8192");
    assert_eq!(dense_8192.factor_scalars_per_phase, 33_558_528);
    assert_eq!(dense_8192.all_phase_payload_bytes, 68_727_865_344);
    assert!(!dense_8192.fits_strictly_below_cap);

    // Cap-boundary and reserve-model distinction:
    // DensePacked excludes the 64 MiB reserve (d = 2, M = 1 => 3 scalars => 96 bytes < 1 MiB),
    // whereas Band includes workspace + 64 MiB reserve and exceeds 1 MiB even at d = 2, M = 1.
    let one_mib = 1_048_576_u64;
    let dense_small = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 2,
        phases: 1,
        scheme: PeriodicMemoryScheme::DensePacked,
        cap_bytes: one_mib,
    })
    .expect("dense d=2, M=1");
    assert_eq!(dense_small.factor_scalars_per_phase, 3);
    assert_eq!(dense_small.modeled_peak_bytes, 96);
    assert!(dense_small.fits_strictly_below_cap);

    let dense_exact_cap = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 2,
        phases: 1,
        scheme: PeriodicMemoryScheme::DensePacked,
        cap_bytes: 96,
    })
    .expect("dense exact cap");
    assert!(!dense_exact_cap.fits_strictly_below_cap);

    let dense_zero_cap = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 2,
        phases: 1,
        scheme: PeriodicMemoryScheme::DensePacked,
        cap_bytes: 0,
    })
    .expect("dense zero cap reports Ok with false fit flag");
    assert_eq!(dense_zero_cap.modeled_peak_bytes, 96);
    assert!(!dense_zero_cap.fits_strictly_below_cap);

    let band_small = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 2,
        phases: 1,
        scheme: PeriodicMemoryScheme::Band {
            half_bandwidth: 0,
            transition_half_bandwidth: 0,
        },
        cap_bytes: one_mib,
    })
    .expect("band d=2, M=1");
    assert!(band_small.modeled_peak_bytes > 64 * one_mib);
    assert!(!band_small.fits_strictly_below_cap);

    let band_exact_cap = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 2,
        phases: 1,
        scheme: PeriodicMemoryScheme::Band {
            half_bandwidth: 0,
            transition_half_bandwidth: 0,
        },
        cap_bytes: band_small.modeled_peak_bytes,
    })
    .expect("band exact cap");
    assert!(!band_exact_cap.fits_strictly_below_cap);

    let band_plus_one = audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
        dimension: 2,
        phases: 1,
        scheme: PeriodicMemoryScheme::Band {
            half_bandwidth: 0,
            transition_half_bandwidth: 0,
        },
        cap_bytes: band_small.modeled_peak_bytes + 1,
    })
    .expect("band cap + 1");
    assert!(band_plus_one.fits_strictly_below_cap);

    // Oversized transition half-bandwidths violating w + 2*b_t < d must return Domain consistently,
    // even at b_t = u64::MAX (never Overflow).
    for oversized_bt in [1_u64, u64::MAX] {
        assert_eq!(
            audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
                dimension: 2,
                phases: 1,
                scheme: PeriodicMemoryScheme::Band {
                    half_bandwidth: 0,
                    transition_half_bandwidth: oversized_bt,
                },
                cap_bytes: one_gib,
            }),
            Err(NoncommutingKypStorageError::Domain)
        );
        assert_eq!(
            audit_periodic_storage_memory_budget(PeriodicMemoryBudgetParams {
                dimension: 2,
                phases: 1,
                scheme: PeriodicMemoryScheme::Hybrid {
                    half_bandwidth: 0,
                    update_rank: 1,
                    transition_half_bandwidth: oversized_bt,
                },
                cap_bytes: one_gib,
            }),
            Err(NoncommutingKypStorageError::Domain)
        );
    }
}

proptest! {
    #[test]
    fn prop_principal_admissibility_implies_correlation_floor(
        r_n in 1_u64..=12,
        r_d in 1_u64..=12,
        a_n in 1_u64..=20,
        b_n in 1_u64..=20,
        c_n in -19_i64..=19,
    ) {
        if (c_n as i128) * (c_n as i128) < (a_n as i128) * (b_n as i128) {
            let v = classify_sparse_graph_correlation_floor(SparseGraphCorrelationParams {
                r_num: r_n,
                r_den: r_d,
                a_num: a_n,
                a_den: 1,
                b_num: b_n,
                b_den: 1,
                c_num: c_n,
                c_den: 1,
            }).expect("SPD inputs must classify");
            // Principal-submatrix admissibility is strictly stronger than (or equal at a=b to)
            // the universal correlation floor rho > (r^2 - 1)/(r^2 + 1).
            if v.principal_submatrix_admissible {
                prop_assert!(v.meets_correlation_floor);
            }
            if a_n == b_n {
                prop_assert_eq!(v.principal_submatrix_admissible, v.meets_correlation_floor);
            }
        }
    }

    #[test]
    fn prop_rotated_spd_iff_matches_exact_parabola_criterion(
        a_n in 1_u64..=10,
        alpha_n in 1_u64..=10,
        d_n in 2_u64..=25,
        c_n in -24_i64..=24,
    ) {
        if c_n.unsigned_abs() < d_n {
            let v = audit_rotated_spd_diagonal_iff(RotatedSpdDiagonalParams {
                a_num: a_n,
                a_den: 1,
                alpha_num: alpha_n,
                alpha_den: 1,
                d_num: d_n,
                d_den: 1,
                c_num: c_n,
                c_den: 1,
            }).expect("SPD G must classify");
            let lhs = (c_n as i128) * (c_n as i128);
            let rhs = 4_i128 * (a_n as i128) * (alpha_n as i128) * (d_n as i128);
            if lhs < rhs {
                prop_assert_eq!(v, RotatedSpdDiagonalVerdict::DiagonalFeasibleByUniformWeight);
            } else {
                prop_assert_eq!(
                    v,
                    RotatedSpdDiagonalVerdict::DiagonalImpossibilityByRank2FarkasDual {
                        exact_boundary: lhs == rhs,
                    }
                );
            }
        }
    }
}
