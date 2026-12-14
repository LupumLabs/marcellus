use proptest::prelude::*;

use super::HallSpectralCertError::{Domain, MarginFailed};
use super::*;

// ---------------------------------------------------------------------------
// &: Schur envelopes, rescaling, memory, separator
// ---------------------------------------------------------------------------

#[test]
fn streamed_schur_floor_certifies_canonical_witness_and_rejects_overclaim() {
    // exact demonstration: A = [[129/64, 1/8], [1/8, 1]] => alpha=1, e=f=1/8, w=1/2,
    // delta=rho=0 gives gamma=2, T=[[1/2, 1/16], [1/16, 129/128]], certifying sigma = 9/10.
    let valid = SchurEnvelopeParams {
        alpha_num: 1,
        alpha_den: 1,
        e_num: 1,
        e_den: 8,
        f_num: 1,
        f_den: 8,
        w_num: 1,
        w_den: 2,
        delta_num: 0,
        delta_den: 1,
        rho_num: 0,
        rho_den: 1,
        sigma_num: 9,
        sigma_den: 10,
    };
    let chk = verify_streamed_schur_floor;
    assert_eq!(chk(valid), Ok(()));
    // Determinant-only failure: sigma = 99/100 keeps BOTH diagonals of I - sigma^2 T^T T strictly
    // positive (p > 0, q > 0) while det = p*q - z^2 < 0 -> exercises the Sylvester determinant gate!
    assert_eq!(
        chk(SchurEnvelopeParams {
            sigma_num: 99,
            sigma_den: 100,
            ..valid
        }),
        Err(MarginFailed)
    );
    // Exact ||T||_2 > 129/128 => sigma = 1 fails diagonal check.
    assert_eq!(
        chk(SchurEnvelopeParams {
            sigma_num: 1,
            sigma_den: 1,
            ..valid
        }),
        Err(MarginFailed)
    );
    // Coarse residual blowing out gamma <= 0 fails closed; cap rejection returns Domain.
    assert_eq!(
        chk(SchurEnvelopeParams {
            rho_num: 20,
            ..valid
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        chk(SchurEnvelopeParams {
            alpha_num: MAX_SCHUR_PARAM + 1,
            ..valid
        }),
        Err(Domain)
    );
}

#[test]
fn diagonal_rescaling_and_skew_accretive_gap_verified() {
    // asymmetric witness: g = d = 1, b = 100, c = 1/100; similarity rho = 1/100 balances
    // off-diagonals to 1 and strictly reduces weighted Frobenius norm (7 < 10005.0001), while
    // Euclidean recovery can never beat ||T||_2.
    let base_id = SchurDiagonalRescaleParams {
        g_num: 1,
        g_den: 1,
        d_num: 1,
        d_den: 1,
        b_num: 100,
        b_den: 1,
        c_num: 1,
        c_den: 100,
        l_low_num: 1,
        l_low_den: 1,
        l_high_num: 1,
        l_high_den: 1,
        r_low_num: 1,
        r_low_den: 1,
        r_high_num: 1,
        r_high_den: 1,
    };
    let res = verify_schur_diagonal_rescaling_contract(SchurDiagonalRescaleParams {
        l_low_den: 100,
        r_low_den: 100,
        ..base_id
    })
    .expect("valid rescaling");
    assert!(
        res.is_similarity
            && res.similarity_weighted_balanced
            && res.weighted_frobenius_strictly_reduced
            && res.euclidean_recovered_frobenius_strictly_worse
    );
    // Identity scaling is a similarity, neither balanced nor Frobenius-reduced, recovery ties.
    let id = verify_schur_diagonal_rescaling_contract(base_id).expect("identity valid");
    assert!(
        id.is_similarity
            && !id.similarity_weighted_balanced
            && !id.weighted_frobenius_strictly_reduced
            && !id.euclidean_recovered_frobenius_strictly_worse
    );

    // Proportional non-similarity (L = 2 I, R = I => A_s = 2 A) must NOT be classified as a similarity!
    let prop_non_sim = verify_schur_diagonal_rescaling_contract(SchurDiagonalRescaleParams {
        b_num: 1,
        c_den: 1,
        l_low_num: 2,
        l_high_num: 2,
        ..base_id
    })
    .expect("L=2I, R=I valid");
    assert!(!prop_non_sim.is_similarity && !prop_non_sim.similarity_weighted_balanced);

    // Cap boundary check.
    assert_eq!(
        verify_schur_diagonal_rescaling_contract(SchurDiagonalRescaleParams {
            g_num: MAX_RESCALE_PARAM + 1,
            ..base_id
        }),
        Err(Domain)
    );

    // skew-accretive cancellation vs triangle-inequality conservatism on A = [[1, 10], [-10, 1]]:
    // True sigma_min = sqrt(101) > 10, Schur complement S = 101.
    // Skew-accretive branch has T_skew = [[1/101, 10/101], [10/101, 1]] (||T_skew||_2 ~ 1.01) -> certifies sigma = 9/10!
    // Uncancelled triangle envelope has T22 = 201/101 ~ 1.99, ||T||_2 ~ 1.995 -> fails even sigma = 51/100!
    let base_skew = SkewAccretiveSchurParams {
        s_lower_num: 101,
        s_lower_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        b_num: 10,
        b_den: 1,
        sigma_num: 9,
        sigma_den: 10,
    };
    assert_eq!(verify_skew_accretive_schur_floor(base_skew), Ok(()));
    assert_eq!(
        verify_streamed_schur_floor(SchurEnvelopeParams {
            alpha_num: 1,
            alpha_den: 1,
            e_num: 10,
            e_den: 1,
            f_num: 10,
            f_den: 1,
            w_num: 1,
            w_den: 101,
            delta_num: 0,
            delta_den: 1,
            rho_num: 0,
            rho_den: 1,
            sigma_num: 51,
            sigma_den: 100,
        }),
        Err(MarginFailed)
    );
    // And even without knowing S > A_LL (passing s_lower = a_ll = 1) at b = 1/2, sigma = 3/5 passes.
    assert_eq!(
        verify_skew_accretive_schur_floor(SkewAccretiveSchurParams {
            s_lower_num: 1,
            b_num: 1,
            b_den: 2,
            sigma_num: 3,
            sigma_den: 5,
            ..base_skew
        }),
        Ok(())
    );
}

#[test]
fn streamed_memory_budget_and_separator_crossover_verified() {
    let four_gib: u64 = 4_u64 << 30;
    // Table: n = 32, L = 2000 -> 1.059262276 GiB; n = 64, L = 2000 -> 1.797543526 GiB.
    let mem = |grid_n, low_dim, budget_bytes| {
        verify_streamed_memory_budget(StreamedMemoryBudgetParams {
            grid_n,
            low_dim,
            budget_bytes,
        })
    };
    let m32 = mem(32, 2000, four_gib).expect("n=32 fits in 4 GiB");
    assert_eq!(
        m32.streamed_payload_bytes,
        3456 * 32_768 + 256 * 4_000_000 + 64 * 2000
    );
    assert!(m32.rectangular_storage_exceeds_budget);
    let m64 = mem(64, 2000, four_gib).expect("n=64 fits in 4 GiB");
    assert_eq!(m64.rectangular_high_columns_bytes, 96_u128 * 262_144 * 2000); // 46.875 GiB
    assert!(m64.rectangular_storage_exceeds_budget);
    assert_eq!(mem(64, 2000, 1_u64 << 30), Err(MarginFailed));
    assert_eq!(mem(MAX_STREAMED_GRID_N + 1, 16, four_gib), Err(Domain));

    // + Neumann separator: q = 1/4, m = 10 => tail = 1/50331648 < 2e-8.
    // For R = 2, crossover n_* = 2 * 2 * 12 = 48: n = 32 does NOT beat dense 3*32^2 = 3072,
    // while n = 64 strictly beats dense 3*64^2 = 12288 (bound 144 * 64 = 9216).
    let base_sep = IdealSeparatorNeumannParams {
        q_num: 1,
        q_den: 4,
        neumann_order: 10,
        stencil_radius: 2,
        components_per_site: 3,
        grid_n: 32,
        tol_num: 2,
        tol_den: 100_000_000,
        patch_geometry: SeparatorPatchGeometry::CoplanarPeriodicHalfPlanes,
    };
    let sep32 = verify_ideal_separator_neumann_contract(base_sep).expect("tail passes 2e-8");
    assert_eq!(sep32.crossover_grid_n, 48);
    assert!(!sep32.beats_dense_cap);
    assert_eq!(
        sep32.truncated_neumann_patch_rank_bound,
        sep32.dense_separator_size
    );

    let sep64 = verify_ideal_separator_neumann_contract(IdealSeparatorNeumannParams {
        grid_n: 64,
        ..base_sep
    })
    .expect("tail passes 2e-8");
    assert!(sep64.beats_dense_cap);
    assert_eq!(sep64.truncated_neumann_patch_rank_bound, 9216);
    assert_eq!(sep64.dense_separator_size, 12_288);

    // Exact crossover n = 48 ties dense cap (beats_dense_cap == false).
    let sep48 = verify_ideal_separator_neumann_contract(IdealSeparatorNeumannParams {
        grid_n: 48,
        ..base_sep
    })
    .expect("n=48 ties");
    assert!(!sep48.beats_dense_cap);

    // Multi-plane patch pair on 8^3 grid (planes x=0,1 vs x=2,3 => 128 DOFs each, R=2, m=0,
    // p=1): rank bound MUST be min(128, 128) = 128 (NOT p*n^2 = 64!), and beats_dense_cap = false.
    let gen_pair = |a: u64, b: u64| IdealSeparatorNeumannParams {
        neumann_order: 0,
        stencil_radius: 2,
        components_per_site: 1,
        grid_n: 8,
        tol_num: 1,
        tol_den: 48,
        patch_geometry: SeparatorPatchGeometry::GeneralPatchPair {
            patch_a_dofs: a,
            patch_b_dofs: b,
        },
        ..base_sep
    };
    let sep_multi = verify_ideal_separator_neumann_contract(gen_pair(128, 128)).expect("valid");
    assert_eq!(sep_multi.truncated_neumann_patch_rank_bound, 128);
    assert_eq!(sep_multi.dense_separator_size, 64);
    assert!(!sep_multi.beats_dense_cap);
    // Asymmetric pair returns min(patch_a_dofs, patch_b_dofs); out-of-range (> p*n^3 = 512) rejects.
    let sep_asym = verify_ideal_separator_neumann_contract(gen_pair(128, 48)).expect("asym");
    assert_eq!(sep_asym.truncated_neumann_patch_rank_bound, 48);
    assert!(!sep_asym.beats_dense_cap);
    // Out-of-range patch (> p*n^3 = 512) MUST return Domain even when tolerance also fails (tol = 1/49).
    assert_eq!(
        verify_ideal_separator_neumann_contract(gen_pair(513, 64)),
        Err(Domain)
    );
    let mut bad_both = gen_pair(513, 64);
    bad_both.tol_den = 49;
    assert_eq!(
        verify_ideal_separator_neumann_contract(bad_both),
        Err(Domain)
    );

    // Regression: max order m = 32 at max q_den = 1_000_000 (needs 678 bits) succeeds without U832 overflow.
    let sep_max = verify_ideal_separator_neumann_contract(IdealSeparatorNeumannParams {
        q_den: MAX_SCHUR_PARAM,
        neumann_order: MAX_NEUMANN_ORDER,
        stencil_radius: 1,
        components_per_site: 1,
        grid_n: 128,
        tol_num: 1,
        tol_den: 1,
        ..base_sep
    })
    .expect("max order + max q_den must not overflow");
    assert_eq!(sep_max.crossover_grid_n, 68);
    assert!(sep_max.beats_dense_cap);
}

// ---------------------------------------------------------------------------
// &: High-block tri-optimum, cross coupling, Riccati, nilpotents
// ---------------------------------------------------------------------------

#[test]
fn high_kyp_tri_optimum_separates_cd_ciso_cp_on_canonical_parameters() {
    // At (alpha = 15/34, kappa = 17/14):
    //   c_d   = 17/15
    //   c_iso = 123675/100744 (q_* = 8381/100744 > 41/500 = 0.082)
    //   c_p   = 255/196       (lambda_min ~ 0.08112 < 41/500)
    // With q = 41/500 and pure d-channel beta_d = 3/7 at mu_L = 1:
    //   - c_p FAILS BOTH isotropic q = 41/500 AND d-channel beta_d = 3/7!
    //   - c_iso PASSES isotropic q = 41/500!
    //   - c_d PASSES d-channel beta_d = 3/7!
    let mk = |c_num: u64, c_den: u64, q_num: u64, q_den: u64| HighKypTriOptParams {
        alpha_num: 15,
        alpha_den: 34,
        kappa_num: 17,
        kappa_den: 14,
        c_num,
        c_den,
        q_num,
        q_den,
        beta_d_num: 3,
        beta_d_den: 7,
        mu_l_num: 1,
        mu_l_den: 1,
    };

    let eval = |cn, cd, qn, qd| {
        let s = verify_high_kyp_tri_optimum_contract(mk(cn, cd, qn, qd)).expect("valid");
        (
            s.isotropic_margin_feasible_for_c_iso,
            s.candidate_certifies_isotropic_margin,
            s.d_channel_feasible_for_c_d,
            s.candidate_certifies_d_channel,
        )
    };
    assert_eq!(eval(255, 196, 41, 500), (true, false, true, false));
    let at_ciso = eval(123_675, 100_744, 41, 500);
    assert!(at_ciso.0 && at_ciso.1);
    // At exact peak q = q_* = 8381/100744, R_H(c_iso) - q_* I is only PSD (det == 0), NOT strict PD.
    let at_peak = eval(123_675, 100_744, 8381, 100_744);
    assert!(!at_peak.0 && !at_peak.1);
    let at_cd = eval(17, 15, 41, 500);
    assert!(at_cd.3 && !at_cd.1);
    // c_p DOES certify the 2/25 isotropic floor.
    assert!(eval(255, 196, 2, 25).1);

    // cross-coupling undecidability witness: mu_L = 1/7, mu_H = 29/196.
    let base_cross = CoupledKypMarginParams {
        mu_l_num: 1,
        mu_l_den: 7,
        mu_h_num: 29,
        mu_h_den: 196,
        beta_num: 1,
        beta_den: 7,
        q_num: 1,
        q_den: 400,
    };
    assert_eq!(verify_coupled_kyp_cross_margin(base_cross), Ok(()));
    assert_eq!(
        verify_coupled_kyp_cross_margin(CoupledKypMarginParams {
            beta_den: 6,
            q_den: 100_000,
            ..base_cross
        }),
        Err(HallSpectralCertError::MarginFailed)
    );
}

#[test]
fn nilpotent_dichotomy_riccati_ldl_and_param_counts_verified() {
    use NilpotentDiagonalVerdict::*;
    let nil = verify_nilpotent_diagonal_lyapunov_dichotomy;
    // Contraction T_unit = [[1/2, 1/2], [-1/2, -1/2]] and [[2,2],[-2,-2]] fail at ALL periods.
    assert_eq!(nil(1, 2, 1, 2), Ok(ObstructedAllPeriods));
    assert_eq!(nil(2, 1, 2, 1), Ok(ObstructedAllPeriods));
    // Giant transient T_skew = [[1/3, 100], [-1/900, -1/3]] admits static diagonal; s = 0 trivial.
    assert_eq!(nil(1, 3, 100, 1), Ok(StaticWitnessCertified));
    assert_eq!(nil(0, 1, 5, 1), Ok(TrivialUpperTriangularCertified));
    // Boundary rejection at r = 0 and cap + 1.
    assert_eq!(nil(1, 3, 0, 1), Err(Domain));
    assert_eq!(nil(1, MAX_NILPOTENT_PARAM + 1, 1, 1), Err(Domain));

    // 2x2 Riccati step LDL^T check: B = (1/4) I, gamma = 3/2, P_next = [[9, 8], [8, 9]].
    // R = (9/4) I - (1/16) [[9, 8], [8, 9]] = (1/16) [[27, -8], [-8, 27]] > 0 (det = 665/256 > 0).
    let base_ric = Riccati2x2StepParams {
        scale: 4,
        b_num: [[1, 0], [0, 1]],
        p_next_num: [[36, 32], [32, 36]],
        gamma_num: 3,
        gamma_den: 2,
    };
    let ric = verify_riccati_2x2_step_ldl;
    assert_eq!(ric(base_ric), Ok(()));
    // Too small gamma = 1 fails R > 0 (16 - 17 < 0 on [1, 1]); non-symmetric P_next fails Domain.
    assert_eq!(
        ric(Riccati2x2StepParams {
            gamma_num: 1,
            gamma_den: 1,
            ..base_ric
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        ric(Riccati2x2StepParams {
            p_next_num: [[36, 31], [32, 36]],
            ..base_ric
        }),
        Err(Domain)
    );

    // exact structured basis parameter counts: 6,489 and 9,837, plus cap checks.
    let cnt = |steps_m, radial_bins_q, harmonic_shifts_b, enrichment_rank_r| {
        compute_structured_kyp_param_count(StructuredKypBasisSpec {
            steps_m,
            radial_bins_q,
            harmonic_shifts_b,
            enrichment_rank_r,
        })
    };
    assert_eq!(cnt(8, 65, 128, 32), Ok(6_489));
    assert_eq!(cnt(8, 65, 728, 24), Ok(9_837));
    assert_eq!(
        cnt(MAX_STRUCTURED_STEPS_M, 1, 0, 0),
        Ok(MAX_STRUCTURED_STEPS_M + 1)
    );
    assert_eq!(cnt(MAX_STRUCTURED_STEPS_M + 1, 1, 0, 0), Err(Domain));
    assert_eq!(cnt(1, 0, 0, MAX_ENRICHMENT_RANK_R + 1), Err(Domain));
}

// ---------------------------------------------------------------------------
// &: Radii polynomial, all-tail Z_far, collapse, Beltrami
// ---------------------------------------------------------------------------

#[test]
fn shear_radii_closures_all_tail_collapse_and_beltrami_shells_verified() {
    let e18: u128 = 1_000_000_000_000_000_000;
    let e21: u128 = 1_000_000_000_000_000_000_000;

    // 1. Both exact compact radii-polynomial closures pass verbatim!
    let base_rad = RadiiClosureParams {
        y0_num: 511,
        y0_den: e21,
        z_num: 139,
        z_den: 1000,
        cr_num: 6,
        cr_den: 1,
        r_num: 1,
        r_den: e18,
        lam_abs_num: 301_881_436,
        lam_den: 1_000_000_000,
    };
    let rad = verify_radii_polynomial_closure;
    assert_eq!(rad(base_rad), Ok(()));
    assert_eq!(
        rad(RadiiClosureParams {
            y0_num: 466,
            z_num: 135,
            cr_num: 4,
            lam_abs_num: 841_778_967,
            ..base_rad
        }),
        Ok(())
    );
    // Regression: noncontractive ball for quadratic T(e) = e^2 (Y_0 = Z = 0, C_R = 1, r = 3/4,
    // |lam| = 1) has self-map (3/4)^2 < 3/4 but Lipschitz constant 2 * C_R * r = 3/2 >= 1 -> MUST reject!
    assert_eq!(
        rad(RadiiClosureParams {
            y0_num: 0,
            y0_den: 1,
            z_num: 0,
            z_den: 1,
            cr_num: 1,
            r_num: 3,
            r_den: 4,
            lam_abs_num: 1,
            lam_den: 1,
            ..base_rad
        }),
        Err(MarginFailed)
    );
    // Failing radii polynomial (Y_0 = 900/10^18 >= (1 - 0.139) * 10^{-18}) fails closed.
    assert_eq!(
        rad(RadiiClosureParams {
            y0_num: 900,
            y0_den: e18,
            ..base_rad
        }),
        Err(MarginFailed)
    );

    // 2. analytical all-tail Z_far checks for both shear backgrounds.
    let tail = verify_shear_all_tail_bound;
    let base_tail = ShearAllTailParams {
        b0_num: 1,
        b0_den: 2,
        shear_k: 1,
        cutoff_m: 20,
        nu_num: 6,
        nu_den: 5,
        z_bound_num: 139,
        z_bound_den: 1000,
    };
    assert_eq!(tail(base_tail), Ok(()));
    assert_eq!(
        tail(ShearAllTailParams {
            b0_den: 4,
            shear_k: 2,
            z_bound_num: 135,
            ..base_tail
        }),
        Ok(())
    );
    assert_eq!(
        tail(ShearAllTailParams {
            z_bound_num: 1,
            ..base_tail
        }),
        Err(MarginFailed)
    );

    // 3. Discrete trial-vector collapse envelope check (exact tau_hat = 1/lam_center, lam_radius = 0,
    //    C_cons = 10, h = 1/100, c_w = 1/5, delta_h = 0 => 1/60 <= 1/50).
    let col = verify_discrete_collapse_envelope;
    let base_col = DiscreteCollapseParams {
        tau_num: 10,
        tau_den: 3,
        lam_num: 3,
        lam_den: 10,
        lam_radius_num: 0,
        lam_radius_den: 1,
        c_cons_num: 10,
        c_cons_den: 1,
        h_num: 1,
        h_den: 100,
        c_w_num: 1,
        c_w_den: 5,
        delta_h_num: 0,
        delta_h_den: 1,
        sigma_upper_num: 1,
        sigma_upper_den: 50,
    };
    assert_eq!(col(base_col), Ok(()));
    assert_eq!(
        col(DiscreteCollapseParams {
            sigma_upper_den: 100,
            ..base_col
        }),
        Err(MarginFailed)
    );
    // Regression: direct handoff of the validated (lam_center = 301881436/10^9, r = 10^-18)
    // from verify_radii_polynomial_closure into verify_discrete_collapse_envelope at tau_hat = 1/lam_center
    // certifies sigma_upper = 10^-6 without rounding loss; also rejects lam_radius_den > MAX_RADII_PARAM.
    let handoff = DiscreteCollapseParams {
        tau_num: base_rad.lam_den,
        tau_den: base_rad.lam_abs_num,
        lam_num: base_rad.lam_abs_num,
        lam_den: base_rad.lam_den,
        lam_radius_num: base_rad.r_num,
        lam_radius_den: base_rad.r_den,
        c_cons_num: 0,
        sigma_upper_num: 1,
        sigma_upper_den: MAX_COLLAPSE_PARAM,
        ..base_col
    };
    assert_eq!(col(handoff), Ok(()));
    assert_eq!(
        col(DiscreteCollapseParams {
            lam_radius_den: MAX_RADII_PARAM + 1,
            ..handoff
        }),
        Err(Domain)
    );
    // Regression: tau_hat cancels enclosure center, but wide radius 1/200 gives tau_hat * r = 1/60 > 1/100.
    assert_eq!(
        col(DiscreteCollapseParams {
            lam_radius_num: 1,
            lam_radius_den: 200,
            c_cons_num: 0,
            sigma_upper_den: 100,
            ..base_col
        }),
        Err(MarginFailed)
    );

    // 4. Fundamental Beltrami sin(pi/8) floor (~0.38268): 38/100 passes, 39/100 fails.
    assert_eq!(verify_fundamental_beltrami_floor(38, 100), Ok(()));
    assert_eq!(
        verify_fundamental_beltrami_floor(39, 100),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_fundamental_beltrami_floor(1, MAX_COLLAPSE_PARAM + 1),
        Err(Domain)
    );

    // 5. Exact 3D lattice Pontryagin negative-index and nullity counts matching Table.
    let expected = [
        (1_u64, 0_u32, 6_u32, true),
        (2, 6, 12, false),
        (4, 26, 6, false),
        (5, 32, 24, false),
        (8, 80, 12, false),
        (9, 92, 30, false),
    ];
    for (k2, neg, nullity, pos_metric) in expected {
        let audit = audit_beltrami_pontryagin_shell(k2).expect("valid shell");
        assert_eq!(
            (
                audit.kappa_sq,
                audit.negative_index,
                audit.resonant_shell_nullity,
                audit.unconditional_positive_metric
            ),
            (k2, neg, nullity, pos_metric)
        );
    }
    assert_eq!(audit_beltrami_pontryagin_shell(0), Err(Domain));
    assert_eq!(
        audit_beltrami_pontryagin_shell(MAX_BELTRAMI_KAPPA_SQ + 1),
        Err(Domain)
    );
}

// ---------------------------------------------------------------------------
// Property-based invariant tests (proptest)
// ---------------------------------------------------------------------------

proptest! {
    #[test]
    fn prop_nilpotent_dichotomy_matches_half_threshold(
        s_num in -500_i64..=500, s_den in 1_u64..=500, r_mag in 1_i64..=500, r_den in 1_u64..=500,
    ) {
        let v = verify_nilpotent_diagonal_lyapunov_dichotomy(s_num, s_den, r_mag, r_den).unwrap();
        let expected = if s_num == 0 {
            NilpotentDiagonalVerdict::TrivialUpperTriangularCertified
        } else if 2 * (s_num.unsigned_abs() as u128) < (s_den as u128) {
            NilpotentDiagonalVerdict::StaticWitnessCertified
        } else {
            NilpotentDiagonalVerdict::ObstructedAllPeriods
        };
        prop_assert_eq!(v, expected);
    }

    #[test]
    fn prop_candidate_never_beats_c_iso_or_c_d_feasibility(
        a_num in 2_u64..=20, a_den in 1_u64..=20, k_num in 2_u64..=20, k_den in 1_u64..=10,
        c_num in 1_u64..=100, c_den in 1_u64..=40, q_num in 1_u64..=100, q_den in 1_u64..=200,
        bd_num in 0_u64..=30, bd_den in 1_u64..=20,
    ) {
        let four_a2_k2 = 4 * (a_num as u128) * (a_num as u128) * (k_num as u128) * (k_num as u128);
        let ad2_kd2 = (a_den as u128) * (a_den as u128) * (k_den as u128) * (k_den as u128);
        prop_assume!(four_a2_k2 > ad2_kd2);
        let s = verify_high_kyp_tri_optimum_contract(HighKypTriOptParams {
            alpha_num: a_num, alpha_den: a_den, kappa_num: k_num, kappa_den: k_den,
            c_num, c_den, q_num, q_den, beta_d_num: bd_num, beta_d_den: bd_den,
            mu_l_num: 1, mu_l_den: 1,
        }).unwrap();
        // Universal optimality: NO candidate c certifies q if c_iso cannot, nor beta_d if c_d cannot.
        prop_assert!(!s.candidate_certifies_isotropic_margin || s.isotropic_margin_feasible_for_c_iso);
        prop_assert!(!s.candidate_certifies_d_channel || s.d_channel_feasible_for_c_d);
    }

    #[test]
    fn prop_separator_crossover_exact(
        m in 1_u32..=12, r in 1_u64..=8, p in 1_u64..=6, n in 2_u64..=256,
    ) {
        let s = verify_ideal_separator_neumann_contract(IdealSeparatorNeumannParams {
            q_num: 1, q_den: 4, neumann_order: m, stencil_radius: r, components_per_site: p,
            grid_n: n, tol_num: 1, tol_den: 1,
            patch_geometry: SeparatorPatchGeometry::CoplanarPeriodicHalfPlanes,
        }).unwrap();
        let n_star = 2 * r * ((m as u64) + 2);
        prop_assert_eq!(s.crossover_grid_n, n_star);
        prop_assert_eq!(s.beats_dense_cap, n > n_star);
        prop_assert_eq!(s.truncated_neumann_patch_rank_bound < s.dense_separator_size, n > n_star);
    }

    #[test]
    fn prop_beltrami_negative_index_monotone_in_kappa_sq(k1 in 1_u64..=32, k2 in 1_u64..=32) {
        let a1 = audit_beltrami_pontryagin_shell(k1).unwrap();
        let a2 = audit_beltrami_pontryagin_shell(k2).unwrap();
        prop_assert!(k1 > k2 || a1.negative_index <= a2.negative_index);
        prop_assert_eq!(a1.unconditional_positive_metric, k1 == 1);
    }
}
