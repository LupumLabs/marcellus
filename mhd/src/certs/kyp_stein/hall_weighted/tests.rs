use proptest::prelude::*;

use super::HallWeightedCertError::{Domain, MarginFailed};
use super::*;

// ---------------------------------------------------------------------------
// H1a/H1b: Weak H^{-2} continuity, viscosity non-vanishing, contour, ray
// ---------------------------------------------------------------------------

#[test]
fn weak_h_minus2_viscosity_contour_and_stagnation_ray_witnesses() {
    let mut amp_nums = [0_u64; MAX_FOURIER_MODES];
    let mut k_norm_nums = [0_u64; MAX_FOURIER_MODES];
    for i in 0..4 {
        amp_nums[i] = 3; // 3/4
        k_norm_nums[i] = 8; // 8/4 = 2
    }
    let h_params = BeltramiHMinus2Params {
        mode_count: 4,
        scale: 4,
        amp_nums,
        k_norm_nums,
        kappa_abs_num: 2,
        kappa_abs_den: 1,
        c_upper_num: 9,
        c_upper_den: 1,
    };
    assert_eq!(verify_beltrami_h_minus2_continuity_bound(h_params), Ok(()));
    assert_eq!(
        verify_beltrami_h_minus2_continuity_bound(BeltramiHMinus2Params {
            c_upper_num: 899,
            c_upper_den: 100,
            ..h_params
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_beltrami_h_minus2_continuity_bound(BeltramiHMinus2Params {
            mode_count: 0,
            ..h_params
        }),
        Err(Domain)
    );
    // Unequal active amplitudes/wavenumbers with non-unit kappa denominator:
    // (1/4)*(1 + (3/2 + 3/2)/2) + (3/4)*(1 + (2 + 3/2)/2) = 10/16 + 33/16 = 43/16.
    let mut asym_amp = [0_u64; MAX_FOURIER_MODES];
    let mut asym_k = [0_u64; MAX_FOURIER_MODES];
    asym_amp[0] = 1;
    asym_amp[1] = 3;
    asym_k[0] = 6;
    asym_k[1] = 8;
    let asym_h = BeltramiHMinus2Params {
        mode_count: 2,
        scale: 4,
        amp_nums: asym_amp,
        k_norm_nums: asym_k,
        kappa_abs_num: 3,
        kappa_abs_den: 2,
        c_upper_num: 43,
        c_upper_den: 16,
    };
    assert_eq!(verify_beltrami_h_minus2_continuity_bound(asym_h), Ok(()));
    assert_eq!(
        verify_beltrami_h_minus2_continuity_bound(BeltramiHMinus2Params {
            c_upper_num: 429,
            c_upper_den: 160,
            ..asym_h
        }),
        Err(MarginFailed)
    );
    // Constant background field B = e_1 at kappa = 0 has all Fourier mass in the k = 0 mean mode:
    // ||B_0|| = 1, ||k|| = 0, |kappa| = 0 => exact C_B = 1 * (1 + (0 + 0)/2) = 1.
    let mut const_amp = [0_u64; MAX_FOURIER_MODES];
    let const_k = [0_u64; MAX_FOURIER_MODES];
    const_amp[0] = 1;
    let const_h = BeltramiHMinus2Params {
        mode_count: 1,
        scale: 1,
        amp_nums: const_amp,
        k_norm_nums: const_k,
        kappa_abs_num: 0,
        kappa_abs_den: 1,
        c_upper_num: 1,
        c_upper_den: 1,
    };
    assert_eq!(verify_beltrami_h_minus2_continuity_bound(const_h), Ok(()));
    assert_eq!(
        verify_beltrami_h_minus2_continuity_bound(BeltramiHMinus2Params {
            c_upper_num: 99,
            c_upper_den: 100,
            ..const_h
        }),
        Err(MarginFailed)
    );

    let visc_k2 = BeltramiViscosityParams {
        kappa_sq: 4,
        nu_num: 1,
        nu_den: 10,
        a_num: 1,
        a_den: 2,
        eta_margin_num: 4,
        eta_margin_den: 5,
        k_norm_num: 2,
        k_norm_den: 1,
        v_sq_floor_num: 2,
        v_sq_floor_den: 5,
    };
    let s2 = verify_beltrami_viscosity_nonvanishing(visc_k2).expect("kappa=2 viscosity passes");
    assert!(s2.has_negative_ql_modes);
    assert!(!s2.used_zero_ql_lattice_bound);

    // Regression: for kappa^2 = 2, the exact lattice value Gamma_QL(2) = sqrt(2) - 1 < 1/2 = kappa^2 / 4,
    // yet the verifier intentionally uses the conservative kappa^2 / 4 fallback and sets
    // `used_zero_ql_lattice_bound == false` (rejecting margins that rely on sqrt(2) - 1).
    let visc_ksq2 = BeltramiViscosityParams {
        kappa_sq: 2,
        nu_num: 1,
        nu_den: 5,
        a_num: 1,
        a_den: 2,
        eta_margin_num: 4,
        eta_margin_den: 5,
        k_norm_num: 3,
        k_norm_den: 2,
        v_sq_floor_num: 8,
        v_sq_floor_den: 15,
    };
    let s_ksq2 =
        verify_beltrami_viscosity_nonvanishing(visc_ksq2).expect("kappa^2=2 fallback passes");
    assert!(s_ksq2.has_negative_ql_modes);
    assert!(!s_ksq2.used_zero_ql_lattice_bound);
    assert_eq!(
        verify_beltrami_viscosity_nonvanishing(BeltramiViscosityParams {
            eta_margin_num: 81,
            eta_margin_den: 100,
            ..visc_ksq2
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_beltrami_viscosity_nonvanishing(BeltramiViscosityParams {
            eta_margin_num: 81,
            eta_margin_den: 100,
            ..visc_k2
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_beltrami_viscosity_nonvanishing(BeltramiViscosityParams {
            v_sq_floor_num: 41,
            v_sq_floor_den: 100,
            ..visc_k2
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_beltrami_viscosity_nonvanishing(BeltramiViscosityParams {
            k_norm_num: 19,
            k_norm_den: 10,
            ..visc_k2
        }),
        Err(Domain)
    );

    let s1 = verify_beltrami_viscosity_nonvanishing(BeltramiViscosityParams {
        kappa_sq: 1,
        nu_num: 10,
        nu_den: 1,
        a_num: 1,
        a_den: 10,
        eta_margin_num: 1,
        eta_margin_den: 1,
        k_norm_num: 1,
        k_norm_den: 1,
        v_sq_floor_num: 1,
        v_sq_floor_den: 1,
    })
    .expect("kappa=1 has Gamma_QL = 0");
    assert!(!s1.has_negative_ql_modes);
    assert!(s1.used_zero_ql_lattice_bound);

    let contour = BeltramiContourGateParams {
        q_high_num: 1,
        q_high_den: 5,
        a_num: 1,
        a_den: 2,
        g0_num: 5,
        g0_den: 2,
        eta_lh_num: 3,
        eta_lh_den: 2,
        r_q_num: 1,
        r_q_den: 20,
        e_round_num: 1,
        e_round_den: 100,
        eps_num: 1,
        eps_den: 2,
        g_schur_num: 5,
        g_schur_den: 1,
    };
    let cs = verify_beltrami_uniform_contour_gate(contour).expect("contour gate valid");
    assert!(cs.homotopy_contraction_certified && cs.uniform_resolvent_transfer_certified);
    assert_eq!(
        verify_beltrami_uniform_contour_gate(BeltramiContourGateParams {
            eps_num: 39,
            eps_den: 100,
            ..contour
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_beltrami_uniform_contour_gate(BeltramiContourGateParams {
            g_schur_num: 49,
            g_schur_den: 10,
            ..contour
        }),
        Err(MarginFailed)
    );

    assert_eq!(verify_stagnation_ray_blowup_time(2, 1, 1, 1, 1, 2), Ok(()));
    assert_eq!(
        verify_stagnation_ray_blowup_time(2, 1, 1, 1, 49, 100),
        Err(MarginFailed)
    );
    assert_eq!(verify_stagnation_ray_blowup_time(7, 5, 1, 1, 5, 7), Ok(()));
    assert_eq!(
        verify_stagnation_ray_blowup_time(7, 5, 3, 2, 10, 21),
        Ok(())
    );
    assert_eq!(
        verify_stagnation_ray_blowup_time(7, 5, 3, 2, 99, 210),
        Err(MarginFailed)
    );
}

// ---------------------------------------------------------------------------
// &: Weighted energy, skew rescue, normal-Gram, RAM
// ---------------------------------------------------------------------------

#[test]
fn weighted_energy_rescue_and_normal_gram_incomparability() {
    let rescued = PerturbedSkewEnergyParams {
        a_num: 1,
        a_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        delta_num: 1,
        delta_den: 15,
        sigma_num: 289,
        sigma_den: 300,
        dh_num: 900,
        dh_den: 899,
        dl_num: 900,
        dl_den: 899,
    };
    assert_eq!(verify_perturbed_skew_energy_floor(rescued), Ok(()));
    assert_eq!(
        verify_perturbed_skew_energy_floor(PerturbedSkewEnergyParams {
            sigma_num: 29,
            sigma_den: 30,
            ..rescued
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_perturbed_skew_energy_floor(PerturbedSkewEnergyParams {
            dh_num: 1,
            dh_den: 1,
            ..rescued
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_perturbed_skew_energy_floor(PerturbedSkewEnergyParams {
            delta_num: 2,
            delta_den: 1,
            sigma_num: 1,
            sigma_den: 1000,
            dh_num: 1000,
            dh_den: 1,
            dl_num: 1000,
            dl_den: 1,
            ..rescued
        }),
        Err(MarginFailed)
    );

    // Asymmetric diagonal margins: a = 2, alpha = 1, delta = 1, sigma = 1/2 gives
    // 4*a*alpha - delta^2 = 7, so exact opposite-Schur floors are dh >= 8/7 and dl >= 4/7.
    let asym = PerturbedSkewEnergyParams {
        a_num: 2,
        a_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        delta_num: 1,
        delta_den: 1,
        sigma_num: 1,
        sigma_den: 2,
        dh_num: 8,
        dh_den: 7,
        dl_num: 4,
        dl_den: 7,
    };
    assert_eq!(verify_perturbed_skew_energy_floor(asym), Ok(()));
    assert_eq!(
        verify_perturbed_skew_energy_floor(PerturbedSkewEnergyParams {
            dh_num: 79,
            dh_den: 70,
            ..asym
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_perturbed_skew_energy_floor(PerturbedSkewEnergyParams {
            dl_num: 39,
            dl_den: 70,
            ..asym
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_perturbed_skew_energy_floor(PerturbedSkewEnergyParams {
            sigma_num: 1,
            sigma_den: 1,
            ..asym
        }),
        Err(MarginFailed)
    );

    let rescue_audit = verify_weighted_skew_rescue_and_spread_barrier(WeightedSkewRescueParams {
        a_num: 1,
        a_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        b1_num: 10,
        b1_den: 1,
        c1_num: 7,
        c1_den: 1,
        b2_num: 10,
        b2_den: 1,
        c2_num: 7,
        c2_den: 1,
        rho_num: 5,
        rho_den: 6,
    })
    .expect("rescue audit valid");
    assert!(!rescue_audit.euclidean_energy_passes);
    assert!(rescue_audit.candidate_rho_energy_passes);
    assert!(!rescue_audit.triangle_bound_passes);
    assert!(rescue_audit.exact_weighted_defect_beats_triangle);
    assert!(rescue_audit.scalar_weight_rescue_exists);

    // Regression (P2): non-unit coordinate scaling W_rho = diag(rho I_L, I_H) (inner-product matrix
    // diag(rho^2 I_L, I_H)) on a = alpha = 1, b1 = b2 = 16, c1 = c2 = 1:
    // - Coordinate scale rho = 1/4 gives B_rho = 4, C_rho = -4, Delta_rho = 0 (passes rescue AND energy gate).
    // - Confusing rho with sqrt(inner-product weight) = 1/2 gives B_rho = 8, C_rho = -2, |Delta_rho| = 6 (fails).
    let coord_exact = verify_weighted_skew_rescue_and_spread_barrier(WeightedSkewRescueParams {
        a_num: 1,
        a_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        b1_num: 16,
        b1_den: 1,
        c1_num: 1,
        c1_den: 1,
        b2_num: 16,
        b2_den: 1,
        c2_num: 1,
        c2_den: 1,
        rho_num: 1,
        rho_den: 4,
    })
    .expect("coordinate scale rho=1/4 valid");
    assert!(!coord_exact.euclidean_energy_passes);
    assert!(coord_exact.candidate_rho_energy_passes && coord_exact.scalar_weight_rescue_exists);
    assert_eq!(
        verify_perturbed_skew_energy_floor(PerturbedSkewEnergyParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            delta_num: 0,
            delta_den: 1,
            sigma_num: 99,
            sigma_den: 100,
            dh_num: 1,
            dh_den: 1,
            dl_num: 1,
            dl_den: 1,
        }),
        Ok(())
    );
    let coord_sqrt_mismatch =
        verify_weighted_skew_rescue_and_spread_barrier(WeightedSkewRescueParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            b1_num: 16,
            b1_den: 1,
            c1_num: 1,
            c1_den: 1,
            b2_num: 16,
            b2_den: 1,
            c2_num: 1,
            c2_den: 1,
            rho_num: 1,
            rho_den: 2,
        })
        .expect("coordinate scale rho=1/2 valid");
    assert!(!coord_sqrt_mismatch.candidate_rho_energy_passes);
    assert_eq!(
        verify_perturbed_skew_energy_floor(PerturbedSkewEnergyParams {
            a_num: 1,
            a_den: 1,
            alpha_num: 1,
            alpha_den: 1,
            delta_num: 6,
            delta_den: 1,
            sigma_num: 1,
            sigma_den: 100,
            dh_num: 100,
            dh_den: 1,
            dl_num: 100,
            dl_den: 1,
        }),
        Err(MarginFailed)
    );

    let spread_blocked = verify_weighted_skew_rescue_and_spread_barrier(WeightedSkewRescueParams {
        a_num: 1,
        a_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        b1_num: 4,
        b1_den: 1,
        c1_num: 1,
        c1_den: 1,
        b2_num: 1,
        b2_den: 1,
        c2_num: 4,
        c2_den: 1,
        rho_num: 1,
        rho_den: 1,
    })
    .expect("spread audit valid");
    assert!(!spread_blocked.euclidean_energy_passes);
    assert!(!spread_blocked.candidate_rho_energy_passes);
    assert!(!spread_blocked.scalar_weight_rescue_exists);

    // Exact barrier equality (a = alpha = 1, (b1, c1, b2, c2) = (3, 1, 1, 3)): both sides equal 64,
    // so strict positivity fails (`scalar_weight_rescue_exists == false`), while b1 = 299/100 passes.
    let spread_eq = verify_weighted_skew_rescue_and_spread_barrier(WeightedSkewRescueParams {
        a_num: 1,
        a_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        b1_num: 3,
        b1_den: 1,
        c1_num: 1,
        c1_den: 1,
        b2_num: 1,
        b2_den: 1,
        c2_num: 3,
        c2_den: 1,
        rho_num: 1,
        rho_den: 1,
    })
    .expect("barrier equality valid");
    assert!(!spread_eq.scalar_weight_rescue_exists);
    let spread_strict = verify_weighted_skew_rescue_and_spread_barrier(WeightedSkewRescueParams {
        a_num: 1,
        a_den: 1,
        alpha_num: 1,
        alpha_den: 1,
        b1_num: 299,
        b1_den: 100,
        c1_num: 1,
        c1_den: 1,
        b2_num: 1,
        b2_den: 1,
        c2_num: 3,
        c2_den: 1,
        rho_num: 1,
        rho_den: 1,
    })
    .expect("just inside barrier valid");
    assert!(spread_strict.scalar_weight_rescue_exists);

    let gram_w = NormalGramFloorParams {
        ell_l_num: 50,
        ell_l_den: 1,
        ell_h_num: 101,
        ell_h_den: 1,
        e_num: 3,
        e_den: 1,
        sigma_num: 7,
        sigma_den: 1,
    };
    assert_eq!(verify_normal_gram_singular_floor(gram_w), Ok(()));
    assert_eq!(
        verify_normal_gram_singular_floor(NormalGramFloorParams {
            sigma_num: 71,
            sigma_den: 10,
            ..gram_w
        }),
        Err(MarginFailed)
    );
    // Strict cross-Gram determinant boundary: ell_L = ell_H = 2, sigma = 1 =>
    // (ell_L - sigma^2) * (ell_H - sigma^2) = 1, so e = 1 fails while e = 99/100 passes.
    let gram_edge = NormalGramFloorParams {
        ell_l_num: 2,
        ell_l_den: 1,
        ell_h_num: 2,
        ell_h_den: 1,
        e_num: 1,
        e_den: 1,
        sigma_num: 1,
        sigma_den: 1,
    };
    assert_eq!(
        verify_normal_gram_singular_floor(gram_edge),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_normal_gram_singular_floor(NormalGramFloorParams {
            e_num: 99,
            e_den: 100,
            ..gram_edge
        }),
        Ok(())
    );
    assert_eq!(
        verify_normal_gram_singular_floor(NormalGramFloorParams {
            ell_h_num: 1,
            ell_h_den: 1,
            e_num: 0,
            e_den: 1,
            ..gram_edge
        }),
        Err(MarginFailed)
    );

    let rot_fail = audit_rotation_normal_gram_collapse(2, 1, 1, 1).expect("rotation audit valid");
    assert!(rot_fail.energy_floor_certified && rot_fail.normal_gram_collapses);
    let rot_ok = audit_rotation_normal_gram_collapse(2, 1, 1, 2).expect("subthreshold valid");
    assert!(rot_ok.energy_floor_certified && !rot_ok.normal_gram_collapses);
    let rot_edge = audit_rotation_normal_gram_collapse(5, 3, 3, 4).expect("boundary valid");
    assert!(rot_edge.normal_gram_collapses);
}

#[test]
fn transfer_contraction_spatial_budgets_and_chebyshev_crossover() {
    let transfer = SchurTransferParams {
        s_num: 1,
        s_den: 64,
        lambda_h_num: 4,
        lambda_h_den: 1,
        t_num: 15,
        t_den: 1,
        gamma_h_num: 1,
        gamma_h_den: 30,
        alpha_num: 1,
        alpha_den: 2,
        eta_z_num: 1,
        eta_z_den: 10,
        g_hat_num: 2,
        g_hat_den: 1,
        b_num: 5,
        b_den: 1,
        r_agg_num: 1,
        r_agg_den: 100,
        e_asm_num: 0,
        e_asm_den: 1,
        eps_num: 3,
        eps_den: 10,
        g_schur_num: 20,
        g_schur_den: 7,
    };
    assert_eq!(
        verify_high_block_residual_and_schur_transfer(transfer),
        Ok(())
    );
    // Regression (P1): nonzero assembly/rounding error e_asm = 1/20 raises transfer bound to 4/10.
    assert_eq!(
        verify_high_block_residual_and_schur_transfer(SchurTransferParams {
            e_asm_num: 1,
            e_asm_den: 20,
            ..transfer
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_high_block_residual_and_schur_transfer(SchurTransferParams {
            e_asm_num: 1,
            e_asm_den: 20,
            eps_num: 4,
            eps_den: 10,
            g_schur_num: 10,
            g_schur_den: 3,
            ..transfer
        }),
        Ok(())
    );
    assert_eq!(
        verify_high_block_residual_and_schur_transfer(SchurTransferParams {
            alpha_num: 5,
            alpha_den: 8,
            ..transfer
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_high_block_residual_and_schur_transfer(SchurTransferParams {
            eps_num: 29,
            eps_den: 100,
            ..transfer
        }),
        Err(MarginFailed)
    );
    // Independent rejections of final g_schur_upper and high-block accretivity (larger gamma_h).
    assert_eq!(
        verify_high_block_residual_and_schur_transfer(SchurTransferParams {
            g_schur_num: 19,
            g_schur_den: 7,
            ..transfer
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_high_block_residual_and_schur_transfer(SchurTransferParams {
            gamma_h_num: 1,
            gamma_h_den: 25,
            ..transfer
        }),
        Err(MarginFailed)
    );

    let four_gib: u64 = 4_u64 << 30;
    let base_fs = FourierShiftBudgetParams {
        r_e_num: 1,
        r_e_den: 2,
        c_e_num: 1,
        c_e_den: 2,
        q_h_num: 1,
        q_h_den: 2,
        steps: 27,
        tol_num: 1,
        tol_den: 100_000_000,
        grid_n: 64,
        low_dim: 2000,
        candidate: SpatialCandidateKind::Symbol20Shifts,
        budget_bytes: four_gib,
    };
    let s20 = verify_fourier_shift_contraction_and_spatial_budget(base_fs)
        .expect("20-shift n=64 fits < 4 GiB and 27 steps hit 1e-8");
    assert_eq!(s20.base_payload_bytes, 1_930_097_664);
    assert_eq!(s20.total_reserved_bytes, 3_909_809_152);
    // Regression (P2): unreduced equivalent fraction 500_000 / 1_000_000 matches 1/2 without overflow.
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            q_h_num: 500_000,
            q_h_den: 1_000_000,
            ..base_fs
        }),
        Ok(s20)
    );
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            q_h_num: 500_000,
            q_h_den: 1_000_000,
            steps: 26,
            ..base_fs
        }),
        Err(MarginFailed)
    );
    // Asymmetric Schur test boundary: r_e = 1/4, q_h = 1/2 => r_e * c_e <= q_h^2 = 1/4 passes at
    // c_e = 1 and rejects at c_e = 5/4 while keeping budget and step-count checks satisfied.
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            r_e_num: 1,
            r_e_den: 4,
            c_e_num: 1,
            c_e_den: 1,
            ..base_fs
        }),
        Ok(s20)
    );
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            r_e_num: 1,
            r_e_den: 4,
            c_e_num: 5,
            c_e_den: 4,
            ..base_fs
        }),
        Err(MarginFailed)
    );
    // Regression (P2): reduced max-cap fractions at 64 steps evaluate exactly without overflow:
    // (749_001 / 1_000_000)^64 < 10^-8 => Ok; (749_999 / 1_000_000)^64 > 10^-8 => MarginFailed!
    assert!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            r_e_num: 749_001,
            r_e_den: 1_000_000,
            c_e_num: 749_001,
            c_e_den: 1_000_000,
            q_h_num: 749_001,
            q_h_den: 1_000_000,
            steps: 64,
            ..base_fs
        })
        .is_ok()
    );
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            r_e_num: 749_999,
            r_e_den: 1_000_000,
            c_e_num: 749_999,
            c_e_den: 1_000_000,
            q_h_num: 749_999,
            q_h_den: 1_000_000,
            steps: 64,
            ..base_fs
        }),
        Err(MarginFailed)
    );
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            r_e_num: 999_983,
            r_e_den: 999_999,
            c_e_num: 999_983,
            c_e_den: 999_999,
            q_h_num: 999_983,
            q_h_den: 999_999,
            steps: 64,
            ..base_fs
        }),
        Err(MarginFailed)
    );
    // Regression (P2): caller budget_bytes below 4 GiB is enforced exactly (passes at
    // s20.total_reserved_bytes and rejects one byte below it).
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            budget_bytes: s20.total_reserved_bytes,
            ..base_fs
        }),
        Ok(s20)
    );
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            budget_bytes: s20.total_reserved_bytes - 1,
            ..base_fs
        }),
        Err(MarginFailed)
    );
    // Regression (P2): oversized caller budget (16 GiB) cannot bypass strict < 4 GiB workstation cap.
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            grid_n: 128,
            low_dim: 1,
            candidate: SpatialCandidateKind::NormalEquation,
            budget_bytes: 16_u64 << 30,
            ..base_fs
        }),
        Err(MarginFailed)
    );
    // Regression (P2): JacobiSide2 uses disjoint 2x2x2 blocks and must reject odd grid sizes (n = 85).
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            grid_n: 85,
            low_dim: 1,
            candidate: SpatialCandidateKind::JacobiSide2,
            ..base_fs
        }),
        Err(Domain)
    );
    let s_jac = verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
        grid_n: 64,
        low_dim: 2000,
        candidate: SpatialCandidateKind::JacobiSide2,
        ..base_fs
    })
    .expect("even n=64 JacobiSide2 passes < 4 GiB");
    assert!(s_jac.total_reserved_bytes < MAX_SPATIAL_BUDGET_BYTES);
    assert_eq!(
        verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
            steps: 26,
            ..base_fs
        }),
        Err(MarginFailed)
    );
    let s_frozen = verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
        candidate: SpatialCandidateKind::FrozenSymbol,
        ..base_fs
    })
    .expect("frozen symbol n=64 valid");
    assert_eq!(s_frozen.total_reserved_bytes, 2_475_357_184);
    let s_ritz = verify_fourier_shift_contraction_and_spatial_budget(FourierShiftBudgetParams {
        steps: 0,
        tol_num: 0,
        tol_den: 0,
        candidate: SpatialCandidateKind::RitzRank32,
        ..base_fs
    })
    .expect("steps=0 skips tol check and RitzRank32 fits < 4 GiB");
    assert!(s_ritz.total_reserved_bytes < MAX_SPATIAL_BUDGET_BYTES);

    assert_eq!(
        verify_strong_coupling_chebyshev_crossover(2, 16_465, 64),
        Ok((131_724, false))
    );
    assert_eq!(
        verify_strong_coupling_chebyshev_crossover(2, 16_465, 131_724),
        Ok((131_724, false))
    );
    assert_eq!(
        verify_strong_coupling_chebyshev_crossover(2, 16_465, 131_725),
        Ok((131_724, true))
    );
}

// ---------------------------------------------------------------------------
// &: Channels, periodic, inertia, chordal
// ---------------------------------------------------------------------------

#[test]
fn channel_optima_dichotomy_and_orthogonal_minimax() {
    // benchmark: alpha = 15/34, kappa = 17/14, p = 2/7, d = 3/11 =>
    // c_* = 82671 / 67522, f_* = 1898884 / 1014101 (~1.87248).
    let bench_c_star = RobustChannelKypParams {
        alpha_num: 15,
        alpha_den: 34,
        kappa_num: 17,
        kappa_den: 14,
        p_num: 2,
        p_den: 7,
        d_num: 3,
        d_den: 11,
        mu_l_num: 749,
        mu_l_den: 400,
        c_num: 82_671,
        c_den: 67_522,
    };
    let rb = verify_robust_channel_kyp_closure(bench_c_star).expect("benchmark valid");
    assert!(
        rb.optimal_gate_passes
            && rb.candidate_in_pd_interval
            && rb.candidate_gate_passes
            && rb.candidate_equals_c_star
    );
    // Using c_p = 255/196 instead of c_* at tight mu_L = 749/400 fails candidate gate while optimal passes.
    let rb_cp = verify_robust_channel_kyp_closure(RobustChannelKypParams {
        c_num: 255,
        c_den: 196,
        ..bench_c_star
    })
    .expect("benchmark at c_p valid");
    assert!(rb_cp.optimal_gate_passes && rb_cp.candidate_in_pd_interval);
    assert!(!rb_cp.candidate_gate_passes && !rb_cp.candidate_equals_c_star);
    // Exact coupled boundary null vector witness: alpha=kappa=1, p=1, d=0, c=2, mu_L=1/3 => fails strict.
    let boundary = verify_robust_channel_kyp_closure(RobustChannelKypParams {
        alpha_num: 1,
        alpha_den: 1,
        kappa_num: 1,
        kappa_den: 1,
        p_num: 1,
        p_den: 1,
        d_num: 0,
        d_den: 1,
        mu_l_num: 1,
        mu_l_den: 3,
        c_num: 2,
        c_den: 1,
    })
    .expect("boundary check valid");
    assert!(
        !boundary.optimal_gate_passes
            && boundary.candidate_in_pd_interval
            && !boundary.candidate_gate_passes
            && boundary.candidate_equals_c_star
    );
    // Candidate c outside PD interval via both 4*alpha*c <= 1 (c = 1/4) and Delta(c) <= 0 (c = 4).
    let out_low = verify_robust_channel_kyp_closure(RobustChannelKypParams {
        alpha_num: 1,
        alpha_den: 1,
        kappa_num: 1,
        kappa_den: 1,
        p_num: 1,
        p_den: 1,
        d_num: 0,
        d_den: 1,
        mu_l_num: 1,
        mu_l_den: 1,
        c_num: 1,
        c_den: 4,
    })
    .expect("c=1/4 out of PD valid");
    assert!(
        out_low.optimal_gate_passes
            && !out_low.candidate_in_pd_interval
            && !out_low.candidate_gate_passes
    );
    let out_high = verify_robust_channel_kyp_closure(RobustChannelKypParams {
        alpha_num: 1,
        alpha_den: 1,
        kappa_num: 1,
        kappa_den: 1,
        p_num: 1,
        p_den: 1,
        d_num: 0,
        d_den: 1,
        mu_l_num: 1,
        mu_l_den: 1,
        c_num: 4,
        c_den: 1,
    })
    .expect("c=4 out of PD valid");
    assert!(
        out_high.optimal_gate_passes
            && !out_high.candidate_in_pd_interval
            && !out_high.candidate_gate_passes
    );
    // Domain rejections: 4*alpha^2*kappa^2 <= 1 and (p, d) = (0, 0).
    assert_eq!(
        verify_robust_channel_kyp_closure(RobustChannelKypParams {
            alpha_num: 1,
            alpha_den: 2,
            kappa_num: 1,
            kappa_den: 1,
            ..bench_c_star
        }),
        Err(Domain)
    );
    assert_eq!(
        verify_robust_channel_kyp_closure(RobustChannelKypParams {
            p_num: 0,
            d_num: 0,
            ..bench_c_star
        }),
        Err(Domain)
    );

    // Witness 1: opposite-sign (10, -1) at alpha=kappa=1 => Q_sign = 61 > 0,
    // PrimaryBranchInterior exiting [c_d, c_p] with minimum 64/3 (65/3 passes, 64/3 fails strict).
    let s_single_phase = classify_signed_channel_kyp_optimum(SignedChannelParams {
        alpha_num: 1,
        alpha_den: 1,
        kappa_num: 1,
        kappa_den: 1,
        ep_num: 10,
        ep_den: 1,
        ed_num: -1,
        ed_den: 1,
        mu_l_num: 65,
        mu_l_den: 3,
    })
    .expect("(10,-1) valid");
    assert_eq!(
        s_single_phase,
        SignedChannelRegime::PrimaryBranchInterior {
            exits_cd_cp_interval: true,
            coupled_gate_passes: true,
        }
    );
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 10,
            ep_den: 1,
            ed_num: -1,
            ed_den: 1,
            mu_l_num: 64,
            mu_l_den: 3,
        }),
        Ok(SignedChannelRegime::PrimaryBranchInterior {
            exits_cd_cp_interval: true,
            coupled_gate_passes: false,
        })
    );
    // Same-sign PrimaryBranchInterior: (1, 1) at alpha=kappa=1 => min = (1+2)^2 / 3 = 3.
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 1,
            ep_den: 1,
            ed_num: 1,
            ed_den: 1,
            mu_l_num: 31,
            mu_l_den: 10,
        }),
        Ok(SignedChannelRegime::PrimaryBranchInterior {
            exits_cd_cp_interval: false,
            coupled_gate_passes: true,
        })
    );
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 1,
            ep_den: 1,
            ed_num: 1,
            ed_den: 1,
            mu_l_num: 3,
            mu_l_den: 1,
        }),
        Ok(SignedChannelRegime::PrimaryBranchInterior {
            exits_cd_cp_interval: false,
            coupled_gate_passes: false,
        })
    );

    // Witness 2: (5/2, -1) at alpha=kappa=1 => Q_sign = -11/4 < 0, dual attains 1.
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 5,
            ep_den: 2,
            ed_num: -1,
            ed_den: 1,
            mu_l_num: 1,
            mu_l_den: 1,
        }),
        Ok(SignedChannelRegime::DualBranchInterior {
            primary_vertical_asymptote: false,
            coupled_gate_passes: false,
        })
    );
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 5,
            ep_den: 2,
            ed_num: -1,
            ed_den: 1,
            mu_l_num: 101,
            mu_l_den: 100,
        }),
        Ok(SignedChannelRegime::DualBranchInterior {
            primary_vertical_asymptote: false,
            coupled_gate_passes: true,
        })
    );

    // Witness 3: (2, -1) at alpha=kappa=1 => u = 0 (vertical asymptote of c1), dual attains 1.
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 2,
            ep_den: 1,
            ed_num: -1,
            ed_den: 1,
            mu_l_num: 101,
            mu_l_den: 100,
        }),
        Ok(SignedChannelRegime::DualBranchInterior {
            primary_vertical_asymptote: true,
            coupled_gate_passes: true,
        })
    );
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 2,
            ep_den: 1,
            ed_num: -1,
            ed_den: 1,
            mu_l_num: 1,
            mu_l_den: 1,
        }),
        Ok(SignedChannelRegime::DualBranchInterior {
            primary_vertical_asymptote: true,
            coupled_gate_passes: false,
        })
    );

    // Witness 4: exact rational singular boundary Q_sign == 0 at alpha = 5/8, kappa = 1, (2, -1).
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 5,
            alpha_den: 8,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 2,
            ep_den: 1,
            ed_num: -1,
            ed_den: 1,
            mu_l_num: 101,
            mu_l_den: 100,
        }),
        Ok(SignedChannelRegime::SingularBoundaryUnattained {
            strict_infimum_gate_passes: true,
        })
    );
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 5,
            alpha_den: 8,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 2,
            ep_den: 1,
            ed_num: -1,
            ed_den: 1,
            mu_l_num: 1,
            mu_l_den: 1,
        }),
        Ok(SignedChannelRegime::SingularBoundaryUnattained {
            strict_infimum_gate_passes: false,
        })
    );
    assert_eq!(
        classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: 1,
            alpha_den: 2,
            kappa_num: 1,
            kappa_den: 1,
            ep_num: 1,
            ep_den: 1,
            ed_num: 0,
            ed_den: 1,
            mu_l_num: 1,
            mu_l_den: 1,
        }),
        Err(Domain)
    );

    // orthogonal two-channel 3-regime witnesses at alpha = kappa = 1 (mu = 3, 2 mu + 1 = 7):
    // Regime I (p = 1, d = 1 => k^2 p^2 = 1 <= 1): D-dominated at c_d, min = 4/3.
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 1,
            p_den: 1,
            d_num: 1,
            d_den: 1,
            mu_l_num: 4,
            mu_l_den: 3,
        }),
        Ok(OrthogonalChannelRegime::DDominatedAtCd {
            coupled_gate_passes: false,
        })
    );
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 1,
            p_den: 1,
            d_num: 1,
            d_den: 1,
            mu_l_num: 41,
            mu_l_den: 30,
        }),
        Ok(OrthogonalChannelRegime::DDominatedAtCd {
            coupled_gate_passes: true,
        })
    );
    // Regime II (p = 2, d = 1 => 1 < 4 < 7): crossover at c_eq = 5/4, min = 64/39.
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 2,
            p_den: 1,
            d_num: 1,
            d_den: 1,
            mu_l_num: 65,
            mu_l_den: 39,
        }),
        Ok(OrthogonalChannelRegime::IncompatibleCrossoverAtCeq {
            coupled_gate_passes: true,
        })
    );
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 2,
            p_den: 1,
            d_num: 1,
            d_den: 1,
            mu_l_num: 64,
            mu_l_den: 39,
        }),
        Ok(OrthogonalChannelRegime::IncompatibleCrossoverAtCeq {
            coupled_gate_passes: false,
        })
    );
    // Non-unit kappa Regime II regression (benchmark alpha=15/34, kappa=17/14, p=7/8, d=1):
    // exact crossover minimax is f_eq = 451584 / 83687 (~5.396107); 54/10 passes, 539/100 fails.
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 15,
            alpha_den: 34,
            kappa_num: 17,
            kappa_den: 14,
            p_num: 7,
            p_den: 8,
            d_num: 1,
            d_den: 1,
            mu_l_num: 54,
            mu_l_den: 10,
        }),
        Ok(OrthogonalChannelRegime::IncompatibleCrossoverAtCeq {
            coupled_gate_passes: true,
        })
    );
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 15,
            alpha_den: 34,
            kappa_num: 17,
            kappa_den: 14,
            p_num: 7,
            p_den: 8,
            d_num: 1,
            d_den: 1,
            mu_l_num: 539,
            mu_l_den: 100,
        }),
        Ok(OrthogonalChannelRegime::IncompatibleCrossoverAtCeq {
            coupled_gate_passes: false,
        })
    );
    // Exact Regime II/III Pell boundary: alpha = 5/2, kappa = 1, d = 1 => 8*alpha^2*kappa^2 - 1 = 49 = 7^2.
    // p = 7 lands in PDominatedAtCp (min = 49/24), while p = 699/100 stays in IncompatibleCrossoverAtCeq.
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 5,
            alpha_den: 2,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 7,
            p_den: 1,
            d_num: 1,
            d_den: 1,
            mu_l_num: 49,
            mu_l_den: 24,
        }),
        Ok(OrthogonalChannelRegime::PDominatedAtCp {
            coupled_gate_passes: false,
        })
    );
    assert!(matches!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 5,
            alpha_den: 2,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 699,
            p_den: 100,
            d_num: 1,
            d_den: 1,
            mu_l_num: 10,
            mu_l_den: 1,
        }),
        Ok(OrthogonalChannelRegime::IncompatibleCrossoverAtCeq {
            coupled_gate_passes: true,
        })
    ));
    // Regime III (p = 3, d = 1 => 9 >= 7): P-dominated at c_p, min = 9/3 = 3.
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 3,
            p_den: 1,
            d_num: 1,
            d_den: 1,
            mu_l_num: 31,
            mu_l_den: 10,
        }),
        Ok(OrthogonalChannelRegime::PDominatedAtCp {
            coupled_gate_passes: true,
        })
    );
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 1,
            alpha_den: 1,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 3,
            p_den: 1,
            d_num: 1,
            d_den: 1,
            mu_l_num: 3,
            mu_l_den: 1,
        }),
        Ok(OrthogonalChannelRegime::PDominatedAtCp {
            coupled_gate_passes: false,
        })
    );
    assert_eq!(
        classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
            alpha_num: 1,
            alpha_den: 2,
            kappa_num: 1,
            kappa_den: 1,
            p_num: 1,
            p_den: 1,
            d_num: 1,
            d_den: 1,
            mu_l_num: 10,
            mu_l_den: 1,
        }),
        Err(Domain)
    );
}

#[test]
fn periodic_barrier_haynsworth_and_chordal_collapse() {
    // optimal single-phase construction at M = 64: P_max = 65, eps = 1 attains P_max/eps = M + 1,
    // strictly beating the 3M/2 = 96; d_low = 1488, r_nilp = 4 => worst-case rank = 1116;
    // rank_r = 96 fits < 1 GiB (exact value 816_032_768 bytes = 0.759990 GiB).
    let one_gib: u64 = MAX_TEMPORAL_BUDGET_BYTES;
    let opt_p = PeriodicAmortizationParams {
        period_m: 64,
        active_phases_s: 1,
        p_max_num: 65,
        p_max_den: 1,
        eps_num: 1,
        eps_den: 1,
        d_low: 1488,
        nilpotent_index_r: 4,
        rank_r: 96,
        budget_bytes: one_gib,
    };
    let ps = verify_periodic_amortization_and_temporal_budget(opt_p).expect("M=64 optimal valid");
    assert!(ps.attains_optimal_condition_floor);
    assert!(ps.strictly_beats_single_phase_ratio);
    assert_eq!(ps.worst_case_static_nilpotent_rank, 1116);
    assert_eq!(ps.temporal_allocation_bytes, 816_032_768);

    // Caller budget_bytes below 1 GiB enforced exactly: passes at exact reservation, fails 1 byte below.
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            budget_bytes: ps.temporal_allocation_bytes,
            ..opt_p
        }),
        Ok(ps)
    );
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            budget_bytes: ps.temporal_allocation_bytes - 1,
            ..opt_p
        }),
        Err(MarginFailed)
    );
    // Zero budget_bytes, zero rank_r, and 1D d_low = 1 (always diagonal) fail Domain.
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            budget_bytes: 0,
            ..opt_p
        }),
        Err(Domain)
    );
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            rank_r: 0,
            ..opt_p
        }),
        Err(Domain)
    );
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            d_low: 1,
            nilpotent_index_r: 1,
            rank_r: 1,
            ..opt_p
        }),
        Err(Domain)
    );
    // Violating universal floor (claiming P_max/eps = 64 < 65 at M=64, s=1) rejected.
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            p_max_num: 64,
            ..opt_p
        }),
        Err(MarginFailed)
    );
    // the rank = 192 at M = 64 exceeds 1 GiB -> rejected EVEN when caller passes 2 GiB!
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            rank_r: 192,
            budget_bytes: 2 * one_gib,
            ..opt_p
        }),
        Err(MarginFailed)
    );
    // Exact 1 GiB strict hard-cap boundary: M = 687, d_low = 7030, rank_r = 2 reserves exactly
    // 1 GiB (1_073_741_824 bytes), so strict `< 1 GiB` rejects even with budget = 2 GiB, while
    // d_low = 7029 passes cleanly.
    let exact_1gib = PeriodicAmortizationParams {
        period_m: 687,
        active_phases_s: 1,
        p_max_num: 688,
        p_max_den: 1,
        eps_num: 1,
        eps_den: 1,
        d_low: 7030,
        nilpotent_index_r: 2,
        rank_r: 2,
        budget_bytes: 2 * one_gib,
    };
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(exact_1gib),
        Err(MarginFailed)
    );
    let below_1gib = verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
        d_low: 7029,
        ..exact_1gib
    })
    .expect("d_low=7029 lies strictly below 1 GiB");
    assert!(below_1gib.temporal_allocation_bytes < one_gib);
    // Multi-phase s = 4 at M = 64: floor is 1 + 64/4 = 17; 17 passes, 1699/100 fails.
    let multi = verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
        active_phases_s: 4,
        p_max_num: 17,
        p_max_den: 1,
        ..opt_p
    })
    .expect("M=64 s=4 optimal valid");
    assert!(multi.attains_optimal_condition_floor && !multi.strictly_beats_single_phase_ratio);
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            active_phases_s: 4,
            p_max_num: 1699,
            p_max_den: 100,
            ..opt_p
        }),
        Err(MarginFailed)
    );
    // M = 2 tie (1 + M = 3 == 3 M / 2 => strictly_beats false) vs M = 3 (4 < 9/2 => true).
    let m2 = verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
        period_m: 2,
        p_max_num: 3,
        ..opt_p
    })
    .expect("M=2 tie valid");
    assert!(m2.attains_optimal_condition_floor && !m2.strictly_beats_single_phase_ratio);
    let m3 = verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
        period_m: 3,
        p_max_num: 4,
        ..opt_p
    })
    .expect("M=3 beats valid");
    assert!(m3.attains_optimal_condition_floor && m3.strictly_beats_single_phase_ratio);
    // Regression (P1): non-dividing M = 3, s = 2 forces longest cyclic gap ceil(3/2) = 2, so the
    // exact attainable floor is 1 + ceil(3/2) = 3 (rejects fractional average 1 + 3/2 = 5/2!).
    assert_eq!(
        verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
            period_m: 3,
            active_phases_s: 2,
            p_max_num: 5,
            p_max_den: 2,
            ..opt_p
        }),
        Err(MarginFailed)
    );
    let m3s2 = verify_periodic_amortization_and_temporal_budget(PeriodicAmortizationParams {
        period_m: 3,
        active_phases_s: 2,
        p_max_num: 3,
        p_max_den: 1,
        ..opt_p
    })
    .expect("M=3 s=2 attains exact floor 3");
    assert!(m3s2.attains_optimal_condition_floor && !m3s2.strictly_beats_single_phase_ratio);

    // exact indefinite-base Haynsworth witness:
    // K_0 = diag(-1, 2, 3), L = (2, 1, 0)^T, N = (0, 1/2, 1)^T, H = diag(1, -1) (scale = 2).
    let mut k_num = [0_i64; MAX_INERTIA_DIM];
    k_num[0] = -2;
    k_num[1] = 4;
    k_num[2] = 6;
    k_num[3] = 999_999; // trailing ignored slot
    let mut y_num = [[0_i64; 2]; MAX_INERTIA_DIM];
    y_num[0] = [4, 0];
    y_num[1] = [2, 1];
    y_num[2] = [0, 2];
    y_num[3] = [999_999, -999_999]; // trailing ignored slot
    let h_single_phase = verify_haynsworth_signed_inertia_kyp(HaynsworthSignedInertiaParams {
        dim: 3,
        rank: 2,
        scale: 2,
        k_num,
        h_num: [2, -2],
        y_num,
    })
    .expect("indefinite-base witness valid");
    assert_eq!((h_single_phase.base_pos, h_single_phase.base_neg), (2, 1));
    assert_eq!(
        (
            h_single_phase.small_pos,
            h_single_phase.small_neg,
            h_single_phase.small_zero
        ),
        (2, 0, 0)
    );
    assert_eq!(
        (
            h_single_phase.full_pos,
            h_single_phase.full_neg,
            h_single_phase.full_zero
        ),
        (3, 0, 0)
    );
    assert!(h_single_phase.small_is_spd && h_single_phase.full_is_spd);

    // indefinite-base trap: K_0 = diag(-1, -1), L = (2, 0)^T, H = (1) (scale = 1).
    // Small Haynsworth matrix S = (3) > 0 (`small_is_spd == true`), yet K = diag(3, -1) is INDEFINITE.
    let mut k_trap = [0_i64; MAX_INERTIA_DIM];
    k_trap[0] = -1;
    k_trap[1] = -1;
    let mut y_trap = [[0_i64; 2]; MAX_INERTIA_DIM];
    y_trap[0] = [2, 999_999]; // rank=1 ignores col 1
    let h_trap = verify_haynsworth_signed_inertia_kyp(HaynsworthSignedInertiaParams {
        dim: 2,
        rank: 1,
        scale: 1,
        k_num: k_trap,
        h_num: [1, 999_999], // rank=1 ignores h_num[1]
        y_num: y_trap,
    })
    .expect("trap audit valid");
    assert!(h_trap.small_is_spd && !h_trap.full_is_spd);
    assert_eq!(
        (h_trap.full_pos, h_trap.full_neg, h_trap.full_zero),
        (1, 1, 0)
    );

    // Singular and negative-definite 2x2 small Haynsworth inertia branches + rank-1 zero/neg:
    // K_0 = diag(1, 1), Y = I_2, H = diag(-1, -1) => K = 0, S = 0 => (small_zero = 2, full_zero = 2).
    let mut k_id = [0_i64; MAX_INERTIA_DIM];
    k_id[0] = 1;
    k_id[1] = 1;
    let mut y_id = [[0_i64; 2]; MAX_INERTIA_DIM];
    y_id[0] = [1, 0];
    y_id[1] = [0, 1];
    let h_z2 = verify_haynsworth_signed_inertia_kyp(HaynsworthSignedInertiaParams {
        dim: 2,
        rank: 2,
        scale: 1,
        k_num: k_id,
        h_num: [-1, -1],
        y_num: y_id,
    })
    .expect("rank-2 zero S valid");
    assert_eq!((h_z2.small_pos, h_z2.small_neg, h_z2.small_zero), (0, 0, 2));
    assert_eq!((h_z2.full_pos, h_z2.full_neg, h_z2.full_zero), (0, 0, 2));
    // K_0 = diag(1, 1), Y = I_2, H = diag(1, 1) => K = 2 I, S = diag(-2, -2) => small = (0, 2, 0).
    let h_n2 = verify_haynsworth_signed_inertia_kyp(HaynsworthSignedInertiaParams {
        dim: 2,
        rank: 2,
        scale: 1,
        k_num: k_id,
        h_num: [1, 1],
        y_num: y_id,
    })
    .expect("rank-2 neg S valid");
    assert_eq!((h_n2.small_pos, h_n2.small_neg, h_n2.small_zero), (0, 2, 0));
    assert!(h_n2.full_is_spd && !h_n2.small_is_spd);
    // K_0 = diag(1, 1), Y = I_2, H = diag(-1, 1) => K = diag(0, 2), S = diag(0, -2) => small = (0, 1, 1).
    let h_nz = verify_haynsworth_signed_inertia_kyp(HaynsworthSignedInertiaParams {
        dim: 2,
        rank: 2,
        scale: 1,
        k_num: k_id,
        h_num: [-1, 1],
        y_num: y_id,
    })
    .expect("rank-2 (0,1,1) S valid");
    assert_eq!((h_nz.small_pos, h_nz.small_neg, h_nz.small_zero), (0, 1, 1));
    assert_eq!((h_nz.full_pos, h_nz.full_neg, h_nz.full_zero), (1, 0, 1));
    // K_0 = diag(-1, 1), Y = I_2, H = diag(1, -1) => K = diag(0, 0)? Wait: H = diag(2, -1) => K = diag(1, 0), S = diag(2, 0) => (1, 0, 1).
    let mut k_ind = [0_i64; MAX_INERTIA_DIM];
    k_ind[0] = -1;
    k_ind[1] = 1;
    let h_pz = verify_haynsworth_signed_inertia_kyp(HaynsworthSignedInertiaParams {
        dim: 2,
        rank: 2,
        scale: 1,
        k_num: k_ind,
        h_num: [2, -1],
        y_num: y_id,
    })
    .expect("rank-2 (1,0,1) S valid");
    assert_eq!((h_pz.small_pos, h_pz.small_neg, h_pz.small_zero), (1, 0, 1));
    assert_eq!((h_pz.full_pos, h_pz.full_neg, h_pz.full_zero), (1, 0, 1));
    // Rank-1 singular S = 0: K_0 = diag(1), Y = [1], H = [-1] => K = 0, S = 0.
    let h_r1z = verify_haynsworth_signed_inertia_kyp(HaynsworthSignedInertiaParams {
        dim: 1,
        rank: 1,
        scale: 1,
        k_num: k_id,
        h_num: [-1, 0],
        y_num: y_id,
    })
    .expect("rank-1 zero S valid");
    assert_eq!(
        (h_r1z.small_pos, h_r1z.small_neg, h_r1z.small_zero),
        (0, 0, 1)
    );
    assert_eq!((h_r1z.full_pos, h_r1z.full_neg, h_r1z.full_zero), (0, 0, 1));
    // Domain check: zero diagonal k_num[0] rejected.
    assert_eq!(
        verify_haynsworth_signed_inertia_kyp(HaynsworthSignedInertiaParams {
            dim: 1,
            rank: 1,
            scale: 1,
            k_num: [0; MAX_INERTIA_DIM],
            h_num: [1, 0],
            y_num: y_id,
        }),
        Err(Domain)
    );

    // chordal path witnesses:
    // 1. a = 4/5, N = 3: 2-cliques SPD, fails at prefix 3 (det = -7/25).
    assert_eq!(
        verify_chordal_path_spd(4, 5, 3),
        Ok(ChordalPathAudit {
            all_two_cliques_spd: true,
            full_matrix_spd: false,
            first_failing_prefix: Some(3),
        })
    );
    // 2. a = 2/3: passes N = 3 (det = 1/9 > 0), yet fails at N = 4 (det = -11/81 < 0).
    assert_eq!(
        verify_chordal_path_spd(2, 3, 3),
        Ok(ChordalPathAudit {
            all_two_cliques_spd: true,
            full_matrix_spd: true,
            first_failing_prefix: None,
        })
    );
    assert_eq!(
        verify_chordal_path_spd(2, 3, 4),
        Ok(ChordalPathAudit {
            all_two_cliques_spd: true,
            full_matrix_spd: false,
            first_failing_prefix: Some(4),
        })
    );
    // 3. Critical a = 1/2 stays strictly SPD all the way to N = 32 (Delta_N = (N+1)/2^N > 0).
    assert_eq!(
        verify_chordal_path_spd(1, 2, 32),
        Ok(ChordalPathAudit {
            all_two_cliques_spd: true,
            full_matrix_spd: true,
            first_failing_prefix: None,
        })
    );
    // 4. Edge cases: N = 1 (vacuously SPD), |a| = 1 (2-clique fails at prefix 2), a = 0 (identity), N = 0 (Domain).
    assert_eq!(
        verify_chordal_path_spd(100, 1, 1),
        Ok(ChordalPathAudit {
            all_two_cliques_spd: true,
            full_matrix_spd: true,
            first_failing_prefix: None,
        })
    );
    assert_eq!(
        verify_chordal_path_spd(1, 1, 4),
        Ok(ChordalPathAudit {
            all_two_cliques_spd: false,
            full_matrix_spd: false,
            first_failing_prefix: Some(2),
        })
    );
    assert_eq!(
        verify_chordal_path_spd(0, 1, 5),
        Ok(ChordalPathAudit {
            all_two_cliques_spd: true,
            full_matrix_spd: true,
            first_failing_prefix: None,
        })
    );
    assert_eq!(verify_chordal_path_spd(1, 2, 0), Err(Domain));
}

// ---------------------------------------------------------------------------
// Property-based invariant checks
// ---------------------------------------------------------------------------

/// Independent exact rational SPD oracle via Bareiss fraction-free Gaussian elimination on the
/// materialized integer matrix `scale^3 * (K_0 + Y H Y^T)` for small `dim <= 4`.
fn direct_full_is_spd_oracle(params: &HaynsworthSignedInertiaParams) -> bool {
    use num_bigint::BigInt;

    let d = params.dim;
    let s = BigInt::from(params.scale);
    let s2 = &s * &s;
    let mut a = vec![vec![BigInt::from(0); d]; d];
    for (i, row) in a.iter_mut().enumerate() {
        row[i] += BigInt::from(params.k_num[i]) * &s2;
        for (j, entry) in row.iter_mut().enumerate() {
            for r in 0..params.rank {
                *entry += BigInt::from(params.y_num[i][r])
                    * BigInt::from(params.h_num[r])
                    * BigInt::from(params.y_num[j][r]);
            }
        }
    }
    let mut prev_piv = BigInt::from(1);
    for k in 0..d {
        if a[k][k] <= BigInt::from(0) {
            return false;
        }
        let piv = a[k][k].clone();
        for i in (k + 1)..d {
            for j in (k + 1)..d {
                a[i][j] = (&a[i][j] * &piv - &a[i][k] * &a[k][j]) / &prev_piv;
            }
        }
        prev_piv = piv;
    }
    true
}

proptest! {
    #[test]
    fn prop_channel_optimum_dominates_every_candidate_weight(
        a_n in 1_u64..40,
        a_d in 1_u64..40,
        k_n in 1_u64..40,
        k_d in 1_u64..40,
        p_n in 0_u64..40,
        p_d in 1_u64..40,
        d_n in 0_u64..40,
        d_d in 1_u64..40,
        ml_n in 1_u64..100,
        ml_d in 1_u64..40,
        c_n in 1_u64..100,
        c_d in 1_u64..40,
    ) {
        prop_assume!(p_n > 0 || d_n > 0);
        let lhs_mu = 4_u128 * (a_n as u128) * (a_n as u128) * (k_n as u128) * (k_n as u128);
        let rhs_mu = (a_d as u128) * (a_d as u128) * (k_d as u128) * (k_d as u128);
        prop_assume!(lhs_mu > rhs_mu);

        let res = verify_robust_channel_kyp_closure(RobustChannelKypParams {
            alpha_num: a_n,
            alpha_den: a_d,
            kappa_num: k_n,
            kappa_den: k_d,
            p_num: p_n,
            p_den: p_d,
            d_num: d_n,
            d_den: d_d,
            mu_l_num: ml_n,
            mu_l_den: ml_d,
            c_num: c_n,
            c_den: c_d,
        }).expect("valid channel parameters");

        if res.candidate_gate_passes {
            prop_assert!(res.optimal_gate_passes);
            prop_assert!(res.candidate_in_pd_interval);
        }
        if res.candidate_equals_c_star {
            prop_assert!(res.candidate_in_pd_interval);
            prop_assert_eq!(res.candidate_gate_passes, res.optimal_gate_passes);
        }
    }

    #[test]
    fn prop_signed_channel_symmetry_and_sandwich_invariants(
        a_n in 1_u64..20,
        a_d in 1_u64..20,
        k_n in 1_u64..20,
        k_d in 1_u64..20,
        ep_n in -30_i64..=30,
        ep_d in 1_u64..20,
        ed_n in -30_i64..=30,
        ed_d in 1_u64..20,
        ml_n in 1_u64..80,
        ml_d in 1_u64..20,
    ) {
        prop_assume!(ep_n != 0 || ed_n != 0);
        let lhs_mu = 4_u128 * (a_n as u128) * (a_n as u128) * (k_n as u128) * (k_n as u128);
        let rhs_mu = (a_d as u128) * (a_d as u128) * (k_d as u128) * (k_d as u128);
        prop_assume!(lhs_mu > rhs_mu);

        let r1 = classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: a_n,
            alpha_den: a_d,
            kappa_num: k_n,
            kappa_den: k_d,
            ep_num: ep_n,
            ep_den: ep_d,
            ed_num: ed_n,
            ed_den: ed_d,
            mu_l_num: ml_n,
            mu_l_den: ml_d,
        }).expect("signed channel valid");
        let r_neg = classify_signed_channel_kyp_optimum(SignedChannelParams {
            alpha_num: a_n,
            alpha_den: a_d,
            kappa_num: k_n,
            kappa_den: k_d,
            ep_num: -ep_n,
            ep_den: ep_d,
            ed_num: -ed_n,
            ed_den: ed_d,
            mu_l_num: ml_n,
            mu_l_den: ml_d,
        }).expect("negated signed channel valid");
        prop_assert_eq!(r1, r_neg);

        if ep_n > 0 && ed_n > 0 {
            let rob = verify_robust_channel_kyp_closure(RobustChannelKypParams {
                alpha_num: a_n,
                alpha_den: a_d,
                kappa_num: k_n,
                kappa_den: k_d,
                p_num: ep_n as u64,
                p_den: ep_d,
                d_num: ed_n as u64,
                d_den: ed_d,
                mu_l_num: ml_n,
                mu_l_den: ml_d,
                c_num: 1,
                c_den: 1,
            }).expect("robust valid");
            let orth = classify_orthogonal_two_channel_minimax(OrthogonalChannelParams {
                alpha_num: a_n,
                alpha_den: a_d,
                kappa_num: k_n,
                kappa_den: k_d,
                p_num: ep_n as u64,
                p_den: ep_d,
                d_num: ed_n as u64,
                d_den: ed_d,
                mu_l_num: ml_n,
                mu_l_den: ml_d,
            }).expect("orthogonal valid");
            let orth_passes = match orth {
                OrthogonalChannelRegime::DDominatedAtCd { coupled_gate_passes }
                | OrthogonalChannelRegime::IncompatibleCrossoverAtCeq { coupled_gate_passes }
                | OrthogonalChannelRegime::PDominatedAtCp { coupled_gate_passes } => coupled_gate_passes,
            };
            if rob.optimal_gate_passes {
                prop_assert!(orth_passes);
            }
        }
    }

    #[test]
    fn prop_haynsworth_inertia_matches_exact_bareiss_spd_oracle(
        dim in 1_usize..=4,
        rank in 1_usize..=2,
        scale in 1_u64..=5,
        k0 in -8_i64..=8,
        k1 in -8_i64..=8,
        k2 in -8_i64..=8,
        k3 in -8_i64..=8,
        h0 in -4_i64..=4,
        h1 in -4_i64..=4,
        y00 in -5_i64..=5,
        y01 in -5_i64..=5,
        y10 in -5_i64..=5,
        y11 in -5_i64..=5,
        y20 in -5_i64..=5,
        y21 in -5_i64..=5,
        y30 in -5_i64..=5,
        y31 in -5_i64..=5,
    ) {
        let mut k_num = [1_i64; MAX_INERTIA_DIM];
        k_num[0] = if k0 == 0 { 1 } else { k0 };
        k_num[1] = if k1 == 0 { -1 } else { k1 };
        k_num[2] = if k2 == 0 { 2 } else { k2 };
        k_num[3] = if k3 == 0 { 3 } else { k3 };
        let h_num = [if h0 == 0 { 1 } else { h0 }, if h1 == 0 { -1 } else { h1 }];
        let mut y_num = [[0_i64; 2]; MAX_INERTIA_DIM];
        y_num[0] = [y00, y01];
        y_num[1] = [y10, y11];
        y_num[2] = [y20, y21];
        y_num[3] = [y30, y31];

        let params = HaynsworthSignedInertiaParams {
            dim,
            rank,
            scale,
            k_num,
            h_num,
            y_num,
        };
        let audit = verify_haynsworth_signed_inertia_kyp(params).expect("valid Haynsworth params");
        prop_assert_eq!(
            (audit.full_pos as usize) + (audit.full_neg as usize) + (audit.full_zero as usize),
            dim
        );
        prop_assert_eq!(audit.full_is_spd, direct_full_is_spd_oracle(&params));
    }

    #[test]
    fn prop_chordal_path_matches_exact_bareiss_spd_oracle(
        a_num in 0_u64..=12,
        a_den in 1_u64..=12,
        n in 1_usize..=10,
    ) {
        use num_bigint::BigInt;

        let audit = verify_chordal_path_spd(a_num, a_den, n).expect("valid chordal path params");
        let mut mat = vec![vec![BigInt::from(0); n]; n];
        for i in 0..n {
            mat[i][i] = BigInt::from(a_den);
            if i + 1 < n {
                mat[i][i + 1] = BigInt::from(a_num);
                mat[i + 1][i] = BigInt::from(a_num);
            }
        }
        let mut prev_piv = BigInt::from(1);
        let mut first_fail: Option<u64> = None;
        for k in 0..n {
            if mat[k][k] <= BigInt::from(0) {
                first_fail = Some((k + 1) as u64);
                break;
            }
            let piv = mat[k][k].clone();
            for i in (k + 1)..n {
                for j in (k + 1)..n {
                    mat[i][j] = (&mat[i][j] * &piv - &mat[i][k] * &mat[k][j]) / &prev_piv;
                }
            }
            prev_piv = piv;
        }
        prop_assert_eq!(audit.first_failing_prefix, first_fail);
        prop_assert_eq!(audit.full_matrix_spd, first_fail.is_none());
        if 2 * a_num <= a_den {
            prop_assert!(audit.full_matrix_spd);
        }
    }

    #[test]
    fn prop_weighted_rescue_hierarchy(
        a_n in 1_u64..25,
        a_d in 1_u64..25,
        al_n in 1_u64..25,
        al_d in 1_u64..25,
        b1_n in 1_u64..25,
        b1_d in 1_u64..25,
        c1_n in 1_u64..25,
        c1_d in 1_u64..25,
        b2_n in 1_u64..25,
        b2_d in 1_u64..25,
        c2_n in 1_u64..25,
        c2_d in 1_u64..25,
        rho_n in 1_u64..25,
        rho_d in 1_u64..25,
    ) {
        let s = verify_weighted_skew_rescue_and_spread_barrier(WeightedSkewRescueParams {
            a_num: a_n,
            a_den: a_d,
            alpha_num: al_n,
            alpha_den: al_d,
            b1_num: b1_n,
            b1_den: b1_d,
            c1_num: c1_n,
            c1_den: c1_d,
            b2_num: b2_n,
            b2_den: b2_d,
            c2_num: c2_n,
            c2_den: c2_d,
            rho_num: rho_n,
            rho_den: rho_d,
        }).expect("valid params");

        if s.triangle_bound_passes {
            prop_assert!(s.candidate_rho_energy_passes);
        }
        if s.candidate_rho_energy_passes || s.euclidean_energy_passes {
            prop_assert!(s.scalar_weight_rescue_exists);
        }
    }
}
