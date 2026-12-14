use super::{
    CertError, DeterminantSignEnclosure, FaceInterval, GAMMA_F32_CAP, HALL_K_F24_CAP,
    HallDiscriminantParams, HorizonStepParams, POT_F32_CAP, PRECOND_ENTRY_CAP, PeriodicGridSpec,
    PersistenceBarParams, RadiiBallParams, TwoEndpointParams, TwoSidedWoodburyParams,
    certify_periodic_cartan_hodge, certify_periodic_cartan_ideal,
    verify_cardinal_spline_div_free_stencil, verify_current_persistence_bar_threshold,
    verify_general_radii_ball, verify_hall_ct_energy_discriminant, verify_horizon_step,
    verify_interval_jacobian_det_sign, verify_krawczyk_null_uniqueness, verify_miranda_face_degree,
    verify_one_sided_cayley_gain, verify_two_endpoint_step_enclosure,
    verify_two_sided_woodbury_margin,
};

#[test]
fn periodic_cartan_ideal_hodge_and_anisotropic_ratios_certify_and_reject() {
    // 0. Hand-computed closed-form 1D mode on 4^3 isotropic grid (h = 1/4, inv_h = 4):
    //    a_0(y) = [0, 1, 0, -1][y], a_1 = a_2 = 0, k = 1 everywhere:
    //    m_2(y) = -4 * (a_0(y+1) - a_0(y)) = [-4, +4, +4, -4][y], m_0 = m_1 = 0.
    //    J_0(y) = +4 * (m_2(y) - m_2(y-1)) = [0, +32, 0, -32][y], J_1 = J_2 = 0.
    //    T_+ J_0(y) = 2 * (J_0(y) + J_0(y+1)) = [+64, +64, -64, -64][y] => g_0 = [+64, +64, -64, -64].
    //    Hence ||g_0||_inf = 64 => g2_f112 = 64^2 = 4096,
    //    Gamma_{0,1} = 4 * |64 - (-64)| = 512, all other Gamma_{ab} = 0.
    //    Row weights for j = 0: 12 * Gamma_{0,1} (s_0) + 32 * Gamma_{0,1} (H_{0,1}) = 44 * 512 = 22528;
    //    Row weights for j = 1: 32 * Gamma_{0,1} (H_{1,0}) = 16384;
    //    Row weights for j = 2: 16 * Gamma_{0,1} (t_{0,2}) = 8192.
    //    Exact max row c_row_f64 = 22528!
    let grid_iso = PeriodicGridSpec {
        n: 4,
        exponents: [0, 0, 0],
    };
    let n = 4_usize;
    let cells = n * n * n;
    let mut a_1d = vec![0_i64; 3 * cells];
    let k_unit = vec![1_i64; cells];
    let unit_wave = [0_i64, 1, 0, -1];
    for z in 0..n {
        for y in 0..n {
            for x in 0..n {
                a_1d[x + n * (y + n * z)] = unit_wave[y];
            }
        }
    }
    let rec_exact =
        certify_periodic_cartan_ideal(grid_iso, &a_1d, &k_unit, 1_u64 << 44, 1_u64 << 31)
            .expect("closed-form 1D mode certifies exactly");
    assert_eq!(rec_exact.summary().g2_f112(), 4_096);
    assert_eq!(rec_exact.summary().gamma_f56()[0][1], 512);
    assert_eq!(rec_exact.summary().c_row_f64(), 22_528);
    assert_eq!(rec_exact.summary().grid(), grid_iso);

    // 0b. Regression: native edge-integrated Hall-CT potential A_tilde = h * A must be divided by
    //     h = 1/4 (multiplied by 4) before F32 encoding. At amplitude 1/64 in edge-integrated
    //     units (2^26 in F32), raw copying gives G_*^2 = 1 and passes Hodge at tau=1, eta=0,
    //     alpha=1, eps=1/64 (256 * 1 * 1/64 = 4 >= 1), whereas the physical potential A = A_tilde/h
    //     (amplitude 1/16, 2^28 in F32) gives G_*^2 = 16 and correctly fails (16 > 4)!
    let mut a_edge_raw = vec![0_i64; 3 * cells];
    let mut a_phys_div_h = vec![0_i64; 3 * cells];
    let k_one_f24 = vec![1_i64 << 24; cells]; // k = 1.0 in F24
    let edge_amp = 1_i64 << 26; // 1/64 in F32
    let phys_amp = edge_amp * 4; // (1/64) / (1/4) = 1/16 in F32
    for z in 0..n {
        for (y, &wy) in unit_wave.iter().enumerate() {
            for x in 0..n {
                let idx = x + n * (y + n * z);
                a_edge_raw[idx] = wy * edge_amp;
                a_phys_div_h[idx] = wy * phys_amp;
            }
        }
    }
    let tau_one = 1_u64 << 44; // tau = 1
    let alpha_one = 1_u64 << 32; // alpha = 1
    let eps_1_64 = 1_u64 << 26; // eps = 1/64
    let rec_edge = certify_periodic_cartan_hodge(
        grid_iso,
        &a_edge_raw,
        &k_one_f24,
        tau_one,
        alpha_one,
        0,
        0,
        1,
        eps_1_64,
    )
    .expect("unconverted edge-integrated amplitude 1/64 has G_*^2 = 1 <= 4");
    assert_eq!(rec_edge.summary().g2_f112(), 1_u128 << 112);
    assert_eq!(
        certify_periodic_cartan_hodge(
            grid_iso,
            &a_phys_div_h,
            &k_one_f24,
            tau_one,
            alpha_one,
            0,
            0,
            1,
            eps_1_64,
        ),
        Err(CertError::MarginFailed)
    );
    // 0c. Exact-equality and 1-F32-ULP shift-pinning regressions for both Cartan verifiers:
    //     - Ideal on a_edge_raw (c_row = 11/8) at tau = 1/2: 1 - tau * c_row / 2 = 21/32 exact.
    //       gamma_eq = 21 * 2^27 passes; gamma_eq + 1 fails with MarginFailed.
    let tau_half = 1_u64 << 43;
    let gamma_eq_f32 = 21_u64 << 27;
    certify_periodic_cartan_ideal(grid_iso, &a_edge_raw, &k_one_f24, tau_half, gamma_eq_f32)
        .expect("ideal Cartan exact equality gamma = 21/32 passes");
    assert_eq!(
        certify_periodic_cartan_ideal(
            grid_iso,
            &a_edge_raw,
            &k_one_f24,
            tau_half,
            gamma_eq_f32 + 1,
        ),
        Err(CertError::MarginFailed)
    );
    //     - Hodge on a_phys_div_h (G_*^2 = 16) at tau = 1, eta = 0, alpha = 1:
    //       256 * alpha * eps == 16 <=> eps = 1/16 (2^28 in F32) passes; eps - 1 fails!
    let eps_eq_f32 = 1_u64 << 28;
    certify_periodic_cartan_hodge(
        grid_iso,
        &a_phys_div_h,
        &k_one_f24,
        tau_one,
        alpha_one,
        0,
        0,
        1,
        eps_eq_f32,
    )
    .expect("Hodge Cartan exact equality eps = 1/16 passes");
    assert_eq!(
        certify_periodic_cartan_hodge(
            grid_iso,
            &a_phys_div_h,
            &k_one_f24,
            tau_one,
            alpha_one,
            0,
            0,
            1,
            eps_eq_f32 - 1,
        ),
        Err(CertError::MarginFailed)
    );
    // 0d. Anisotropic face-mean B vs face-flux m = (V_cell / h_a) * B conversion regression:
    //     On n = 4, exponents = [0, 1, 2] (h = (1/4, 1/2, 1), V_cell = 1/8, areas = (1/2, 1/4, 1/8)),
    //     setting A_z(1, 1, 0) = 1 (A_tilde_z(1, 1, 0) = h_z * 1 = 1) gives face-mean curl
    //     B_x(1,0,0) = +2, B_y(0,1,0) = -4 (raw sum 2 - 4 = -2 != 0), while face-area-scaled flux
    //     m_a = (V_cell / h_a) * B_a gives m_x(1,0,0) = +1, m_y(0,1,0) = -1 (D_2 m == 0) matching
    //     HallCtModel::flux_from_potential identically at every site!
    let grid_aniso_conv = PeriodicGridSpec {
        n: 4,
        exponents: [0, 1, 2],
    };
    let h_vec = [0.25_f64, 0.5_f64, 1.0_f64];
    let v_cell = h_vec[0] * h_vec[1] * h_vec[2];
    let limits = crate::hall_ct::HallCtGridLimits { max_sites: cells };
    let spec = crate::hall_ct::HallCtSpec::uniform([4, 4, 4], h_vec, 1.0, 0.0, limits)
        .expect("valid anisotropic HallCtSpec");
    let model = crate::hall_ct::HallCtModel::new(spec, limits).expect("valid HallCtModel");
    let mut native_pot = vec![[0.0_f64; 3]; cells];
    let idx_110 = 1 + n;
    native_pot[idx_110][2] = 0.0625; // A_tilde_z = h_z * A_z = 1.0 * (1/16)
    let native_flux = model
        .flux_from_potential(&native_pot, [0.0; 3])
        .expect("native curl succeeds");
    // Reconstruct exact physical face-mean curl B = C^+ (A_tilde / h_a) and verify
    // m_a = (V_cell / h_a) * B_a matches native_flux and satisfies D_2 m = 0 everywhere.
    let mut a_phys_conv = vec![0_i64; 3 * cells];
    a_phys_conv[2 * cells + idx_110] = 1_i64 << 28; // A_z = 1/16 in F32
    let mut b_mean = vec![[0.0_f64; 3]; cells];
    for z in 0..n {
        for y in 0..n {
            for x in 0..n {
                let s = x + n * (y + n * z);
                let sx = ((x + 1) % n) + n * (y + n * z);
                let sy = x + n * (((y + 1) % n) + n * z);
                let sz = x + n * (y + n * ((z + 1) % n));
                let az = |q: usize| (a_phys_conv[2 * cells + q] as f64) / ((1_u64 << 32) as f64);
                let ay = |q: usize| (a_phys_conv[cells + q] as f64) / ((1_u64 << 32) as f64);
                let ax = |q: usize| (a_phys_conv[q] as f64) / ((1_u64 << 32) as f64);
                b_mean[s][0] = (az(sy) - az(s)) / h_vec[1] - (ay(sz) - ay(s)) / h_vec[2];
                b_mean[s][1] = (ax(sz) - ax(s)) / h_vec[2] - (az(sx) - az(s)) / h_vec[0];
                b_mean[s][2] = (ay(sx) - ay(s)) / h_vec[0] - (ax(sy) - ax(s)) / h_vec[1];
                for axis in 0..3 {
                    let m_a = (v_cell / h_vec[axis]) * b_mean[s][axis];
                    assert_eq!(m_a, native_flux[s][axis]);
                }
            }
        }
    }
    // At the origin (0,0,0), raw face-mean divergence is (2 - 4)/16 = -1/8 != 0, while flux D_2 m == 0.
    let s100 = 1;
    let s010 = n;
    assert_eq!(
        (b_mean[s100][0] - b_mean[0][0]) + (b_mean[s010][1] - b_mean[0][1]),
        -0.125
    );
    assert_eq!(
        (native_flux[s100][0] - native_flux[0][0]) + (native_flux[s010][1] - native_flux[0][1]),
        0.0
    );
    // And certifying the physical potential a_phys_conv on grid_aniso_conv succeeds cleanly!
    certify_periodic_cartan_ideal(
        grid_aniso_conv,
        &a_phys_conv,
        &k_one_f24,
        1_u64 << 32,
        1_u64 << 31,
    )
    .expect("anisotropic physical potential certifies cleanly at small tau");
    // 0e. Axis-asymmetric k_f24 lookup regression: on 4^3 isotropic grid with A_x(y) = [1,1,0,0][y],
    //     T_+ J_0(y) = [+64, 0, -64, 0][y]. Placing a single nonzero k_f24 = 1 at (x=1, y=0, z=0)
    //     (x-fastest index 1) must yield g2_f112 == 4096 (whereas an x/y swap reads (0,1,0) => 0);
    //     placing k_f24 = 1 at (0, 1, 0) (index 4) must yield g2_f112 == 0!
    let mut a_step_y = vec![0_i64; 3 * cells];
    let step_y = [1_i64, 1, 0, 0];
    for z in 0..n {
        for (y, &sy) in step_y.iter().enumerate() {
            for x in 0..n {
                a_step_y[x + n * (y + n * z)] = sy;
            }
        }
    }
    let mut k_at_100 = vec![0_i64; cells];
    k_at_100[1] = 1; // (x=1, y=0, z=0)
    let rec_k100 =
        certify_periodic_cartan_ideal(grid_iso, &a_step_y, &k_at_100, 1_u64 << 44, 1_u64 << 31)
            .expect("single-site k at (1,0,0) certifies");
    assert_eq!(rec_k100.summary().g2_f112(), 4_096);
    let mut k_at_010 = vec![0_i64; cells];
    k_at_010[n] = 1; // (x=0, y=1, z=0)
    let rec_k010 =
        certify_periodic_cartan_ideal(grid_iso, &a_step_y, &k_at_010, 1_u64 << 44, 1_u64 << 31)
            .expect("single-site k at (0,1,0) certifies");
    assert_eq!(rec_k010.summary().g2_f112(), 0);

    // Shape and input-range rejections on Cartan entry points:
    assert_eq!(
        certify_periodic_cartan_ideal(
            PeriodicGridSpec {
                n: 5,
                exponents: [0, 0, 0]
            },
            &a_1d,
            &k_unit,
            1,
            1
        ),
        Err(CertError::Shape)
    );
    assert_eq!(
        certify_periodic_cartan_ideal(
            PeriodicGridSpec {
                n: 4,
                exponents: [0, 0, 3]
            },
            &a_1d,
            &k_unit,
            1,
            1
        ),
        Err(CertError::Shape)
    );
    let mut a_oob = a_1d.clone();
    a_oob[0] = POT_F32_CAP + 1;
    assert_eq!(
        certify_periodic_cartan_ideal(grid_iso, &a_oob, &k_unit, 1, 1),
        Err(CertError::Domain)
    );
    let mut k_oob = k_unit.clone();
    k_oob[0] = HALL_K_F24_CAP + 1;
    assert_eq!(
        certify_periodic_cartan_ideal(grid_iso, &a_1d, &k_oob, 1, 1),
        Err(CertError::Domain)
    );

    // 1. Construct a nonzero 3-component periodic 4^3 potential in x-fastest layout.
    let mut a_pot = vec![0_i64; 3 * cells];
    let mut k_f24 = vec![1_i64 << 16; cells];
    let wave = [0_i64, 1 << 16, 0, -(1 << 16)];
    for z in 0..n {
        for y in 0..n {
            for x in 0..n {
                let idx = x + n * (y + n * z);
                a_pot[idx] = wave[y];
                a_pot[cells + idx] = wave[z];
                a_pot[2 * cells + idx] = wave[x];
                if (x + y + z) % 2 == 1 {
                    k_f24[idx] = 2 << 16;
                }
            }
        }
    }

    // Small tau = 2^-10 (tau_f44 = 2^34) easily certifies rank-0 ideal margin gamma = 1/2 (2^31).
    let tau_f44 = 1_u64 << 34;
    let gamma_half = 1_u64 << 31;
    let rec_iso = certify_periodic_cartan_ideal(grid_iso, &a_pot, &k_f24, tau_f44, gamma_half)
        .expect("isotropic 4^3 smooth background certifies rank-0 ideal margin");
    assert!(rec_iso.summary().c_row_f64() > 0);
    assert!(rec_iso.summary().g2_f112() > 0);
    assert_eq!(rec_iso.potential_f32().len(), 3 * cells);
    assert_eq!(rec_iso.hall_coeff_f24().len(), cells);

    // Asking for full gamma = 1 (2^32) with nonzero c_row and nonzero tau fails closed with MarginFailed.
    assert_eq!(
        certify_periodic_cartan_ideal(grid_iso, &a_pot, &k_f24, tau_f44, GAMMA_F32_CAP),
        Err(CertError::MarginFailed)
    );

    // 2. Anisotropic exponents e = [0, 1, 2] exercise exact power-of-two ratio_weight_exact
    //    (both left shifts and exact divisibility right shifts >> 2 on 12 and 16).
    //    First verify exact closed-form values on the 1D mode a_1d (inv_h = [4, 2, 1]):
    //      m_2 = [-2, 2, 2, -2], J_0 = [0, 8, 0, -8], g_0 = [16, 16, -16, -16] => g2_f112 = 256,
    //      Gamma_{0,1} = 2 * 32 = 64; row j=0 gets (24 + 32) * 64 = 3584 (reversed aspect would give 2432).
    let grid_aniso = PeriodicGridSpec {
        n: 4,
        exponents: [0, 1, 2],
    };
    let rec_aniso_exact =
        certify_periodic_cartan_ideal(grid_aniso, &a_1d, &k_unit, 1_u64 << 44, 1_u64 << 31)
            .expect("anisotropic e=[0,1,2] 1D mode certifies with exact aspect weights");
    assert_eq!(rec_aniso_exact.summary().g2_f112(), 256);
    assert_eq!(rec_aniso_exact.summary().gamma_f56()[0][1], 64);
    assert_eq!(rec_aniso_exact.summary().c_row_f64(), 3_584);

    let rec_aniso = certify_periodic_cartan_ideal(grid_aniso, &a_pot, &k_f24, tau_f44, gamma_half)
        .expect("anisotropic e=[0,1,2] 4^3 background certifies rank-0 ideal margin");
    assert_ne!(
        rec_aniso.summary().c_row_f64(),
        rec_iso.summary().c_row_f64()
    );

    // 3. Free-alpha ambient Hodge penalty with exact nu_hi >= tau * eta / 2 check:
    //    tau = 2^-10, eta = 1/2 => tau * eta / 2 = 2^-12 => nu_hi_f32 = 2^20 is exact!
    let nu_exact = 1_u64 << 20;
    let alpha_ok = 1_u64 << 32; // alpha = 1
    let eps_ok = 1_u64 << 30; // eps = 1/4
    let rec_hodge = certify_periodic_cartan_hodge(
        grid_aniso, &a_pot, &k_f24, tau_f44, alpha_ok, nu_exact, 1, 2, eps_ok,
    )
    .expect("free-alpha Hodge penalty certifies with exact nu_hi");
    assert_eq!(rec_hodge.eta_ratio(), (1, 2));

    // Unsound nu_hi below tau * eta / 2 (nu_exact - 1) is rejected with Domain!
    assert_eq!(
        certify_periodic_cartan_hodge(
            grid_aniso,
            &a_pot,
            &k_f24,
            tau_f44,
            alpha_ok,
            nu_exact - 1,
            1,
            2,
            eps_ok,
        ),
        Err(CertError::Domain)
    );
    // alpha <= nu_hi rejected with Domain.
    assert_eq!(
        certify_periodic_cartan_hodge(
            grid_aniso, &a_pot, &k_f24, tau_f44, nu_exact, nu_exact, 1, 2, eps_ok,
        ),
        Err(CertError::Domain)
    );

    // 4. Two-sided Woodbury singular margin with non-unit denominators:
    //    m = 2/3, s = 3/5, beta*pY*pZ = 2/5 => m*s = 2/5, m^2*s = 4/15, m*s + bpz = 4/5
    //    => max gamma = (4/15) / (4/5) = 1/3 exact!
    let wb_ok = TwoSidedWoodburyParams {
        gamma_num: 1,
        gamma_den: 3,
        m_num: 2,
        m_den: 3,
        s_num: 3,
        s_den: 5,
        beta_py_pz_num: 2,
        beta_py_pz_den: 5,
    };
    verify_two_sided_woodbury_margin(wb_ok).expect("tight gamma = 1/3 passes two-sided Woodbury");
    let mut wb_bad = wb_ok;
    wb_bad.gamma_num = 34;
    wb_bad.gamma_den = 100;
    assert_eq!(
        verify_two_sided_woodbury_margin(wb_bad),
        Err(CertError::MarginFailed)
    );
    // Regression: identical rational bounds encoded over M = 2^52 vs denominator 1 must agree
    // (both cleared sides equal 2^260 and certify cleanly in U512).
    let m52 = 1_u64 << 52;
    let wb_unit_eq = TwoSidedWoodburyParams {
        gamma_num: 1,
        gamma_den: 1,
        m_num: 1,
        m_den: 1,
        s_num: 1,
        s_den: 1,
        beta_py_pz_num: 0,
        beta_py_pz_den: 1,
    };
    let wb_scaled_eq = TwoSidedWoodburyParams {
        gamma_num: m52,
        gamma_den: m52,
        m_num: m52,
        m_den: m52,
        s_num: m52,
        s_den: m52,
        beta_py_pz_num: 0,
        beta_py_pz_den: m52,
    };
    assert_eq!(
        verify_two_sided_woodbury_margin(wb_scaled_eq),
        verify_two_sided_woodbury_margin(wb_unit_eq)
    );
    verify_two_sided_woodbury_margin(wb_scaled_eq)
        .expect("M = 2^52 equality encoding certifies cleanly in U512");
}

#[test]
fn radii_ball_hall_discriminant_two_endpoint_cayley_and_horizon() {
    // 1. General radii-polynomial ball (reference fixed-point replay fixture):
    //    Z = 0, Y = 2^-50, A = 1, r = 3 * 2^-50 => Y + A r^2 < r and Z + 2 A r = 6 * 2^-50 < 1.
    let ball_ok = RadiiBallParams {
        z_num: 0,
        d_den: 1_u64 << 50,
        y1_num: 1,
        a0_num: 1_u64 << 50,
        r_num: 3,
        h_den: 1_u64 << 50,
    };
    let ball_sum = verify_general_radii_ball(ball_ok).expect("radii ball certifies");
    assert_eq!(ball_sum.lipschitz_num, [6_u64 << 50, 0, 0, 0]);
    assert_eq!(ball_sum.lipschitz_den, [0, 1_u64 << 36, 0, 0]); // (2^50)*(2^50) = 2^100 = 2^36 * 2^64

    // Regression: nonzero linear defect Z = 1/2, A = Y = 0 reports exact Lipschitz bound 1/2 (not 0!).
    let ball_z_only = RadiiBallParams {
        z_num: 1,
        d_den: 2,
        y1_num: 0,
        a0_num: 0,
        r_num: 1,
        h_den: 4,
    };
    let ball_z_sum = verify_general_radii_ball(ball_z_only).expect("Z = 1/2, A = 0 certifies");
    assert_eq!(ball_z_sum.lipschitz_num, [4, 0, 0, 0]);
    assert_eq!(ball_z_sum.lipschitz_den, [8, 0, 0, 0]);

    // Nonzero Z = 1/4 and A = 1/4 at r = 1/2 gives exact Lipschitz bound Z + 2 A r = 1/4 + 1/4 = 1/2.
    let ball_both = RadiiBallParams {
        z_num: 1,
        d_den: 4,
        y1_num: 0,
        a0_num: 1,
        r_num: 1,
        h_den: 2,
    };
    let ball_both_sum = verify_general_radii_ball(ball_both).expect("Z = 1/4, A = 1/4 certifies");
    assert_eq!(ball_both_sum.lipschitz_num, [4, 0, 0, 0]);
    assert_eq!(ball_both_sum.lipschitz_den, [8, 0, 0, 0]);
    // Self-mapping equality & rejection with Z = A = 1/4, r = 1/2 (contraction factor 1/2 < 1):
    // Y = 5/16 hits exact equality 5/16 + 1/16 == (3/4)*(1/2); Y = 6/16 fails self-mapping.
    let ball_selfmap_eq = RadiiBallParams {
        z_num: 4,
        d_den: 16,
        y1_num: 5,
        a0_num: 4,
        r_num: 1,
        h_den: 2,
    };
    verify_general_radii_ball(ball_selfmap_eq)
        .expect("self-mapping equality Y = 5/16 passes with contraction 1/2");
    let mut ball_selfmap_fail = ball_selfmap_eq;
    ball_selfmap_fail.y1_num = 6;
    assert_eq!(
        verify_general_radii_ball(ball_selfmap_fail),
        Err(CertError::MarginFailed)
    );

    // Contraction failure when 2 A r >= 1 - Z: A = 1, Z = 0, Y = 0, r = 1/2 => 2 A r = 1 (not < 1).
    let ball_no_contr = RadiiBallParams {
        z_num: 0,
        d_den: 2,
        y1_num: 0,
        a0_num: 2,
        r_num: 1,
        h_den: 2,
    };
    assert_eq!(
        verify_general_radii_ball(ball_no_contr),
        Err(CertError::MarginFailed)
    );

    // 2. Hall-CT energy discriminant table (n = 16, 32, 64, 128 at tau*||k||_inf = 1):
    //    At n = 64, gamma = 67/200_000: Y = 10^-15 PASSES (Y_crit ~ 6.73e-14), Y = 10^-12 FAILS!
    let disc_64_pass = HallDiscriminantParams {
        n: 64,
        gamma_num: 67,
        gamma_den: 200_000,
        tau_k_num: 1,
        tau_k_den: 1,
        y_num: 1,
        y_den: 1_000_000_000_000_000,
    };
    verify_hall_ct_energy_discriminant(disc_64_pass)
        .expect("n=64, gamma=67/200000, Y=1e-15 passes discriminant");
    let mut disc_64_fail = disc_64_pass;
    disc_64_fail.y_den = 1_000_000_000_000; // Y = 1e-12 > 6.73e-14
    assert_eq!(
        verify_hall_ct_energy_discriminant(disc_64_fail),
        Err(CertError::MarginFailed)
    );
    // At n = 128, gamma = 67/200_000, Y = 10^-15 still passes (Y_crit ~ 5.95e-15).
    let mut disc_128_pass = disc_64_pass;
    disc_128_pass.n = 128;
    verify_hall_ct_energy_discriminant(disc_128_pass)
        .expect("n=128, gamma=67/200000, Y=1e-15 passes discriminant");

    // Mandatory n >= 3 guard rejects n = 2 (periodic aliasing witness!).
    let mut disc_n2 = disc_64_pass;
    disc_n2.n = 2;
    assert_eq!(
        verify_hall_ct_energy_discriminant(disc_n2),
        Err(CertError::Domain)
    );
    // Regression: unreduced fixed-point encodings (2^31/2^32, 2^44/2^44, 1/2^50) match reduced
    // ratios (1/2, 1/1, 1/2^50) instead of overflowing U256.
    let disc_fp_reduced = HallDiscriminantParams {
        n: 64,
        gamma_num: 1,
        gamma_den: 2,
        tau_k_num: 1,
        tau_k_den: 1,
        y_num: 1,
        y_den: 1_u64 << 50,
    };
    let disc_fp_unreduced = HallDiscriminantParams {
        n: 64,
        gamma_num: 1_u64 << 31,
        gamma_den: 1_u64 << 32,
        tau_k_num: 1_u64 << 44,
        tau_k_den: 1_u64 << 44,
        y_num: 1,
        y_den: 1_u64 << 50,
    };
    assert_eq!(
        verify_hall_ct_energy_discriminant(disc_fp_unreduced),
        verify_hall_ct_energy_discriminant(disc_fp_reduced)
    );
    verify_hall_ct_energy_discriminant(disc_fp_unreduced)
        .expect("unreduced F32/F44 encodings reduce cleanly and certify");
    // Regression: exact zero residual must pass without overflowing 261-bit RHS cross-product.
    let disc_zero_y_large = HallDiscriminantParams {
        n: 4,
        gamma_num: (1_u64 << 32) - 1,
        gamma_den: 1_u64 << 32,
        tau_k_num: (1_u64 << 63) - 1,
        tau_k_den: 1_u64 << 63,
        y_num: 0,
        y_den: 1,
    };
    verify_hall_ct_energy_discriminant(disc_zero_y_large)
        .expect("exact zero residual passes unconditionally for large valid ratios");
    // Regression: odd F32/F44 numerators with shared powers of two across both sides must cancel
    // 2^170 instead of overflowing a 319-bit cleared RHS.
    let disc_odd_fp = HallDiscriminantParams {
        n: 64,
        gamma_num: (1_u64 << 31) - 1,
        gamma_den: 1_u64 << 32,
        tau_k_num: (1_u64 << 34) - 1,
        tau_k_den: 1_u64 << 44,
        y_num: 1,
        y_den: 1_u64 << 50,
    };
    verify_hall_ct_energy_discriminant(disc_odd_fp)
        .expect("odd F32/F44 numerators cancel shared powers of two and pass");
    // Regression: coprime odd denominators (312-bit cleared RHS) certify cleanly in U640.
    let disc_odd_den_u640 = HallDiscriminantParams {
        n: 64,
        gamma_num: (1_u64 << 31) - 1,
        gamma_den: 1_u64 << 32,
        tau_k_num: (1_u64 << 44) - 1,
        tau_k_den: (1_u64 << 44) + 1,
        y_num: 1,
        y_den: (1_u64 << 50) - 1,
    };
    verify_hall_ct_energy_discriminant(disc_odd_den_u640)
        .expect("odd-denominator 319-bit Hall discriminant certifies cleanly in U640");
    // Exact-equality regression: n = 8, gamma = 1, tau_k = 1, Y = 1/1152 gives
    // 81 * 8^7 / 1152^2 = 128 == 128 * 1^4, so strict `<` must reject with MarginFailed.
    let disc_exact_eq = HallDiscriminantParams {
        n: 8,
        gamma_num: 1,
        gamma_den: 1,
        tau_k_num: 1,
        tau_k_den: 1,
        y_num: 1,
        y_den: 1_152,
    };
    assert_eq!(
        verify_hall_ct_energy_discriminant(disc_exact_eq),
        Err(CertError::MarginFailed)
    );
    // Exact equal-bit-length tie-break test for u256_pow2_lt:
    // n = 4 (4^7 = 2^14), gamma = 1/1, tau_k = 1/1, Y = 1 / 2^4 =>
    // LHS = 81 * 2^14 / 2^8 = 81 * 2^6, RHS = 128 = 2^7 => 81 * 2^6 > 2^7 (MarginFailed);
    // at Y = 1 / 2^7 => LHS = 81 * 2^0 = 81 < 128 = 2^7 (Ok);
    // at n = 4, gamma = 3/1 (3^4 = 81), tau_k = 1/1, Y = 1 / 2^3 =>
    // LHS = 81 * 2^14 / 2^6 = 81 * 2^8, RHS = 81 * 2^7 => MarginFailed (equal odd part, shift 8 > 7);
    // at Y = 1 / 2^4 => LHS = 81 * 2^6 < 81 * 2^7 => Ok;
    // at n = 4, gamma = 3/1, tau_k = 2/1, Y = 1 / 2^4 => LHS = 81 * 2^8 > 81 * 2^7 => MarginFailed;
    // at n = 4, gamma = 3/1, tau_k = 1/1, Y = 9 / 2^7 =>
    // LHS = 81 * 81 * 2^0 = 6561, RHS = 81 * 2^7 = 10368 (both 14 bits -> equal bit-len shift check!).
    let disc_eq_bitlen_pass = HallDiscriminantParams {
        n: 4,
        gamma_num: 3,
        gamma_den: 1,
        tau_k_num: 1,
        tau_k_den: 1,
        y_num: 9,
        y_den: 128,
    };
    verify_hall_ct_energy_discriminant(disc_eq_bitlen_pass)
        .expect("equal-bit-length shift alignment 6561 < 10368 passes");
    let mut disc_eq_bitlen_fail = disc_eq_bitlen_pass;
    disc_eq_bitlen_fail.y_num = 12; // 81 * 144 = 11664 > 10368 (both 14 bits!)
    assert_eq!(
        verify_hall_ct_energy_discriminant(disc_eq_bitlen_fail),
        Err(CertError::MarginFailed)
    );

    // 3. Two-endpoint multi-step enclosure:
    //    gamma = 1, ell = 1, tau*C_Q = 1, Y = 1/1000, u = 1/100, v = 2/100:
    //    contraction: 1*(3/100) < 2; self-map: 4*(1/100) + 4/1000 + 9/10000 = 0.0449 <= 0.08.
    let two_ep_ok = TwoEndpointParams {
        gamma_num: 1,
        gamma_den: 1,
        ell_num: 1,
        ell_den: 1,
        tau_cq_num: 1,
        tau_cq_den: 1,
        y_num: 1,
        y_den: 1_000,
        u_num: 1,
        v_num: 2,
        uv_den: 100,
    };
    verify_two_endpoint_step_enclosure(two_ep_ok).expect("two-endpoint step certifies");
    let mut two_ep_tight_fail = two_ep_ok;
    two_ep_tight_fail.v_num = 1; // v = u = 1/100 cannot absorb positive Y + quadratic term
    assert_eq!(
        verify_two_endpoint_step_enclosure(two_ep_tight_fail),
        Err(CertError::MarginFailed)
    );
    // Contraction failure: tau*C_Q*(u+v) = 100 * (3/100) = 3 >= 2*gamma = 2.
    let mut two_ep_contr_fail = two_ep_ok;
    two_ep_contr_fail.tau_cq_num = 100;
    assert_eq!(
        verify_two_endpoint_step_enclosure(two_ep_contr_fail),
        Err(CertError::MarginFailed)
    );
    // Exact-equality contraction regression: gamma = 1, tau*C_Q = 2, u = Y = 0, v = 1 satisfies
    // self-map (2 <= 4) but hits contraction equality tau*C_Q*(u+v) == 2*gamma => MarginFailed.
    let two_ep_contr_eq = TwoEndpointParams {
        gamma_num: 1,
        gamma_den: 1,
        ell_num: 1,
        ell_den: 1,
        tau_cq_num: 2,
        tau_cq_den: 1,
        y_num: 0,
        y_den: 1,
        u_num: 0,
        v_num: 1,
        uv_den: 1,
    };
    assert_eq!(
        verify_two_endpoint_step_enclosure(two_ep_contr_eq),
        Err(CertError::MarginFailed)
    );
    // Zero-dynamics regression (tau = 0, eta = 0 => gamma = ell = 1, u = 0):
    // A midpoint residual ||F(m)||_W = 1 means endpoint defect ||2 F(m)||_W = 2, so the exact
    // endpoint distance is 2; passing Y = ||2 F(m)||_W = 2 rejects v = 1 and certifies v = 2.
    let two_ep_zero_dyn_reject_v1 = TwoEndpointParams {
        gamma_num: 1,
        gamma_den: 1,
        ell_num: 1,
        ell_den: 1,
        tau_cq_num: 0,
        tau_cq_den: 1,
        y_num: 2, // 2 * ||F(m)||_W for ||F(m)||_W = 1
        y_den: 1,
        u_num: 0,
        v_num: 1,
        uv_den: 1,
    };
    assert_eq!(
        verify_two_endpoint_step_enclosure(two_ep_zero_dyn_reject_v1),
        Err(CertError::MarginFailed)
    );
    let mut two_ep_zero_dyn_pass_v2 = two_ep_zero_dyn_reject_v1;
    two_ep_zero_dyn_pass_v2.v_num = 2;
    verify_two_endpoint_step_enclosure(two_ep_zero_dyn_pass_v2)
        .expect("doubled midpoint residual Y = 2*||F(m)||_W certifies exact endpoint radius v = 2");
    // Regression: odd-numerator F32/F44/F50 two-endpoint inputs need 267 bits before clearing
    // and must evaluate cleanly in U512 without Overflow.
    let two_ep_odd_fp = TwoEndpointParams {
        gamma_num: (1_u64 << 31) - 1,
        gamma_den: 1_u64 << 32,
        ell_num: (1_u64 << 44) + 1,
        ell_den: 1_u64 << 44,
        tau_cq_num: (1_u64 << 44) - 1,
        tau_cq_den: 1_u64 << 44,
        y_num: 1,
        y_den: 1_u64 << 50,
        u_num: (1_u64 << 46) + 1,
        v_num: (1_u64 << 47) + 1,
        uv_den: 1_u64 << 50,
    };
    verify_two_endpoint_step_enclosure(two_ep_odd_fp)
        .expect("odd-numerator F32/F44/F50 two-endpoint inputs certify without overflow");
    // Regression: high-bit gamma_num = 2^63, ell_num = 2^63 must widen before * 4 (no u128 wrap).
    // With gamma = 1, ell = 2, u = v = 1, Y = 0, tau*C_Q = 0: 4*1*2*1 = 8 > 4*1*1 = 4 => MarginFailed.
    let two_ep_highbit = TwoEndpointParams {
        gamma_num: 1_u64 << 63,
        gamma_den: 1_u64 << 63,
        ell_num: 1_u64 << 63,
        ell_den: 1_u64 << 62,
        tau_cq_num: 0,
        tau_cq_den: 1,
        y_num: 0,
        y_den: 1,
        u_num: 1,
        v_num: 1,
        uv_den: 1,
    };
    assert_eq!(
        verify_two_endpoint_step_enclosure(two_ep_highbit),
        Err(CertError::MarginFailed)
    );
    // Regression: zero old radius u_num = 0 with large rational components M = u64::MAX - 3 must
    // short-circuit zero terms instead of spuriously overflowing 4 * M^4.
    let m_big = u64::MAX - 3;
    let two_ep_zero_u = TwoEndpointParams {
        gamma_num: m_big,
        gamma_den: m_big,
        ell_num: m_big,
        ell_den: m_big / 4,
        tau_cq_num: 0,
        tau_cq_den: m_big,
        y_num: 0,
        y_den: m_big,
        u_num: 0,
        v_num: 1,
        uv_den: 1,
    };
    verify_two_endpoint_step_enclosure(two_ep_zero_u)
        .expect("zero old radius with large rational components certifies without overflow");

    // 4. Sharp one-sided Cayley step gain: a = 1/3, s = 1 => (1 + 1/3)/(1 - 1/3) = 2.
    verify_one_sided_cayley_gain(1, 3, 1, 1, 2, 1).expect("exact sharp Cayley gain ell = 2 passes");
    assert_eq!(
        verify_one_sided_cayley_gain(1, 3, 1, 1, 199, 100),
        Err(CertError::MarginFailed)
    );
    // Regression: large-denominator equality a = d/d = 1, s = (d/2)/d = 1/2 => ell = 3 requires 129-bit sum.
    let d_big = u64::MAX - 1;
    verify_one_sided_cayley_gain(d_big, d_big, d_big / 2, d_big, 3, 1)
        .expect("large-denominator Cayley gain widens sum to U256 without overflow");
    // a * s >= 1 rejected with Domain.
    assert_eq!(
        verify_one_sided_cayley_gain(1, 2, 2, 1, 10, 1),
        Err(CertError::Domain)
    );

    // 5. Horizon step replay (fixing the reference horizon script's q_den == 0 bug) and exact step_den > 1 equality:
    //    With step_den = 2, q_den = 1, u = 0, v = 2/2 = 1, p_num = 0, eps = 0:
    //    q_den * v = 1 == c_num * (u + v)^2 holds at equality for c_num = 1 (passes) and fails for c_num = 2.
    let h_eq = HorizonStepParams {
        u_num: 0,
        v_num: 2,
        step_den: 2,
        p_num: 0,
        q_den: 1,
        eps_num: 0,
        c_num: 1,
        budget_num: 2,
    };
    verify_horizon_step(h_eq).expect("exact equality at step_den = 2, c_num = 1 passes");
    let mut h_eq_fail = h_eq;
    h_eq_fail.c_num = 2;
    assert_eq!(verify_horizon_step(h_eq_fail), Err(CertError::MarginFailed));

    // Regression: all-u64::MAX linear inputs with c_num = 0 must report MarginFailed, not Overflow.
    let h_max_lin = HorizonStepParams {
        u_num: u64::MAX,
        v_num: u64::MAX,
        step_den: u64::MAX,
        p_num: u64::MAX,
        q_den: u64::MAX,
        eps_num: u64::MAX,
        c_num: 0,
        budget_num: u64::MAX,
    };
    assert_eq!(verify_horizon_step(h_max_lin), Err(CertError::MarginFailed));

    let h_ok = HorizonStepParams {
        u_num: 10,
        v_num: 12,
        step_den: 1_000,
        p_num: 101,
        q_den: 100,
        eps_num: 1,
        c_num: 1,
        budget_num: 100,
    };
    verify_horizon_step(h_ok).expect("horizon step certifies");
    let mut h_zero_q = h_ok;
    h_zero_q.q_den = 0;
    h_zero_q.p_num = 0;
    assert_eq!(verify_horizon_step(h_zero_q), Err(CertError::Domain));
    let mut h_over_budget = h_ok;
    h_over_budget.budget_num = 11;
    assert_eq!(
        verify_horizon_step(h_over_budget),
        Err(CertError::MarginFailed)
    );
}

#[test]
fn solenoidal_stencil_miranda_krawczyk_hyperbolicity_and_persistence() {
    // 1. Exact 27-cell Haynes-Parnell solenoidal polynomial face means (all 27 cells D_2 = 0):
    //    fx(i,j,k) at x-face i in {-1,0,1,2} -> center i0 in {-1,0,1}, side in {-1,+1},
    //    using twice-face-mean formulas for twice-face-mean solenoidal stencils.
    let mut fx = [0_i128; 36];
    let mut fy = [0_i128; 36];
    let mut fz = [0_i128; 36];
    // For cells (ic, jc, kc) in {-1, 0, 1}^3 (indices 0..3):
    //   x-face index i in 0..4 sits at x2 = 2*i - 3 (i.e. {-3, -1, +1, +3}):
    //   2 * mean_x(x2) = 3*x2^3 - 9*x2.
    for k in 0..3_usize {
        for j in 0..3_usize {
            for i in 0..4_usize {
                let x2 = (2 * (i as i128)) - 3;
                fx[i + 4 * (j + 3 * k)] = 3 * x2 * x2 * x2 - 9 * x2;
            }
        }
    }
    //   y-face index j in 0..4 sits at y2 = 2*j - 3, cell x-center ic = (i as i128) - 1:
    //   2 * mean_y(ic, y2) = (12 - 36*ic^2)*y2 + 48*ic^2 - 24.
    for k in 0..3_usize {
        for j in 0..4_usize {
            let y2 = (2 * (j as i128)) - 3;
            for i in 0..3_usize {
                let ic = (i as i128) - 1;
                fy[i + 3 * (j + 4 * k)] = (12 - 36 * ic * ic) * y2 + 48 * ic * ic - 24;
            }
        }
    }
    //   z-face index k in 0..4 sits at z2 = 2*k - 3: 2 * mean_z(z2) = -6 * z2.
    for k in 0..4_usize {
        let z2 = (2 * (k as i128)) - 3;
        for j in 0..3_usize {
            for i in 0..3_usize {
                fz[i + 3 * (j + 3 * k)] = -6 * z2;
            }
        }
    }
    let st_rec = verify_cardinal_spline_div_free_stencil(&fx, &fy, &fz)
        .expect("27-cell polynomial stencil is exactly discrete divergence-free");
    assert_eq!(st_rec.fx()[0], fx[0]);
    assert_eq!(st_rec.fy()[0], fy[0]);
    assert_eq!(st_rec.fz()[0], fz[0]);

    // Perturbing one face mean breaks discrete D_2 f = 0 (first z-plane and final (2,2,2) cell).
    let mut bad_fx = fx;
    bad_fx[5] += 1;
    assert_eq!(
        verify_cardinal_spline_div_free_stencil(&bad_fx, &fy, &fz),
        Err(CertError::DivergenceFailed)
    );
    let mut bad_fz_last = fz;
    bad_fz_last[35] += 1;
    assert_eq!(
        verify_cardinal_spline_div_free_stencil(&fx, &fy, &bad_fz_last),
        Err(CertError::DivergenceFailed)
    );

    // 2. Miranda face-degree certificate on linear null (x, y, -2z) with P = diag(1, 1, -1):
    //    det(P) = -1, all three axes have minus < 0 < plus => degree = -1!
    let p_linear = [[1_i64, 0, 0], [0, 1, 0], [0, 0, -1]];
    let bounds_ok = [
        [
            FaceInterval { lo: -10, hi: -1 },
            FaceInterval { lo: 1, hi: 10 },
        ],
        [
            FaceInterval { lo: -10, hi: -1 },
            FaceInterval { lo: 1, hi: 10 },
        ],
        [
            FaceInterval { lo: -20, hi: -2 },
            FaceInterval { lo: 2, hi: 20 },
        ],
    ];
    let deg_rec = verify_miranda_face_degree(p_linear, &bounds_ok)
        .expect("strict opposite-sign faces certify degree -1");
    assert_eq!(deg_rec.summary().det_p, -1);
    assert_eq!(deg_rec.summary().degree, -1);
    assert_eq!(deg_rec.preconditioner(), p_linear);

    // Flipping orientation on axis 0 (minus > 0 > plus) flips certified degree from -1 to +1.
    let mut bounds_flipped = bounds_ok;
    bounds_flipped[0] = [
        FaceInterval { lo: 1, hi: 10 },
        FaceInterval { lo: -10, hi: -1 },
    ];
    let deg_flip = verify_miranda_face_degree(p_linear, &bounds_flipped)
        .expect("reversed axis-0 faces certify degree +1");
    assert_eq!(deg_flip.summary().degree, 1);

    // Inverted interval lo > hi fails closed with Domain.
    let mut bounds_inv = bounds_ok;
    bounds_inv[2][0] = FaceInterval { lo: 5, hi: 4 };
    assert_eq!(
        verify_miranda_face_degree(p_linear, &bounds_inv),
        Err(CertError::Domain)
    );

    // Zero-touching face fails closed with SignAmbiguous!
    let mut bounds_touch = bounds_ok;
    bounds_touch[1][0].hi = 0;
    assert_eq!(
        verify_miranda_face_degree(p_linear, &bounds_touch),
        Err(CertError::SignAmbiguous)
    );
    // Same-sign opposite faces (both strictly positive) also fail closed with SignAmbiguous.
    let mut bounds_same_sign = bounds_ok;
    bounds_same_sign[1] = [FaceInterval { lo: 1, hi: 2 }, FaceInterval { lo: 1, hi: 2 }];
    assert_eq!(
        verify_miranda_face_degree(p_linear, &bounds_same_sign),
        Err(CertError::SignAmbiguous)
    );
    // Singular preconditioner fails closed with Domain!
    let p_sing = [[1_i64, 0, 0], [0, 1, 0], [0, 0, 0]];
    assert_eq!(
        verify_miranda_face_degree(p_sing, &bounds_ok),
        Err(CertError::Domain)
    );

    // 3. Krawczyk null uniqueness: center_abs = [1, 2, 1] / 1000, q = 3/8, radius = 1/100 =>
    //    (1 - 3/8) * (1/100) = 5/800 = 0.00625 > 0.002 => passes!
    verify_krawczyk_null_uniqueness([1, 2, 1], 1_000, 3, 8, 1, 100)
        .expect("Krawczyk contraction and center inclusion certify unique null");
    assert_eq!(
        verify_krawczyk_null_uniqueness([1, 7, 1], 1_000, 3, 8, 1, 100),
        Err(CertError::MarginFailed)
    );
    assert_eq!(
        verify_krawczyk_null_uniqueness([1, 1, 7], 1_000, 3, 8, 1, 100),
        Err(CertError::MarginFailed)
    );
    assert_eq!(
        verify_krawczyk_null_uniqueness([1, 1, 1], 1_000, 8, 8, 1, 100),
        Err(CertError::Domain)
    );
    // Exact-equality Krawczyk regression: 5/800 + (3/8)*(1/100) == 1/100 => MarginFailed.
    assert_eq!(
        verify_krawczyk_null_uniqueness([5, 0, 0], 800, 3, 8, 1, 100),
        Err(CertError::MarginFailed)
    );

    // 4. Interval 3x3 Jacobian determinant sign & trace-zero consistency:
    //    B = (x, y, -2z) => J = diag(1, 1, -2), det = -2 < 0 (Negative).
    //    Add interval uncertainty +/- 1/10 scaled by 10: diag([9..11], [9..11], [-21..-19]).
    let j_lo = [[9_i64, -1, -1], [-1, 9, -1], [-1, -1, -21]];
    let j_hi = [[11_i64, 1, 1], [1, 11, 1], [1, 1, -19]];
    match verify_interval_jacobian_det_sign(j_lo, j_hi)
        .expect("perturbed linear null Jacobian has strictly negative determinant")
    {
        DeterminantSignEnclosure::Negative { det_lo, det_hi } => {
            assert!(det_lo <= det_hi && det_hi < 0);
        }
        DeterminantSignEnclosure::Positive { .. } => panic!("expected Negative"),
    }
    // Positive with nonzero off-diagonal coupling: J = [[2, 1, 0], [0, -1, 1], [1, 0, -1]]
    // has tr = 0 and exact det = 2*(1 - 0) - 1*(0 - 1) = +3 > 0.
    let j_pos = [[2_i64, 1, 0], [0, -1, 1], [1, 0, -1]];
    match verify_interval_jacobian_det_sign(j_pos, j_pos)
        .expect("off-diagonal trace-zero Jacobian has strictly positive determinant")
    {
        DeterminantSignEnclosure::Positive { det_lo, det_hi } => {
            assert_eq!(det_lo, 3);
            assert_eq!(det_hi, 3);
        }
        DeterminantSignEnclosure::Negative { .. } => panic!("expected Positive"),
    }
    // Zero-containing determinant enclosure fails closed with SignAmbiguous (both singular midpoint
    // and nonsingular midpoint [[1, [0,4], 0], [[0,2], 1, 0], [0, 0, -2]] with midpoint det = +2
    // and enclosure [-2, +14])!
    let j_amb_lo = [[-1_i64, 0, 0], [0, -1, 0], [0, 0, -1]];
    let j_amb_hi = [[1_i64, 0, 0], [0, 1, 0], [0, 0, 1]];
    assert_eq!(
        verify_interval_jacobian_det_sign(j_amb_lo, j_amb_hi),
        Err(CertError::SignAmbiguous)
    );
    let j_nonsing_mid_lo = [[1_i64, 0, 0], [0, 1, 0], [0, 0, -2]];
    let j_nonsing_mid_hi = [[1_i64, 4, 0], [2, 1, 0], [0, 0, -2]];
    assert_eq!(
        verify_interval_jacobian_det_sign(j_nonsing_mid_lo, j_nonsing_mid_hi),
        Err(CertError::SignAmbiguous)
    );
    // Non-trace-zero enclosure (tr_lo > 0) fails closed with DivergenceFailed!
    let j_bad_tr = [[10_i64, 0, 0], [0, 10, 0], [0, 0, 10]];
    assert_eq!(
        verify_interval_jacobian_det_sign(j_bad_tr, j_bad_tr),
        Err(CertError::DivergenceFailed)
    );
    // Out-of-range Jacobian entry fails closed with Domain!
    let j_big = [[PRECOND_ENTRY_CAP + 1, 0, 0], [0, 0, 0], [0, 0, 0]];
    assert_eq!(
        verify_interval_jacobian_det_sign(j_big, j_big),
        Err(CertError::Domain)
    );

    // 5. scalar |J|^2 H_0 persistence bar survival threshold (discrete Yee curl):
    //    At isotropic n = 64 (h = [1/64; 3]), S_J = 8, eps_f = 512 / 10^14 (= 5.12e-12):
    //    d_J <= 7 * 64 * 5.12e-12 ~ 2.29e-9 => 2*(2*8*d_J + d_J^2) ~ 7.34e-8.
    //    A bar of lifetime 10^-7 = 1/10_000_000 PASSES; lifetime 7e-8 = 7/100_000_000 FAILS!
    let bar_pass = PersistenceBarParams {
        birth_sq_num: 10,
        death_sq_num: 0,
        bar_den: 100_000_000, // 1e-7
        s_num: 8,
        s_den: 1,
        eps_f_num: 512,
        eps_f_den: 100_000_000_000_000, // 5.12e-12
        h_num: [1, 1, 1],
        h_den: [64, 64, 64],
    };
    verify_current_persistence_bar_threshold(bar_pass)
        .expect("1e-7 bar exceeds 7.34e-8 n=64 bottleneck threshold");
    let mut bar_fail = bar_pass;
    bar_fail.birth_sq_num = 7; // 7e-8 < 7.34e-8
    assert_eq!(
        verify_current_persistence_bar_threshold(bar_fail),
        Err(CertError::MarginFailed)
    );
    let mut bar_empty = bar_pass;
    bar_empty.birth_sq_num = bar_empty.death_sq_num;
    assert_eq!(
        verify_current_persistence_bar_threshold(bar_empty),
        Err(CertError::Domain)
    );
    // Regression: anisotropic grid (1, 1/64, 1) must use h_min = 1/64, not h_x = 1!
    // Lifetime 2304, S_J = 64, eps_f = 1: passes at isotropic h = (1, 1, 1) (threshold 1890 < 2304)
    // but fails closed at anisotropic h = (1, 1/64, 1) (where d_J <= 7 * 64 = 448).
    let bar_aniso_iso = PersistenceBarParams {
        birth_sq_num: 2_304,
        death_sq_num: 0,
        bar_den: 1,
        s_num: 64,
        s_den: 1,
        eps_f_num: 1,
        eps_f_den: 1,
        h_num: [1, 1, 1],
        h_den: [1, 1, 1],
    };
    verify_current_persistence_bar_threshold(bar_aniso_iso)
        .expect("isotropic h = 1 passes lifetime 2304 > 1890");
    // Exact-equality persistence regression: threshold == 2*(2*64*7 + 49) == 1890 => MarginFailed,
    // while lifetime 1891 passes.
    let mut bar_exact_eq = bar_aniso_iso;
    bar_exact_eq.birth_sq_num = 1_890;
    assert_eq!(
        verify_current_persistence_bar_threshold(bar_exact_eq),
        Err(CertError::MarginFailed)
    );
    bar_exact_eq.birth_sq_num = 1_891;
    verify_current_persistence_bar_threshold(bar_exact_eq)
        .expect("lifetime 1891 strictly exceeds exact threshold 1890");
    let mut bar_aniso_thin_y = bar_aniso_iso;
    bar_aniso_thin_y.h_den = [1, 64, 1];
    assert_eq!(
        verify_current_persistence_bar_threshold(bar_aniso_thin_y),
        Err(CertError::MarginFailed)
    );
    let mut bar_aniso_thin_z = bar_aniso_iso;
    bar_aniso_thin_z.h_den = [1, 1, 64];
    assert_eq!(
        verify_current_persistence_bar_threshold(bar_aniso_thin_z),
        Err(CertError::MarginFailed)
    );
    // Regression: exact zero face-mean error bound with large denominators passes without overflow.
    let bar_zero_eps_large = PersistenceBarParams {
        birth_sq_num: 1_024,
        death_sq_num: 0,
        bar_den: 1_024,
        s_num: 1,
        s_den: 1,
        eps_f_num: 0,
        eps_f_den: 1_u64 << 63,
        h_num: [(1_u64 << 61) - 1; 3],
        h_den: [1_u64 << 63; 3],
    };
    verify_current_persistence_bar_threshold(bar_zero_eps_large)
        .expect("exact zero face-mean error bound passes for large valid denominators");
    // Regression: large odd denominators (>256-bit cleared product) evaluate cleanly in U512.
    let bar_odd_large_u512 = PersistenceBarParams {
        birth_sq_num: (1_u64 << 61) - 1,
        death_sq_num: 0,
        bar_den: (1_u64 << 60) - 1,
        s_num: (1_u64 << 59) - 1,
        s_den: (1_u64 << 60) - 3,
        eps_f_num: 1,
        eps_f_den: (1_u64 << 62) - 1,
        h_num: [(1_u64 << 61) - 1; 3],
        h_den: [(1_u64 << 62) - 3; 3],
    };
    verify_current_persistence_bar_threshold(bar_odd_large_u512)
        .expect("large odd-denominator persistence inputs certify cleanly in U512");
}
