use num_bigint::BigUint;
use proptest::prelude::*;

use super::{
    AmplificationEnvelope, AugmentedInertiaTransferParams, BlockSchurMajorantParams,
    ChebyshevNormalResidualParams, DecoupledHighKypParams, DriftHighModeParams,
    FourierShiftOperator, FractionalThetaGateParams, H2MixedInverseParams,
    HallSharpDiscriminantParams, HssRightResidualParams, IDEAL_WITNESS_CELLS, IDEAL_WITNESS_LEN,
    MAX_QUANT_BUDGET_GRID_N, MAX_QUANT_FRACTION_BITS, MAX_SHARP_HALL_GRID_N,
    MidpointEnergyGainParams, NeutralBoundaryMode, PreconditionedX2RadiiParams,
    QuantizationBudgetParams, QuantizationBudgetRegime, RadiiQ64Inputs, ScaledMat3,
    ShadowBuilderError, ShadowCertError, StagedSchurQ64Inputs, WeightedCommutatorParams,
    WeightedGramRadiiParams, X2RadiiShortParams, compute_certified_q2_sinusoidal_upper,
    compute_certified_q2_upper, verify_block_schur_mixed_inverse_majorant,
    verify_chebyshev_normal_residual_bound, verify_decoupled_high_kyp_margin,
    verify_factored_augmented_inertia_transfer, verify_fourier_shift_contract,
    verify_fractional_theta_7_over_4_gate, verify_h2_mixed_inverse_envelope,
    verify_hall_discriminant_336_625, verify_hss_right_residual_bound,
    verify_ideal_hall_negative_energy_n8_boxed, verify_midpoint_energy_gain,
    verify_neumann_right_preconditioner, verify_neutral_drift_budget,
    verify_preconditioned_x2_radii_gate, verify_quantization_envelope_budget, verify_radii_q64,
    verify_staged_schur_q64, verify_staggered_drift_high_mode_absorption,
    verify_triangular_m_matrix_comparison, verify_two_weight_block_schur,
    verify_weighted_commutator_mixed_inverse, verify_weighted_gram_radii_gate,
    verify_x2_radii_short_rational,
};

#[test]
fn h1_h2_sharp_discriminant_mixed_inverse_neumann_and_x2_short_rational() {
    // 1. Tightened 336/625 L^2 discriminant vs baseline 81/128:
    //    At n = 128, gamma = 67/200_000, tau_k = 1:
    //    81/128 threshold is ~5.946e-15, 336/625 threshold is ~6.451e-15 (+8.49% headroom)!
    //    So Y = 6.2e-15 = 62 / 10^16 PASSES 336/625 (even though it fails 81/128),
    //    while Y = 6.5e-15 = 65 / 10^16 FAILS!
    let disc_128_pass = HallSharpDiscriminantParams {
        n: 128,
        gamma_num: 67,
        gamma_den: 200_000,
        tau_k_num: 1,
        tau_k_den: 1,
        y_num: 62,
        y_den: 10_000_000_000_000_000,
    };
    verify_hall_discriminant_336_625(disc_128_pass)
        .expect("6.2e-15 passes tightened 336/625 discriminant at n = 128");
    let mut disc_128_fail = disc_128_pass;
    disc_128_fail.y_num = 65;
    assert_eq!(
        verify_hall_discriminant_336_625(disc_128_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Exact equality test: n = 4 (4^7 = 16384 = 2^14), gamma = 1, tau_k = 5 (25),
    // 336 * 2^14 * 25 * y^2 == 625 <=> y^2 = 25 / (336 * 2^14) -> pick cleaner exact squares:
    // n = 7? Use n = 4, gamma = 2 (gamma^4 = 16 => 625 * 16 = 10000),
    // tau_k = 1, n = 4 => 336 * 16384 = 5_505_024 = 2^18 * 21. Not a square.
    // Clean exact equality: gamma = 6, n = 4: 625 * 1296 = 810_000; still has factor 21.
    // Use tau_k_num = 25, gamma_num = 28 (28^4 = 614_656), simpler: use n = 21!
    // At n = 21: 336 * 21^7 = 16 * 21^8 = (4 * 21^4)^2 exact square!!
    // With gamma = 1, tau_k = 1, y = 25 / (4 * 21^4) = 25 / 777_924:
    // LHS = 336 * 21^7 * 625 / (4 * 21^4)^2 = 625 == 625 * 1^4 EXACT EQUALITY!
    let disc_exact_eq = HallSharpDiscriminantParams {
        n: 21,
        gamma_num: 1,
        gamma_den: 1,
        tau_k_num: 1,
        tau_k_den: 1,
        y_num: 25,
        y_den: 777_924,
    };
    assert_eq!(
        verify_hall_discriminant_336_625(disc_exact_eq),
        Err(ShadowCertError::MarginFailed)
    );
    let mut disc_just_below = disc_exact_eq;
    disc_just_below.y_den = 777_925;
    verify_hall_discriminant_336_625(disc_just_below)
        .expect("y strictly below exact 25/777924 boundary passes");
    // Wide >512-bit U640 rational-encoding invariance test on the same exact n = 21 boundary:
    let wide_scale = 1_u64 << 43;
    let disc_wide_eq = HallSharpDiscriminantParams {
        n: 21,
        gamma_num: 1_u64 << 63,
        gamma_den: 1_u64 << 63,
        tau_k_num: 1_u64 << 63,
        tau_k_den: 1_u64 << 63,
        y_num: 25 * wide_scale,
        y_den: 777_924 * wide_scale,
    };
    assert_eq!(
        verify_hall_discriminant_336_625(disc_wide_eq),
        Err(ShadowCertError::MarginFailed)
    );
    let mut disc_wide_below = disc_wide_eq;
    disc_wide_below.y_den += 1;
    verify_hall_discriminant_336_625(disc_wide_below)
        .expect("wide 513-bit U640 encoding 1 unit below exact boundary passes");
    // n = 2 and n > MAX_SHARP_HALL_GRID_N rejected with Domain.
    let mut disc_n2 = disc_128_pass;
    disc_n2.n = 2;
    assert_eq!(
        verify_hall_discriminant_336_625(disc_n2),
        Err(ShadowCertError::Domain)
    );
    let mut disc_nbig = disc_128_pass;
    disc_nbig.n = MAX_SHARP_HALL_GRID_N + 1;
    assert_eq!(
        verify_hall_discriminant_336_625(disc_nbig),
        Err(ShadowCertError::Domain)
    );
    // Malformed 0/0 residual must reject with Domain rather than taking the y_num == 0 shortcut.
    let mut disc_zero_over_zero = disc_128_pass;
    disc_zero_over_zero.y_num = 0;
    disc_zero_over_zero.y_den = 0;
    assert_eq!(
        verify_hall_discriminant_336_625(disc_zero_over_zero),
        Err(ShadowCertError::Domain)
    );

    // 2. Mesh-uniform mixed inverse S_2 >= 2 + (1 + 2*t*D + t^2*C^2/s) / gamma:
    //    Exact benchmark: s = 1/64, gamma = 67/200_000, t = 15, C = 5, D = 32:
    //    1 + 2*15*32 + 225*25*64 = 1 + 960 + 360_000 = 360_961.
    //    2 + 360_961 * 200_000 / 67 = (134 + 72_192_200_000) / 67 = 72_192_200_134 / 67 exact!
    let h1_bench_eq = H2MixedInverseParams {
        s_num: 1,
        s_den: 64,
        gamma_num: 67,
        gamma_den: 200_000,
        t_num: 15,
        t_den: 1,
        c_num: 5,
        d_num: 32,
        cd_den: 1,
        s2_num: 72_192_200_134,
        s2_den: 67,
    };
    verify_h2_mixed_inverse_envelope(h1_bench_eq)
        .expect("exact benchmark S_2 = 72192200134/67 passes at equality");
    let mut h1_bench_fail = h1_bench_eq;
    h1_bench_fail.s2_num -= 1;
    assert_eq!(
        verify_h2_mixed_inverse_envelope(h1_bench_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // S_2 <= 2 always fails closed with MarginFailed; t = 0 reduces to S_2 >= 2 + 1/gamma.
    let mut h1_s2_le2 = h1_bench_eq;
    h1_s2_le2.s2_num = 2;
    h1_s2_le2.s2_den = 1;
    assert_eq!(
        verify_h2_mixed_inverse_envelope(h1_s2_le2),
        Err(ShadowCertError::MarginFailed)
    );
    let h1_t0 = H2MixedInverseParams {
        s_num: 1,
        s_den: 64,
        gamma_num: 1,
        gamma_den: 2,
        t_num: 0,
        t_den: 1,
        c_num: 99,
        d_num: 99,
        cd_den: 1,
        s2_num: 4,
        s2_den: 1,
    };
    verify_h2_mixed_inverse_envelope(h1_t0).expect("t = 0 reduces to exact S_2 = 2 + 1/gamma = 4");
    // Fractional t_den, cd_den regression: s = 1/2, gamma = 1, t = 1/2, C = 2/3, D = 1/3
    // => 2 + (1 + 2*(1/2)*(1/3) + (1/4)*(4/9)/(1/2)) = 2 + 1 + 1/3 + 2/9 = 32/9 exact!
    let h1_frac_eq = H2MixedInverseParams {
        s_num: 1,
        s_den: 2,
        gamma_num: 1,
        gamma_den: 1,
        t_num: 1,
        t_den: 2,
        c_num: 2,
        d_num: 1,
        cd_den: 3,
        s2_num: 32,
        s2_den: 9,
    };
    verify_h2_mixed_inverse_envelope(h1_frac_eq)
        .expect("fractional t_den/cd_den exact equality S_2 = 32/9 passes");
    let mut h1_frac_fail = h1_frac_eq;
    h1_frac_fail.s2_num = 31;
    assert_eq!(
        verify_h2_mixed_inverse_envelope(h1_frac_fail),
        Err(ShadowCertError::MarginFailed)
    );
    let k40 = 1_u64 << 40;
    let h1_frac_wide = H2MixedInverseParams {
        s_num: k40,
        s_den: 2 * k40,
        gamma_num: k40,
        gamma_den: k40,
        t_num: k40,
        t_den: 2 * k40,
        c_num: 2 * k40,
        d_num: k40,
        cd_den: 3 * k40,
        s2_num: 32 * k40,
        s2_den: 9 * k40,
    };
    verify_h2_mixed_inverse_envelope(h1_frac_wide)
        .expect("wide rescaled fractional S_2 = 32/9 passes identically");
    let mut h1_frac_wide_fail = h1_frac_wide;
    h1_frac_wide_fail.s2_num -= 1;
    assert_eq!(
        verify_h2_mixed_inverse_envelope(h1_frac_wide_fail),
        Err(ShadowCertError::MarginFailed)
    );

    // 3. Neumann right-preconditioner (S.1): beta = 1000, delta = 1/2 => S_2 = 2000 exact.
    verify_neumann_right_preconditioner(1_000, 1, 1, 2, 2_000, 1)
        .expect("Neumann exact equality beta / (1 - delta) == S_2 passes");
    assert_eq!(
        verify_neumann_right_preconditioner(1_000, 1, 1, 2, 1_999, 1),
        Err(ShadowCertError::MarginFailed)
    );
    assert_eq!(
        verify_neumann_right_preconditioner(1_000, 1, 2, 2, 2_000, 1),
        Err(ShadowCertError::Domain)
    );
    // Fractional denominators beta = 2/3, delta = 1/4 => exact boundary S_2 = 8/9.
    verify_neumann_right_preconditioner(2, 3, 1, 4, 8, 9)
        .expect("fractional Neumann exact equality (2/3)/(3/4) == 8/9 passes");
    assert_eq!(
        verify_neumann_right_preconditioner(2, 3, 1, 4, 7, 9),
        Err(ShadowCertError::MarginFailed)
    );

    // 4. Short-rational X_2 radii discriminant (S.4): 4 * t * q_2 * S_2^2 * Y < 1.
    //    t = 15, q_2 = 1690, S_2 = 3140 => 4*15*1690*3140^2 = 999_763_656_000 < 10^12!
    //    So Y = 10^-12 passes at S_2 = 3140 and fails at S_2 = 3141!
    let x2_pass = X2RadiiShortParams {
        t_num: 15,
        t_den: 1,
        q2_num: 1_690,
        q2_den: 1,
        s2_num: 3_140,
        s2_den: 1,
        y_num: 1,
        y_den: 1_000_000_000_000,
    };
    verify_x2_radii_short_rational(x2_pass).expect("S_2 = 3140 passes Y = 1e-12");
    let mut x2_fail = x2_pass;
    x2_fail.s2_num = 3_141;
    assert_eq!(
        verify_x2_radii_short_rational(x2_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Exact equality 4 * t * q_2 * S_2^2 * Y == 1 fails closed; Y = 0 passes.
    let x2_eq = X2RadiiShortParams {
        t_num: 15,
        t_den: 1,
        q2_num: 1_690,
        q2_den: 1,
        s2_num: 1,
        s2_den: 1,
        y_num: 1,
        y_den: 101_400,
    };
    assert_eq!(
        verify_x2_radii_short_rational(x2_eq),
        Err(ShadowCertError::MarginFailed)
    );
    let mut x2_zero_y = x2_eq;
    x2_zero_y.y_num = 0;
    verify_x2_radii_short_rational(x2_zero_y).expect("Y = 0 passes short-rational X_2 check");
    // Malformed 0/0 residual must reject with Domain rather than taking the y_num == 0 shortcut.
    let mut x2_zero_over_zero = x2_zero_y;
    x2_zero_over_zero.y_den = 0;
    assert_eq!(
        verify_x2_radii_short_rational(x2_zero_over_zero),
        Err(ShadowCertError::Domain)
    );
    // Conditional benchmark regression at Y ~ 10^-24 via u128 y_den:
    //   t = 15, q_2 = 1690, S_2 = 1_077_495_525 => Y_crit ~= 8.4944e-24:
    //   Y = 8 / 10^24 passes; Y = 9 / 10^24 fails closed with MarginFailed!
    let x2_1e24_pass = X2RadiiShortParams {
        t_num: 15,
        t_den: 1,
        q2_num: 1_690,
        q2_den: 1,
        s2_num: 1_077_495_525,
        s2_den: 1,
        y_num: 8,
        y_den: 1_000_000_000_000_000_000_000_000_u128,
    };
    verify_x2_radii_short_rational(x2_1e24_pass)
        .expect("Y = 8e-24 passes conditional S_2 via u128 y_den");
    let mut x2_1e24_fail = x2_1e24_pass;
    x2_1e24_fail.y_num = 9;
    assert_eq!(
        verify_x2_radii_short_rational(x2_1e24_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Non-unit denominators t = 1/2, q_2 = 2/3, S_2 = 3/2 => 4 * t * q_2 * S_2^2 = 3:
    // Y = 1/3 hits exact equality (MarginFailed); Y = 1/4 passes.
    let x2_frac_eq = X2RadiiShortParams {
        t_num: 1,
        t_den: 2,
        q2_num: 2,
        q2_den: 3,
        s2_num: 3,
        s2_den: 2,
        y_num: 1,
        y_den: 3,
    };
    assert_eq!(
        verify_x2_radii_short_rational(x2_frac_eq),
        Err(ShadowCertError::MarginFailed)
    );
    let mut x2_frac_pass = x2_frac_eq;
    x2_frac_pass.y_den = 4;
    verify_x2_radii_short_rational(x2_frac_pass)
        .expect("fractional X_2 inputs with 4*t*q2*S2^2*Y = 3/4 < 1 pass");
}

#[test]
fn h3_h5_q64_radii_staged_schur_and_neutral_drift_certify_and_reject() {
    // 1. Q64 radii (M = 10_000 surrogate: B = 5000, C = 2, E = 2^-50, R = 2^-37):
    //    In Q64: B = 5000 * 2^64, C = 2 * 2^64, E = 2^14, R = 2^27!
    let q64_ok = RadiiQ64Inputs {
        b: [0, 5_000, 0, 0],
        e: [1_u64 << 14, 0, 0, 0],
        c: [0, 2, 0, 0],
        r: [1_u64 << 27, 0, 0, 0],
    };
    let rec_r = verify_radii_q64(&q64_ok).expect("M=10_000 surrogate Q64 radii certifies");
    assert_eq!(rec_r.inputs(), &q64_ok);
    // Zero B or zero R rejected with Domain; bit-cap exceedance rejected with CapExceeded.
    let mut q64_zero_r = q64_ok;
    q64_zero_r.r = [0; 4];
    assert_eq!(verify_radii_q64(&q64_zero_r), Err(ShadowCertError::Domain));
    let mut q64_cap = q64_ok;
    q64_cap.r = [1_u64 << 32, 0, 0, 0]; // 33 bits > 32
    assert_eq!(
        verify_radii_q64(&q64_cap),
        Err(ShadowCertError::CapExceeded)
    );
    // Exact 241-bit cap endpoint (B = 2^80 - 1, E = 2^32 - 1, C = 2^88 - 1, R = 2^32 - 1):
    // must evaluate cleanly without Overflow and reject with MarginFailed!
    let q64_cap_end = RadiiQ64Inputs {
        b: [u64::MAX, 0xffff, 0, 0],
        e: [0xffff_ffff, 0, 0, 0],
        c: [u64::MAX, 0xff_ffff, 0, 0],
        r: [0xffff_ffff, 0, 0, 0],
    };
    assert_eq!(
        verify_radii_q64(&q64_cap_end),
        Err(ShadowCertError::MarginFailed)
    );
    // Exact self-map equality with strict contraction passes; E + 1 fails self-map.
    // B = 2^70, C = 2^86, R = 2^22 => B*C*R = 2^178 (2*B*C*R = 2^179 < 2^192),
    // B*C*R^2 = 2^200, R*2^192 = 2^214, B*E*2^128 = (2^14 - 1)*2^200 => E = 65_532!
    let q64_selfmap_eq = RadiiQ64Inputs {
        b: [0, 1_u64 << 6, 0, 0],
        e: [65_532, 0, 0, 0],
        c: [0, 1_u64 << 22, 0, 0],
        r: [1_u64 << 22, 0, 0, 0],
    };
    verify_radii_q64(&q64_selfmap_eq)
        .expect("exact self-map equality with strict contraction passes");
    let mut q64_selfmap_fail = q64_selfmap_eq;
    q64_selfmap_fail.e[0] += 1;
    assert_eq!(
        verify_radii_q64(&q64_selfmap_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Self-map passes (lhs = 2^221 < 2^222 = rhs) while contraction hits exact equality
    // 2 * B * C * R == 2^192 (B = 2^79, C = 2^82, R = 2^30, E = 0) => must fail closed!
    let q64_contr_eq = RadiiQ64Inputs {
        b: [0, 1_u64 << 15, 0, 0],
        e: [0; 4],
        c: [0, 1_u64 << 18, 0, 0],
        r: [1_u64 << 30, 0, 0, 0],
    };
    assert_eq!(
        verify_radii_q64(&q64_contr_eq),
        Err(ShadowCertError::MarginFailed)
    );

    // 2. Staged Q64 Schur (b_r = 101, b_h = 2, c_12 = c_21 = 1/1024):
    //    q = 202 / 1_048_576 => q_hi = 202 * 2^44 in Q64;
    //    Row 1 = 101 + 202/1024 = 101.197..., divided by (1 - q) < 102 => B_total = 102 passes!
    let schur_ok = StagedSchurQ64Inputs {
        b_r: [0, 101, 0, 0],
        b_h: [0, 2, 0, 0],
        c_12: [1_u64 << 54, 0, 0, 0], // 1/1024 in Q64
        c_21: [1_u64 << 54, 0, 0, 0],
        q_hi: [202_u64 << 44, 0, 0, 0],
        b_total: [0, 102, 0, 0],
    };
    let rec_s = verify_staged_schur_q64(&schur_ok, NeutralBoundaryMode::CenteredPhase)
        .expect("staged Q64 Schur certifies B_total = 102");
    assert_eq!(rec_s.inputs(), &schur_ok);
    assert_eq!(rec_s.neutral_mode(), NeutralBoundaryMode::CenteredPhase);
    // Audit-catch regression (h5_u256_demo.cpp:69): all-zero inputs MUST be rejected with Domain!
    let schur_all_zero = StagedSchurQ64Inputs {
        b_r: [0; 4],
        b_h: [0; 4],
        c_12: [0; 4],
        c_21: [0; 4],
        q_hi: [0; 4],
        b_total: [0; 4],
    };
    assert_eq!(
        verify_staged_schur_q64(&schur_all_zero, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::Domain)
    );
    // Individual block positivity guards (zero couplings, sufficient total bound):
    let schur_zero_br = StagedSchurQ64Inputs {
        b_r: [0; 4],
        b_h: [0, 2, 0, 0],
        c_12: [0; 4],
        c_21: [0; 4],
        q_hi: [0; 4],
        b_total: [0, 10, 0, 0],
    };
    assert_eq!(
        verify_staged_schur_q64(&schur_zero_br, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::Domain)
    );
    let schur_zero_bh = StagedSchurQ64Inputs {
        b_r: [0, 2, 0, 0],
        b_h: [0; 4],
        c_12: [0; 4],
        c_21: [0; 4],
        q_hi: [0; 4],
        b_total: [0, 10, 0, 0],
    };
    assert_eq!(
        verify_staged_schur_q64(&schur_zero_bh, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::Domain)
    );
    let schur_zero_bt = StagedSchurQ64Inputs {
        b_r: [0, 2, 0, 0],
        b_h: [0, 2, 0, 0],
        c_12: [0; 4],
        c_21: [0; 4],
        q_hi: [0; 4],
        b_total: [0; 4],
    };
    assert_eq!(
        verify_staged_schur_q64(&schur_zero_bt, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::Domain)
    );
    // Too-small B_total = 101 fails Row 1 with MarginFailed.
    let mut schur_tight = schur_ok;
    schur_tight.b_total = [0, 101, 0, 0];
    assert_eq!(
        verify_staged_schur_q64(&schur_tight, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::MarginFailed)
    );
    // Independent Row 2 failure (swap b_r = 2, b_h = 101, b_total = 101 => Row 1 passes, Row 2 fails).
    let mut schur_row2_fail = schur_ok;
    schur_row2_fail.b_r = [0, 2, 0, 0];
    schur_row2_fail.b_h = [0, 101, 0, 0];
    schur_row2_fail.b_total = [0, 101, 0, 0];
    assert_eq!(
        verify_staged_schur_q64(&schur_row2_fail, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::MarginFailed)
    );
    // Small-gain witness failure (q_hi 1 ULP too small) fails with MarginFailed.
    let mut schur_q_fail = schur_ok;
    schur_q_fail.q_hi[0] -= 1;
    assert_eq!(
        verify_staged_schur_q64(&schur_q_fail, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::MarginFailed)
    );
    // q_hi == 2^64 fails with Domain.
    let mut schur_q_one = schur_ok;
    schur_q_one.q_hi = [0, 1, 0, 0];
    assert_eq!(
        verify_staged_schur_q64(&schur_q_one, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::Domain)
    );
    // Asymmetric coupling regression (B_r = B_h = 1, couplings {1/2, 1/4}, q_hi = 1/8):
    // max row = (1 + 1/2)/(7/8) = 12/7 <= 7/4, min row = (1 + 1/4)/(7/8) = 10/7 <= 3/2 < 12/7.
    let q64_one = [0, 1, 0, 0];
    let q64_half = [1_u64 << 63, 0, 0, 0];
    let q64_quarter = [1_u64 << 62, 0, 0, 0];
    let q64_eighth = [1_u64 << 61, 0, 0, 0];
    let q64_seven_quarters = [3_u64 << 62, 1, 0, 0];
    let q64_three_halves = [1_u64 << 63, 1, 0, 0];
    for &(c_12, c_21) in &[(q64_half, q64_quarter), (q64_quarter, q64_half)] {
        let asym_ok = StagedSchurQ64Inputs {
            b_r: q64_one,
            b_h: q64_one,
            c_12,
            c_21,
            q_hi: q64_eighth,
            b_total: q64_seven_quarters,
        };
        verify_staged_schur_q64(&asym_ok, NeutralBoundaryMode::CenteredPhase)
            .expect("asymmetric coupling with B_total = 7/4 passes in both orientations");
        let mut asym_q_tight = asym_ok;
        asym_q_tight.q_hi[0] -= 1;
        assert_eq!(
            verify_staged_schur_q64(&asym_q_tight, NeutralBoundaryMode::CenteredPhase),
            Err(ShadowCertError::MarginFailed)
        );
        let mut asym_b_tight = asym_ok;
        asym_b_tight.b_total = q64_three_halves;
        assert_eq!(
            verify_staged_schur_q64(&asym_b_tight, NeutralBoundaryMode::CenteredPhase),
            Err(ShadowCertError::MarginFailed)
        );
    }
    // Triangular q_hi = 0 exact row equality (gap_q64 == 2^64):
    // B_r = 2, B_h = 3, c_12 = 1/2, c_21 = 0 => Row 1 = 2 + 2*(1/2)*3 = 5, Row 2 = 3.
    let tri_exact = StagedSchurQ64Inputs {
        b_r: [0, 2, 0, 0],
        b_h: [0, 3, 0, 0],
        c_12: q64_half,
        c_21: [0; 4],
        q_hi: [0; 4],
        b_total: [0, 5, 0, 0],
    };
    verify_staged_schur_q64(&tri_exact, NeutralBoundaryMode::FixedInitial)
        .expect("triangular q_hi = 0 at exact Row 1 equality B_total = 5 passes");
    let mut tri_tight = tri_exact;
    tri_tight.b_total = [u64::MAX, 4, 0, 0];
    assert_eq!(
        verify_staged_schur_q64(&tri_tight, NeutralBoundaryMode::FixedInitial),
        Err(ShadowCertError::MarginFailed)
    );
    // Coupling at exact 2^80 bit cap in an otherwise admissible triangular Schur input returns CapExceeded.
    let mut tri_c12_cap = tri_exact;
    tri_c12_cap.c_12 = [0, 1_u64 << 16, 0, 0]; // 2^80 (81 bits > 80)
    assert_eq!(
        verify_staged_schur_q64(&tri_c12_cap, NeutralBoundaryMode::FixedInitial),
        Err(ShadowCertError::CapExceeded)
    );
    let mut tri_c21_cap = tri_exact;
    tri_c21_cap.c_12 = [0; 4];
    tri_c21_cap.c_21 = [0, 1_u64 << 16, 0, 0]; // 2^80 (81 bits > 80)
    assert_eq!(
        verify_staged_schur_q64(&tri_c21_cap, NeutralBoundaryMode::FixedInitial),
        Err(ShadowCertError::CapExceeded)
    );
    // Multi-limb (> 1.0) coupling regression exercising non-zero upper Q64 limb on c_12 and c_21:
    // B_r = B_h = 1, couplings {2, 1/8} in both orientations => q = 1/4, max row = (1 + 2)/(3/4) = 4.
    let q64_two = [0, 2, 0, 0];
    let q64_four = [0, 4, 0, 0];
    let q64_four_minus_1 = [u64::MAX, 3, 0, 0];
    for &(c_12, c_21) in &[(q64_two, q64_eighth), (q64_eighth, q64_two)] {
        let int_cpl_ok = StagedSchurQ64Inputs {
            b_r: q64_one,
            b_h: q64_one,
            c_12,
            c_21,
            q_hi: q64_quarter,
            b_total: q64_four,
        };
        verify_staged_schur_q64(&int_cpl_ok, NeutralBoundaryMode::CenteredPhase)
            .expect("multi-limb coupling {2, 1/8} passes at exact q_hi = 1/4, B_total = 4");
        let mut int_cpl_q_tight = int_cpl_ok;
        int_cpl_q_tight.q_hi[0] -= 1;
        assert_eq!(
            verify_staged_schur_q64(&int_cpl_q_tight, NeutralBoundaryMode::CenteredPhase),
            Err(ShadowCertError::MarginFailed)
        );
        let mut int_cpl_b_tight = int_cpl_ok;
        int_cpl_b_tight.b_total = q64_four_minus_1;
        assert_eq!(
            verify_staged_schur_q64(&int_cpl_b_tight, NeutralBoundaryMode::CenteredPhase),
            Err(ShadowCertError::MarginFailed)
        );
    }

    // 3. Neutral-mode drift budget: M = 10_000, eps = 10^-15:
    //    CenteredPhase exact equality R_0 = 5 * 10^-12 passes; FixedInitial requires 10^-11!
    verify_neutral_drift_budget(
        10_000,
        1,
        1_000_000_000_000_000,
        5,
        1_000_000_000_000,
        NeutralBoundaryMode::CenteredPhase,
    )
    .expect("CenteredPhase exact M*eps/2 == 5e-12 passes");
    assert_eq!(
        verify_neutral_drift_budget(
            10_000,
            1,
            1_000_000_000_000_000,
            5,
            1_000_000_000_000,
            NeutralBoundaryMode::FixedInitial,
        ),
        Err(ShadowCertError::MarginFailed)
    );
    verify_neutral_drift_budget(
        10_000,
        1,
        1_000_000_000_000_000,
        10,
        1_000_000_000_000,
        NeutralBoundaryMode::FixedInitial,
    )
    .expect("FixedInitial exact M*eps == 1e-11 passes");
    // Zero-step chain (z_0 = 0) passes with zero budget under both boundary modes.
    verify_neutral_drift_budget(0, 7, 1, 0, 1, NeutralBoundaryMode::CenteredPhase)
        .expect("steps = 0 with zero budget passes CenteredPhase");
    verify_neutral_drift_budget(0, 7, 1, 0, 1, NeutralBoundaryMode::FixedInitial)
        .expect("steps = 0 with zero budget passes FixedInitial");
    // Zero budget denominator with positive defect must reject with Domain.
    assert_eq!(
        verify_neutral_drift_budget(1, 1, 1, 1, 0, NeutralBoundaryMode::CenteredPhase),
        Err(ShadowCertError::Domain)
    );
    assert_eq!(
        verify_neutral_drift_budget(1, 1, 1, 1, 0, NeutralBoundaryMode::FixedInitial),
        Err(ShadowCertError::Domain)
    );
}

#[test]
fn mixed_inverse_schur_m_matrix_midpoint_and_hss_chebyshev_gates() {
    // 1. Fused (C6) gate: t=15, q2=1690, Y=10^-12 => exact threshold S_2 < 3140.371465...
    //    Upward-rounded 3140.4 MUST fail; 3140.3714 MUST pass!
    let c6_pass = PreconditionedX2RadiiParams {
        t_num: 15,
        t_den: 1,
        q_num: 1_690,
        q_den: 1,
        beta_num: 15_701_857, // 3140.3714 * (1 - 1/2) = 1570.1857
        beta_den: 10_000,
        delta_num: 1,
        delta_den: 2,
        y_num: 1,
        y_den: 1_000_000_000_000,
    };
    verify_preconditioned_x2_radii_gate(c6_pass)
        .expect("S_2 = 3140.3714 strictly below 3140.371465... passes");
    let mut c6_rounded_up = c6_pass;
    c6_rounded_up.beta_num = 15_702_000; // S_2 = 3140.4
    assert_eq!(
        verify_preconditioned_x2_radii_gate(c6_rounded_up),
        Err(ShadowCertError::MarginFailed)
    );
    // Exact equality must be rejected (strict contraction `<`, not `<=`):
    // t = q = beta = 1, delta = 1/2, Y = 1/16 => LHS = 4 * 1/16 = 1/4 == (1 - 1/2)^2 = RHS!
    assert_eq!(
        verify_preconditioned_x2_radii_gate(PreconditionedX2RadiiParams {
            t_num: 1,
            t_den: 1,
            q_num: 1,
            q_den: 1,
            beta_num: 1,
            beta_den: 1,
            delta_num: 1,
            delta_den: 2,
            y_num: 1,
            y_den: 16,
        }),
        Err(ShadowCertError::MarginFailed)
    );
    let mut c6_bad_delta = c6_pass;
    c6_bad_delta.delta_num = 2;
    assert_eq!(
        verify_preconditioned_x2_radii_gate(c6_bad_delta),
        Err(ShadowCertError::Domain)
    );

    // 2. Weighted commutator (A4): eps = 3/4 (sqrt(1-eps) = 1/2), ell = 1/4 => 1/(1/2 - 1/4) = 4.
    let a4_exact = WeightedCommutatorParams {
        eps_num: 3,
        eps_den: 4,
        ell_num: 1,
        ell_den: 4,
        s2_num: 4,
        s2_den: 1,
    };
    verify_weighted_commutator_mixed_inverse(a4_exact).expect("exact S_2 = 4 passes (A4)");
    let mut a4_fail = a4_exact;
    a4_fail.s2_num = 399;
    a4_fail.s2_den = 100;
    assert_eq!(
        verify_weighted_commutator_mixed_inverse(a4_fail),
        Err(ShadowCertError::MarginFailed)
    );

    // 3. Weighted Gram (A5): t=15, q=1690, Y=10^-12 => 4*t*q*Y = 101400 / 10^12.
    let a5_pass = WeightedGramRadiiParams {
        t_num: 15,
        t_den: 1,
        q_num: 1_690,
        q_den: 1,
        y_num: 1,
        y_den: 1_000_000_000_000,
        sb2_num: 101_401,
        sb2_den: 1_000_000_000_000,
    };
    verify_weighted_gram_radii_gate(a5_pass).expect("sigma_B^2 > 101400e-12 passes (A5)");
    let mut a5_eq = a5_pass;
    a5_eq.sb2_num = 101_400;
    assert_eq!(
        verify_weighted_gram_radii_gate(a5_eq),
        Err(ShadowCertError::MarginFailed)
    );

    // 4. 2x2 Block-Schur majorant (P6)-(P7):
    //    Diagonal case a=3, b0=0, c0=0, h0=4 => M = diag(3, 4), ||M||_2 = 4, ||M||_F = 5.
    //    Exercises the tighter Sylvester determinant branch (4 < 5)!
    let p7_diag = BlockSchurMajorantParams {
        den: 1,
        a_num: 3,
        b0_num: 0,
        c0_num: 0,
        h0_num: 4,
        s2_num: 4,
        s2_den: 1,
    };
    verify_block_schur_mixed_inverse_majorant(p7_diag)
        .expect("exact spectral norm S_2 = 4 < ||M||_F = 5 passes via Sylvester branch");
    let mut p7_diag_fail = p7_diag;
    p7_diag_fail.s2_num = 399;
    p7_diag_fail.s2_den = 100;
    assert_eq!(
        verify_block_schur_mixed_inverse_majorant(p7_diag_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Coupled non-diagonal case: a=2, b0=1/2, c0=1/2, h0=1 (den=2) => M = [[2, 1], [1, 3/2]].
    // ||M||_F^2 = 4 + 1 + 1 + 9/4 = 33/4 = 8.25, det(M) = 2.
    // Characteristic poly of M^T M: lam^2 - (33/4) lam + 4 = 0 => lam_max = (33 + sqrt(833))/8 ~= 7.7327 => ||M||_2 ~= 2.7808.
    let p7_coupled = BlockSchurMajorantParams {
        den: 2,
        a_num: 4,
        b0_num: 1,
        c0_num: 1,
        h0_num: 2,
        s2_num: 279,
        s2_den: 100,
    };
    verify_block_schur_mixed_inverse_majorant(p7_coupled)
        .expect("S_2 = 2.79 > 2.7808 passes coupled (P7)");
    let mut p7_coupled_fail = p7_coupled;
    p7_coupled_fail.s2_num = 278;
    assert_eq!(
        verify_block_schur_mixed_inverse_majorant(p7_coupled_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Large 40-bit common denominator diagonal equality regression (widened U512*U512 -> U1024):
    let d40 = 1_u64 << 40;
    let p7_large_diag = BlockSchurMajorantParams {
        den: d40,
        a_num: d40 - 1,
        b0_num: 0,
        c0_num: 0,
        h0_num: d40 - 1,
        s2_num: d40 - 1,
        s2_den: d40,
    };
    verify_block_schur_mixed_inverse_majorant(p7_large_diag)
        .expect("large 40-bit common denominator diagonal equality passes in U1024");
    let mut p7_large_fail = p7_large_diag;
    p7_large_fail.s2_num = d40 - 2;
    assert_eq!(
        verify_block_schur_mixed_inverse_majorant(p7_large_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Max-u64 common denominator diagonal identity regression (col0_sq + col1_sq would overflow U512):
    let p7_max_id = BlockSchurMajorantParams {
        den: u64::MAX,
        a_num: u64::MAX,
        b0_num: 0,
        c0_num: 0,
        h0_num: u64::MAX,
        s2_num: u64::MAX,
        s2_den: u64::MAX,
    };
    verify_block_schur_mixed_inverse_majorant(p7_max_id)
        .expect("u64::MAX identity majorant passes without U512 sum overflow");
    // Equivalent failed-bound encoding regression: all-1 vs all-u64::MAX represent M=[[1,1],[1,2]], S2=1
    // and MUST both return MarginFailed (never Overflow when n11 or col_sq exceeds intermediate width).
    let p7_all_one = BlockSchurMajorantParams {
        den: 1,
        a_num: 1,
        b0_num: 1,
        c0_num: 1,
        h0_num: 1,
        s2_num: 1,
        s2_den: 1,
    };
    let p7_all_max = BlockSchurMajorantParams {
        den: u64::MAX,
        a_num: u64::MAX,
        b0_num: u64::MAX,
        c0_num: u64::MAX,
        h0_num: u64::MAX,
        s2_num: u64::MAX,
        s2_den: u64::MAX,
    };
    assert_eq!(
        verify_block_schur_mixed_inverse_majorant(p7_all_one),
        Err(ShadowCertError::MarginFailed)
    );
    assert_eq!(
        verify_block_schur_mixed_inverse_majorant(p7_all_max),
        Err(ShadowCertError::MarginFailed)
    );

    // 5. Triangular M-matrix comparison (C5): T = [[4, 1, 0], [0, 3, 1], [0, 0, 2]] (scale 1).
    //    x = [1, 2, 1]: row0: 4*1 - 1*2 = 2 >= 2; row1: 3*2 - 1*1 = 5 >= 2; row2: 2*1 = 2 >= 2.
    let t_abs = [4, 1, 0, 0, 3, 1, 0, 0, 2];
    let x = [1, 2, 1];
    let max_x = verify_triangular_m_matrix_comparison(3, &t_abs, &x, 2)
        .expect("M-matrix witness certifies ||T^-1||_inf <= 2/2 = 1");
    assert_eq!(max_x, 2);
    assert_eq!(
        verify_triangular_m_matrix_comparison(3, &t_abs, &x, 3),
        Err(ShadowCertError::MarginFailed)
    );
    // Rational-entry M-matrix regression (common denominator D = 4):
    // T = [[1/2, -1/4], [0, 1/2]] => T^-1 = [[2, 1], [0, 2]], ||T^-1||_inf = 3.
    // Scaled by D = 4: t_abs = [2, 1, 0, 2], x = [3, 2], rhs_scale = 4 => D * max(x) / rhs_scale = 3!
    let t_rat = [2_u64, 1, 0, 2];
    let x_rat = [3_u64, 2];
    let max_x_rat = verify_triangular_m_matrix_comparison(2, &t_rat, &x_rat, 4)
        .expect("D=4 scaled rational M-matrix certifies ||T^-1||_inf <= 4 * 3 / 4 = 3");
    assert_eq!(max_x_rat, 3);
    assert_eq!(
        verify_triangular_m_matrix_comparison(2, &t_rat, &x_rat, 5),
        Err(ShadowCertError::MarginFailed)
    );
    // 5b. Dense two-weight block Schur (C2) with asymmetric residual and distinct weights:
    //     R = [[0, 6], [0, 0]], scale = 12, u = [2, 1], v = [1, 3] =>
    //     row 0: 6*3 = 18 <= 9*2; col 1: 6*2 = 12 <= 4*3; (9*4)/(12^2) = 1/4 == (1/2)^2!
    let r_asym = [0_u64, 6, 0, 0];
    verify_two_weight_block_schur(2, &r_asym, &[2, 1], &[1, 3], 9, 4, 12, 1, 2)
        .expect("asymmetric two-weight Schur equality passes");
    assert_eq!(
        verify_two_weight_block_schur(2, &r_asym, &[2, 1], &[1, 3], 8, 4, 12, 1, 2),
        Err(ShadowCertError::MarginFailed)
    );
    assert_eq!(
        verify_two_weight_block_schur(2, &r_asym, &[2, 1], &[1, 3], 9, 3, 12, 1, 2),
        Err(ShadowCertError::MarginFailed)
    );
    assert_eq!(
        verify_two_weight_block_schur(2, &r_asym, &[1, 3], &[2, 1], 9, 4, 12, 1, 2),
        Err(ShadowCertError::MarginFailed)
    );

    // 6. Fractional theta = 7/4 gate: n=16 threshold S2*/S2 < 0.3767.
    let e6_pass = FractionalThetaGateParams {
        q_74_num: 750,
        q_74_den: 1,
        q_2_num: 595,
        q_2_den: 1,
        s2_adj_num: 39,
        s2_adj_den: 100,
        s2_num: 1,
        s2_den: 1,
    };
    verify_fractional_theta_7_over_4_gate(e6_pass)
        .expect("(750/595)^4 * 0.39 = 0.985 < 1 passes (E6)");
    let mut e6_fail = e6_pass;
    e6_fail.s2_adj_num = 40;
    assert_eq!(
        verify_fractional_theta_7_over_4_gate(e6_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // 600-bit reduced-rational regression (U640 width): D = 2^60, q_74 = S2* = (D-1)/D, q_2 = S2 = (D+1)/D.
    let d60 = 1_u64 << 60;
    let e6_600bit = FractionalThetaGateParams {
        q_74_num: d60 - 1,
        q_74_den: d60,
        q_2_num: d60 + 1,
        q_2_den: d60,
        s2_adj_num: d60 - 1,
        s2_adj_den: d60,
        s2_num: d60 + 1,
        s2_den: d60,
    };
    verify_fractional_theta_7_over_4_gate(e6_600bit)
        .expect("600-bit reduced-rational (E6) comparison passes in U640");

    // 7. Skew-independent midpoint energy gain (ST5)-(ST6):
    //    Recurrence (e_j - e_{j-1}) + Z_j (e_j + e_{j-1})/2 = d_j, e_0 = 0.
    //    p0 = 2, g_max/g_min = 4 => sqrt(g+/g-) = 2:
    //    Needs K_a >= 2 / 2 = 1 and K_e >= 2 / sqrt(2 * 2) = 1.
    let st_pass = MidpointEnergyGainParams {
        p0_num: 2,
        p0_den: 1,
        g_min_num: 1,
        g_max_num: 4,
        k_a_num: 1,
        k_a_den: 1,
        k_e_num: 1,
        k_e_den: 1,
    };
    verify_midpoint_energy_gain(st_pass).expect("skew-independent midpoint energy gain passes");
    // Scalar 1-step recurrence regression: G=1, Z=p0=4, e0=0, d1=1 => a1=1/6, e1=1/3!
    // Must reject K_a = 1/8 (< 1/6) and K_e = 1/4 (< 1/3), and accept K_a = 1/4, K_e = 36/100 (> 1/sqrt(8)).
    let st_scalar_bad_a = MidpointEnergyGainParams {
        p0_num: 4,
        p0_den: 1,
        g_min_num: 1,
        g_max_num: 1,
        k_a_num: 1,
        k_a_den: 8,
        k_e_num: 36,
        k_e_den: 100,
    };
    assert_eq!(
        verify_midpoint_energy_gain(st_scalar_bad_a),
        Err(ShadowCertError::MarginFailed)
    );
    let mut st_scalar_bad_e = st_scalar_bad_a;
    st_scalar_bad_e.k_a_num = 1;
    st_scalar_bad_e.k_a_den = 4;
    st_scalar_bad_e.k_e_num = 1;
    st_scalar_bad_e.k_e_den = 4;
    assert_eq!(
        verify_midpoint_energy_gain(st_scalar_bad_e),
        Err(ShadowCertError::MarginFailed)
    );
    let mut st_scalar_ok = st_scalar_bad_e;
    st_scalar_ok.k_e_num = 36;
    st_scalar_ok.k_e_den = 100;
    verify_midpoint_energy_gain(st_scalar_ok)
        .expect("G=1, p0=4 accepts K_a = 1/4 >= 1/4 and K_e = 0.36 >= 1/sqrt(8)");

    // 8. HSS right-residual and Chebyshev normal-equation contraction bounds.
    //    mu=1, L=9, alpha=3 => q_alpha = max(6/12, 2/4) = 1/2; ((3+9)/(3+1)) * (1/2)^4 = 3/16 < 1/5.
    let hss_pass = HssRightResidualParams {
        mu: 1,
        l_bound: 9,
        alpha: 3,
        steps: 4,
        delta_num: 1,
        delta_den: 5,
    };
    verify_hss_right_residual_bound(hss_pass).expect("3/16 <= 1/5 passes HSS right-residual");
    let mut hss_fail = hss_pass;
    hss_fail.steps = 3; // 3/8 > 1/5
    assert_eq!(
        verify_hss_right_residual_bound(hss_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Upper-endpoint dominance regression: mu = alpha = 1, L = 3, 1 step, delta = 1/4:
    // lower factor |1-1|/2 = 0, upper factor |3-1|/4 = 1/2 => bound = (4/2)*(1/2) = 1 > 1/4 -> MarginFailed!
    assert_eq!(
        verify_hss_right_residual_bound(HssRightResidualParams {
            mu: 1,
            l_bound: 3,
            alpha: 1,
            steps: 1,
            delta_num: 1,
            delta_den: 4,
        }),
        Err(ShadowCertError::MarginFailed)
    );
    // 129-bit HSS endpoint comparison overflow regression:
    // mu = 1, alpha = u64::MAX, L = (1<<63) - 1, steps = 1, delta = 1/2 => exact bound ~3/2 > 1/2!
    let hss_129bit = HssRightResidualParams {
        mu: 1,
        l_bound: (1_u64 << 63) - 1,
        alpha: u64::MAX,
        steps: 1,
        delta_num: 1,
        delta_den: 2,
    };
    assert_eq!(
        verify_hss_right_residual_bound(hss_129bit),
        Err(ShadowCertError::MarginFailed)
    );

    // Chebyshev: gamma=1, L_A=3 => (L_A-gamma)/(L_A+gamma) = 1/2; 2*(1/2)^3 = 1/4 <= 1/4.
    let cheb_pass = ChebyshevNormalResidualParams {
        gamma: 1,
        l_a: 3,
        steps: 3,
        delta_num: 1,
        delta_den: 4,
    };
    verify_chebyshev_normal_residual_bound(cheb_pass)
        .expect("2*(1/2)^3 = 1/4 passes Chebyshev normal bound");
    let mut cheb_fail = cheb_pass;
    cheb_fail.steps = 2; // 1/2 > 1/4
    assert_eq!(
        verify_chebyshev_normal_residual_bound(cheb_fail),
        Err(ShadowCertError::MarginFailed)
    );
    // Equal-endpoint Chebyshev regression: A_V = I => gamma = L_A = 1, 1 step => bound 0 <= 1/2!
    verify_chebyshev_normal_residual_bound(ChebyshevNormalResidualParams {
        gamma: 1,
        l_a: 1,
        steps: 1,
        delta_num: 1,
        delta_den: 2,
    })
    .expect("equal singular bounds L_A == gamma == 1 certify in 1 step");
    // 32-step scaled-denominator regression (U2304): D = 2^24, delta = 1/2.
    let d24 = 1_u64 << 24;
    verify_hss_right_residual_bound(HssRightResidualParams {
        mu: d24,
        l_bound: 9 * d24,
        alpha: 3 * d24,
        steps: 32,
        delta_num: 1,
        delta_den: 2,
    })
    .expect("32-step scaled HSS bound 3/2^32 <= 1/2 passes in U2304");
    verify_chebyshev_normal_residual_bound(ChebyshevNormalResidualParams {
        gamma: d24,
        l_a: 3 * d24,
        steps: 32,
        delta_num: 1,
        delta_den: 2,
    })
    .expect("32-step scaled Chebyshev bound 2/2^32 <= 1/2 passes in U2304");
}

#[test]
fn tier2_certified_q2_fourier_shift_and_ideal_n8_negative_energy() {
    // Exact outward-rounding check at n = 2, s = 1/16, k_bracket = 2:
    // Modes on Z_2^3: 1 mode at w=1, 3 at w=2, 3 at w=3, 1 at w=4 => E_2^2 = 1 + 3/4 + 3/9 + 1/16 = 103/48.
    // Exact q_2 = (2 / (1/16)) * sqrt(103/48) = 32 * sqrt(103/48) = 46.8757222166...
    // Outward ceiling at den = 10^6 MUST be >= 46_875_723 (strictly rejecting inward 46_875_722)!
    let q2_n2 = compute_certified_q2_upper(2, 1, 16, 2, 1).expect("n=2 exact q_2 certifies");
    let qn = q2_n2.q2_upper_num() as u128;
    let qd = q2_n2.q2_upper_den() as u128;
    assert!(
        48 * qn * qn >= 103 * 1024 * qd * qd,
        "n=2 q_2 must outward-bound 32*sqrt(103/48): got {qn}/{qd}"
    );
    assert!(q2_n2.q2_upper_num() >= 46_875_723 && q2_n2.q2_upper_num() <= 46_875_730);
    // Exact outward-rounding check at n = 6, s = 1/36, k_bracket = 1 (covers both sine-enclosure
    // branches via exact rational sin^2(pi*m/6) in {0, 1/4, 3/4, 1}, so 4*n^2*s*sin^2 in {0,1,3,4}):
    // sum_m 1/w(m)^2 = 10_173_179_839 / 1_202_401_200, exact q_2^2 = 27 * 10_173_179_839 / 25_050_025.
    let q2_n6 = compute_certified_q2_upper(6, 1, 36, 1, 1).expect("n=6 exact q_2 certifies");
    let q6n = q2_n6.q2_upper_num() as u128;
    let q6d = q2_n6.q2_upper_den() as u128;
    assert!(
        25_050_025_u128 * q6n * q6n >= 27_u128 * 10_173_179_839_u128 * q6d * q6d,
        "n=6 q_2 must outward-bound exact 36*sqrt(10173179839/1202401200): got {q6n}/{q6d}"
    );
    assert!(q2_n6.q2_upper_num() >= 104_714_341 && q2_n6.q2_upper_num() <= 104_715_000);
    // 1. Tier-2 outward-certified per-grid q_2 for exact sinusoidal k at s = 1/64:
    //    Sharpens all-grid 1690 down to <= 606 (n=16) .. <= 592 (n=64) and feeds Tier-1 (C6)!
    let q2_16 = compute_certified_q2_sinusoidal_upper(16).expect("n=16 q_2 certifies");
    assert_eq!(q2_16.n(), 16);
    assert_eq!((q2_16.s_num(), q2_16.s_den()), (1, 64));
    assert_eq!((q2_16.k_bracket_num(), q2_16.k_bracket_den()), (1627, 800));
    assert!(
        q2_16.q2_upper_num() <= 606 * q2_16.q2_upper_den()
            && q2_16.q2_upper_num() >= 604 * q2_16.q2_upper_den(),
        "expected n=16 sinusoidal q_2 in [604, 606], got {}/{}",
        q2_16.q2_upper_num(),
        q2_16.q2_upper_den()
    );
    let q2_64 = compute_certified_q2_sinusoidal_upper(64).expect("n=64 q_2 certifies");
    assert!(
        q2_64.q2_upper_num() <= 598 * q2_64.q2_upper_den()
            && q2_64.q2_upper_num() >= 597 * q2_64.q2_upper_den(),
        "expected n=64 sinusoidal q_2 in [597, 598] (exact 597.5188), got {}/{}",
        q2_64.q2_upper_num(),
        q2_64.q2_upper_den()
    );
    let q2_128 = compute_certified_q2_sinusoidal_upper(128).expect("n=128 q_2 certifies");
    assert!(
        q2_128.q2_upper_num() <= 594 * q2_128.q2_upper_den()
            && q2_128.q2_upper_num() >= 593 * q2_128.q2_upper_den(),
        "expected n=128 sinusoidal q_2 in [593, 594] (exact 593.268), got {}/{}",
        q2_128.q2_upper_num(),
        q2_128.q2_upper_den()
    );
    // With sharpened q_2 (~605.3), S_2 = 5200 (beta = 2600, delta = 1/2) now passes Y = 10^-12!
    let c6_from_builder =
        q2_16.into_preconditioned_radii_params(15, 1, 2_600, 1, 1, 2, 1, 1_000_000_000_000);
    verify_preconditioned_x2_radii_gate(c6_from_builder)
        .expect("sharpened q_2 (~605.3) certifies S_2 = 5200 at Y = 10^-12");
    // Large-Nyquist regression: n = 512, s = 16, k_bracket = 2 (w_lo >= 2^60 fast path).
    let q2_large = compute_certified_q2_upper(512, 16, 1, 2, 1)
        .expect("n=512, s=16 certifies without w_lo^2 overflow");
    assert!(q2_large.q2_upper_num() > 0);
    // Reduced Q40 regression (final quotient needs >128-bit intermediate numerator):
    // n = 16, D = 2^40, s = (D/64 + 1)/D, k_bracket = (2*D + 1)/D.
    let d40 = 1_u64 << 40;
    let q2_q40 = compute_certified_q2_upper(16, d40 / 64 + 1, d40, 2 * d40 + 1, d40)
        .expect("reduced Q40 inputs certify via U256 ceil division");
    assert!(q2_q40.q2_upper_num() <= 12_288_000_000);

    // 2. Tier-2 Fourier-shift grouped residual contract (C1)-(C2) with explicit P-Pi check.
    //    Exercise mode-dependent grouped cancellation & k - b wraparound:
    //    On dim = 3, A = I + diag(c_k / 10) T_1, M = I - diag(c_k / 10) T_1 with c = [1, 2, 3]:
    //    At nu = 1, a_0(k) m_1(k) + a_1(k) m_0(k-1) = (-c_k + c_k) / 10 = 0 identically!
    //    At nu = 2, a_1(k) m_1((k + 2) % 3) = -c_k * c_{(k+2)%3} / 100 in {-3, -2, -6}/100!
    let dim = 3;
    let id3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    let blk_x = |c: i64| [[c, 0, 0], [0, 0, 0], [0, 0, 0]];
    let a = FourierShiftOperator {
        dim,
        den: 10,
        terms: vec![
            (0, vec![[[10, 0, 0], [0, 10, 0], [0, 0, 10]]; dim]),
            (1, vec![blk_x(1), blk_x(2), blk_x(3)]),
        ],
    };
    let m = FourierShiftOperator {
        dim,
        den: 10,
        terms: vec![
            (0, vec![[[10, 0, 0], [0, 10, 0], [0, 0, 10]]; dim]),
            (1, vec![blk_x(-1), blk_x(-2), blk_x(-3)]),
        ],
    };
    let pi_blocks = vec![ScaledMat3::IDENTITY; dim];
    let p_blocks = vec![
        ScaledMat3 {
            entries: [[2, 0, 0], [0, 3, 0], [0, 0, 4]],
            den: 1,
        };
        dim
    ];
    let weights = [1_u64, 1, 1];
    let summary =
        verify_fourier_shift_contract(&a, &m, &pi_blocks, &p_blocks, &weights, &weights, 1, 10)
            .expect("mode-dependent k-b grouped cancellation leaves max 0.06 <= delta=0.1");
    assert_eq!(summary.scale, [100_u64 << 48, 0, 0, 0]);
    assert_eq!((summary.row_weight_den, summary.col_weight_den), (1, 1));
    assert_eq!(summary.row_num[0], 6_u64 << 48);
    assert_eq!(summary.col_num, summary.row_num);
    // Reject zero Schur weight immediately.
    assert_eq!(
        verify_fourier_shift_contract(&a, &m, &pi_blocks, &p_blocks, &[0, 1, 1], &weights, 1, 10),
        Err(ShadowBuilderError::Domain)
    );
    // Reject synchronous block-product work cap before allocating the product buffer:
    // dim = 64, 33 * 33 * 64 = 69_696 > MAX_FOURIER_SHIFT_BLOCK_PRODUCTS (65_536).
    let cap_dim = 64;
    let cap_terms: Vec<(usize, Vec<[[i64; 3]; 3]>)> =
        (0..33).map(|s| (s, vec![[[0; 3]; 3]; cap_dim])).collect();
    let a_cap = FourierShiftOperator {
        dim: cap_dim,
        den: 1,
        terms: cap_terms.clone(),
    };
    let m_cap = FourierShiftOperator {
        dim: cap_dim,
        den: 1,
        terms: cap_terms,
    };
    let pi_cap = vec![ScaledMat3::IDENTITY; cap_dim];
    let w_cap = vec![1_u64; cap_dim];
    assert_eq!(
        verify_fourier_shift_contract(&a_cap, &m_cap, &pi_cap, &pi_cap, &w_cap, &w_cap, 1, 2),
        Err(ShadowBuilderError::CapExceeded)
    );
    // Reject one-empty, maximum-shift case (dim = 512, 512 A-shifts, empty M -> invariance work 524,288 > 65,536).
    let empty_cap_dim = 512;
    let a_full_empty_m = FourierShiftOperator {
        dim: empty_cap_dim,
        den: 1,
        terms: (0..empty_cap_dim)
            .map(|s| (s, vec![[[0; 3]; 3]; empty_cap_dim]))
            .collect(),
    };
    let m_empty = FourierShiftOperator {
        dim: empty_cap_dim,
        den: 1,
        terms: Vec::new(),
    };
    let pi_512_cap = vec![ScaledMat3::IDENTITY; empty_cap_dim];
    let w_512_cap = vec![1_u64; empty_cap_dim];
    assert_eq!(
        verify_fourier_shift_contract(
            &a_full_empty_m,
            &m_empty,
            &pi_512_cap,
            &pi_512_cap,
            &w_512_cap,
            &w_512_cap,
            1,
            2,
        ),
        Err(ShadowBuilderError::CapExceeded)
    );
    // Exact work-cap boundary including 3 * dim commutation/idempotence products:
    // dim = 512, 1 M-shift: 42 A-shifts gives 3*512 + 2*512*43 + 512*42 = 67,072 > 65,536 (CapExceeded),
    // while 41 A-shifts gives 3*512 + 2*512*42 + 512*41 = 65,536 == MAX_FOURIER_SHIFT_BLOCK_PRODUCTS (Ok)!
    let m_512_id = FourierShiftOperator {
        dim: empty_cap_dim,
        den: 1,
        terms: vec![(0, vec![id3; empty_cap_dim])],
    };
    let make_a_512_shifts = |n_shifts: usize| FourierShiftOperator {
        dim: empty_cap_dim,
        den: 1,
        terms: (0..n_shifts)
            .map(|s| {
                let blk = if s == 0 { id3 } else { [[0; 3]; 3] };
                (s, vec![blk; empty_cap_dim])
            })
            .collect(),
    };
    assert_eq!(
        verify_fourier_shift_contract(
            &make_a_512_shifts(42),
            &m_512_id,
            &pi_512_cap,
            &pi_512_cap,
            &w_512_cap,
            &w_512_cap,
            1,
            2,
        ),
        Err(ShadowBuilderError::CapExceeded)
    );
    verify_fourier_shift_contract(
        &make_a_512_shifts(41),
        &m_512_id,
        &pi_512_cap,
        &pi_512_cap,
        &w_512_cap,
        &w_512_cap,
        1,
        2,
    )
    .expect("dim = 512, 41 A-shifts, 1 M-shift hits exact work cap 65,536 and passes");
    // Direct edge-case tests for multiplication-free U512 -> U256 outward integer sqrt.
    {
        use super::builders::ceil_sqrt_u512_to_u256;
        use crate::exact_limbs::{u256_add, u256_mul_wide, u512_add, u512_sub};
        assert_eq!(ceil_sqrt_u512_to_u256([0; 8]), Some([0; 4]));
        assert_eq!(
            ceil_sqrt_u512_to_u256([1, 0, 0, 0, 0, 0, 0, 0]),
            Some([1, 0, 0, 0])
        );
        assert_eq!(
            ceil_sqrt_u512_to_u256([2, 0, 0, 0, 0, 0, 0, 0]),
            Some([2, 0, 0, 0])
        );
        assert_eq!(
            ceil_sqrt_u512_to_u256([4, 0, 0, 0, 0, 0, 0, 0]),
            Some([2, 0, 0, 0])
        );
        assert_eq!(
            ceil_sqrt_u512_to_u256([u64::MAX, u64::MAX, 0, 0, 0, 0, 0, 0]),
            Some([0, 1, 0, 0])
        );
        assert_eq!(
            ceil_sqrt_u512_to_u256([0, 0, 1, 0, 0, 0, 0, 0]),
            Some([0, 1, 0, 0])
        );
        assert_eq!(
            ceil_sqrt_u512_to_u256([1, 0, 1, 0, 0, 0, 0, 0]),
            Some([1, 1, 0, 0])
        );
        let r_mid = [
            0x1234_5678_9abc_def0,
            0xfedc_ba98_7654_3210,
            0x00ff_ee00_1122_3344,
            0x0001_0002_0003_0004,
        ];
        let sq_mid = u256_mul_wide(r_mid, r_mid);
        assert_eq!(ceil_sqrt_u512_to_u256(sq_mid), Some(r_mid));
        assert_eq!(
            ceil_sqrt_u512_to_u256(u512_sub(sq_mid, [1, 0, 0, 0, 0, 0, 0, 0]).expect("sq - 1")),
            Some(r_mid)
        );
        assert_eq!(
            ceil_sqrt_u512_to_u256(u512_add(sq_mid, [1, 0, 0, 0, 0, 0, 0, 0]).expect("sq + 1")),
            u256_add(r_mid, [1, 0, 0, 0])
        );
        let r_max = [u64::MAX; 4];
        let sq_max = u256_mul_wide(r_max, r_max);
        assert_eq!(ceil_sqrt_u512_to_u256(sq_max), Some(r_max));
        assert_eq!(
            ceil_sqrt_u512_to_u256(u512_add(sq_max, [1, 0, 0, 0, 0, 0, 0, 0]).expect("sq_max + 1")),
            None
        );
        assert_eq!(ceil_sqrt_u512_to_u256([u64::MAX; 8]), None);
    }
    // Near-work-cap nonzero irrational-Frobenius residual test:
    // dim = 512, 8 A-shifts (0..8), 10 M-shifts (0, 8, ..., 72) => total work = 60,928 <= 65,536,
    // producing 80 * 512 = 40,960 nonzero residual blocks (40,448 with irrational Frobenius norms)!
    {
        let a_0_blk = [[100, 0, 0], [1, 100, 0], [0, 0, 100]];
        let m_0_blk = [[100, 0, 0], [0, 100, 0], [0, 0, 100]];
        let off_blk = [[1, 0, 0], [1, 0, 0], [0, 0, 0]];
        let a_near_cap = FourierShiftOperator {
            dim: empty_cap_dim,
            den: 100,
            terms: (0..8)
                .map(|s| {
                    let blk = if s == 0 { a_0_blk } else { off_blk };
                    (s, vec![blk; empty_cap_dim])
                })
                .collect(),
        };
        let m_near_cap = FourierShiftOperator {
            dim: empty_cap_dim,
            den: 100,
            terms: (0..10)
                .map(|j| {
                    let blk = if j == 0 { m_0_blk } else { off_blk };
                    (j * 8, vec![blk; empty_cap_dim])
                })
                .collect(),
        };
        let near_cap_sum = verify_fourier_shift_contract(
            &a_near_cap,
            &m_near_cap,
            &pi_512_cap,
            &pi_512_cap,
            &w_512_cap,
            &w_512_cap,
            1,
            2,
        )
        .expect("40,960 nonzero irrational-Frobenius blocks near work cap certify cleanly");
        assert_eq!(near_cap_sum.scale, [10_000_u64 << 48, 0, 0, 0]);
        assert!(near_cap_sum.row_num[0] > 0 || near_cap_sum.row_num[1] > 0);
        assert_eq!(near_cap_sum.row_num, near_cap_sum.col_num);
    }
    // Reject non-commuting P and Pi!
    let pi_proj = vec![
        ScaledMat3 {
            entries: [[1, 0, 0], [0, 0, 0], [0, 0, 0]],
            den: 1,
        };
        dim
    ];
    let p_noncomm = vec![
        ScaledMat3 {
            entries: [[1, 1, 0], [0, 1, 0], [0, 0, 1]],
            den: 1,
        };
        dim
    ];
    assert_eq!(
        verify_fourier_shift_contract(&a, &m, &pi_proj, &p_noncomm, &weights, &weights, 1, 2),
        Err(ShadowBuilderError::Domain)
    );
    // Reject non-idempotent Pi!
    let pi_bad = vec![
        ScaledMat3 {
            entries: [[2, 0, 0], [0, 2, 0], [0, 0, 2]],
            den: 1,
        };
        dim
    ];
    assert_eq!(
        verify_fourier_shift_contract(&a, &m, &pi_bad, &p_blocks, &weights, &weights, 1, 2),
        Err(ShadowBuilderError::Domain)
    );
    // Reject out-of-subspace cancellation counterexample:
    // dim = 1, Pi = diag(1,0,0), P = I, A = e1 e2^T, M = swap(e1, e2) => A M = Pi yet A|_V = 0!
    let a_sing = FourierShiftOperator {
        dim: 1,
        den: 1,
        terms: vec![(0, vec![[[0, 1, 0], [0, 0, 0], [0, 0, 0]]])],
    };
    let m_leak = FourierShiftOperator {
        dim: 1,
        den: 1,
        terms: vec![(0, vec![[[0, 1, 0], [1, 0, 0], [0, 0, 0]]])],
    };
    let pi_1 = [ScaledMat3 {
        entries: [[1, 0, 0], [0, 0, 0], [0, 0, 0]],
        den: 1,
    }];
    let p_1 = [ScaledMat3::IDENTITY];
    assert_eq!(
        verify_fourier_shift_contract(&a_sing, &m_leak, &pi_1, &p_1, &[1], &[1], 1, 2),
        Err(ShadowBuilderError::Domain)
    );
    // Isolate A-invariance (A(V) subseteq V) independently of M-invariance:
    // Pi = diag(1,0,0), P = I, M = Pi (satisfies M = Pi M Pi), A = I + (1/4) e2 e1^T
    // has residual ||Pi - A M||_F = 1/4 <= 1/2 yet maps e1 outside range(Pi) -> Domain!
    let a_out_of_v = FourierShiftOperator {
        dim: 1,
        den: 4,
        terms: vec![(0, vec![[[4, 0, 0], [1, 4, 0], [0, 0, 4]]])],
    };
    let m_pi_valid = FourierShiftOperator {
        dim: 1,
        den: 1,
        terms: vec![(0, vec![[[1, 0, 0], [0, 0, 0], [0, 0, 0]]])],
    };
    assert_eq!(
        verify_fourier_shift_contract(&a_out_of_v, &m_pi_valid, &pi_1, &p_1, &[1], &[1], 1, 2),
        Err(ShadowBuilderError::Domain)
    );
    // Reject duplicate shifts up front (prevents quadratic term explosion).
    let a_dup = FourierShiftOperator {
        dim: 1,
        den: 1,
        terms: vec![(0, vec![id3]), (0, vec![id3])],
    };
    let m_1 = FourierShiftOperator {
        dim: 1,
        den: 1,
        terms: vec![(0, vec![id3])],
    };
    assert_eq!(
        verify_fourier_shift_contract(&a_dup, &m_1, &p_1, &p_1, &[1], &[1], 1, 2),
        Err(ShadowBuilderError::Domain)
    );
    // Q32 fixed-point contraction regression (a.den * m.den = 2^64 > u64::MAX):
    // dim = 1, Pi = P = I, A = M = ((2^32 - 1)/2^32) I => ||I - A M||_F < 2^-31 <= 1/2.
    let q32_den = 1_u64 << 32;
    let q32_num = (q32_den - 1) as i64;
    let q32_blk = [[q32_num, 0, 0], [0, q32_num, 0], [0, 0, q32_num]];
    let a_q32 = FourierShiftOperator {
        dim: 1,
        den: q32_den,
        terms: vec![(0, vec![q32_blk])],
    };
    let m_q32 = a_q32.clone();
    let q32_summary = verify_fourier_shift_contract(&a_q32, &m_q32, &p_1, &p_1, &[1], &[1], 1, 2)
        .expect("Q32 * Q32 (2^64 denominator) certifies via exact U256 scale = reduced_den * 2^48");
    assert_eq!(q32_summary.scale, [0, 1_u64 << 48, 0, 0]);
    // Q43 identity-encoding regression: A = M = Pi = P = (2^43 I) / 2^43 must reduce upfront
    // before multiplying and produce the exact same delta = 0 summary as unit-denominator I/1!
    let q43_den = 1_u64 << 43;
    let q43_i = q43_den as i64;
    let q43_id = [[q43_i, 0, 0], [0, q43_i, 0], [0, 0, q43_i]];
    let a_q43_id = FourierShiftOperator {
        dim: 1,
        den: q43_den,
        terms: vec![(0, vec![q43_id])],
    };
    let pi_q43_id = [ScaledMat3 {
        entries: q43_id,
        den: q43_den,
    }];
    let id_unit_sum = verify_fourier_shift_contract(&m_1, &m_1, &p_1, &p_1, &[1], &[1], 0, 1)
        .expect("unit-denominator identity passes at delta = 0");
    let id_q43_sum = verify_fourier_shift_contract(
        &a_q43_id,
        &a_q43_id,
        &pi_q43_id,
        &pi_q43_id,
        &[1],
        &[1],
        0,
        1,
    )
    .expect("Q43 identity reduces upfront and passes at delta = 0 without 2^129 overflow");
    assert_eq!(id_q43_sum, id_unit_sum);
    // Sub-2^-32 target with reduced residual denominator > u64::MAX (2^80):
    // A = M = diag((2^40 - 1) / 2^40, 1, 1) => exact residual (2^41 - 1)/2^80 < 2^-38!
    let q40_den = 1_u64 << 40;
    let q40_i = q40_den as i64;
    let a_q40_sub = FourierShiftOperator {
        dim: 1,
        den: q40_den,
        terms: vec![(0, vec![[[q40_i - 1, 0, 0], [0, q40_i, 0], [0, 0, q40_i]]])],
    };
    let sub32_sum = verify_fourier_shift_contract(
        &a_q40_sub,
        &a_q40_sub,
        &p_1,
        &p_1,
        &[1],
        &[1],
        1,
        1_u64 << 38,
    )
    .expect("Q40 * Q40 residual (2^41 - 1)/2^80 certifies delta = 2^-38 via exact U256 scale");
    assert_eq!(sub32_sum.scale, [0, 0, 1, 0]);
    assert_eq!(sub32_sum.row_num[0], ((1_u64 << 41) - 1) << 48);
    assert_eq!(sub32_sum.col_num, sub32_sum.row_num);
    // LCM common-denominator regression (avoids 2^47 * D^2 i128 overflow when D divides am_den):
    // D = 2^40 + 1, Pi = v v^T / D for v = (2^20, 1, 0), A = (1/2 - 2^-47) I, M = 2 Pi => defect 2^-46 Pi!
    let d_lcm = (1_u64 << 40) + 1;
    let v0 = 1_i64 << 20;
    let v_outer = [[v0 * v0, v0, 0], [v0, 1, 0], [0, 0, 0]];
    let pi_lcm = [ScaledMat3 {
        entries: v_outer,
        den: d_lcm,
    }];
    let a_lcm_den = 1_u64 << 47;
    let a_lcm_num = ((1_u64 << 46) - 1) as i64;
    let a_lcm = FourierShiftOperator {
        dim: 1,
        den: a_lcm_den,
        terms: vec![(
            0,
            vec![[[a_lcm_num, 0, 0], [0, a_lcm_num, 0], [0, 0, a_lcm_num]]],
        )],
    };
    let m_lcm = FourierShiftOperator {
        dim: 1,
        den: d_lcm,
        terms: vec![(
            0,
            vec![[[2 * v0 * v0, 2 * v0, 0], [2 * v0, 2, 0], [0, 0, 0]]],
        )],
    };
    let lcm_sum = verify_fourier_shift_contract(&a_lcm, &m_lcm, &pi_lcm, &p_1, &[1], &[1], 1, 2)
        .expect("LCM denominator 2^47 * D certifies defect 2^-46 Pi <= 1/2");
    assert_eq!(lcm_sum.row_num, lcm_sum.col_num);
    // Q48 invariance regression (Pi * A * Pi forms (2^48 - 1) * 2^80 > i128::MAX; must pass in I256):
    // P = I, v = (2^20, 1, 0), Pi = v v^T / (2^40 + 1), A = (1 - 2^-48) I, M = Pi, delta = 2^-48!
    let a_q48_den = 1_u64 << 48;
    let a_q48_num = (a_q48_den - 1) as i64;
    let a_q48 = FourierShiftOperator {
        dim: 1,
        den: a_q48_den,
        terms: vec![(
            0,
            vec![[[a_q48_num, 0, 0], [0, a_q48_num, 0], [0, 0, a_q48_num]]],
        )],
    };
    let m_pi_lcm = FourierShiftOperator {
        dim: 1,
        den: d_lcm,
        terms: vec![(0, vec![v_outer])],
    };
    let q48_sum =
        verify_fourier_shift_contract(&a_q48, &m_pi_lcm, &pi_lcm, &p_1, &[1], &[1], 1, a_q48_den)
            .expect("Q48 Pi*A*Pi invariance passes in I256 and certifies defect 2^-48 == delta");
    assert_eq!(q48_sum.row_num, q48_sum.col_num);
    // Q60 wide-denominator regression (LCM common_den = 2^120 * (2^26 + 1) > u128::MAX):
    // P = I, v = (2^13, 1, 0), Pi = v v^T / (2^26 + 1), A = (1 - 2^-60) I, M = (2^34 - 1) v v^T / 2^60!
    let d_q26 = (1_u64 << 26) + 1;
    let v13 = 1_i64 << 13;
    let v13_outer = [[v13 * v13, v13, 0], [v13, 1, 0], [0, 0, 0]];
    let pi_q26 = [ScaledMat3 {
        entries: v13_outer,
        den: d_q26,
    }];
    let q60_den = 1_u64 << 60;
    let q60_num = (q60_den - 1) as i64;
    let a_q60 = FourierShiftOperator {
        dim: 1,
        den: q60_den,
        terms: vec![(0, vec![[[q60_num, 0, 0], [0, q60_num, 0], [0, 0, q60_num]]])],
    };
    let m_q60_c = (1_i64 << 34) - 1;
    let m_q60 = FourierShiftOperator {
        dim: 1,
        den: q60_den,
        terms: vec![(
            0,
            vec![[
                [m_q60_c * v13 * v13, m_q60_c * v13, 0],
                [m_q60_c * v13, m_q60_c, 0],
                [0, 0, 0],
            ]],
        )],
    };
    let q60_sum = verify_fourier_shift_contract(
        &a_q60,
        &m_q60,
        &pi_q26,
        &p_1,
        &[1],
        &[1],
        1,
        1_u64 << 26,
    )
    .expect(
        "Q60 common_den = 2^120*(2^26 + 1) > u128::MAX certifies delta = 2^-26 via U256/U512/U832",
    );
    assert_eq!(q60_sum.row_num, q60_sum.col_num);
    // Mixed wide-denominator exact-rational regression (reduced_den = 3 * 2^64 > u64::MAX):
    // Mode 0 has (2/3, 1) -> residual 1/3; Mode 1 has (1 - 2^-32, 1 + 2^-32) -> residual 2^-64.
    // Both row and column maxima equal 1/3 exactly, so delta = 1/3 MUST certify!
    let e1_scale = |v: i64| [[v, 0, 0], [0, 0, 0], [0, 0, 0]];
    let pi_r1_2 = [ScaledMat3 {
        entries: e1_scale(1),
        den: 1,
    }; 2];
    let p_id_2 = [ScaledMat3::IDENTITY; 2];
    let a_mixed_wide = FourierShiftOperator {
        dim: 2,
        den: 3 * q32_den,
        terms: vec![(
            0,
            vec![
                e1_scale((2 * q32_den) as i64),
                e1_scale((3 * (q32_den - 1)) as i64),
            ],
        )],
    };
    let m_mixed_wide = FourierShiftOperator {
        dim: 2,
        den: q32_den,
        terms: vec![(
            0,
            vec![e1_scale(q32_den as i64), e1_scale((q32_den + 1) as i64)],
        )],
    };
    let mixed_wide_sum = verify_fourier_shift_contract(
        &a_mixed_wide,
        &m_mixed_wide,
        &pi_r1_2,
        &p_id_2,
        &[1, 1],
        &[1, 1],
        1,
        3,
    )
    .expect(
        "two-mode residual (1/3, 2^-64) with reduced_den = 3 * 2^64 certifies exact delta = 1/3",
    );
    assert_eq!(mixed_wide_sum.scale, [0, 3_u64 << 48, 0, 0]);
    assert_eq!(mixed_wide_sum.row_num, [0, 1_u64 << 48, 0, 0, 0, 0, 0, 0]);
    assert_eq!(mixed_wide_sum.col_num, mixed_wide_sum.row_num);
    // Nonuniform-weight exact equality regression:
    // dim = 1, Pi = P = I, A = diag(1/2, 1, 1), M = I, u = [3], v = [2], delta = 1/2
    // => exact R = 1/3, C = 3/4, R * C = 1/4 == delta^2 (must pass without weight-division rounding!).
    let a_r1_half = FourierShiftOperator {
        dim: 1,
        den: 2,
        terms: vec![(0, vec![[[1, 0, 0], [0, 2, 0], [0, 0, 2]]])],
    };
    let nonunif_sum = verify_fourier_shift_contract(&a_r1_half, &m_1, &p_1, &p_1, &[3], &[2], 1, 2)
        .expect(
            "nonuniform weights u=[3], v=[2] certify exact equality R*C = (1/3)*(3/4) == (1/2)^2",
        );
    assert_eq!(
        (nonunif_sum.row_weight_den, nonunif_sum.col_weight_den),
        (3, 2)
    );
    assert_eq!(nonunif_sum.scale, [2_u64 << 48, 0, 0, 0]);
    assert_eq!(nonunif_sum.row_num[0], 2_u64 << 48);
    assert_eq!(nonunif_sum.col_num[0], 3_u64 << 48);
    // Shift-order invariance regression (6 modes, P = Pi = I, A = I + N, M = I - N with N^2 = 0):
    // N[i, j] = (-1)^j * (2^63 - 2) on component 0 => A M = I exactly; both shift orders
    // [0, 1, 2, 3, 4, 5] and [1, 3, 5, 0, 2, 4] must certify identically at delta = 0 in I256!
    let c_big = i64::MAX - 1;
    let build_nilpotent_pair = |order: [usize; 6]| -> (FourierShiftOperator, FourierShiftOperator) {
        let mut a_terms = Vec::with_capacity(6);
        let mut m_terms = Vec::with_capacity(6);
        for s in order {
            let mut a_blks = Vec::with_capacity(6);
            let mut m_blks = Vec::with_capacity(6);
            for k in 0..6 {
                let col = (k + 6 - s) % 6;
                let n_val = if col % 2 == 0 { c_big } else { -c_big };
                if s == 0 {
                    a_blks.push([[1 + n_val, 0, 0], [0, 1, 0], [0, 0, 1]]);
                    m_blks.push([[1 - n_val, 0, 0], [0, 1, 0], [0, 0, 1]]);
                } else {
                    a_blks.push([[n_val, 0, 0], [0, 0, 0], [0, 0, 0]]);
                    m_blks.push([[-n_val, 0, 0], [0, 0, 0], [0, 0, 0]]);
                }
            }
            a_terms.push((s, a_blks));
            m_terms.push((s, m_blks));
        }
        (
            FourierShiftOperator {
                dim: 6,
                den: 1,
                terms: a_terms,
            },
            FourierShiftOperator {
                dim: 6,
                den: 1,
                terms: m_terms,
            },
        )
    };
    let pi_6 = [ScaledMat3::IDENTITY; 6];
    let w_6 = [1_u64; 6];
    let (a_ord1, m_ord1) = build_nilpotent_pair([0, 1, 2, 3, 4, 5]);
    let (a_ord2, m_ord2) = build_nilpotent_pair([1, 3, 5, 0, 2, 4]);
    let nil_sum1 = verify_fourier_shift_contract(&a_ord1, &m_ord1, &pi_6, &pi_6, &w_6, &w_6, 0, 1)
        .expect("N^2 = 0 exact inverse passes in shift order [0,1,2,3,4,5]");
    let nil_sum2 = verify_fourier_shift_contract(&a_ord2, &m_ord2, &pi_6, &pi_6, &w_6, &w_6, 0, 1)
        .expect("N^2 = 0 exact inverse also passes in shift order [1,3,5,0,2,4] via I256");
    assert_eq!(nil_sum1, nil_sum2);
    assert_eq!((nil_sum1.row_num, nil_sum1.col_num), ([0; 8], [0; 8]));
    // Q32 rank-1 orthogonal projector onto (1, 1, 0) equality regression:
    // Pi = (1/2) [[1,1,0],[1,1,0],[0,0,0]], A = I (Q32), M = Pi/2 (Q32) => exact ||Pi/2||_F == 1/2 == delta!
    let pi_rank1 = [ScaledMat3 {
        entries: [[1, 1, 0], [1, 1, 0], [0, 0, 0]],
        den: 2,
    }];
    let a_id_q32 = FourierShiftOperator {
        dim: 1,
        den: q32_den,
        terms: vec![(
            0,
            vec![[
                [q32_den as i64, 0, 0],
                [0, q32_den as i64, 0],
                [0, 0, q32_den as i64],
            ]],
        )],
    };
    let q32_quarter = (q32_den / 4) as i64;
    let m_half_pi_q32 = FourierShiftOperator {
        dim: 1,
        den: q32_den,
        terms: vec![(
            0,
            vec![[
                [q32_quarter, q32_quarter, 0],
                [q32_quarter, q32_quarter, 0],
                [0, 0, 0],
            ]],
        )],
    };
    let rank1_summary =
        verify_fourier_shift_contract(&a_id_q32, &m_half_pi_q32, &pi_rank1, &p_1, &[1], &[1], 1, 2)
            .expect("Q32 rank-1 projector equality ||Pi/2||_F == 1/2 certifies via U256/U512");
    assert_eq!(rank1_summary.scale, [4_u64 << 48, 0, 0, 0]);
    assert_eq!(rank1_summary.row_num[0] * 2, rank1_summary.scale[0]);
    // Tight 1-ULP outward-rounding regression on irrational Frobenius norm sqrt(2)/2:
    // P = Pi = M = I, A = I - R where R has two 1/2 entries in col 0 (scale = 2^49).
    // floor(2^49 * sqrt(2)/2) = 398_065_729_532_860 MUST fail; +1 MUST pass!
    let a_sqrt2_half = FourierShiftOperator {
        dim: 1,
        den: 2,
        terms: vec![(0, vec![[[1, 0, 0], [-1, 2, 0], [0, 0, 2]]])],
    };
    let sqrt2_floor: u64 = 398_065_729_532_860;
    let den_2_49: u64 = 1_u64 << 49;
    assert_eq!(
        verify_fourier_shift_contract(
            &a_sqrt2_half,
            &m_1,
            &p_1,
            &p_1,
            &[1],
            &[1],
            sqrt2_floor,
            den_2_49,
        ),
        Err(ShadowBuilderError::MarginFailed)
    );
    let sqrt2_ceil_sum = verify_fourier_shift_contract(
        &a_sqrt2_half,
        &m_1,
        &p_1,
        &p_1,
        &[1],
        &[1],
        sqrt2_floor + 1,
        den_2_49,
    )
    .expect("ceil(2^49 * sqrt(2)/2) / 2^49 certifies tight outward Frobenius bound");
    assert_eq!(sqrt2_ceil_sum.scale, [den_2_49, 0, 0, 0]);
    assert_eq!(sqrt2_ceil_sum.row_num[0], sqrt2_floor + 1);
    assert_eq!(sqrt2_ceil_sum.col_num[0], sqrt2_floor + 1);
    // Two-entry Q32 irrational-norm regression:
    // P = Pi = M = I, A = I - R where R has two entries 2^-32 in column 0 => ||R||_F = sqrt(2)*2^-32 < 3*2^-33!
    let a_q32_two = FourierShiftOperator {
        dim: 1,
        den: q32_den,
        terms: vec![(
            0,
            vec![[
                [(q32_den - 1) as i64, 0, 0],
                [-1, q32_den as i64, 0],
                [0, 0, q32_den as i64],
            ]],
        )],
    };
    let q32_two_sum = verify_fourier_shift_contract(
        &a_q32_two,
        &m_1,
        &p_1,
        &p_1,
        &[1],
        &[1],
        3,
        1_u64 << 33,
    )
    .expect("two-entry Q32 residual sqrt(2)*2^-32 certifies delta = 3*2^-33 via exact U256 scale");
    assert_eq!(q32_two_sum.scale, [0, 1_u64 << 16, 0, 0]);
    // Exact 1/3 boundary under common_den > u64::MAX:
    // Pi = diag(1, 0, 0), P = I, A = (2/3) Pi with den = 3 * 2^32, M = Pi with den = 1 vs den = 2^32.
    let a_two_thirds = FourierShiftOperator {
        dim: 1,
        den: 3 * q32_den,
        terms: vec![(
            0,
            vec![[[(2 * q32_den) as i64, 0, 0], [0, 0, 0], [0, 0, 0]]],
        )],
    };
    let m_pi_den1 = FourierShiftOperator {
        dim: 1,
        den: 1,
        terms: vec![(0, vec![[[1, 0, 0], [0, 0, 0], [0, 0, 0]]])],
    };
    let m_pi_q32 = FourierShiftOperator {
        dim: 1,
        den: q32_den,
        terms: vec![(0, vec![[[q32_den as i64, 0, 0], [0, 0, 0], [0, 0, 0]]])],
    };
    let one_third_exact =
        verify_fourier_shift_contract(&a_two_thirds, &m_pi_den1, &pi_1, &p_1, &[1], &[1], 1, 3)
            .expect("exact 1/3 boundary passes when common_den fits u64");
    assert_eq!(one_third_exact.row_num[0] * 3, one_third_exact.scale[0]);
    let one_third_fallback =
        verify_fourier_shift_contract(&a_two_thirds, &m_pi_q32, &pi_1, &p_1, &[1], &[1], 1, 3)
            .expect("exact 1/3 boundary also passes when common_den > u64::MAX");
    assert_eq!(one_third_fallback, one_third_exact);
    assert_eq!(one_third_fallback.scale, [3_u64 << 48, 0, 0, 0]);
    assert_eq!(one_third_fallback.row_num[0], 1_u64 << 48);
    // Encoding-invariance regression for irrational Frobenius norm sqrt(3)/2 < 9/10:
    // dim = 1, P = Pi = I, A = I/2, M = I/1 vs M = 10 I / 10 must produce identical passing summaries!
    let a_half = FourierShiftOperator {
        dim: 1,
        den: 2,
        terms: vec![(0, vec![id3])],
    };
    let m_id_1 = FourierShiftOperator {
        dim: 1,
        den: 1,
        terms: vec![(0, vec![id3])],
    };
    let m_id_10 = FourierShiftOperator {
        dim: 1,
        den: 10,
        terms: vec![(0, vec![[[10, 0, 0], [0, 10, 0], [0, 0, 10]]])],
    };
    let enc1 = verify_fourier_shift_contract(&a_half, &m_id_1, &p_1, &p_1, &[1], &[1], 9, 10)
        .expect("M = I/1 certifies ||I/2||_F = sqrt(3)/2 < 9/10");
    let enc10 = verify_fourier_shift_contract(&a_half, &m_id_10, &p_1, &p_1, &[1], &[1], 9, 10)
        .expect("M = 10 I / 10 certifies ||I/2||_F = sqrt(3)/2 < 9/10");
    assert_eq!(enc1, enc10);
    assert_eq!(rank1_summary.col_num[0] * 2, rank1_summary.scale[0]);
    // Sparse dim = 512 single-shift regression (O(dim) memory and time, zero 38 MiB dense scratch).
    let d512 = 512;
    let a_512 = FourierShiftOperator {
        dim: d512,
        den: 1,
        terms: vec![(0, vec![id3; d512])],
    };
    let pi_512 = vec![ScaledMat3::IDENTITY; d512];
    let w_512 = vec![1_u64; d512];
    let s512 =
        verify_fourier_shift_contract(&a_512, &a_512, &pi_512, &pi_512, &w_512, &w_512, 1, 2)
            .expect("sparse dim = 512 single-shift identity certifies in O(dim)");
    assert_eq!((s512.row_num, s512.col_num), ([0; 8], [0; 8]));
    // Reject mismatched projector denominators across pi_blocks (I/1 vs 2I/2).
    let pi_mismatch = [
        ScaledMat3::IDENTITY,
        ScaledMat3 {
            entries: [[2, 0, 0], [0, 2, 0], [0, 0, 2]],
            den: 2,
        },
    ];
    let p_2 = [ScaledMat3::IDENTITY; 2];
    let id_2 = FourierShiftOperator {
        dim: 2,
        den: 1,
        terms: vec![(0, vec![id3; 2])],
    };
    assert_eq!(
        verify_fourier_shift_contract(&id_2, &id_2, &pi_mismatch, &p_2, &[1, 1], &[1, 1], 1, 2),
        Err(ShadowBuilderError::Domain)
    );
    // Asymmetric sparse Fourier contract with distinct positive weights u = [2, 1], v = [1, 1]:
    // dim = 2, A = (10/12) I + (8/12) at (k=0, shift=1), M = I
    // => residual R = [[2, 8], [0, 2]] / 12:
    //    u = [2, 1], v = [1, 1] gives exact R = 5/12, C = 3/2 => 5/8 <= (5/6)^2 = 25/36 (PASS),
    //    while swapped u = [1, 1], v = [2, 1] gives R = 1, C = 5/6 => 5/6 > 25/36 (FAIL)!
    let diag10 = [[10, 0, 0], [0, 12, 0], [0, 0, 12]];
    let a_asym = FourierShiftOperator {
        dim: 2,
        den: 12,
        terms: vec![
            (0, vec![diag10, diag10]),
            (1, vec![[[8, 0, 0], [0, 0, 0], [0, 0, 0]], [[0; 3]; 3]]),
        ],
    };
    let asym_sum =
        verify_fourier_shift_contract(&a_asym, &id_2, &p_2, &p_2, &[2, 1], &[1, 1], 5, 6)
            .expect("asymmetric sparse Fourier contract passes with u=[2,1], v=[1,1]");
    assert_eq!(asym_sum.scale, [6_u64 << 48, 0, 0, 0]);
    assert_eq!((asym_sum.row_weight_den, asym_sum.col_weight_den), (2, 1));
    assert_eq!(asym_sum.row_num[0], 5_u64 << 48);
    assert_eq!(asym_sum.col_num[0], 9_u64 << 48);
    // Threshold-monotonicity regressions (both dyadic 1/4+1/4 and non-dyadic 1/6+1/6):
    // 1. Two rank-1 residual blocks of norm 1/4 per row/col: delta = 1/2 vs 2147483649 / 4294967297.
    let a_two_qtr = FourierShiftOperator {
        dim: 2,
        den: 4,
        terms: vec![
            (0, vec![[[3, 0, 0], [0, 4, 0], [0, 0, 4]]; 2]),
            (1, vec![[[-1, 0, 0], [0, 0, 0], [0, 0, 0]]; 2]),
        ],
    };
    let mono_tight =
        verify_fourier_shift_contract(&a_two_qtr, &id_2, &p_2, &p_2, &[1, 1], &[1, 1], 1, 2)
            .expect("two 1/4 residual blocks pass at delta = 1/2");
    let mono_loose = verify_fourier_shift_contract(
        &a_two_qtr,
        &id_2,
        &p_2,
        &p_2,
        &[1, 1],
        &[1, 1],
        2_147_483_649,
        4_294_967_297,
    )
    .expect("loosening delta to 2147483649/4294967297 must still pass identically");
    assert_eq!(mono_tight, mono_loose);
    assert_eq!(mono_tight.scale, [4_u64 << 48, 0, 0, 0]);
    assert_eq!(mono_tight.row_num[0], 2_u64 << 48);
    assert_eq!(mono_tight.col_num[0], 2_u64 << 48);
    // 2. Two rank-1 residual blocks of norm 1/6 per row/col (non-dyadic reduced_den = 6):
    //    delta = 1/3 passes, AND strictly looser delta = 1431655767 / 4294967299 MUST pass identically!
    let a_two_sixth = FourierShiftOperator {
        dim: 2,
        den: 6,
        terms: vec![
            (0, vec![[[5, 0, 0], [0, 6, 0], [0, 0, 6]]; 2]),
            (1, vec![[[-1, 0, 0], [0, 0, 0], [0, 0, 0]]; 2]),
        ],
    };
    let mono6_tight =
        verify_fourier_shift_contract(&a_two_sixth, &id_2, &p_2, &p_2, &[1, 1], &[1, 1], 1, 3)
            .expect("two 1/6 residual blocks pass at exact delta = 1/3");
    let mono6_loose = verify_fourier_shift_contract(
        &a_two_sixth,
        &id_2,
        &p_2,
        &p_2,
        &[1, 1],
        &[1, 1],
        1_431_655_767,
        4_294_967_299,
    )
    .expect("loosening delta to 1431655767/4294967299 must still pass identically");
    assert_eq!(mono6_tight, mono6_loose);
    assert_eq!(mono6_tight.scale, [6_u64 << 48, 0, 0, 0]);
    assert_eq!(mono6_tight.row_num[0], 2_u64 << 48);
    assert_eq!(mono6_tight.col_num[0], 2_u64 << 48);
    assert_eq!(
        verify_fourier_shift_contract(&a_asym, &id_2, &p_2, &p_2, &[1, 1], &[2, 1], 5, 6),
        Err(ShadowBuilderError::MarginFailed)
    );
    // Equivalent rational encoding invariance regression (D = 2^40, delta = 1/D):
    // M = Pi/1 (common_den = D) and M = (D*Pi)/D (common_den = D^2 > u64::MAX) MUST both pass!
    let d40_f = 1_u64 << 40;
    let d40_i = d40_f as i64;
    let pi_x1 = [ScaledMat3 {
        entries: [[1, 0, 0], [0, 0, 0], [0, 0, 0]],
        den: 1,
    }];
    let a_d40 = FourierShiftOperator {
        dim: 1,
        den: d40_f,
        terms: vec![(0, vec![[[d40_i - 1, 0, 0], [0, 0, 0], [0, 0, 0]]])],
    };
    let m_d40_unit = FourierShiftOperator {
        dim: 1,
        den: 1,
        terms: vec![(0, vec![[[1, 0, 0], [0, 0, 0], [0, 0, 0]]])],
    };
    let m_d40_scaled = FourierShiftOperator {
        dim: 1,
        den: d40_f,
        terms: vec![(0, vec![[[d40_i, 0, 0], [0, 0, 0], [0, 0, 0]]])],
    };
    let s_unit =
        verify_fourier_shift_contract(&a_d40, &m_d40_unit, &pi_x1, &p_1, &[1], &[1], 1, d40_f)
            .expect("D=2^40 unit-denominator M passes at delta=1/D");
    let s_scaled =
        verify_fourier_shift_contract(&a_d40, &m_d40_scaled, &pi_x1, &p_1, &[1], &[1], 1, d40_f)
            .expect(
                "D=2^40 scaled-denominator M retains delta_den precision and passes identically",
            );
    assert_eq!(s_unit, s_scaled);

    // 3. Tier-1/Tier-2 exact checked-i128 n = 8 ideal Hall-CT negative-energy witness!
    //    Run on a small 128 KiB worker stack (< 168 KiB scratch workspace) to prove direct heap
    //    allocation with zero stack temporary!
    let mut a_int: Box<[i64; IDEAL_WITNESS_LEN]> = vec![0_i64; IDEAL_WITNESS_LEN]
        .into_boxed_slice()
        .try_into()
        .expect("a_int len");
    let mut pot_int: Box<[i64; IDEAL_WITNESS_LEN]> = vec![0_i64; IDEAL_WITNESS_LEN]
        .into_boxed_slice()
        .try_into()
        .expect("pot_int len");
    let k_int: Box<[i64; IDEAL_WITNESS_CELLS]> = vec![1_i64 << 24; IDEAL_WITNESS_CELLS]
        .into_boxed_slice()
        .try_into()
        .expect("k_int len");
    a_int[2 * IDEAL_WITNESS_CELLS] = -(1_i64 << 31);
    a_int[IDEAL_WITNESS_CELLS + 64] = -(1_i64 << 31);
    pot_int[0] = 1;
    pot_int[IDEAL_WITNESS_CELLS + 8] = 2;
    pot_int[2 * IDEAL_WITNESS_CELLS + 1] = 3;

    let a_move = a_int;
    let k_move = k_int;
    let pot_move = pot_int;
    let handle = std::thread::Builder::new()
        .name("small-stack-n8-witness".to_string())
        .stack_size(128 * 1024)
        .spawn(move || {
            let summary = verify_ideal_hall_negative_energy_n8_boxed(&a_move, &k_move, &pot_move)
                .expect("exact sparse n=8 negative-energy witness certifies on 128 KiB stack");
            assert_eq!(summary.w_norm_sq, 3_584);
            assert_eq!(summary.drift_sum, -5_478_682_989_891_736_829_952_i128);
            let expected_den = (1_i128 << 65) * 3_584;
            let expected_energy = expected_den + 960 * (-5_478_682_989_891_736_829_952_i128);
            assert_eq!(summary.rayleigh_denominator, expected_den);
            assert_eq!(summary.energy_numerator, expected_energy);
            assert!(summary.energy_numerator < 0);
            assert!(summary.max_intermediate_bits <= 100);

            let mut a_pos: Box<[i64; IDEAL_WITNESS_LEN]> = a_move.clone();
            for v in a_pos.iter_mut() {
                *v = -*v;
            }
            assert_eq!(
                verify_ideal_hall_negative_energy_n8_boxed(&a_pos, &k_move, &pot_move),
                Err(ShadowBuilderError::MarginFailed)
            );
            let zero_pot: Box<[i64; IDEAL_WITNESS_LEN]> = vec![0_i64; IDEAL_WITNESS_LEN]
                .into_boxed_slice()
                .try_into()
                .expect("zero_pot len");
            assert_eq!(
                verify_ideal_hall_negative_energy_n8_boxed(&a_move, &k_move, &zero_pot),
                Err(ShadowBuilderError::MarginFailed)
            );
        })
        .expect("spawn 128 KiB stack worker");
    handle.join().expect("small-stack worker finished cleanly");

    // 4. Asymmetric, nonconstant dyadic Hall-CT cross-check against production `crate::hall_ct`:
    //    Verifies index repacking (c*512 + 64*x + 8*y + z -> x + 8*y + 64*z), exact 2^-38 flux
    //    scaling, native zero divergence, live HallCtState midpoint agreement, and exact rational
    //    Rayleigh quotient match against production Hall-CT midpoint Jacobian (breaks under x/z swap!).
    use crate::hall_ct::{
        HallCtBudget, HallCtControl, HallCtGridLimits, HallCtLimits, HallCtSpec, HallCtState,
        HallCtWorkspace, certify::compute_exact_hall_emf_numerators,
    };
    use crate::signed_current_replay::native_ct::helicity::Grid as HelicityGrid;

    let pos_zfast = |x: usize, y: usize, z: usize| 64 * x + 8 * y + z;
    let site_xfast = |x: usize, y: usize, z: usize| x + 8 * y + 64 * z;
    let curl_plus_zfast = |u: &[i64; IDEAL_WITNESS_LEN]| -> Vec<i128> {
        let mut out = vec![0_i128; IDEAL_WITNESS_LEN];
        let c1 = [1_usize, 2, 0];
        let c2 = [2_usize, 0, 1];
        for i in 0..3 {
            let a = c1[i];
            let b = c2[i];
            for x in 0..8 {
                for y in 0..8 {
                    for z in 0..8 {
                        let q = pos_zfast(x, y, z);
                        let mut pa = [x, y, z];
                        pa[a] = (pa[a] + 1) % 8;
                        let mut pb = [x, y, z];
                        pb[b] = (pb[b] + 1) % 8;
                        let qa = pos_zfast(pa[0], pa[1], pa[2]);
                        let qb = pos_zfast(pb[0], pb[1], pb[2]);
                        let db = (u[b * 512 + qa] as i128) - (u[b * 512 + q] as i128);
                        let da = (u[a * 512 + qb] as i128) - (u[a * 512 + q] as i128);
                        out[i * 512 + q] = 8 * (db - da);
                    }
                }
            }
        }
        out
    };

    let mut k_asym_i16 = vec![0_i16; IDEAL_WITNESS_CELLS];
    let mut k_asym_int: Box<[i64; IDEAL_WITNESS_CELLS]> = vec![0_i64; IDEAL_WITNESS_CELLS]
        .into_boxed_slice()
        .try_into()
        .expect("k_asym_int len");
    let mut k_asym_phys = vec![0.0_f64; IDEAL_WITNESS_CELLS];
    for x in 0..8 {
        for y in 0..8 {
            for z in 0..8 {
                // Strictly asymmetric across x, y, z so x/z transposition changes the operator!
                let kv = (1 + (x % 3) + 2 * (y % 2) + 4 * (z % 2)) as i16;
                k_asym_i16[site_xfast(x, y, z)] = kv;
                k_asym_int[pos_zfast(x, y, z)] = (kv as i64) << 22;
                k_asym_phys[site_xfast(x, y, z)] = (kv as f64) * 0.25;
            }
        }
    }
    let mut a_asym_int: Box<[i64; IDEAL_WITNESS_LEN]> = vec![0_i64; IDEAL_WITNESS_LEN]
        .into_boxed_slice()
        .try_into()
        .expect("a_asym_int len");
    let mut pot_asym_int: Box<[i64; IDEAL_WITNESS_LEN]> = vec![0_i64; IDEAL_WITNESS_LEN]
        .into_boxed_slice()
        .try_into()
        .expect("pot_asym_int len");
    // Choose a_asym_int as multiples of 2^28 so m_int = 8*curl_+(a_asym_int) is a multiple of 2^31
    // (m_flux = 2^-38 * m_int = 2^-7 * m_i16 fits exact small i16!).
    a_asym_int[2 * 512 + pos_zfast(0, 0, 0)] = -(1_i64 << 28);
    a_asym_int[512 + pos_zfast(1, 0, 0)] = -(1_i64 << 28);
    a_asym_int[pos_zfast(0, 2, 1)] = 1_i64 << 28;
    pot_asym_int[pos_zfast(0, 0, 0)] = 1;
    pot_asym_int[512 + pos_zfast(0, 1, 0)] = 2;
    pot_asym_int[2 * 512 + pos_zfast(0, 0, 1)] = 3;
    pot_asym_int[pos_zfast(1, 2, 0)] = -1;

    let asym_wit =
        verify_ideal_hall_negative_energy_n8_boxed(&a_asym_int, &k_asym_int, &pot_asym_int)
            .expect("asymmetric nonconstant dyadic witness certifies negative energy");
    assert!(asym_wit.energy_numerator < 0);

    // Repack m_int and w_int into Hall-CT's x-fastest layout with documented 2^-38 flux scale.
    let m_int_vec = curl_plus_zfast(&a_asym_int);
    let w_int_vec = curl_plus_zfast(&pot_asym_int);
    let mut m_i16 = vec![[0_i16; 3]; IDEAL_WITNESS_CELLS];
    let mut w_i16 = vec![[0_i16; 3]; IDEAL_WITNESS_CELLS];
    let mut m_flux = vec![[0.0_f64; 3]; IDEAL_WITNESS_CELLS];
    let mut w_flux = vec![[0.0_f64; 3]; IDEAL_WITNESS_CELLS];
    let scale_2_neg38 = 2.0_f64.powi(-38);
    for x in 0..8 {
        for y in 0..8 {
            for z in 0..8 {
                let src = pos_zfast(x, y, z);
                let dst = site_xfast(x, y, z);
                for c in 0..3 {
                    let mv = m_int_vec[c * 512 + src];
                    let wv = w_int_vec[c * 512 + src];
                    assert_eq!(mv & ((1_i128 << 31) - 1), 0);
                    assert_eq!(wv & 7, 0);
                    m_i16[dst][c] = (mv >> 31) as i16;
                    w_i16[dst][c] = (wv >> 3) as i16;
                    m_flux[dst][c] = (mv as f64) * scale_2_neg38;
                    w_flux[dst][c] = (wv as f64) * scale_2_neg38;
                }
            }
        }
    }

    // Build production HallCtModel on 8^3 with h = 1/8, eta = 0, and asymmetric k_phys.
    let grid_limits = HallCtGridLimits { max_sites: 512 };
    let model = HallCtSpec {
        extents: [8, 8, 8],
        spacing: [0.125, 0.125, 0.125],
        hall_coefficient: k_asym_phys,
        resistivity: 0.0,
    }
    .build(grid_limits)
    .expect("build 8^3 production HallCtModel");
    let state_m =
        HallCtState::new(model.clone(), m_flux.clone(), 0.0, 1e-12).expect("valid m_flux state");
    let state_w = HallCtState::new(model.clone(), w_flux, 0.0, 1e-12).expect("valid w_flux state");
    assert_eq!(
        state_m
            .evaluate()
            .expect("eval m")
            .diagnostics
            .max_divergence,
        0.0
    );
    assert_eq!(
        state_w
            .evaluate()
            .expect("eval w")
            .diagnostics
            .max_divergence,
        0.0
    );

    // Exact directional derivative of production Hall-CT EMF:
    // Q(m + w) - Q(m - w) = 2 * DQ(m)[w] identically for homogeneous quadratic Hall EMF!
    let one_nz = std::num::NonZeroU8::new(1).expect("nonzero 1");
    let hgrid = HelicityGrid::new([8, 8, 8], [one_nz, one_nz, one_nz], 512)
        .expect("valid 8^3 helicity grid");
    let mut mw_plus = vec![[0_i16; 3]; IDEAL_WITNESS_CELLS];
    let mut mw_minus = vec![[0_i16; 3]; IDEAL_WITNESS_CELLS];
    for s in 0..IDEAL_WITNESS_CELLS {
        for c in 0..3 {
            mw_plus[s][c] = m_i16[s][c] + w_i16[s][c];
            mw_minus[s][c] = m_i16[s][c] - w_i16[s][c];
        }
    }
    let emf_plus = compute_exact_hall_emf_numerators(hgrid, &k_asym_i16, &mw_plus, &mw_plus)
        .expect("exact production Hall EMF at m + w");
    let emf_minus = compute_exact_hall_emf_numerators(hgrid, &k_asym_i16, &mw_minus, &mw_minus)
        .expect("exact production Hall EMF at m - w");
    let emf_m = compute_exact_hall_emf_numerators(hgrid, &k_asym_i16, &m_i16, &m_i16)
        .expect("exact production Hall EMF at m");

    // Forward curl on x-fastest 8^3: curl_+(E)[q, a] = (E[q+e_j, k] - E[q, k]) - (E[q+e_k, j] - E[q, j]).
    let forward_curl_xfast = |e: &[[i128; 3]]| -> Vec<[i128; 3]> {
        let mut out = vec![[0_i128; 3]; IDEAL_WITNESS_CELLS];
        for x in 0..8 {
            for y in 0..8 {
                for z in 0..8 {
                    let s = site_xfast(x, y, z);
                    let px = site_xfast((x + 1) % 8, y, z);
                    let py = site_xfast(x, (y + 1) % 8, z);
                    let pz = site_xfast(x, y, (z + 1) % 8);
                    out[s] = [
                        (e[py][2] - e[s][2]) - (e[pz][1] - e[s][1]),
                        (e[pz][0] - e[s][0]) - (e[px][2] - e[s][2]),
                        (e[px][1] - e[s][1]) - (e[py][0] - e[s][0]),
                    ];
                }
            }
        }
        out
    };

    // Verify live HallCtState::prepare matches exact production Hall EMF scale & sign at h = 1/8:
    // E_Hall_prod(m_flux) = (h^2 / (2048 * V^2)) * 2^-2 * (2^-7)^2 * emf_m = 2^-15 * emf_m,
    // so b_0 = m_flux + (dt / 2) * curl_+(E_Hall_prod(m_flux)) solves to exact midpoint m_flux!
    let curl_m = forward_curl_xfast(&emf_m);
    let dt_probe = 2.0_f64.powi(-10);
    let mut b0_probe = vec![[0.0_f64; 3]; IDEAL_WITNESS_CELLS];
    let emf_to_phys = 2.0_f64.powi(-15);
    for s in 0..IDEAL_WITNESS_CELLS {
        for c in 0..3 {
            b0_probe[s][c] = m_flux[s][c] + 0.5 * dt_probe * (curl_m[s][c] as f64) * emf_to_phys;
        }
    }
    let mut probe_state =
        HallCtState::new(model.clone(), b0_probe.clone(), 0.0, 1e-12).expect("probe b0 state");
    let mut workspace = HallCtWorkspace::for_model(&model).expect("workspace");
    let mut budget = HallCtBudget::new(1_000_000);
    let limits = HallCtLimits {
        max_iterations: std::num::NonZeroU32::new(64).expect("nonzero 64"),
        faraday_residual: 1e-13,
        divergence: 1e-12,
        energy_balance: 1e-12,
        relaxation: 1.0,
    };
    let prepared = probe_state
        .prepare(
            dt_probe,
            HallCtControl::default(),
            limits,
            &mut workspace,
            &mut budget,
        )
        .expect("live HallCtState::prepare converges to exact midpoint m_flux");
    let mut max_mid_err = 0.0_f64;
    for s in 0..IDEAL_WITNESS_CELLS {
        for c in 0..3 {
            let live_mid = 0.5 * (b0_probe[s][c] + prepared.candidate_flux()[s][c]);
            max_mid_err = max_mid_err.max((live_mid - m_flux[s][c]).abs());
        }
    }
    assert!(
        max_mid_err < 1e-13,
        "live HallCtState midpoint must match repacked m_flux (max_mid_err = {max_mid_err})"
    );

    // Exact rational comparison of production Hall-CT midpoint Jacobian Rayleigh quotient at t = 15:
    // (1 + 15 * <w_flux, DQ_prod(m_flux)[w_flux]> / ||w_flux||^2)
    //   = (256 * ||w_i16||^2 + 15 * <w_i16, curl_+(de_num)>) / (256 * ||w_i16||^2)
    // MUST equal `asym_wit.energy_numerator / asym_wit.rayleigh_denominator` EXACTLY!
    let mut de_num = vec![[0_i128; 3]; IDEAL_WITNESS_CELLS];
    for s in 0..IDEAL_WITNESS_CELLS {
        for c in 0..3 {
            let diff = emf_plus[s][c] - emf_minus[s][c];
            assert_eq!(diff & 1, 0);
            de_num[s][c] = diff / 2;
        }
    }
    let dq_num = forward_curl_xfast(&de_num);
    let mut w_i16_norm2 = 0_i128;
    let mut prod_quad = 0_i128;
    for s in 0..IDEAL_WITNESS_CELLS {
        for c in 0..3 {
            let wv = w_i16[s][c] as i128;
            w_i16_norm2 += wv * wv;
            prod_quad += wv * dq_num[s][c];
        }
    }
    // Check cross-multiplied exact equality:
    // (256 * w_i16_norm2 + 15 * prod_quad) / (256 * w_i16_norm2) == energy_numerator / rayleigh_denominator.
    let prod_den = 256_i128 * w_i16_norm2;
    let prod_num = prod_den + 15_i128 * prod_quad;
    // Notice rayleigh_denominator = 2^65 * (64 * w_i16_norm2) = 2^63 * prod_den!
    assert_eq!(asym_wit.rayleigh_denominator, prod_den * (1_i128 << 63));
    assert_eq!(asym_wit.energy_numerator, prod_num * (1_i128 << 63));
}

#[test]
fn factored_augmented_inertia_drift_kyp_and_quantization_gates() {
    // 1. n=32 augmented target: sigma = 1/2000, rho = 2^-25, beta = 337/4, S2 < 4000.
    //    Triangle envelope gives (1 + 337/4)^2 = 116281 / 16; sharp congruence gives (337^2 + 32) / 16 = 113601 / 16.
    let n32_tri = AugmentedInertiaTransferParams {
        sigma_num: 1,
        sigma_den: 2_000,
        rho_num: 1,
        rho_den: 1_u64 << 25,
        beta_num: 337,
        beta_den: 4,
        s2_cap_num: 4_000,
        s2_cap_den: 1,
        envelope: AmplificationEnvelope::TriangleOnePlusBetaSq,
    };
    let s_tri = verify_factored_augmented_inertia_transfer(n32_tri)
        .expect("n=32 triangle amplification certifies S2 < 4000");
    assert_eq!((s_tri.amp_num, s_tri.amp_den), (116_281, 16));

    let n32_sharp = AugmentedInertiaTransferParams {
        envelope: AmplificationEnvelope::SharpBetaSqPlusTwo,
        ..n32_tri
    };
    let s_sharp = verify_factored_augmented_inertia_transfer(n32_sharp)
        .expect("sharp beta^2 + 2 envelope certifies S2 < 4000");
    assert_eq!((s_sharp.amp_num, s_sharp.amp_den), (113_601, 16));

    // Strict advantage of sharp congruence envelope over triangle envelope at a tight S2 cap:
    // At beta = 337/4, sigma = 1/2000, rho = 2^-25:
    //   triangle: sigma - eps = 1/2000 - 116281/536870912 = 152154456 / 536870912000 => S2 = 3528.46
    //   sharp:    sigma - eps = 1/2000 - 113601/536870912 = 154834456 / 536870912000 => S2 = 3467.39
    // So s2_cap = 3500 PASSES sharp and FAILS triangle!
    let mut tight_tri = n32_tri;
    tight_tri.s2_cap_num = 3_500;
    assert_eq!(
        verify_factored_augmented_inertia_transfer(tight_tri),
        Err(ShadowCertError::MarginFailed)
    );
    let mut tight_sharp = n32_sharp;
    tight_sharp.s2_cap_num = 3_500;
    verify_factored_augmented_inertia_transfer(tight_sharp)
        .expect("sharp envelope certifies tight S2 < 3500 where triangle fails");

    // Naive-transfer counterexample (sigma = 1/4, rho = 1/64, beta = 16) MUST be rejected!
    let naive_ce = AugmentedInertiaTransferParams {
        sigma_num: 1,
        sigma_den: 4,
        rho_num: 1,
        rho_den: 64,
        beta_num: 16,
        beta_den: 1,
        s2_cap_num: 100,
        s2_cap_den: 1,
        envelope: AmplificationEnvelope::SharpBetaSqPlusTwo,
    };
    assert_eq!(
        verify_factored_augmented_inertia_transfer(naive_ce),
        Err(ShadowCertError::MarginFailed)
    );

    // 2. Staggered drift high-mode absorption (s = 1/64, t = 15, G = 1, B = 1, lam = 160000):
    //    sqrt_lam_lo = 400 (400^2 == 160000), a_H = 1/64 - 15/400 - ... wait: pick B = 1/10 so a_H > 0!
    //    1/64 = 0.015625; t*B/400 = 1.5/400 = 0.00375; (93/8)*15/160000 = 1395/1280000 = 0.0010898
    //    => a_H > 0.0107 > 1/100!
    let drift_ok = DriftHighModeParams {
        s_num: 1,
        s_den: 64,
        t_num: 15,
        t_den: 1,
        g_num: 1,
        g_den: 1,
        b_num: 1,
        b_den: 10,
        lam_num: 160_000,
        lam_den: 1,
        sqrt_lam_num: 400,
        sqrt_lam_den: 1,
        a_min_num: 1,
        a_min_den: 100,
    };
    verify_staggered_drift_high_mode_absorption(drift_ok)
        .expect("high-mode drift absorption passes");
    // Uncertified sqrt_lam_lo > sqrt(lam) fails closed with Domain.
    let mut bad_sqrt = drift_ok;
    bad_sqrt.sqrt_lam_num = 401;
    assert_eq!(
        verify_staggered_drift_high_mode_absorption(bad_sqrt),
        Err(ShadowCertError::Domain)
    );
    // Low lambda below (93/8)*t*G/s = 11160 fails closed with MarginFailed.
    let mut low_lam = drift_ok;
    low_lam.lam_num = 10_000;
    low_lam.sqrt_lam_num = 100;
    assert_eq!(
        verify_staggered_drift_high_mode_absorption(low_lam),
        Err(ShadowCertError::MarginFailed)
    );

    // 3. Decoupled high-block KYP strict completed-square margin:
    //    alpha = 15/34, kappa = 17/14:
    //    - Coupled c = 17/14 attains mu = 1/7 = 28/196 (fails 29/196, is_optimal_storage = false).
    //    - Optimal decoupled c = 255/196 attains mu = 29/196 (is_optimal_storage = true).
    let coupled_kyp = DecoupledHighKypParams {
        alpha_num: 15,
        alpha_den: 34,
        c_num: 17,
        c_den: 14,
        kappa_num: 17,
        kappa_den: 14,
        mu_min_num: 1,
        mu_min_den: 7,
    };
    let s_coupled = verify_decoupled_high_kyp_margin(coupled_kyp)
        .expect("coupled c=kappa=17/14 certifies mu = 1/7");
    assert!(!s_coupled.is_optimal_storage);

    let mut coupled_too_tight = coupled_kyp;
    coupled_too_tight.mu_min_num = 29;
    coupled_too_tight.mu_min_den = 196;
    assert_eq!(
        verify_decoupled_high_kyp_margin(coupled_too_tight),
        Err(ShadowCertError::MarginFailed)
    );

    let optimal_kyp = DecoupledHighKypParams {
        c_num: 255,
        c_den: 196,
        ..coupled_too_tight
    };
    let s_opt = verify_decoupled_high_kyp_margin(optimal_kyp)
        .expect("optimal decoupled c=255/196 certifies mu = 29/196 > 1/7");
    assert!(s_opt.is_optimal_storage);

    // 4. Safe quantization bit-budget table (eps_q = 1/1000):
    //    n = 16, 32, 64, 128, 256 -> resistive s=1/64: b = 20..24; ideal: b = 25, 29, 32, 36, 39!
    let expected = [
        (16_u64, 20_u32, 25_u32),
        (32, 21, 29),
        (64, 22, 32),
        (128, 23, 36),
        (256, 24, 39),
    ];
    for (n, b_res, b_ideal) in expected {
        verify_quantization_envelope_budget(QuantizationBudgetParams {
            n,
            fraction_bits: b_res,
            eps_num: 1,
            eps_den: 1_000,
            regime: QuantizationBudgetRegime::ResistiveS1Over64,
        })
        .expect("safe resistive bit count passes");
        assert_eq!(
            verify_quantization_envelope_budget(QuantizationBudgetParams {
                n,
                fraction_bits: b_res - 1,
                eps_num: 1,
                eps_den: 1_000,
                regime: QuantizationBudgetRegime::ResistiveS1Over64,
            }),
            Err(ShadowCertError::MarginFailed)
        );
        verify_quantization_envelope_budget(QuantizationBudgetParams {
            n,
            fraction_bits: b_ideal,
            eps_num: 1,
            eps_den: 1_000,
            regime: QuantizationBudgetRegime::Ideal,
        })
        .expect("safe ideal bit count passes");
        assert_eq!(
            verify_quantization_envelope_budget(QuantizationBudgetParams {
                n,
                fraction_bits: b_ideal - 1,
                eps_num: 1,
                eps_den: 1_000,
                regime: QuantizationBudgetRegime::Ideal,
            }),
            Err(ShadowCertError::MarginFailed)
        );
    }
    // Domain rejections: non-multiple of 4, out-of-range grid or bit count.
    assert_eq!(
        verify_quantization_envelope_budget(QuantizationBudgetParams {
            n: 18,
            fraction_bits: 30,
            eps_num: 1,
            eps_den: 1_000,
            regime: QuantizationBudgetRegime::Ideal,
        }),
        Err(ShadowCertError::Domain)
    );
    assert_eq!(
        verify_quantization_envelope_budget(QuantizationBudgetParams {
            n: MAX_QUANT_BUDGET_GRID_N + 4,
            fraction_bits: 30,
            eps_num: 1,
            eps_den: 1_000,
            regime: QuantizationBudgetRegime::Ideal,
        }),
        Err(ShadowCertError::Domain)
    );
    assert_eq!(
        verify_quantization_envelope_budget(QuantizationBudgetParams {
            n: 16,
            fraction_bits: MAX_QUANT_FRACTION_BITS + 1,
            eps_num: 1,
            eps_den: 1_000,
            regime: QuantizationBudgetRegime::Ideal,
        }),
        Err(ShadowCertError::Domain)
    );
}

// `(mu_den + mu_num) * alpha_den` needs 129 bits here. It used to wrap in release builds, so
// this false margin (about -0.96, claimed 1.0) was accepted.
#[test]
fn decoupled_kyp_margin_with_a_65_bit_sum_is_refused() {
    let params = DecoupledHighKypParams {
        alpha_num: 1 << 63,
        alpha_den: (1 << 63) + 1,
        c_num: 1,
        c_den: 100,
        kappa_num: 1,
        kappa_den: 1,
        mu_min_num: u64::MAX - 1,
        mu_min_den: u64::MAX,
    };
    assert_eq!(
        verify_decoupled_high_kyp_margin(params),
        Err(ShadowCertError::MarginFailed)
    );
}

#[test]
fn factored_inertia_and_drift_high_mode_word_edge_overflow_and_margins() {
    // 1. Word-edge beta_num/beta_den overflow amp_num in both envelopes without wrapping.
    let mut ovf_tri = AugmentedInertiaTransferParams {
        sigma_num: 1,
        sigma_den: 2,
        rho_num: 1,
        rho_den: 100,
        beta_num: u64::MAX,
        beta_den: u64::MAX,
        s2_cap_num: 10,
        s2_cap_den: 1,
        envelope: AmplificationEnvelope::TriangleOnePlusBetaSq,
    };
    assert_eq!(
        verify_factored_augmented_inertia_transfer(ovf_tri),
        Err(ShadowCertError::Overflow)
    );
    ovf_tri.envelope = AmplificationEnvelope::SharpBetaSqPlusTwo;
    assert_eq!(
        verify_factored_augmented_inertia_transfer(ovf_tri),
        Err(ShadowCertError::Overflow)
    );
    // Sharp envelope checked_add overflow: 2 * (2^63)^2 = 2^127 fits, plus (2^64 - 1)^2 overflows u128.
    assert_eq!(
        verify_factored_augmented_inertia_transfer(AugmentedInertiaTransferParams {
            beta_den: 1_u64 << 63,
            ..ovf_tri
        }),
        Err(ShadowCertError::Overflow)
    );

    // Near-edge valid scaling (beta = 1 = 2^62 / 2^62): sharp gives amp = 3, triangle gives 4.
    // With sigma = 1/2, rho = 1/12: sharp margin = 1/2 - 3/12 = 1/4 (S2 = 4), triangle = 1/6 (S2 = 6).
    let edge_beta = 1_u64 << 62;
    let near_ok = AugmentedInertiaTransferParams {
        sigma_num: 1,
        sigma_den: 2,
        rho_num: 1,
        rho_den: 12,
        beta_num: edge_beta,
        beta_den: edge_beta,
        s2_cap_num: 5,
        s2_cap_den: 1,
        envelope: AmplificationEnvelope::SharpBetaSqPlusTwo,
    };
    verify_factored_augmented_inertia_transfer(near_ok)
        .expect("sharp 2^62/2^62 beta = 1 certifies S2 = 4 < 5");
    assert_eq!(
        verify_factored_augmented_inertia_transfer(AugmentedInertiaTransferParams {
            s2_cap_num: 4,
            ..near_ok
        }),
        Err(ShadowCertError::MarginFailed)
    );
    assert_eq!(
        verify_factored_augmented_inertia_transfer(AugmentedInertiaTransferParams {
            envelope: AmplificationEnvelope::TriangleOnePlusBetaSq,
            ..near_ok
        }),
        Err(ShadowCertError::MarginFailed)
    );

    // 2. Staggered drift high-mode absorption: exact boundary vs MarginFailed vs U512 Overflow.
    //    s = 1, t = 1, G = 8, B = 1, lam = 100, sqrt_lam = 10 =>
    //    pure drift: 8 * 1 * 100 = 800 > 93 * 8 = 744;
    //    coercivity: 1 - 1/10 - 93/100 = -3/100 (fails). With lam = 10000, sqrt_lam = 100:
    //    1 - 1/100 - 93/10000 = 9807/10000 exact!
    let drift_exact = DriftHighModeParams {
        s_num: 1,
        s_den: 1,
        t_num: 1,
        t_den: 1,
        g_num: 8,
        g_den: 1,
        b_num: 1,
        b_den: 1,
        lam_num: 10_000,
        lam_den: 1,
        sqrt_lam_num: 100,
        sqrt_lam_den: 1,
        a_min_num: 9_807,
        a_min_den: 10_000,
    };
    verify_staggered_drift_high_mode_absorption(drift_exact)
        .expect("exact coercivity equality 9807/10000 passes");
    assert_eq!(
        verify_staggered_drift_high_mode_absorption(DriftHighModeParams {
            a_min_num: 9_808,
            ..drift_exact
        }),
        Err(ShadowCertError::MarginFailed)
    );
    // Pure-drift equality 8 * s * lam == 93 * t * G fails closed even with B = 0 and tiny a_min.
    assert_eq!(
        verify_staggered_drift_high_mode_absorption(DriftHighModeParams {
            s_num: 93,
            s_den: 8,
            g_num: 10_000,
            b_num: 0,
            a_min_num: 1,
            a_min_den: u64::MAX,
            ..drift_exact
        }),
        Err(ShadowCertError::MarginFailed)
    );
    // Word-edge u64::MAX denominators stay strictly within U512 (<= 456 bits) and distinguish
    // admissible from inadmissible coercivity without overflow or wrapping.
    let drift_word_edge_ok = DriftHighModeParams {
        s_num: u64::MAX,
        s_den: 1,
        t_num: 1,
        t_den: u64::MAX,
        g_num: 1,
        g_den: u64::MAX,
        b_num: 1,
        b_den: u64::MAX,
        lam_num: u64::MAX,
        lam_den: 1,
        sqrt_lam_num: u64::MAX,
        sqrt_lam_den: u64::MAX,
        a_min_num: 1,
        a_min_den: u64::MAX,
    };
    verify_staggered_drift_high_mode_absorption(drift_word_edge_ok)
        .expect("u64::MAX-scale admissible drift inputs evaluate in U512 without overflow");
    assert_eq!(
        verify_staggered_drift_high_mode_absorption(DriftHighModeParams {
            a_min_num: u64::MAX,
            a_min_den: 1,
            ..drift_word_edge_ok
        }),
        Err(ShadowCertError::MarginFailed)
    );
}

fn near_a_word_edge() -> impl Strategy<Value = u64> {
    prop_oneof![
        1_u64..8,
        (0_u64..4).prop_map(|d| (1 << 63) - 2 + d),
        (0_u64..4).prop_map(|d| u64::MAX - d),
        1_u64..,
    ]
}

proptest! {
    #[test]
    fn decoupled_kyp_margin_matches_integer_arithmetic(
        [alpha_num, alpha_den, c_num, c_den] in prop::array::uniform4(near_a_word_edge()),
        [kappa_num, kappa_den, mu_min_num, mu_min_den] in prop::array::uniform4(near_a_word_edge()),
    ) {
        let big = |x: u64| BigUint::from(x);
        let (kn2, cd2) = (big(kappa_num).pow(2), big(c_den).pow(2));
        let (kd2, cn2) = (big(kappa_den).pow(2), big(c_num).pow(2));
        let lhs = big(4) * alpha_num * c_num * c_den * &kn2 * mu_min_den;
        let rhs = (big(mu_min_den) + mu_min_num) * alpha_den * cd2 * &kn2
            + cn2 * &kd2 * alpha_den * mu_min_den;
        let expected = if rhs <= lhs {
            let optimal = big(c_num) * alpha_den * kd2 == big(2) * alpha_num * c_den * kn2;
            Ok(optimal)
        } else {
            Err(ShadowCertError::MarginFailed)
        };
        let params = DecoupledHighKypParams {
            alpha_num,
            alpha_den,
            c_num,
            c_den,
            kappa_num,
            kappa_den,
            mu_min_num,
            mu_min_den,
        };
        prop_assert_eq!(
            verify_decoupled_high_kyp_margin(params).map(|s| s.is_optimal_storage),
            expected
        );
    }
}
