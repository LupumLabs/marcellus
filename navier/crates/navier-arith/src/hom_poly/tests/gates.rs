use super::*;

#[test]
fn u512_shifted_product_k3_block_majorant_f1_2x2_and_continuation_gates() {
    // 1. `check_u512_product_lt_shifted`: exact equality, strict vs non-strict, and shift overflow.
    let u4 = |v: u64| [v, 0, 0, 0];
    // `3 * 5 * 2^4 = 240`, `15 * 1 * 2^4 = 240`.
    assert_eq!(
        check_u512_product_lt_shifted(u4(3), u4(5), 4, u4(15), u4(1), 4, false),
        HomStatus::Ok
    );
    assert_eq!(
        check_u512_product_lt_shifted(u4(3), u4(5), 4, u4(15), u4(1), 4, true),
        HomStatus::BracketFailed
    );
    // Large shifts that cancel (`shift_lhs = 1000, shift_rhs = 1001`): `240 < 480`.
    assert_eq!(
        check_u512_product_lt_shifted(u4(3), u4(5), 1000, u4(15), u4(1), 1001, true),
        HomStatus::Ok
    );
    // Right shift overflows 512 bits with nonzero RHS -> strictly dominates LHS (< 2^512).
    assert_eq!(
        check_u512_product_lt_shifted([u64::MAX; 4], [u64::MAX; 4], 0, u4(1), u4(1), 512, true),
        HomStatus::Ok
    );
    // Left shift overflows 512 bits with nonzero LHS -> strictly exceeds RHS (< 2^512).
    assert_eq!(
        check_u512_product_lt_shifted(u4(1), u4(1), 512, [u64::MAX; 4], [u64::MAX; 4], 0, false),
        HomStatus::BracketFailed
    );
    // Zero RHS stays zero even under huge shift (`0 * 2^600 == 0`).
    assert_eq!(
        check_u512_product_lt_shifted(u4(1), u4(1), 0, u4(0), u4(7), 600, false),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_u512_product_lt_shifted(u4(0), u4(5), 600, u4(0), u4(7), 0, false),
        HomStatus::Ok
    );
    assert_eq!(
        check_u512_product_lt_shifted(u4(0), u4(5), 600, u4(0), u4(7), 0, true),
        HomStatus::BracketFailed
    );

    // 2. `check_temporal_block_majorant` (K3): 2 x 3 table with column sums [10, 12, 7].
    let table = [u4(4), u4(5), u4(3), u4(6), u4(7), u4(4)];
    assert_eq!(
        check_temporal_block_majorant(2, 3, &table, u4(12), false),
        HomStatus::Ok
    );
    assert_eq!(
        check_temporal_block_majorant(2, 3, &table, u4(12), true),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_temporal_block_majorant(2, 3, &table, u4(13), true),
        HomStatus::Ok
    );
    assert_eq!(
        check_temporal_block_majorant(2, 3, &table, u4(11), false),
        HomStatus::BracketFailed
    );
    // Column sum overflowing U256 proves sum >= 2^256 > z_bound -> BracketFailed.
    assert_eq!(
        check_temporal_block_majorant(2, 1, &[[u64::MAX; 4], u4(1)], [u64::MAX; 4], false),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_temporal_block_majorant(0, 1, &[], u4(1), false),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_temporal_block_majorant(2, 2, &table, u4(20), false),
        HomStatus::InvalidScale
    );

    // 3. `check_weighted_matrix_contraction_2x2` (F1):
    // K = (1/10) * [[3, 2], [4, 5]], v = (2, 3):
    // row 0: 3*2 + 2*3 = 12 < 10*2 = 20; row 1: 4*2 + 5*3 = 23 < 10*3 = 30.
    let f1 = WeightedMatrix2x2Input {
        k00: u4(3),
        k01: u4(2),
        k10: u4(4),
        k11: u4(5),
        v0: u4(2),
        v1: u4(3),
        denom: u4(10),
    };
    assert_eq!(check_weighted_matrix_contraction_2x2(&f1), HomStatus::Ok);
    // Equality on row 1 (`4*2 + 5*3 = 23`, `denom = 23/3` -> set k11 = 7, k10 = 4 => 8+21 = 29, v1 = 3, denom = 10 -> 29 < 30; k10 = 5 => 31 >= 30).
    let f1_eq_row1 = WeightedMatrix2x2Input {
        k10: u4(3),
        k11: u4(8),
        ..f1
    }; // 3*2 + 8*3 = 30 == 10*3
    assert_eq!(
        check_weighted_matrix_contraction_2x2(&f1_eq_row1),
        HomStatus::BracketFailed
    );
    let f1_zero_v = WeightedMatrix2x2Input { v0: u4(0), ..f1 };
    assert_eq!(
        check_weighted_matrix_contraction_2x2(&f1_zero_v),
        HomStatus::InvalidScale
    );
    let f1_zero_d = WeightedMatrix2x2Input { denom: u4(0), ..f1 };
    assert_eq!(
        check_weighted_matrix_contraction_2x2(&f1_zero_d),
        HomStatus::InvalidScale
    );
    // Overflowing sum p0 + p1 >= 2^512 > rhs -> BracketFailed.
    let f1_ovf = WeightedMatrix2x2Input {
        k00: [u64::MAX; 4],
        k01: [u64::MAX; 4],
        v0: [u64::MAX; 4],
        v1: [u64::MAX; 4],
        denom: [u64::MAX; 4],
        ..f1
    };
    assert_eq!(
        check_weighted_matrix_contraction_2x2(&f1_ovf),
        HomStatus::BracketFailed
    );

    // 4. `check_parametric_continuation_gate`: exact dyadic witness on grid `2^-20`.
    // Use `nu = 39 / 1024` (close to `19 / 500`), `G_bound = 2`, `r = 1/128`,
    // `Y0 = 1/16384`, `Yeps = 1/16`, `Z0 = 1/4`, `Zeps = 1/2`, `Z2 = 1`,
    // `beta0 = 1/2`, `beta_r = 1`, `beta_eps = 1`, `eps = 1/1024`.
    let g = 20u32;
    let scale = 1u128 << g;
    let base_pcg = ParametricContinuationGateInput {
        grid_shift: g,
        nu_scaled: 39 * (scale / 1024),
        g_bound: 2 * scale,
        n_vert: 167,
        quad_coeff: 10,
        eps_scaled: scale / 1024,
        radius: scale / 128,
        y0: scale / 16_384,
        y_eps: scale / 16,
        z0: scale / 4,
        z_eps: scale / 2,
        z2: scale,
        beta0: scale / 2,
        beta_r: scale,
        beta_eps: scale,
    };
    // At `nu = 39/1024`, `G = 2`:
    // `quad_coeff = 10`: threshold `(2 + 40 / (39/1024)) / (39/1024) = 27628.48` -> `N = 167` passes, `N = 166` fails.
    // `quad_coeff = 5`: threshold `(2 + 20 / (39/1024)) / (39/1024) = 13840.48` -> `N = 118` passes, `N = 117` fails.
    assert_eq!(check_parametric_continuation_gate(&base_pcg), HomStatus::Ok);
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            n_vert: 166,
            ..base_pcg
        }),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            n_vert: 118,
            quad_coeff: 5,
            ..base_pcg
        }),
        HomStatus::Ok
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            n_vert: 117,
            quad_coeff: 5,
            ..base_pcg
        }),
        HomStatus::BracketFailed
    );
    // Domain guards: `quad_coeff < 5`, `radius == 0`, `nu == 0`, `n_vert == 0`, `grid_shift > 64`.
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            quad_coeff: 4,
            ..base_pcg
        }),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            radius: 0,
            ..base_pcg
        }),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            nu_scaled: 0,
            ..base_pcg
        }),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            n_vert: 0,
            ..base_pcg
        }),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            grid_shift: 65,
            ..base_pcg
        }),
        HomStatus::InvalidScale
    );
    // Exact-equality boundary fixtures for each inequality independently.
    // (a) Vertical damping equality: `nu = 1`, `G = 1`, `quad_coeff = 8`, `N = 3` gives `9 == 1 + 8`.
    let vert_eq = ParametricContinuationGateInput {
        nu_scaled: scale,
        g_bound: scale,
        quad_coeff: 8,
        n_vert: 3,
        ..base_pcg
    };
    assert_eq!(
        check_parametric_continuation_gate(&vert_eq),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            n_vert: 4,
            ..vert_eq
        }),
        HomStatus::Ok
    );

    // (b) Radii equality with all five terms (`Y0`, `Y_eps*eps`, `Z0*r`, `Z_eps*eps*r`, `Z2*r^2`)
    // strictly positive, and Lipschitz, vertical damping, and transversality strictly satisfied:
    // `r = 8192/2^20`, `Y_eps*eps = 64/2^20`, `Z0*r = 2048/2^20`, `Z_eps*eps*r = 4/2^20`,
    // `Z2*r^2 = 64/2^20` => `Y0 = (8192 - 2180)/2^20 = 6012/2^20`.
    let y0_rad_eq = 6012u128;
    let rad_eq = ParametricContinuationGateInput {
        y0: y0_rad_eq,
        ..base_pcg
    };
    assert_eq!(
        check_parametric_continuation_gate(&rad_eq),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            y0: y0_rad_eq - 1,
            ..rad_eq
        }),
        HomStatus::Ok
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            y_eps: rad_eq.y_eps - 1,
            ..rad_eq
        }),
        HomStatus::Ok
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            z_eps: rad_eq.z_eps - 1,
            ..rad_eq
        }),
        HomStatus::Ok
    );

    // (c) Lipschitz equality with `eps > 0`, `Z_eps > 0`, and strict radii invariance
    // (`98/16384 < 128/16384 = r`), vertical damping, and transversality:
    // `Z_eps*eps = 1/2048 = 512/2^20`, `2*Z2*r = 1/2 = 524288/2^20`
    // => `Z0 = (1048576 - 524288 - 512)/2^20 = 523776/2^20`.
    let z0_lip_eq = scale / 2 - scale / 2048;
    let lip_eq = ParametricContinuationGateInput {
        z0: z0_lip_eq,
        z2: 32 * scale,
        ..base_pcg
    };
    assert_eq!(
        check_parametric_continuation_gate(&lip_eq),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            z0: z0_lip_eq - 1,
            ..lip_eq
        }),
        HomStatus::Ok
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            z_eps: lip_eq.z_eps - 1,
            ..lip_eq
        }),
        HomStatus::Ok
    );

    // (d) Transversality equality with `beta_r*r > 0`, `beta_eps*eps > 0`, and all other
    // inequalities strict: `beta0 = r + eps`.
    let tr_eq = ParametricContinuationGateInput {
        beta0: base_pcg.radius + base_pcg.eps_scaled,
        ..base_pcg
    };
    assert_eq!(
        check_parametric_continuation_gate(&tr_eq),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            beta0: base_pcg.radius + base_pcg.eps_scaled + 1,
            ..tr_eq
        }),
        HomStatus::Ok
    );
    assert_eq!(
        check_parametric_continuation_gate(&ParametricContinuationGateInput {
            beta_eps: tr_eq.beta_eps - 1,
            ..tr_eq
        }),
        HomStatus::Ok
    );
}
