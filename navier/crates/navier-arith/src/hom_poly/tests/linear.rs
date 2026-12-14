use super::*;

#[test]
fn hom_wronskian_and_b2_star_contract_enforce_degree32_cap() {
    // Near-pole scalar B2* test: D(u) = (1 - u) + 257 u = 1 + 256 u (degree 1, D > 0),
    // N(u) = 2 (degree 0), M(u) = 4 (degree 0), A(u) = -4 (degree 0).
    // Exact Wronskian: W(A, D) = A' D - A D' = 0 - (-4)(256) = +1024;
    // W(M, D) = 0 - 4(256) = -1024.
    let d = poly_from_i64(&[1, 257]);
    let a = poly_from_i64(&[-4]);
    let m = poly_from_i64(&[4]);
    assert_eq!(hom_controls_positive(&d), HomStatus::Ok);

    let w_ad = hom_wronskian(&a, &d);
    assert_eq!(w_ad.status, HomStatus::Ok);
    assert_eq!(
        hom_equal(&w_ad.poly, &poly_from_i64(&[1024])),
        HomStatus::Ok
    );

    let w_md = hom_wronskian(&m, &d);
    assert_eq!(w_md.status, HomStatus::Ok);
    assert_eq!(
        hom_equal(&w_md.poly, &poly_from_i64(&[-1024])),
        HomStatus::Ok
    );

    // Degree-33 pre-cancellation Wronskian (deg A = 17, deg D = 17 => 17 + 17 - 1 = 33 > 32)
    // must be rejected BEFORE multiplication.
    let mut a17 = HOM_POLY_ZERO;
    a17.degree = 17;
    a17.coeffs[0] = i256_from_i64(1);
    let mut d17 = HOM_POLY_ZERO;
    d17.degree = 17;
    d17.coeffs[0] = i256_from_i64(1);
    assert_eq!(hom_wronskian(&a17, &d17).status, HomStatus::InvalidDegree);

    // Exact-fit boundary (deg A = 16, deg D = 17 => 16 + 17 - 1 = 32) succeeds.
    let mut a16 = HOM_POLY_ZERO;
    a16.degree = 16;
    a16.coeffs[0] = i256_from_i64(1);
    assert_eq!(hom_wronskian(&a16, &d17).status, HomStatus::Ok);
}

#[test]
fn hom_add_aligned_and_content_reduction_enforce_exact_identities() {
    let p = poly_from_i64(&[3, -6, 9]);
    let red = poly_from_i64(&[1, -2, 3]);
    assert_eq!(
        check_content_reduction(&p, [12, 0, 0, 0], &red, [4, 0, 0, 0], [3, 0, 0, 0]),
        HomStatus::Ok
    );
    // Wrong scale factor or tampered sign fails.
    assert_eq!(
        check_content_reduction(&p, [13, 0, 0, 0], &red, [4, 0, 0, 0], [3, 0, 0, 0]),
        HomStatus::EqualityFailed
    );
    assert_eq!(
        check_content_reduction(&p, [12, 0, 0, 0], &red, [4, 0, 0, 0], [0, 0, 0, 0]),
        HomStatus::InvalidScale
    );

    // Aligned linear combination: 2 * [1, 2] + (-3) * [1] = [2, 4] + [-3, -3] = [-1, 1].
    let sum = hom_add_aligned(
        &poly_from_i64(&[1, 2]),
        i256_from_i64(2),
        &poly_from_i64(&[1]),
        i256_from_i64(-3),
    );
    assert_eq!(sum.status, HomStatus::Ok);
    assert_eq!(
        hom_equal(&sum.poly, &poly_from_i64(&[-1, 1])),
        HomStatus::Ok
    );

    // Cancellation-masked I320 overflow: |2^319| + |2^319| == 2^320 overflows majorant even though sum == 0.
    let big = I256 {
        negative: false,
        limbs: [0, 0, 0, 1u64 << 63], // 2^255
    };
    let scale_pos = I256 {
        negative: false,
        limbs: [1u64 << 63, 0, 0, 0], // 2^63 -> product = 2^318; use 2^64 -> product = 2^319
    };
    let scale_2_64_pos = I256 {
        negative: false,
        limbs: [0, 1, 0, 0], // 2^64 -> product = 2^319
    };
    let scale_2_64_neg = I256 {
        negative: true,
        limbs: [0, 1, 0, 0], // -2^64 -> product = -2^319
    };
    let mut p_big = HOM_POLY_ZERO;
    p_big.degree = 0;
    p_big.coeffs[0] = big;
    assert_eq!(
        hom_add_aligned(&p_big, scale_pos, &p_big, i256_neg(scale_pos)).status,
        HomStatus::Ok
    );
    assert_eq!(
        hom_add_aligned(&p_big, scale_2_64_pos, &p_big, scale_2_64_neg).status,
        HomStatus::WidthLimit
    );
}

#[test]
fn fraction_reduction_endpoint_match_and_dyadic_aligned_add() {
    // 1. Scalar fraction reduction (zero GCD multiply-back):
    // (-45045 * 7) / (45045 * 11) == -7 / 11 with factor_g = 45045.
    let g = [45_045u64, 0, 0, 0];
    let raw_num = i256_from_i64(-7 * 45_045);
    let raw_den = [11 * 45_045, 0, 0, 0];
    let red_num = i256_from_i64(-7);
    let red_den = [11, 0, 0, 0];
    assert_eq!(
        check_fraction_reduction(raw_num, raw_den, red_num, red_den, g),
        HomStatus::Ok
    );
    // Zero numerator with valid denominator reduction passes; sign flip fails.
    assert_eq!(
        check_fraction_reduction(I256_ZERO, raw_den, I256_ZERO, red_den, g),
        HomStatus::Ok
    );
    assert_eq!(
        check_fraction_reduction(raw_num, raw_den, i256_from_i64(7), red_den, g),
        HomStatus::EqualityFailed
    );
    assert_eq!(
        check_fraction_reduction(raw_num, [0; 4], red_num, red_den, g),
        HomStatus::InvalidScale
    );

    // 2. Cross-piece projective-gauge trace match D_{j+1}(0) M_j(1) == D_j(1) M_{j+1}(0):
    // (-3 * 2^50) / (4 * 2^50) == (-15 * 2^48) / (20 * 2^48) without global cross-piece LCM.
    let left_num = i256_from_i128(-3i128 << 50);
    let left_den = [4u64 << 50, 0, 0, 0];
    let right_num = i256_from_i128(-15i128 << 48);
    let right_den = [20u64 << 48, 0, 0, 0];
    assert_eq!(
        check_hom_endpoint_match(left_num, left_den, right_num, right_den),
        HomStatus::Ok
    );
    assert_eq!(
        check_hom_endpoint_match(left_num, left_den, i256_from_i128(15i128 << 48), right_den),
        HomStatus::EqualityFailed
    );
    assert_eq!(
        check_hom_endpoint_match(left_num, [0; 4], right_num, right_den),
        HomStatus::InvalidScale
    );

    // 3. Dyadic shift-aligned linear combination 2^3 * (1 - u + 2 u) - 2^1 * (3) = [2, 10]:
    let a = poly_from_i64(&[1, 2]);
    let b = poly_from_i64(&[3]);
    let res = hom_add_dyadic_aligned(&a, 3, &b, 1, true);
    assert_eq!(res.status, HomStatus::Ok);
    assert_eq!(res.poly.degree, 1);
    assert_eq!(res.poly.coeffs[0], i256_from_i64(2));
    assert_eq!(res.poly.coeffs[1], i256_from_i64(10));

    // Pre-cancellation I320 majorant guard: 2^64 * (2^255) - 2^64 * (2^255) = 0,
    // yet |pa| + |pb| = 2^320 overflows I320 and must refuse with WidthLimit.
    let mut big = HOM_POLY_ZERO;
    big.degree = 0;
    big.coeffs[0] = I256 {
        negative: false,
        limbs: [0, 0, 0, 1u64 << 63],
    };
    assert_eq!(
        hom_add_dyadic_aligned(&big, 64, &big, 64, true).status,
        HomStatus::WidthLimit
    );

    // Elevated cancellation regression: A = 2^255; degree-0 [A] minus degree-2 [A, 2A - 1, A]
    // elevates [A] to [A, 2A, A] in I320 (2A overflows I256!), then cancels to [0, 1, 0].
    let two_a_minus_one = I256 {
        negative: false,
        limbs: [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
    };
    let mut p_deg2 = HOM_POLY_ZERO;
    p_deg2.degree = 2;
    p_deg2.coeffs[0] = big.coeffs[0];
    p_deg2.coeffs[1] = two_a_minus_one;
    p_deg2.coeffs[2] = big.coeffs[0];

    let expected = poly_from_i64(&[0, 1, 0]);
    let res_aligned = hom_add_aligned(&big, i256_from_i64(1), &p_deg2, i256_from_i64(-1));
    assert_eq!(res_aligned.status, HomStatus::Ok);
    assert_eq!(hom_equal(&res_aligned.poly, &expected), HomStatus::Ok);

    let res_dyadic = hom_add_dyadic_aligned(&big, 0, &p_deg2, 0, true);
    assert_eq!(res_dyadic.status, HomStatus::Ok);
    assert_eq!(hom_equal(&res_dyadic.poly, &expected), HomStatus::Ok);
}

#[test]
fn hom_wronskian_degree_zero_operand_skips_unnecessary_elevation() {
    // f = 1 (deg 0), g deg 2 with homogeneous controls [-2^254, 0, 2^254].
    // Exact derivative g' has deg 1 controls [2^255, 2^255]; W(f, g) = -g' has
    // deg 1 controls [-2^255, -2^255], both representable in I256 without WidthLimit.
    let pow2_254 = I256 {
        negative: false,
        limbs: [0, 0, 0, 1u64 << 62],
    };
    let neg_pow2_254 = I256 {
        negative: true,
        limbs: [0, 0, 0, 1u64 << 62],
    };
    let neg_pow2_255 = I256 {
        negative: true,
        limbs: [0, 0, 0, 1u64 << 63],
    };
    let pos_pow2_255 = I256 {
        negative: false,
        limbs: [0, 0, 0, 1u64 << 63],
    };
    let mut f = HOM_POLY_ZERO;
    f.degree = 0;
    f.coeffs[0] = i256_from_i64(1);

    let mut g = HOM_POLY_ZERO;
    g.degree = 2;
    g.coeffs[0] = neg_pow2_254;
    g.coeffs[1] = I256_ZERO;
    g.coeffs[2] = pow2_254;

    let w_fg = hom_wronskian(&f, &g);
    assert_eq!(w_fg.status, HomStatus::Ok);
    assert_eq!(w_fg.poly.degree, 1);
    assert_eq!(w_fg.poly.coeffs[0], neg_pow2_255);
    assert_eq!(w_fg.poly.coeffs[1], neg_pow2_255);

    // Symmetric case: W(g, f) = +g' has deg 1 controls [+2^255, +2^255].
    let w_gf = hom_wronskian(&g, &f);
    assert_eq!(w_gf.status, HomStatus::Ok);
    assert_eq!(w_gf.poly.degree, 1);
    assert_eq!(w_gf.poly.coeffs[0], pos_pow2_255);
    assert_eq!(w_gf.poly.coeffs[1], pos_pow2_255);
}

#[test]
fn hom_deriv_and_wronskian_cancel_in_wide_accumulator_before_narrowing() {
    // 1. Derivative cancellation: A = 2^254, controls [A, 2A, 2A, A] (deg 3).
    //    Middle coefficient is 2*(2A) - 2*(2A) = 2^256 - 2^256 = 0, exact derivative [-A, 0, A].
    let a = I256 {
        negative: false,
        limbs: [0, 0, 0, 1u64 << 62],
    };
    let neg_a = I256 {
        negative: true,
        limbs: [0, 0, 0, 1u64 << 62],
    };
    let two_a = I256 {
        negative: false,
        limbs: [0, 0, 0, 1u64 << 63],
    };
    let mut p = HOM_POLY_ZERO;
    p.degree = 3;
    p.coeffs[0] = a;
    p.coeffs[1] = two_a;
    p.coeffs[2] = two_a;
    p.coeffs[3] = a;
    let dp = hom_deriv(&p);
    assert_eq!(dp.status, HomStatus::Ok);
    assert_eq!(dp.poly.degree, 2);
    assert_eq!(dp.poly.coeffs[0], neg_a);
    assert_eq!(dp.poly.coeffs[1], I256_ZERO);
    assert_eq!(dp.poly.coeffs[2], a);

    // 2. Wronskian cancellation: A = 2^128, f = [A, 2A + 1], g = [A + 1, 2A + 3].
    //    Each convolution exceeds 2^256 - 1 (2A^2 = 2^257), yet W(f, g) = [1, 1] fits in I256.
    let a128 = I256 {
        negative: false,
        limbs: [0, 0, 1, 0],
    };
    let a128_p1 = I256 {
        negative: false,
        limbs: [1, 0, 1, 0],
    };
    let two_a128_p1 = I256 {
        negative: false,
        limbs: [1, 0, 2, 0],
    };
    let two_a128_p3 = I256 {
        negative: false,
        limbs: [3, 0, 2, 0],
    };
    let mut f = HOM_POLY_ZERO;
    f.degree = 1;
    f.coeffs[0] = a128;
    f.coeffs[1] = two_a128_p1;
    let mut g = HOM_POLY_ZERO;
    g.degree = 1;
    g.coeffs[0] = a128_p1;
    g.coeffs[1] = two_a128_p3;

    let w = hom_wronskian(&f, &g);
    assert_eq!(w.status, HomStatus::Ok);
    assert_eq!(w.poly.degree, 1);
    assert_eq!(w.poly.coeffs[0], i256_from_i64(1));
    assert_eq!(w.poly.coeffs[1], i256_from_i64(1));

    // 3. Wronskian with wide derivatives exceeding I256 before cancellation:
    //    A = 2^255, f = [A, 0, A + 1], g = [1, 0, 1] -> f' = [-2^256, 2^256 + 2] exceeds I256,
    //    yet W(f, g) = deg-3 [0, 2, 2, 0] cancels in I320 and narrows cleanly!
    let a255 = I256 {
        negative: false,
        limbs: [0, 0, 0, 1u64 << 63],
    };
    let a255_p1 = I256 {
        negative: false,
        limbs: [1, 0, 0, 1u64 << 63],
    };
    let mut f_wide = HOM_POLY_ZERO;
    f_wide.degree = 2;
    f_wide.coeffs[0] = a255;
    f_wide.coeffs[1] = I256_ZERO;
    f_wide.coeffs[2] = a255_p1;
    let mut g_pos = HOM_POLY_ZERO;
    g_pos.degree = 2;
    g_pos.coeffs[0] = i256_from_i64(1);
    g_pos.coeffs[1] = I256_ZERO;
    g_pos.coeffs[2] = i256_from_i64(1);

    let w_wide = hom_wronskian(&f_wide, &g_pos);
    assert_eq!(w_wide.status, HomStatus::Ok);
    assert_eq!(w_wide.poly.degree, 3);
    assert_eq!(w_wide.poly.coeffs[0], I256_ZERO);
    assert_eq!(w_wide.poly.coeffs[1], i256_from_i64(2));
    assert_eq!(w_wide.poly.coeffs[2], i256_from_i64(2));
    assert_eq!(w_wide.poly.coeffs[3], I256_ZERO);

    // Degree-0 zero operand against wide-derivative f_wide also cancels cleanly to zero.
    let w_zero = hom_wronskian(&HOM_POLY_ZERO, &f_wide);
    assert_eq!(w_zero.status, HomStatus::Ok);
    assert_eq!(w_zero.poly.degree, 1);
    assert_eq!(w_zero.poly.coeffs[0], I256_ZERO);
    assert_eq!(w_zero.poly.coeffs[1], I256_ZERO);

    // 320-bit intermediate product boundary: A = 2^160, f = [A, 2A + 1], g = [A + 1, 2A + 3].
    // Exact W(f, g) = [1, 1], yet intermediate product (A + 1) * (2A + 1) > 2^320 fails closed
    // with WidthLimit under the documented 320-bit intermediate-product contract.
    let a160 = I256 {
        negative: false,
        limbs: [0, 0, 1u64 << 32, 0],
    };
    let a160_p1 = I256 {
        negative: false,
        limbs: [1, 0, 1u64 << 32, 0],
    };
    let two_a160_p1 = I256 {
        negative: false,
        limbs: [1, 0, 1u64 << 33, 0],
    };
    let two_a160_p3 = I256 {
        negative: false,
        limbs: [3, 0, 1u64 << 33, 0],
    };
    let mut f160 = HOM_POLY_ZERO;
    f160.degree = 1;
    f160.coeffs[0] = a160;
    f160.coeffs[1] = two_a160_p1;
    let mut g160 = HOM_POLY_ZERO;
    g160.degree = 1;
    g160.coeffs[0] = a160_p1;
    g160.coeffs[1] = two_a160_p3;
    assert_eq!(hom_wronskian(&f160, &g160).status, HomStatus::WidthLimit);

    // Non-unit common denominator D = 4: price y = 1/2 (2/4), radius = 1/2 (2/4),
    // no mode terms, tolerance 1/4 = 4/16 -> tol_scaled uses product denominator D^2 = 16.
    assert_eq!(
        check_dual_price_bound(
            [2, 0, 0, 0],
            [0, 0, 0, 0],
            [2, 0, 0, 0],
            &[],
            &[],
            u512_from_u64(4)
        ),
        HomStatus::Ok
    );
    assert_eq!(
        check_dual_price_bound(
            [2, 0, 0, 0],
            [0, 0, 0, 0],
            [2, 0, 0, 0],
            &[],
            &[],
            u512_from_u64(3)
        ),
        HomStatus::BracketFailed
    );

    // Matrix row-count resource cap boundary: HOM_MAT_MAX_ROWS accepted, +1 refused.
    let mut diag_target = [I256_ZERO; HOM_MAT_TOTAL];
    diag_target[hom_mat_entry_index_checked(1, 0, 0, 0, 0).unwrap()] =
        i256_from_i64(HOM_MAT_MAX_ROWS as i64);
    let mut unit_row = HOM_MAT_ZERO_ROW;
    unit_row.weight = i256_from_i64(1);
    unit_row.coeffs[hom_mat_row_index_checked(1, 0, 0, 0).unwrap()] = i256_from_i64(1);
    let max_rows = [unit_row; HOM_MAT_MAX_ROWS];
    assert_eq!(
        check_hom_matrix_factor_dd(1, 0, i256_from_i64(1), &diag_target, &max_rows),
        HomStatus::Ok
    );
    let too_many_rows = [unit_row; HOM_MAT_MAX_ROWS + 1];
    assert_eq!(
        check_hom_matrix_factor_dd(1, 0, i256_from_i64(1), &diag_target, &too_many_rows),
        HomStatus::InvalidScale
    );
}
