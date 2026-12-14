use super::*;
use std::vec;

#[test]
fn hom_matrix_factor_dd_certifies_grazing_rotating_strain_and_e8_scale60() {
    // 1. Grazing irrational contact: M(u) = [[4, 4u], [4u, 4u^2 + 4(2u^2 - 1)^2]], deg 4.
    // Normalized controls (B_0..B_4) of (m00, m01, m11):
    //   B_0 = (4, 0, 4), B_1 = (4, 1, 4), B_2 = (4, 2, 2), B_3 = (4, 3, -2), B_4 = (4, 4, 8).
    // Convert to homogeneous controls by multiplying slice j by C(4, j) = [1, 4, 6, 4, 1].
    let mut grazing = [I256_ZERO; HOM_MAT_TOTAL];
    let b_grazing = [(4, 0, 4), (4, 1, 4), (4, 2, 2), (4, 3, -2), (4, 4, 8)];
    for (j, &(m00, m01, m11)) in b_grazing.iter().enumerate() {
        let c = hom_binom_16(4, j) as i64;
        grazing[hom_mat_entry_index_checked(2, 4, j, 0, 0).unwrap()] = i256_from_i64(c * m00);
        grazing[hom_mat_entry_index_checked(2, 4, j, 0, 1).unwrap()] = i256_from_i64(c * m01);
        grazing[hom_mat_entry_index_checked(2, 4, j, 1, 1).unwrap()] = i256_from_i64(c * m11);
    }
    // Direct DD with zero rows fails because B_3 has negative diagonal -2.
    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(1), &grazing, &[]),
        HomStatus::SignFailed
    );

    // Two exact integer factor rows:
    //   f_1(u) = (2, 2u) = (2(1-u) + 2u, 0*(1-u) + 2u), deg 1
    //   f_2(u) = (0, 2(2u^2 - 1)) = (0, -2(1-u)^2 - 4u(1-u) + 2u^2), deg 2
    let mut row1 = HOM_MAT_ZERO_ROW;
    row1.degree = 1;
    row1.weight = i256_from_i64(1);
    row1.coeffs[hom_mat_row_index_checked(2, 1, 0, 0).unwrap()] = i256_from_i64(2);
    row1.coeffs[hom_mat_row_index_checked(2, 1, 1, 0).unwrap()] = i256_from_i64(2);
    row1.coeffs[hom_mat_row_index_checked(2, 1, 1, 1).unwrap()] = i256_from_i64(2);

    let mut row2 = HOM_MAT_ZERO_ROW;
    row2.degree = 2;
    row2.weight = i256_from_i64(1);
    row2.coeffs[hom_mat_row_index_checked(2, 2, 0, 1).unwrap()] = i256_from_i64(-2);
    row2.coeffs[hom_mat_row_index_checked(2, 2, 1, 1).unwrap()] = i256_from_i64(-4);
    row2.coeffs[hom_mat_row_index_checked(2, 2, 2, 1).unwrap()] = i256_from_i64(2);

    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(1), &grazing, &[row1, row2]),
        HomStatus::Ok
    );
    // Perturbing m11 at slice 2 downward by 1 breaks exact factorization -> SignFailed.
    let mut bad_grazing = grazing;
    bad_grazing[hom_mat_entry_index_checked(2, 4, 2, 1, 1).unwrap()] = i256_from_i64(6 * 2 - 1);
    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(1), &bad_grazing, &[row1, row2]),
        HomStatus::SignFailed
    );

    // 2. Rotating eigenframe M_H(u) = [[H^2, H^2 u], [H^2 u, 1 + H^2 u^2]], H = 100_000, deg 2.
    // Homogeneous controls:
    //   j=0: (H^2, 0, 1), j=1: (2*H^2, H^2, 2), j=2: (H^2, H^2, 1 + H^2).
    let h: i128 = 100_000;
    let h2 = h * h;
    let mut rot = [I256_ZERO; HOM_MAT_TOTAL];
    rot[hom_mat_entry_index_checked(2, 2, 0, 0, 0).unwrap()] = i256_from_i128(h2);
    rot[hom_mat_entry_index_checked(2, 2, 0, 1, 1).unwrap()] = i256_from_i64(1);
    rot[hom_mat_entry_index_checked(2, 2, 1, 0, 0).unwrap()] = i256_from_i128(2 * h2);
    rot[hom_mat_entry_index_checked(2, 2, 1, 0, 1).unwrap()] = i256_from_i128(h2);
    rot[hom_mat_entry_index_checked(2, 2, 1, 1, 1).unwrap()] = i256_from_i64(2);
    rot[hom_mat_entry_index_checked(2, 2, 2, 0, 0).unwrap()] = i256_from_i128(h2);
    rot[hom_mat_entry_index_checked(2, 2, 2, 0, 1).unwrap()] = i256_from_i128(h2);
    rot[hom_mat_entry_index_checked(2, 2, 2, 1, 1).unwrap()] = i256_from_i128(1 + h2);
    // Zero rows fails DD because slice 1 has m11 = 2 < H^2.
    assert_eq!(
        check_hom_matrix_factor_dd(2, 2, i256_from_i64(1), &rot, &[]),
        HomStatus::SignFailed
    );
    // Single degree-1 row f(u) = (H, H*u) leaves residual diag(0, 1) which is DD!
    let mut rot_row = HOM_MAT_ZERO_ROW;
    rot_row.degree = 1;
    rot_row.weight = i256_from_i64(1);
    rot_row.coeffs[hom_mat_row_index_checked(2, 1, 0, 0).unwrap()] = i256_from_i128(h);
    rot_row.coeffs[hom_mat_row_index_checked(2, 1, 1, 0).unwrap()] = i256_from_i128(h);
    rot_row.coeffs[hom_mat_row_index_checked(2, 1, 1, 1).unwrap()] = i256_from_i128(h);
    assert_eq!(
        check_hom_matrix_factor_dd(2, 2, i256_from_i64(1), &rot, &[rot_row]),
        HomStatus::Ok
    );

    // 3. Odd-degree 3x3 LMI with u and (1-u) weights:
    let mut odd3 = [I256_ZERO; HOM_MAT_TOTAL];
    let s0 = [
        (0, 0, 4),
        (0, 1, 3),
        (0, 2, -3),
        (1, 1, 4),
        (1, 2, -3),
        (2, 2, 4),
    ];
    let s1 = [
        (0, 0, 4),
        (0, 1, -6),
        (0, 2, 3),
        (1, 1, 13),
        (1, 2, -6),
        (2, 2, 4),
    ];
    for &(a, b, v) in &s0 {
        odd3[hom_mat_entry_index_checked(3, 1, 0, a, b).unwrap()] = i256_from_i64(v);
    }
    for &(a, b, v) in &s1 {
        odd3[hom_mat_entry_index_checked(3, 1, 1, a, b).unwrap()] = i256_from_i64(v);
    }
    assert_eq!(
        check_hom_matrix_factor_dd(3, 1, i256_from_i64(1), &odd3, &[]),
        HomStatus::SignFailed
    );
    let mut w_u = HOM_MAT_ZERO_ROW;
    w_u.degree = 0;
    w_u.u_pow = 1;
    w_u.weight = i256_from_i64(3);
    w_u.coeffs[hom_mat_row_index_checked(3, 0, 0, 0).unwrap()] = i256_from_i64(1);
    w_u.coeffs[hom_mat_row_index_checked(3, 0, 0, 1).unwrap()] = i256_from_i64(-2);
    w_u.coeffs[hom_mat_row_index_checked(3, 0, 0, 2).unwrap()] = i256_from_i64(1);

    let mut w_1mu = HOM_MAT_ZERO_ROW;
    w_1mu.degree = 0;
    w_1mu.one_minus_u_pow = 1;
    w_1mu.weight = i256_from_i64(3);
    w_1mu.coeffs[hom_mat_row_index_checked(3, 0, 0, 0).unwrap()] = i256_from_i64(1);
    w_1mu.coeffs[hom_mat_row_index_checked(3, 0, 0, 1).unwrap()] = i256_from_i64(1);
    w_1mu.coeffs[hom_mat_row_index_checked(3, 0, 0, 2).unwrap()] = i256_from_i64(-1);

    assert_eq!(
        check_hom_matrix_factor_dd(3, 1, i256_from_i64(1), &odd3, &[w_u, w_1mu]),
        HomStatus::Ok
    );

    // 4. 8x8 E_8 Cartan-like tree matrix: hub 2 with arms of lengths 1, 2, 4.
    let mut e8 = [I256_ZERO; HOM_MAT_TOTAL];
    for i in 0..8 {
        e8[hom_mat_entry_index_checked(8, 0, 0, i, i).unwrap()] = i256_from_i64(2);
    }
    for &(a, b) in &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)] {
        e8[hom_mat_entry_index_checked(8, 0, 0, a, b).unwrap()] = i256_from_i64(-1);
    }
    // Hub node 2 has 3 neighbors, so diag 2 < 3 fails direct DD!
    assert_eq!(
        check_hom_matrix_factor_dd(8, 0, i256_from_i64(1), &e8, &[]),
        HomStatus::SignFailed
    );
    // Sequential exact pivot elimination on 60 * E_8 leaves zero residual.
    let e8_rows_exact: [(i64, [i64; 8]); 8] = [
        (30, [2, -1, 0, 0, 0, 0, 0, 0]),
        (10, [0, 3, -2, 0, 0, 0, 0, 0]),
        (30, [0, 0, -1, 0, 0, 0, 0, 2]),
        (30, [0, 0, 0, 0, 0, -1, 2, 0]),
        (10, [0, 0, 0, 0, -2, 3, 0, 0]),
        (5, [0, 0, 0, -3, 4, 0, 0, 0]),
        (3, [0, 0, -4, 5, 0, 0, 0, 0]),
        (2, [0, 0, 1, 0, 0, 0, 0, 0]),
    ];
    let mut e8_rows = [HOM_MAT_ZERO_ROW; 8];
    for (idx, &(w, vec)) in e8_rows_exact.iter().enumerate() {
        e8_rows[idx].weight = i256_from_i64(w);
        for (c, &val) in vec.iter().enumerate() {
            e8_rows[idx].coeffs[hom_mat_row_index_checked(8, 0, 0, c).unwrap()] =
                i256_from_i64(val);
        }
    }
    assert_eq!(
        check_hom_matrix_factor_dd(8, 0, i256_from_i64(60), &e8, &e8_rows),
        HomStatus::Ok
    );

    // 5. Validation, checked-indexing anti-aliasing, & width-limit refusals.
    assert_eq!(hom_mat_upper_slot_checked(0, 0, 0), None);
    assert_eq!(hom_mat_upper_slot_checked(9, 0, 0), None);
    assert_eq!(hom_mat_upper_slot_checked(2, 0, 2), None);
    assert_eq!(hom_mat_upper_slot_checked(2, usize::MAX, 0), None);
    assert_eq!(
        hom_mat_upper_slot_checked(3, 2, 0),
        hom_mat_upper_slot_checked(3, 0, 2)
    );
    assert_eq!(hom_mat_row_index_checked(8, 8, 0, 8), None);
    assert_eq!(hom_mat_row_index_checked(8, 9, 0, 0), None);
    assert_eq!(hom_mat_row_index_checked(8, 2, 3, 0), None);
    assert_eq!(hom_mat_entry_index_checked(2, 17, 0, 0, 0), None);
    assert_eq!(hom_mat_entry_index_checked(2, 4, 5, 0, 0), None);
    assert_eq!(hom_mat_entry_index_checked(2, 4, 0, 2, 0), None);
    assert_eq!(hom_mat_entry_index_checked(8, 16, usize::MAX, 0, 0), None);
    assert_eq!(
        check_hom_matrix_factor_dd(0, 0, i256_from_i64(1), &e8, &[]),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_hom_matrix_factor_dd(9, 0, i256_from_i64(1), &e8, &[]),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_hom_matrix_factor_dd(2, 17, i256_from_i64(1), &grazing, &[]),
        HomStatus::InvalidDegree
    );
    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(0), &grazing, &[]),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(-1), &grazing, &[]),
        HomStatus::InvalidScale
    );
    let mut bad_row = row2;
    bad_row.u_pow = 1; // 2*2 + 1 = 5 > 4 -> InvalidDegree
    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(1), &grazing, &[bad_row]),
        HomStatus::InvalidDegree
    );
    let mut neg_w = row1;
    neg_w.weight = i256_from_i64(-1);
    assert_eq!(
        check_hom_matrix_factor_dd(2, 4, i256_from_i64(1), &grazing, &[neg_w]),
        HomStatus::InvalidScale
    );
    // Overflow in 320-bit scale * target triggers WidthLimit cleanly.
    let huge = I256 {
        negative: false,
        limbs: [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
    };
    let mut huge_target = [I256_ZERO; HOM_MAT_TOTAL];
    huge_target[hom_mat_entry_index_checked(1, 0, 0, 0, 0).unwrap()] = huge;
    assert_eq!(
        check_hom_matrix_factor_dd(1, 0, huge, &huge_target, &[]),
        HomStatus::WidthLimit
    );
}

#[test]
fn sym_matrix_factor_dd_deg0_streams_dim_131_200_and_enforces_contracts() {
    // Keep HOM_MAT_MAX_DIM = 8 unchanged for polynomial matrices while supporting dim <= 200 here.
    assert_eq!(HOM_MAT_MAX_DIM, 8);
    assert_eq!(SYM_DD_MAX_DIM, 200);
    assert_eq!(SYM_DD_MAX_RANK, 200);

    // Checked index helpers validate bounds and symmetry.
    assert_eq!(sym_dd_upper_slot_checked(0, 0, 0), None);
    assert_eq!(sym_dd_upper_slot_checked(SYM_DD_MAX_DIM + 1, 0, 0), None);
    assert_eq!(sym_dd_upper_slot_checked(4, 4, 0), None);
    assert_eq!(
        sym_dd_upper_slot_checked(4, 1, 3),
        sym_dd_upper_slot_checked(4, 3, 1)
    );
    assert_eq!(sym_dd_upper_slot_checked(4, 1, 3), Some(7));
    assert_eq!(sym_dd_factor_index_checked(4, 2, 1, 3), Some(7));
    assert_eq!(sym_dd_factor_index_checked(4, 2, 2, 0), None);

    for dim in [1_usize, 9, 131, 200] {
        let tri = dim * (dim + 1) / 2;
        let mut upper = vec![I256_ZERO; tri];
        for i in 0..dim {
            upper[sym_dd_upper_slot_checked(dim, i, i).unwrap()] = i256_from_i64(5);
            if i + 1 < dim {
                upper[sym_dd_upper_slot_checked(dim, i, i + 1).unwrap()] = i256_from_i64(1);
            }
        }
        if dim == 1 {
            // Direct DD (`rank == 0`) with exact zero-slack margin `10` at scale `2`.
            assert_eq!(
                check_sym_matrix_factor_dd_deg0(
                    1,
                    0,
                    true,
                    i256_from_i64(2),
                    &upper,
                    &[],
                    &[],
                    &[i256_from_i64(10)],
                ),
                HomStatus::Ok
            );
            assert_eq!(
                check_sym_matrix_factor_dd_deg0(
                    1,
                    0,
                    true,
                    i256_from_i64(2),
                    &upper,
                    &[],
                    &[],
                    &[i256_from_i64(11)],
                ),
                HomStatus::SignFailed
            );
            continue;
        }
        // Rank-1 factor `V = [1, -1, 0, ..., 0]`, weight `1`, scale `2`:
        // row 0: diag = 9, off_sum = 3, exact slack at margin[0] = 6;
        // row 1: diag = 9, off_sum = 5, exact slack at margin[1] = 4;
        // rows >= 2: diag = 10, off_sum <= 4, margin = 5.
        let mut factor_rows = vec![I256_ZERO; dim];
        factor_rows[sym_dd_factor_index_checked(dim, 1, 0, 0).unwrap()] = i256_from_i64(1);
        factor_rows[sym_dd_factor_index_checked(dim, 1, 0, 1).unwrap()] = i256_from_i64(-1);
        let weights = [i256_from_i64(1)];
        let mut margins = vec![i256_from_i64(5); dim];
        margins[0] = i256_from_i64(6);
        margins[1] = i256_from_i64(4);
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &upper,
                &factor_rows,
                &weights,
                &margins,
            ),
            HomStatus::Ok
        );
        // Raising margin[0] by 1 fails due to off-diagonal factor contribution.
        let mut tight_fail = margins.clone();
        tight_fail[0] = i256_from_i64(7);
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &upper,
                &factor_rows,
                &weights,
                &tight_fail,
            ),
            HomStatus::SignFailed
        );
        // Negative off-diagonal residual fails via absolute-value off-diagonal sum.
        let mut neg_off = upper.clone();
        neg_off[sym_dd_upper_slot_checked(dim, 0, 1).unwrap()] = i256_from_i64(-6);
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &neg_off,
                &factor_rows,
                &weights,
                &margins,
            ),
            HomStatus::SignFailed
        );
        // Zero weight is permitted (`w_k >= 0`) and zero margin is permitted only when `!require_strict`.
        let mut zero_margins = margins.clone();
        zero_margins[0] = I256_ZERO;
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &upper,
                &factor_rows,
                &[I256_ZERO],
                &zero_margins,
            ),
            HomStatus::InvalidScale
        );
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                false,
                i256_from_i64(2),
                &upper,
                &factor_rows,
                &[I256_ZERO],
                &zero_margins,
            ),
            HomStatus::Ok
        );
    }

    // Reject caps, non-canonical zero, negative scale/weight, and width overflow.
    let neg_zero = I256 {
        negative: true,
        limbs: [0, 0, 0, 0],
    };
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(0, 0, false, i256_from_i64(1), &[], &[], &[], &[]),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            SYM_DD_MAX_DIM + 1,
            0,
            false,
            i256_from_i64(1),
            &[],
            &[],
            &[],
            &[],
        ),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            1,
            0,
            false,
            neg_zero,
            &[i256_from_i64(1)],
            &[],
            &[],
            &[I256_ZERO],
        ),
        HomStatus::InvalidWord
    );
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            1,
            0,
            false,
            i256_from_i64(1),
            &[neg_zero],
            &[],
            &[],
            &[I256_ZERO],
        ),
        HomStatus::InvalidWord
    );
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            1,
            1,
            false,
            i256_from_i64(1),
            &[i256_from_i64(1)],
            &[i256_from_i64(1)],
            &[i256_from_i64(-1)],
            &[I256_ZERO],
        ),
        HomStatus::InvalidScale
    );
    let big = I256 {
        negative: false,
        limbs: [0, 0, 0, 1u64 << 63],
    };
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(1, 0, false, big, &[big], &[], &[], &[I256_ZERO],),
        HomStatus::WidthLimit
    );
    // Zero-weight factor with square `2^320` exceeding `I320` is skipped after canonical check.
    let pow2_160 = I256 {
        negative: false,
        limbs: [0, 0, 1u64 << 32, 0],
    };
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            1,
            1,
            true,
            i256_from_i64(1),
            &[i256_from_i64(1)],
            &[pow2_160],
            &[I256_ZERO],
            &[i256_from_i64(1)],
        ),
        HomStatus::Ok
    );
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            1,
            1,
            true,
            i256_from_i64(1),
            &[i256_from_i64(1)],
            &[pow2_160],
            &[i256_from_i64(1)],
            &[i256_from_i64(1)],
        ),
        HomStatus::WidthLimit
    );
    let neg_zero = I256 {
        negative: true,
        limbs: [0; 4],
    };
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            1,
            1,
            true,
            i256_from_i64(1),
            &[i256_from_i64(1)],
            &[neg_zero],
            &[I256_ZERO],
            &[i256_from_i64(1)],
        ),
        HomStatus::InvalidWord
    );
    // Rank-2 accumulation: factor 0 alone leaves `R` strictly DD (`Ok`), while factor 1 flips to `SignFailed`.
    let m2_upper = [i256_from_i64(10), i256_from_i64(2), i256_from_i64(10)];
    let f2_rows = [
        i256_from_i64(2),
        i256_from_i64(1),
        i256_from_i64(2),
        i256_from_i64(0),
    ];
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            2,
            1,
            true,
            i256_from_i64(1),
            &m2_upper,
            &f2_rows[..2],
            &[i256_from_i64(1)],
            &[i256_from_i64(3), i256_from_i64(3)],
        ),
        HomStatus::Ok
    );
    assert_eq!(
        check_sym_matrix_factor_dd_deg0(
            2,
            2,
            true,
            i256_from_i64(1),
            &m2_upper,
            &f2_rows,
            &[i256_from_i64(1), i256_from_i64(1)],
            &[i256_from_i64(3), i256_from_i64(3)],
        ),
        HomStatus::SignFailed
    );
}
