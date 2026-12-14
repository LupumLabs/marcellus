//! Exact arithmetic and kernel-replay companions for `SpaceTimeWienerAndGeneralSchurHypotheses.lean`.

use navier_arith::hom_poly::{HomStatus, check_radii_polynomial_contraction};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::Signed;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn mat_mul_2x2(a: &[[BigRational; 2]; 2], b: &[[BigRational; 2]; 2]) -> [[BigRational; 2]; 2] {
    [
        [
            &a[0][0] * &b[0][0] + &a[0][1] * &b[1][0],
            &a[0][0] * &b[0][1] + &a[0][1] * &b[1][1],
        ],
        [
            &a[1][0] * &b[0][0] + &a[1][1] * &b[1][0],
            &a[1][0] * &b[0][1] + &a[1][1] * &b[1][1],
        ],
    ]
}

fn mat_add_2x2(a: &[[BigRational; 2]; 2], b: &[[BigRational; 2]; 2]) -> [[BigRational; 2]; 2] {
    [
        [&a[0][0] + &b[0][0], &a[0][1] + &b[0][1]],
        [&a[1][0] + &b[1][0], &a[1][1] + &b[1][1]],
    ]
}

fn mat_sub_2x2(a: &[[BigRational; 2]; 2], b: &[[BigRational; 2]; 2]) -> [[BigRational; 2]; 2] {
    [
        [&a[0][0] - &b[0][0], &a[0][1] - &b[0][1]],
        [&a[1][0] - &b[1][0], &a[1][1] - &b[1][1]],
    ]
}

fn mat_neg_2x2(a: &[[BigRational; 2]; 2]) -> [[BigRational; 2]; 2] {
    [
        [-a[0][0].clone(), -a[0][1].clone()],
        [-a[1][0].clone(), -a[1][1].clone()],
    ]
}

#[test]
fn generalized_noncommutative_block_ldu_schur_and_full_2x2_psd() {
    let id = [[rat(1, 1), rat(0, 1)], [rat(0, 1), rat(1, 1)]];
    // Non-commuting 2x2 blocks `B, C, E, D, F, Q` with strictly nonzero `E_D = I - Q * D != 0`!
    let b = [[rat(3, 1), rat(1, 2)], [rat(-1, 3), rat(2, 1)]];
    let c = [[rat(1, 4), rat(-1, 5)], [rat(2, 7), rat(1, 3)]];
    let e = [[rat(-1, 6), rat(1, 2)], [rat(1, 5), rat(-1, 4)]];
    let d = [[rat(4, 1), rat(1, 2)], [rat(-1, 4), rat(5, 1)]];
    // Approximate shell inverse `Q` inverts only the diagonal of `D`, leaving `E_D != 0`.
    let q = [[rat(1, 4), rat(0, 1)], [rat(0, 1), rat(1, 5)]];
    let sq = mat_sub_2x2(&b, &mat_mul_2x2(&mat_mul_2x2(&c, &q), &e));
    let f = [[rat(1, 3), rat(-1, 12)], [rat(1, 18), rat(1, 2)]];

    let ef = mat_sub_2x2(&id, &mat_mul_2x2(&f, &sq));
    let ed = mat_sub_2x2(&id, &mat_mul_2x2(&q, &d));
    assert_ne!(ed, [[rat(0, 1), rat(0, 1)], [rat(0, 1), rat(0, 1)]]);

    let a11 = f.clone();
    let a12 = mat_neg_2x2(&mat_mul_2x2(&mat_mul_2x2(&f, &c), &q));
    let a21 = mat_neg_2x2(&mat_mul_2x2(&mat_mul_2x2(&q, &e), &f));
    let a22 = mat_add_2x2(
        &q,
        &mat_mul_2x2(&mat_mul_2x2(&mat_mul_2x2(&mat_mul_2x2(&q, &e), &f), &c), &q),
    );

    // Exact 4-block defect `I - A * J` matches `[[E_F, -F*C*E_D], [-Q*E*E_F, (I + Q*E*F*C)*E_D]]`.
    let d11 = mat_sub_2x2(
        &id,
        &mat_add_2x2(&mat_mul_2x2(&a11, &b), &mat_mul_2x2(&a12, &e)),
    );
    let d12 = mat_neg_2x2(&mat_add_2x2(&mat_mul_2x2(&a11, &c), &mat_mul_2x2(&a12, &d)));
    let d21 = mat_neg_2x2(&mat_add_2x2(&mat_mul_2x2(&a21, &b), &mat_mul_2x2(&a22, &e)));
    let d22 = mat_sub_2x2(
        &id,
        &mat_add_2x2(&mat_mul_2x2(&a21, &c), &mat_mul_2x2(&a22, &d)),
    );

    assert_eq!(d11, ef);
    assert_eq!(d12, mat_neg_2x2(&mat_mul_2x2(&mat_mul_2x2(&f, &c), &ed)));
    assert_eq!(d21, mat_neg_2x2(&mat_mul_2x2(&mat_mul_2x2(&q, &e), &ef)));
    let qefc = mat_mul_2x2(&mat_mul_2x2(&mat_mul_2x2(&q, &e), &f), &c);
    assert_eq!(d22, mat_mul_2x2(&mat_add_2x2(&id, &qefc), &ed));

    // Exact block-shear factorization `A = [[I, 0], [-Q*E, I]] * [[F, 0], [0, Q]] * [[I, -C*Q], [0, I]]`.
    let zero = [[rat(0, 1), rat(0, 1)], [rat(0, 1), rat(0, 1)]];
    let neg_qe = mat_neg_2x2(&mat_mul_2x2(&q, &e));
    let neg_cq = mat_neg_2x2(&mat_mul_2x2(&c, &q));
    assert_eq!(a11, mat_mul_2x2(&mat_mul_2x2(&id, &f), &id));
    assert_eq!(a12, mat_mul_2x2(&mat_mul_2x2(&id, &f), &neg_cq));
    assert_eq!(
        a21,
        mat_add_2x2(
            &mat_mul_2x2(&mat_mul_2x2(&neg_qe, &f), &id),
            &mat_mul_2x2(&mat_mul_2x2(&id, &q), &zero)
        )
    );
    assert_eq!(
        a22,
        mat_add_2x2(
            &mat_mul_2x2(&mat_mul_2x2(&neg_qe, &f), &neg_cq),
            &mat_mul_2x2(&mat_mul_2x2(&id, &q), &id)
        )
    );

    // Full 4-entry 2x2 PSD test vs incomplete 2-condition gate on `M = diag(1, 2), z = 1`.
    let check_psd_full = |m11: &BigRational,
                          m12: &BigRational,
                          m21: &BigRational,
                          m22: &BigRational,
                          z: &BigRational|
     -> bool {
        let z2 = z * z;
        let q11 = &z2 - (m11 * m11 + m21 * m21);
        let q22 = &z2 - (m12 * m12 + m22 * m22);
        let q12 = m11 * m12 + m21 * m22;
        q11 >= rat(0, 1) && q22 >= rat(0, 1) && &q12 * &q12 <= &q11 * &q22
    };
    let check_psd_incomplete = |m11: &BigRational,
                                m12: &BigRational,
                                m21: &BigRational,
                                m22: &BigRational,
                                z: &BigRational|
     -> bool {
        let z2 = z * z;
        let q11 = &z2 - (m11 * m11 + m21 * m21);
        let q22 = &z2 - (m12 * m12 + m22 * m22);
        let q12 = m11 * m12 + m21 * m22;
        q11 >= rat(0, 1) && &q12 * &q12 <= &q11 * &q22
    };
    assert!(check_psd_full(
        &rat(1, 2),
        &rat(1, 5),
        &rat(1, 4),
        &rat(1, 3),
        &rat(3, 4)
    ));
    assert!(!check_psd_full(
        &rat(1, 1),
        &rat(0, 1),
        &rat(0, 1),
        &rat(2, 1),
        &rat(1, 1)
    ));
    // Incomplete gate falsely accepts `M = diag(1, 2), z = 1` despite `||M (0, 1)||_2^2 = 4 > 1`.
    assert!(check_psd_incomplete(
        &rat(1, 1),
        &rat(0, 1),
        &rat(0, 1),
        &rat(2, 1),
        &rat(1, 1)
    ));
    let mv_sq = rat(2, 1) * rat(2, 1);
    let z2_v_sq = rat(1, 1) * rat(1, 1);
    assert!(mv_sq > z2_v_sq);

    // Unequal rectangular active/tail split (`dim_F = 1`, `dim_T = 2`) with nonzero shell defect
    // `E_D = I_2 - Q * D != 0`: verifies all four rectangular defect identities on `R^1 x R^2`.
    let b1 = rat(3, 1);
    let c12 = [rat(1, 4), rat(-1, 5)]; // 1 x 2
    let e21 = [rat(-1, 6), rat(1, 2)]; // 2 x 1
    let d22 = [[rat(4, 1), rat(1, 2)], [rat(-1, 4), rat(5, 1)]]; // 2 x 2
    let q22 = [[rat(1, 4), rat(0, 1)], [rat(0, 1), rat(1, 5)]]; // diagonal approx inverse
    let ed22 = mat_sub_2x2(&id, &mat_mul_2x2(&q22, &d22));
    assert_ne!(ed22, zero);
    let qe21 = [
        &q22[0][0] * &e21[0] + &q22[0][1] * &e21[1],
        &q22[1][0] * &e21[0] + &q22[1][1] * &e21[1],
    ];
    let sq1 = &b1 - (&c12[0] * &qe21[0] + &c12[1] * &qe21[1]);
    let f1 = rat(1, 3);
    let ef1 = rat(1, 1) - &f1 * &sq1;
    let fc12 = [&f1 * &c12[0], &f1 * &c12[1]];
    let a12_r = [
        -(&fc12[0] * &q22[0][0] + &fc12[1] * &q22[1][0]),
        -(&fc12[0] * &q22[0][1] + &fc12[1] * &q22[1][1]),
    ];
    let a21_r = [-(&qe21[0] * &f1), -(&qe21[1] * &f1)];
    let mut a22_r = q22.clone();
    for i in 0..2 {
        for j in 0..2 {
            a22_r[i][j] += -&a21_r[i] * (-&a12_r[j] / &f1);
        }
    }
    // Check `(1,1)` = `E_F`, `(1,2)` = `-F*C*E_D`, `(2,1)` = `-Q*E*E_F`, `(2,2)` = `(I + Q*E*F*C)*E_D`.
    assert_eq!(
        rat(1, 1) - (&f1 * &b1 + &a12_r[0] * &e21[0] + &a12_r[1] * &e21[1]),
        ef1
    );
    for j in 0..2 {
        let lhs_12 = -(&f1 * &c12[j] + &a12_r[0] * &d22[0][j] + &a12_r[1] * &d22[1][j]);
        let rhs_12 = -(&fc12[0] * &ed22[0][j] + &fc12[1] * &ed22[1][j]);
        assert_eq!(lhs_12, rhs_12);
    }
    for i in 0..2 {
        let lhs_21 = -(&a21_r[i] * &b1 + &a22_r[i][0] * &e21[0] + &a22_r[i][1] * &e21[1]);
        let rhs_21 = -&qe21[i] * &ef1;
        assert_eq!(lhs_21, rhs_21);
    }
    for i in 0..2 {
        for j in 0..2 {
            let lhs_22 = (if i == j { rat(1, 1) } else { rat(0, 1) })
                - (&a21_r[i] * &c12[j] + &a22_r[i][0] * &d22[0][j] + &a22_r[i][1] * &d22[1][j]);
            let rhs_22 = ((if i == 0 { rat(1, 1) } else { rat(0, 1) }) + &qe21[i] * &fc12[0])
                * &ed22[0][j]
                + ((if i == 1 { rat(1, 1) } else { rat(0, 1) }) + &qe21[i] * &fc12[1])
                    * &ed22[1][j];
            assert_eq!(lhs_22, rhs_22);
        }
    }
}

#[test]
fn ceiling_shift_u256_boundary_and_mixed_frequency_radii_replay() {
    // Exact ceiling shift `(x + 2^s - 1) >> s`:
    // At `b = 274`, `x = 2^274 - 1`: `s = 18` gives `2^256` (overflows `U256`!),
    // while `s = 19 = b - 255` gives `2^255 < 2^256` (safe in `U256`!).
    let rshift_ceil = |x: &BigUint, s: u32| -> BigUint {
        let step = BigUint::from(1u8) << s;
        (x + &step - BigUint::from(1u8)) >> s
    };
    let u256_limit = BigUint::from(1u8) << 256u32;
    let x = (BigUint::from(1u8) << 274u32) - BigUint::from(1u8);
    assert_eq!(rshift_ceil(&x, 18), u256_limit);
    assert!(rshift_ceil(&x, 19) < u256_limit);

    // Mixed-frequency factor-2 bilinear vs. diagonal trap replayed in the trusted Rust radii kernel:
    // For `B((a1, u1), (a2, u2)) = (Ct / 2) * (a1 * u2 + a2 * u1)` and `Q(x) = B(x, x)` at `Ct = 1, sigma = 1`:
    // - Diagonal unit vector `x_diag = (1 / (2 * sigma), 1 / 2)` gives `Z2_diag = |B(x, x)| = 1/4` (`64 / 256`),
    // - Off-diagonal unit vectors `x = (1 / sigma, 0)` and `h = (0, 1)` give the symmetric bilinear norm
    //   `Z2_bilin = |B(x, h)| = Ct / (2 * sigma) = 1/2` (`128 / 256`), and Frechet derivative magnitude
    //   `|DQ(x)[h]| = 2 * |B(x, h)| = 2 * Z2_bilin = Ct / sigma = 1`.
    // `check_radii_polynomial_contraction` takes the bilinear coefficient `Z2` and supplies the factor `2`
    // in `Z1 + 2 * Z2 * R < 1`: at `grid_shift = 8`, `Y = 0`, `Z1 = 1/2` (`128`), `R = 1/2` (`128`),
    // using the diagonal constant `Z2_diag` falsely passes (`Ok`), whereas the true bilinear constant
    // `Z2_bilin` (giving derivative bound `2 * Z2_bilin * R = 1/2`, so `Z1 + 2 * Z2_bilin * R = 1`)
    // properly rejects (`BracketFailed`).
    let bilinear = |ct: &BigRational,
                    a1: &BigRational,
                    u1: &BigRational,
                    a2: &BigRational,
                    u2: &BigRational| { (ct / rat(2, 1)) * (a1 * u2 + a2 * u1) };
    let ct = rat(1, 1);
    let sigma = rat(1, 1);
    let z2_diag = bilinear(
        &ct,
        &(rat(1, 2) / &sigma),
        &rat(1, 2),
        &(rat(1, 2) / &sigma),
        &rat(1, 2),
    );
    let z2_bilin = bilinear(
        &ct,
        &(rat(1, 1) / &sigma),
        &rat(0, 1),
        &rat(0, 1),
        &rat(1, 1),
    );
    let dq_norm = rat(2, 1) * &z2_bilin;
    assert_eq!(z2_diag, rat(1, 4));
    assert_eq!(z2_bilin, rat(1, 2));
    assert_eq!(dq_norm, rat(1, 1));
    let scale = rat(256, 1);
    let z2_diag_q: u128 = (&z2_diag * &scale).to_integer().try_into().unwrap();
    let z2_bilin_q: u128 = (&z2_bilin * &scale).to_integer().try_into().unwrap();
    assert_eq!(
        check_radii_polynomial_contraction(0, 128, z2_diag_q, 128, 8),
        HomStatus::Ok
    );
    assert_eq!(
        check_radii_polynomial_contraction(0, 128, z2_bilin_q, 128, 8),
        HomStatus::BracketFailed
    );
}

#[test]
fn weighted_schur_perron_m_matrix_and_spectral_vs_l1_separation() {
    // H2c: Weighted two-vector Schur-Perron bound sharpens `B = [[0, 1, 1], [1, 0, 0], [1, 0, 0]]`:
    // Unweighted `||B||_1 = ||B||_inf = 2`, while `u = v = (3, 2, 2)` satisfies
    // `B v = (4, 3, 3) <= (3/2) * (3, 2, 2)`, certifying `||B||_2 <= 3/2 < 2` (exact `sqrt(2)`).
    let b = [
        [rat(0, 1), rat(1, 1), rat(1, 1)],
        [rat(1, 1), rat(0, 1), rat(0, 1)],
        [rat(1, 1), rat(0, 1), rat(0, 1)],
    ];
    let u = [rat(3, 1), rat(2, 1), rat(2, 1)];
    let v = [rat(3, 1), rat(2, 1), rat(2, 1)];
    let z = rat(3, 2);
    for i in 0..3 {
        let row_sum = &b[i][0] * &v[0] + &b[i][1] * &v[1] + &b[i][2] * &v[2];
        assert!(row_sum <= &z * &u[i]);
        let col_sum = &b[0][i] * &u[0] + &b[1][i] * &u[1] + &b[2][i] * &u[2];
        assert!(col_sum <= &z * &v[i]);
    }
    let x = [rat(1, 1), rat(2, 1), rat(-1, 1)];
    let mut bx_sq = rat(0, 1);
    let mut x_sq = rat(0, 1);
    for i in 0..3 {
        let bi = &b[i][0] * &x[0] + &b[i][1] * &x[1] + &b[i][2] * &x[2];
        bx_sq += &bi * &bi;
        x_sq += &x[i] * &x[i];
    }
    assert!(bx_sq <= &z * &z * &x_sq);

    // H2d: M-matrix comparison witness `T = [[3, -1], [-1, 3]]`, `v = (1/2, 1/2)`:
    // `|T_ii| v_i - sum_{j!=i} |T_ij| v_j = 3/2 - 1/2 = 1`, certifying `|x_i| <= (1/2) * ||T x||_inf`.
    let t = [[rat(3, 1), rat(-1, 1)], [rat(-1, 1), rat(3, 1)]];
    let vw = [rat(1, 2), rat(1, 2)];
    for i in 0..2 {
        let j = 1 - i;
        assert!(
            t[i][i].abs() * &vw[i] - t[i][j].abs() * &vw[j] >= rat(1, 1),
            "M-matrix inequality must hold"
        );
    }
    let xm = [rat(2, 1), rat(-1, 1)];
    let tx = [
        &t[0][0] * &xm[0] + &t[0][1] * &xm[1],
        &t[1][0] * &xm[0] + &t[1][1] * &xm[1],
    ];
    let m_inf = tx[0].abs().max(tx[1].abs());
    for i in 0..2 {
        assert!(xm[i].abs() <= &vw[i] * &m_inf);
    }

    // H2f: Spectral norm `< 1` does not certify Wiener `l^1` contraction:
    // First column `(3/8, 3/8, 3/8, 3/8)^T` has `||E||_2 = 3/4 < 1` yet `||E||_1 = 3/2 > 1`.
    let col = [rat(3, 8), rat(3, 8), rat(3, 8), rat(3, 8)];
    let col_l2_sq: BigRational = col.iter().map(|c| c * c).sum();
    let col_l1: BigRational = col.iter().map(Signed::abs).sum();
    assert_eq!(col_l2_sq, rat(9, 16));
    assert!(col_l2_sq < rat(1, 1));
    assert_eq!(col_l1, rat(3, 2));
    assert!(col_l1 > rat(1, 1));
}

#[test]
fn sparse_triangular_fibonacci_and_multiple_shooting_obstructions() {
    // `T = I - S - S^2` exact solve on all-ones RHS at `d = 178`: `x_{d-1} = F_{d+2} - 1` (124 bits!).
    let d = 178usize;
    let mut x = vec![BigInt::from(0); d];
    for k in 0..d {
        let mut val = BigInt::from(1);
        if k >= 1 {
            val += &x[k - 1];
        }
        if k >= 2 {
            val += &x[k - 2];
        }
        x[k] = val;
    }
    // Check `T * x = 1` everywhere and verify `x[177]` needs 124 bits!
    assert_eq!(x[0], BigInt::from(1));
    assert_eq!(&x[1] - &x[0], BigInt::from(1));
    for k in 2..d {
        assert_eq!(&x[k] - &x[k - 1] - &x[k - 2], BigInt::from(1));
    }
    assert_eq!(x[d - 1].bits(), 124);

    // Multiple-shooting bidiagonal sensitivity at `g = 2, N = 20`: `||K_N^{-1}||_inf >= 2^20 - 1 = 1048575`.
    let n = 20usize;
    let g = BigInt::from(2);
    let mut y = vec![BigInt::from(0); n];
    y[0] = BigInt::from(1);
    for k in 1..n {
        y[k] = BigInt::from(1) + &g * &y[k - 1];
    }
    assert_eq!(y[n - 1], BigInt::from((1u64 << 20) - 1));
}
