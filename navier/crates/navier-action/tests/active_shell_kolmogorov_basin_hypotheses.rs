//! Numerical and exact-kernel companion tests for active-shell Kolmogorov metrics,
//! division-free Schur tail checks, sharpened R-independent 2.5D trapping, and
//! frozen-spectrum / Beltrami / Taylor-Green refutations.

use navier_arith::hom_poly::{
    HOM_MAT_TOTAL, HOM_MAT_ZERO_ROW, HomMatrixFactorRow, HomStatus, I256, I256_ZERO,
    check_hom_matrix_factor_dd, i256_from_i128,
};

fn build_constant_2x2_dd_certificate(m00: i128, m01: i128, m11: i128) -> HomStatus {
    // For any SPD 2x2 matrix [[m00, m01], [m01, m11]] with m00 > 0 and det = m00*m11 - m01^2 >= 0,
    // m00 * M = (m00, m01)^T (m00, m01) + det * (0, 1)^T (0, 1), all integer division-free.
    let det = m00 * m11 - m01 * m01;
    let mut entries = [I256_ZERO; HOM_MAT_TOTAL];
    entries[0] = i256_from_i128(m00);
    entries[1] = i256_from_i128(m01);
    entries[2] = i256_from_i128(m11);

    let mut row0 = HomMatrixFactorRow {
        weight: i256_from_i128(1),
        ..HOM_MAT_ZERO_ROW
    };
    row0.coeffs[0] = i256_from_i128(m00);
    row0.coeffs[1] = i256_from_i128(m01);

    if det == 0 {
        return check_hom_matrix_factor_dd(2, 0, i256_from_i128(m00), &entries, &[row0]);
    }

    let mut row1 = HomMatrixFactorRow {
        weight: i256_from_i128(det),
        ..HOM_MAT_ZERO_ROW
    };
    row1.coeffs[1] = i256_from_i128(1);

    check_hom_matrix_factor_dd(2, 0, i256_from_i128(m00), &entries, &[row0, row1])
}

#[test]
fn rotating_eigenbasis_lyapunov_and_short_box_metrics_replay_exact_kernel() {
    // Rotating eigenbasis counterexample: B = [[1, 3], [-3, -3]] has frozen eigenvalue +1
    // in D = diag(1, -3), yet P = [[7, 3], [3, 5]] is strictly SPD (det = 26) and
    // -(B^T P + P B) = diag(4, 12) is strictly SPD.
    assert_eq!(
        build_constant_2x2_dd_certificate(7, 3, 5),
        HomStatus::Ok,
        "P = [[7,3],[3,5]] must pass DD factor check"
    );

    assert_eq!(
        build_constant_2x2_dd_certificate(4, 0, 12),
        HomStatus::Ok,
        "-(B^T P + P B) = diag(4, 12) must pass DD check"
    );

    // Exact Kolmogorov energy-threshold congruence `[[8, R], [R, 2]]` (det = 16 - R^2):
    // - At R = 3 < 4: det = 7 > 0 (SPD), accepted by the exact DD factor certificate.
    // - At R = 4: det = 0 (rank-1 PSD boundary), accepted using only the pivot factor row.
    // - At R = 5 > 4: det = -9 < 0 (indefinite); the negative-weight Cholesky factor is rejected
    //   as `InvalidScale`, and subtracting only the nonnegative rank-1 pivot `(8, 5)^T(8, 5)`
    //   leaves negative Schur complement `[[0, 0], [0, -9]]`, rejected as `SignFailed`.
    assert_eq!(8 * 2 - 3 * 3, 7);
    assert_eq!(
        build_constant_2x2_dd_certificate(8, 3, 2),
        HomStatus::Ok,
        "SPD Kolmogorov matrix [[8, 3], [3, 2]] at R = 3 must pass DD factor check"
    );
    assert_eq!(8 * 2 - 4 * 4, 0);
    assert_eq!(
        build_constant_2x2_dd_certificate(8, 4, 2),
        HomStatus::Ok,
        "PSD boundary Kolmogorov matrix [[8, 4], [4, 2]] at R = 4 must pass DD factor check"
    );
    assert_eq!(8 * 2 - 5 * 5, -9);
    assert_eq!(
        build_constant_2x2_dd_certificate(8, 5, 2),
        HomStatus::InvalidScale,
        "negative Cholesky determinant weight at R = 5 must be rejected"
    );
    let mut indef_entries = [I256_ZERO; HOM_MAT_TOTAL];
    indef_entries[0] = i256_from_i128(8);
    indef_entries[1] = i256_from_i128(5);
    indef_entries[2] = i256_from_i128(2);
    let mut pivot_row = HomMatrixFactorRow {
        weight: i256_from_i128(1),
        ..HOM_MAT_ZERO_ROW
    };
    pivot_row.coeffs[0] = i256_from_i128(8);
    pivot_row.coeffs[1] = i256_from_i128(5);
    assert_eq!(
        check_hom_matrix_factor_dd(2, 0, i256_from_i128(8), &indef_entries, &[pivot_row]),
        HomStatus::SignFailed,
        "indefinite Schur complement [[0, 0], [0, -9]] at R = 5 must fail sign check"
    );

    // Short-box Kolmogorov 2x2 metric at b = 4 (L_x = 1/2), R = 10:
    // Clear denominators by 4*b^2 = 64:
    // M = [[64*(b-1) + R^2, -32*R/b], [-32*R/b, 64]] = [[192 + 100, -80], [-80, 64]]
    // det = 292*64 - 6400 = 12288 = 64*192 > 0!
    assert_eq!(
        build_constant_2x2_dd_certificate(292, -80, 64),
        HomStatus::Ok,
        "short-box Kolmogorov metric at R=10 must pass"
    );
}

#[test]
fn pure_tail_h1_coercivity_and_sharpened_25d_radius_witnesses() {
    // Verify exact rational ABC pure-tail H^1 coercivity test:
    // D = (n/R)^2 - 8 - 3/n > 0 and D^2 > 96/n (in cleared exact integer arithmetic).
    let abc_tail_ok = |r: u128, n: u128| -> bool {
        // D = (n^3 - 8*R^2*n - 3*R^2) / (R^2 * n)
        let lhs = n * n * n;
        let sub = 8 * r * r * n + 3 * r * r;
        if lhs <= sub {
            return false;
        }
        let d_num = lhs - sub;
        // D^2 > 96 / n  <=>  d_num^2 > 96 * R^4 * n
        d_num * d_num > 96 * r * r * r * r * n
    };
    // At R = 5: n = K^2 = 25 (K = 5) clears ABC H^1 pure-tail coercivity (25 > 5*(2*sqrt2 + sqrt(3/25))).
    assert!(!abc_tail_ok(5, 16));
    assert!(abc_tail_ok(5, 25));
    // At R = 50: K = 13 (n = 169) clears ABC H^1 pure-tail coercivity; K = 12 (n = 144) fails.
    assert!(!abc_tail_ok(50, 144));
    assert!(abc_tail_ok(50, 169));

    // Verify exact rational Kolmogorov pure-tail H^1 coercivity test:
    // n > R and n * (n - R)^2 > R^2.
    let kolm_tail_ok = |r: u128, n: u128| -> bool { n > r && n * (n - r) * (n - r) > r * r };
    assert!(!kolm_tail_ok(5, 4));
    assert!(kolm_tail_ok(5, 9)); // K = 3 clears R = 5
    assert!(!kolm_tail_ok(50, 49));
    assert!(kolm_tail_ok(50, 64)); // K = 8 clears R = 50

    // Verify sharpened R-independent 2.5D Kolmogorov trapping beats polynomial radius at R = 50
    // by > 200x (and beats scalar 4.4e-41 by > 10^41x).
    let poly_r50 = 100.0_f64 / (17.0 * (2.0 * 50.0 + 1.0));
    let sharp_r50 = 200.0_f64 / 17.0;
    let dyadic_sharp = (1u64 << 20) as f64 / 88179.0;
    assert!(sharp_r50 > 200.0 * poly_r50);
    assert!(dyadic_sharp > sharp_r50 && dyadic_sharp > 11.89);

    // Confirm Taylor-Green Poisson pressure vertical derivative -d_Z p at (0, 0, pi/4) equals 1/4 != 0.
    let tg_vert_accel = ((2.0_f64 * 0.0).cos() + (2.0_f64 * 0.0).cos())
        * (2.0 * std::f64::consts::FRAC_PI_4).sin()
        / 8.0;
    assert!((tg_vert_accel - 0.25).abs() < 1e-15);

    // Exact trigonometric quadrature on [0, 2*pi]^3 (8^3 grid is exact for deg <= 7):
    // For equal-ABC B = (sin Z + cos Y, sin X + cos Z, sin Y + cos X),
    // Beltrami C = (0, sin X, cos X), and orthogonal solenoidal F = (0, -sin Z * cos X, 0),
    // volume-normalized average of ((B.grad)F + (F.grad)B) . C equals 1/4 while . B equals 0.
    let n_grid = 8usize;
    let mut sum_c = 0.0_f64;
    let mut sum_b = 0.0_f64;
    let step = std::f64::consts::TAU / (n_grid as f64);
    for ix in 0..n_grid {
        let x = (ix as f64) * step;
        let (sx, cx) = x.sin_cos();
        for iy in 0..n_grid {
            let y = (iy as f64) * step;
            let (sy, cy) = y.sin_cos();
            for iz in 0..n_grid {
                let z = (iz as f64) * step;
                let (sz, cz) = z.sin_cos();
                let b0 = sz + cy;
                let b1 = sx + cz;
                let b2 = sy + cx;
                // (B.grad)F + (F.grad)B
                let t0 = sz * sy * cx;
                let t1 = b0 * (sz * sx) + b2 * (-cz * cx);
                let t2 = -sz * cx * cy;
                sum_c += t1 * sx + t2 * cx;
                sum_b += t0 * b0 + t1 * b1 + t2 * b2;
            }
        }
    }
    let avg_c = sum_c / ((n_grid * n_grid * n_grid) as f64);
    let avg_b = sum_b / ((n_grid * n_grid * n_grid) as f64);
    assert!(
        (avg_c - 0.25).abs() < 1e-14,
        "Beltrami 6D cross-projection must equal 1/4, got {avg_c}"
    );
    assert!(
        avg_b.abs() < 1e-14,
        "Beltrami 1D span projection must vanish, got {avg_b}"
    );

    // Silence unused import warning if I256 type is checked directly.
    let _zero: I256 = I256_ZERO;
}
