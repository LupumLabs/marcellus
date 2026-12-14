//! Exact arithmetic and kernel-replay companions for `DecayingReferenceBasinHypotheses.lean`.

use navier_arith::hom_poly::{
    HOM_MAT_TOTAL, HOM_MAT_ZERO_ROW, HomMatrixFactorRow, HomStatus, I256, I256_ZERO,
    check_hom_matrix_factor_dd, check_radii_polynomial_contraction, hom_mat_entry_index_checked,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

fn i256_from_i64(val: i64) -> I256 {
    if val == 0 {
        I256_ZERO
    } else {
        I256 {
            negative: val < 0,
            limbs: [val.unsigned_abs(), 0, 0, 0],
        }
    }
}

/// Exact rational hypergeometric series partial sum plus geometric tail bound for `S_d(eta)`:
/// `t_0 = 1`, `t_{k+1} = t_k * eta / (k + 1 + d)`, tail `<= t_N * r / (1 - r)` where
/// `r = eta / (N + 1 + d) < 1`.
fn exact_riccati_series_upper(eta: &BigRational, d: &BigRational, n_terms: usize) -> BigRational {
    let mut term = BigRational::from_integer(BigInt::from(1));
    let mut sum = term.clone();
    for k in 0..n_terms {
        let den = BigRational::from_integer(BigInt::from(k + 1)) + d;
        term = (&term * eta) / den;
        sum += &term;
    }
    let tail_den = BigRational::from_integer(BigInt::from(n_terms + 1)) + d;
    let r = eta / tail_den;
    let one = BigRational::from_integer(BigInt::from(1));
    assert!(r < one, "series cutoff N must satisfy eta < N + 1 + d");
    let tail = (&term * &r) / (&one - &r);
    sum + tail
}

#[test]
fn riccati_series_enclosure_and_beyond_wiener_wall_witness() {
    // Equal-ABC decaying reference at `a = 5 * nu` (`q = 2*pi`, `d = 1`):
    // verify `(2 * sqrt(2) + sqrt(3)) * (5 / (2*pi)) < 11/3` using certified rational brackets
    // `sqrt(2) < 14143/10000`, `sqrt(3) < 17321/10000`, and `pi > 31415/10000`.
    let sqrt2_hi = BigRational::new(BigInt::from(14_143), BigInt::from(10_000));
    let sqrt3_hi = BigRational::new(BigInt::from(17_321), BigInt::from(10_000));
    let pi_lo = BigRational::new(BigInt::from(31_415), BigInt::from(10_000));
    assert!(&sqrt2_hi * &sqrt2_hi > BigRational::from_integer(BigInt::from(2)));
    assert!(&sqrt3_hi * &sqrt3_hi > BigRational::from_integer(BigInt::from(3)));
    let eta = BigRational::new(BigInt::from(11), BigInt::from(3));
    let eta_abc_hi = (BigRational::from_integer(BigInt::from(2)) * &sqrt2_hi + &sqrt3_hi)
        * BigRational::from_integer(BigInt::from(5))
        / (BigRational::from_integer(BigInt::from(2)) * &pi_lo);
    assert!(
        eta_abc_hi < eta,
        "equal-ABC parameter must lie below eta = 11/3"
    );
    let d = BigRational::from_integer(BigInt::from(1));
    let upper = exact_riccati_series_upper(&eta, &d, 20);
    assert!(upper > BigRational::from_integer(BigInt::from(1)));
    assert!(upper < BigRational::from_integer(BigInt::from(11)));

    // Exact integer comparison proving `15 * sqrt(2) > 3 * sqrt(3) * pi` using `pi < 355/113`:
    // `(15 * sqrt(2))^2 = 450`, `(3 * sqrt(3) * 355 / 113)^2 = 27 * 126025 / 12769 < 267 < 450`.
    let lhs_sq = BigRational::from_integer(BigInt::from(450));
    let pi_hi = BigRational::new(BigInt::from(355), BigInt::from(113));
    let rhs_sq = BigRational::from_integer(BigInt::from(27)) * &pi_hi * &pi_hi;
    assert!(rhs_sq < lhs_sq);

    // Exact Beltrami spectral-gap defect constant: for `|k|^2 >= 2`, `|k| / (|k| - 1) <= 2 + sqrt(2)`
    // with equality at `|k|^2 = 2`, while for `|k|^2 = 3`, `sqrt(3) / (sqrt(3) - 1) < 2 + sqrt(2)`.
    let k3_ratio = 3.0_f64.sqrt() / (3.0_f64.sqrt() - 1.0);
    let sharp = 2.0 + 2.0_f64.sqrt();
    assert!(k3_ratio < sharp);
    assert!((2.0_f64.sqrt() / (2.0_f64.sqrt() - 1.0) - sharp).abs() < 1e-14);
}

#[test]
fn planar_stretching_and_energy_vs_wiener_refutations() {
    // 2.5D witness `U = (a sin Y, 0, b cos X + c sin X sin Y)` at `a = b = c = 1`:
    // average over uniform 16x16 midpoint grid equals exact integral `2 * pi^3`.
    let q = 2.0 * std::f64::consts::PI;
    let grid = 16usize;
    let mut acc = 0.0_f64;
    for ix in 0..grid {
        let x = (ix as f64 + 0.5) / (grid as f64);
        let xx = q * x;
        for iy in 0..grid {
            let y = (iy as f64 + 0.5) / (grid as f64);
            let yy = q * y;
            let w1 = q * xx.sin() * yy.cos();
            let w2 = q * (xx.sin() - xx.cos() * yy.sin());
            let w3 = -q * yy.cos();
            let s1 = w2 * (q * yy.cos());
            let s3 = w1 * (q * (-xx.sin() + xx.cos() * yy.sin())) + w2 * (q * xx.sin() * yy.cos());
            acc += s1 * w1 + s3 * w3;
        }
    }
    let avg = acc / ((grid * grid) as f64);
    let exact = 2.0 * std::f64::consts::PI.powi(3);
    assert!((avg - exact).abs() < 1e-11, "avg={avg}, exact={exact}");

    // Energy-only tail coercivity refutation on `K_N = [N, 2N]^3`:
    // `H_0^2 <= 16 / N -> 0` while `A_{-1}^{int} >= 1 / sqrt(3)`.
    for n in [1_u64, 4, 16, 64] {
        let card = (n + 1).pow(3) as f64;
        let h0_sq = 2.0 * card / (n.pow(4) as f64);
        let a_neg1_lb = 2.0 * card / (2.0 * 3.0_f64.sqrt() * (n.pow(3) as f64));
        assert!(h0_sq <= 16.0 / (n as f64) + 1e-12);
        assert!(a_neg1_lb >= 1.0 / 3.0_f64.sqrt() - 1e-12);
    }
}

#[test]
fn non_normal_ak_metric_psd_witness_and_finite_iterate_kernel_check() {
    // Replay the exact rank-1 PSD witness `3 * (-(P A_K + A_K^T P) - (2/3) P) = 4 * [[1, -1], [-1, 1]]`
    // in normalized coordinates `(x, w = 3 K y / 4)` directly through `check_hom_matrix_factor_dd`:
    // target `M = [[4, -4], [-4, 4]]` with `scale = 1` and rank-1 factor `weight = 4`, row `[1, -1]`
    // leaves exact zero remainder (PSD)!
    let mut target = [I256_ZERO; HOM_MAT_TOTAL];
    target[hom_mat_entry_index_checked(2, 0, 0, 0, 0).unwrap()] = i256_from_i64(4);
    target[hom_mat_entry_index_checked(2, 0, 0, 0, 1).unwrap()] = i256_from_i64(-4);
    target[hom_mat_entry_index_checked(2, 0, 0, 1, 1).unwrap()] = i256_from_i64(4);
    let mut row = HomMatrixFactorRow {
        weight: i256_from_i64(4),
        ..HOM_MAT_ZERO_ROW
    };
    row.coeffs[0] = i256_from_i64(1);
    row.coeffs[1] = i256_from_i64(-1);
    assert_eq!(
        check_hom_matrix_factor_dd(2, 0, i256_from_i64(1), &target, &[row]),
        HomStatus::Ok
    );
    // Over-subtracting with `weight = 5` leaves negative diagonal `-1` and must be rejected.
    let mut bad_row = row;
    bad_row.weight = i256_from_i64(5);
    assert_eq!(
        check_hom_matrix_factor_dd(2, 0, i256_from_i64(1), &target, &[bad_row]),
        HomStatus::SignFailed
    );

    // Exact rational comparison at `K = 10, beta = 1`:
    // `r_metric = 16 / 2700` strictly exceeds `r_naive = 2 / 1000` and `r_iter = 8 / (11 * 38^2)`.
    let r_metric = BigRational::new(BigInt::from(16), BigInt::from(2700));
    let r_naive = BigRational::new(BigInt::from(2), BigInt::from(1000));
    let r_iter = BigRational::new(BigInt::from(8), BigInt::from(11 * 38 * 38));
    assert!(r_naive < r_metric);
    assert!(r_iter < r_metric);

    // Verify H5c finite-iterate decay-toward-zero scalar bound directly:
    // with `rho = 1/2`, `c2 = beta * J_h * M_h^2 = 1/4`, and `r = 1/4 < (1 - rho) / (4 * c2) = 1/2`,
    // `rho * r + c2 * r^2 = 9/64 <= ((3 * rho + 1) / 4) * r = 5/32` with `(3 * rho + 1) / 4 = 5/8 < 1`.
    let rho = BigRational::new(BigInt::from(1), BigInt::from(2));
    let c2 = BigRational::new(BigInt::from(1), BigInt::from(4));
    let r_open = BigRational::new(BigInt::from(1), BigInt::from(4));
    let one = BigRational::from_integer(BigInt::from(1));
    let h5c_thresh = (&one - &rho) / (BigRational::from_integer(BigInt::from(4)) * &c2);
    assert!(
        r_open < h5c_thresh,
        "r = 1/4 must satisfy strict H5c premise r < 1/2"
    );
    let decay_factor = (BigRational::from_integer(BigInt::from(3)) * &rho + &one)
        / BigRational::from_integer(BigInt::from(4));
    assert!(decay_factor < one);
    let image_bound = &rho * &r_open + &c2 * &r_open * &r_open;
    assert!(image_bound <= &decay_factor * &r_open);

    // Independently replay the radii-polynomial contraction checker on the smooth quadratic map
    // `T(x) = (1/2) * x + (1/4) * x^2` on `|x| <= 1/4`, whose derivative bound
    // `|T'(x)| = |1/2 + x / 2| <= 1/2 + 2 * (1/4) * (1/4) = 5/8 < 1` establishes pairwise
    // Lipschitz contraction with `Y = 0, Z1 = 1/2, Z2 = 1/4, R = 1/4` at grid shift `G = 8`.
    assert_eq!(
        check_radii_polynomial_contraction(0, 128, 64, 64, 8),
        HomStatus::Ok
    );
    // Boundary rejection when `Z1 + 2*Z2*R = 1` (`Z1 = 1/2, Z2 = 1/2, R = 1/2`):
    assert_eq!(
        check_radii_polynomial_contraction(0, 128, 128, 128, 8),
        HomStatus::BracketFailed
    );

    // 2-cycle diagonal-weight lower bound: for `a = 3, b = 4`, `max(a*d1/d2, b*d2/d1)^2 >= 12`.
    let a = BigRational::from_integer(BigInt::from(3));
    let b = BigRational::from_integer(BigInt::from(4));
    for (d1, d2) in [(1, 1), (1, 3), (5, 2), (7, 11)] {
        let r1 = BigRational::new(BigInt::from(d1), BigInt::from(d2));
        let r2 = BigRational::new(BigInt::from(d2), BigInt::from(d1));
        let m = (&a * &r1).max(&b * &r2);
        assert!(&m * &m >= &a * &b);
        assert!(!m.is_zero());
    }
}
