//! Executable exact-arithmetic falsification and positive-bridge tests mirroring
//! `proofs/Navier/FourierHilbertHypotheses.lean` one-to-one:
//!
//! 1. H1: Solenoidal Wiener non-reduction and non-cubic shell obstruction vs. exact 48-element
//!    cubic-orbit `2/3` Leray-projection identity for arbitrary non-axis directions.
//! 2. H2: 4-mode `C_2^2 / 2` pressure-conflation refutation vs. traceless strain determinant
//!    sharpness and 27-component `Y`-tensor isometry.
//! 3. H3: Fundamental-shell 5D strain anisotropy (`2 = S_4/3 > 6/5`, `3B = 0`) vs. exact
//!    orthogonal `(3 B_O, A_O)` cubic-orbit decomposition.
//! 4. H4: Cubical trapezoid `2/9` corner deficit and asymmetric triad truncation failure vs.
//!    exact finite-sum Fourier triad skew-symmetry.
//! 5. H5: 4-mode pressure sign/gauge witness and `N`-wave subcritical `r_0^2` blowup vs.
//!    transverse-fiber secular eigenvalue bound and exact attainment.
//! 6. H6: High-tail Agmon non-shrinkage witness (`M = 4`, `4 < |k|_inf <= 48`, ratio `> 0.288 > 0.149`) vs.
//!    symmetric 3 x 3 Schur-test majorant.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn sum_cubic_orbit<F: Fn(i64, i64, i64) -> BigRational>(
    a: i64,
    b: i64,
    c: i64,
    f: F,
) -> BigRational {
    let perms = [
        (a, b, c),
        (a, c, b),
        (b, a, c),
        (b, c, a),
        (c, a, b),
        (c, b, a),
    ];
    let mut total = BigRational::zero();
    for (x, y, z) in perms {
        for sx in [-1i64, 1] {
            for sy in [-1i64, 1] {
                for sz in [-1i64, 1] {
                    total += f(sx * x, sy * y, sz * z);
                }
            }
        }
    }
    total
}

#[test]
fn h1_solenoidal_wiener_nonreduction_and_cubic_orbit_two_thirds() {
    // 1. 6-mode real solenoidal Hermitian field on {+-e1, +-e2, +-e3} achieves Wiener ratio
    //    (sum |w_k|)^2 / (sum |w_k|^2) = 36 / 6 = 6 > 4, derived directly from the mode array.
    let modes = [
        ([1i64, 0, 0], [0i64, 1, 0]),
        ([-1, 0, 0], [0, 1, 0]),
        ([0, 1, 0], [0, 0, 1]),
        ([0, -1, 0], [0, 0, 1]),
        ([0, 0, 1], [1, 0, 0]),
        ([0, 0, -1], [1, 0, 0]),
    ];
    let mut wiener_sum = 0i64;
    let mut l2_sq = 0i64;
    for &(k, w) in &modes {
        assert_eq!(k[0] * w[0] + k[1] * w[1] + k[2] * w[2], 0);
        assert!(
            modes
                .iter()
                .any(|&(k2, w2)| k2 == [-k[0], -k[1], -k[2]] && w2 == w),
            "witness must be conjugate-symmetric (real field)"
        );
        let norm_sq = w[0] * w[0] + w[1] * w[1] + w[2] * w[2];
        let norm = norm_sq.isqrt();
        assert_eq!(
            norm * norm,
            norm_sq,
            "each mode amplitude has exact integer norm"
        );
        wiener_sum += norm;
        l2_sq += norm_sq;
    }
    let ratio = rat(wiener_sum * wiener_sum, l2_sq);
    assert_eq!(ratio, rat(6, 1));
    assert!(ratio > rat(2 * (modes.len() as i64), 3));

    // 2. Non-cubic 4-mode set {+-e1, +-e2} with direction e3 gives 4 > 8/3.
    let noncubic_modes = [[1i64, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0]];
    let e3 = [0i64, 0, 1];
    let noncubic_sum: BigRational = noncubic_modes
        .iter()
        .map(|k| {
            let k_sq = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
            let dot = k[0] * e3[0] + k[1] * e3[1] + k[2] * e3[2];
            rat(k_sq - dot * dot, k_sq)
        })
        .sum();
    assert_eq!(noncubic_sum, rat(4, 1));
    assert!(noncubic_sum > rat(8, 3));

    // 3. Exact 48-element cubic orbit identity for non-axis direction e = (2, -3, 5) on (1, 2, 4).
    let (e1, e2, e3) = (2i64, -3i64, 5i64);
    let e_sq = e1 * e1 + e2 * e2 + e3 * e3;
    let (a, b, c) = (1i64, 2i64, 4i64);
    let r_sq = a * a + b * b + c * c;
    let proj_sum = sum_cubic_orbit(a, b, c, |k1, k2, k3| {
        let dot = e1 * k1 + e2 * k2 + e3 * k3;
        rat(e_sq * (k1 * k1 + k2 * k2 + k3 * k3) - dot * dot, 1)
    });
    assert_eq!(proj_sum, rat(32 * r_sq * e_sq, 1));
}

#[test]
fn h2_c2_sq_half_pressure_refuted_and_y_tensor_isometry() {
    // 1. Explicit 4-mode real solenoidal witness (scaled by 8):
    //    w(x) = (cos(2 pi x2) + (1/4) cos(2 pi (x1 + x2)), -(1/4) cos(2 pi (x1 + x2)), 0).
    //    Compute E_2 and centered full-plane pressure directly from the Fourier coefficients.
    let modes4 = [
        ([0i64, 1, 0], [4i64, 0, 0]),
        ([0, -1, 0], [4, 0, 0]),
        ([1, 1, 0], [1, -1, 0]),
        ([-1, -1, 0], [1, -1, 0]),
    ];
    for &(k, w) in &modes4 {
        assert_eq!(k[0] * w[0] + k[1] * w[1] + k[2] * w[2], 0);
        assert!(
            modes4
                .iter()
                .any(|&(kk, ww)| kk == [-k[0], -k[1], -k[2]] && ww == w)
        );
    }
    let mut e2_scaled = 0i64;
    for &(k, w) in &modes4 {
        let k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
        let w2 = w[0] * w[0] + w[1] * w[1] + w[2] * w[2];
        e2_scaled += k2 * k2 * w2;
    }
    let mut plane_p_scaled = 0i64;
    for &(h, wh) in &modes4 {
        for &(m, wm) in &modes4 {
            let k = [h[0] + m[0], h[1] + m[1], h[2] + m[2]];
            if k[0] != 0 && k[1] == 0 && k[2] == 0 {
                let d1 = k[0] * wh[0] + k[1] * wh[1] + k[2] * wh[2];
                let d2 = k[0] * wm[0] + k[1] * wm[1] + k[2] * wm[2];
                assert_eq!((d1 * d2) % (k[0] * k[0]), 0);
                plane_p_scaled -= (d1 * d2) / (k[0] * k[0]);
            }
        }
    }
    assert_eq!(e2_scaled, 48);
    assert_eq!(plane_p_scaled, -16);
    // Using upper rational pi < 63/20 = 3.15:
    // |plane_p_scaled| / ((2 pi)^4 * e2_scaled) > (1/2) * (20784 / 2^20)^2.
    let c2 = rat(20_784, 1 << 20);
    let c2_sq_half = &c2 * &c2 / rat(2, 1);
    let two_pi_ub = rat(63, 10);
    let two_pi_4_ub = &two_pi_ub * &two_pi_ub * &two_pi_ub * &two_pi_ub;
    let witness_lb = rat(plane_p_scaled.abs(), e2_scaled) / two_pi_4_ub;
    assert!(witness_lb > c2_sq_half);

    // 2. Traceless symmetric 3x3 sharpness at diag(2, -1, -1): tr(S^3) = 6, |S|_F^2 = 6,
    //    tr(S^3)^2 = 36 = |S|_F^6 / 6, and tr(S^3) = 3 det(S) = 3 * 2 = 6.
    let (s11, s22, s33) = (2i64, -1i64, -1i64);
    assert_eq!(s11 + s22 + s33, 0);
    let f2 = s11 * s11 + s22 * s22 + s33 * s33;
    let tr3 = s11.pow(3) + s22.pow(3) + s33.pow(3);
    let det = s11 * s22 * s33;
    assert_eq!(tr3, 3 * det);
    assert_eq!(tr3 * tr3 * 6, f2 * f2 * f2);

    // 3. Pointwise 27-component Y-tensor isometry on a concrete solenoidal symmetric Hessian H.
    //    Build H_{j,im} = a_j * k_i * k_m with a . k = 0: a = (1, -2, 1), k = (1, 1, 1).
    let a = [1i64, -2, 1];
    let k = [1i64, 1, 1];
    assert_eq!(a[0] * k[0] + a[1] * k[1] + a[2] * k[2], 0);
    let h: [[[BigRational; 3]; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|i| std::array::from_fn(|m| rat(a[j] * k[i] * k[m], 1)))
    });
    let d: [BigRational; 3] = std::array::from_fn(|j| &h[j][0][0] + &h[j][1][1] + &h[j][2][2]);
    let mut y_sq = BigRational::zero();
    let mut h_sq = BigRational::zero();
    for j in 0..3 {
        for i in 0..3 {
            for m in 0..3 {
                let dji = if j == i {
                    d[m].clone()
                } else {
                    BigRational::zero()
                };
                let djm = if j == m {
                    d[i].clone()
                } else {
                    BigRational::zero()
                };
                let dim = if i == m {
                    d[j].clone()
                } else {
                    BigRational::zero()
                };
                let y = rat(2, 1) * &h[j][i][m] + rat(1, 2) * (dji + djm) - dim;
                y_sq += &y * &y;
                h_sq += &h[j][i][m] * &h[j][i][m];
            }
        }
    }
    let d_sq: BigRational = d.iter().map(|v| v * v).sum();
    assert_eq!(y_sq, rat(4, 1) * h_sq - d_sq);
}

#[test]
fn h3_fundamental_shell_strain_anisotropy_and_orbit_decomposition() {
    // 1. Fundamental shell {+-e1, +-e2, +-e3}: off-diagonal unit strain gives 2 > 6/5,
    //    diagonal unit strain diag(2, -1, -1)/sqrt(6) gives 0.
    let shell = [
        (1i64, 0, 0),
        (-1, 0, 0),
        (0, 1, 0),
        (0, -1, 0),
        (0, 0, 1),
        (0, 0, -1),
    ];
    let mut off_gram = BigRational::zero();
    let mut diag_gram = BigRational::zero();
    for &(k1, k2, k3) in &shell {
        off_gram += rat(k2 * k2 + k1 * k1, 2) - rat(2 * k1 * k1 * k2 * k2, 1);
        let num_diag = 2 * k1 * k1 - k2 * k2 - k3 * k3;
        diag_gram += rat(4 * k1 * k1 + k2 * k2 + k3 * k3, 6) - rat(num_diag * num_diag, 6);
    }
    assert_eq!(off_gram, rat(2, 1));
    assert!(off_gram > rat(6, 5));
    assert_eq!(diag_gram, BigRational::zero());

    // 2. General orbit (1, 2, 3) with traceless symmetric E = [[1, 3, -2], [3, -2, 4], [-2, 4, 1]].
    let (a, b, c) = (1i64, 2, 3);
    let (e11, e22, e33, e12, e13, e23) = (1i64, -2, 1, 3, -2, 4);
    assert_eq!(e11 + e22 + e33, 0);
    let gram = sum_cubic_orbit(a, b, c, |k1, k2, k3| {
        let r2 = k1 * k1 + k2 * k2 + k3 * k3;
        let v1 = e11 * k1 + e12 * k2 + e13 * k3;
        let v2 = e12 * k1 + e22 * k2 + e23 * k3;
        let v3 = e13 * k1 + e23 * k2 + e33 * k3;
        let q = e11 * k1 * k1
            + e22 * k2 * k2
            + e33 * k3 * k3
            + 2 * (e12 * k1 * k2 + e13 * k1 * k3 + e23 * k2 * k3);
        rat(r2 * (v1 * v1 + v2 * v2 + v3 * v3) - q * q, 1)
    });
    let p4 = a.pow(4) + b.pow(4) + c.pow(4);
    let q4 = a * a * b * b + b * b * c * c + c * c * a * a;
    let a_orb = 16 * p4;
    let b_orb = 16 * q4;
    let e_diag_sq = e11 * e11 + e22 * e22 + e33 * e33;
    let e_off_sq = 2 * (e12 * e12 + e13 * e13 + e23 * e23);
    assert_eq!(gram, rat(3 * b_orb * e_diag_sq + a_orb * e_off_sq, 1));
    assert_eq!(a_orb + 2 * b_orb, 16 * (a * a + b * b + c * c).pow(2));
    assert!(a_orb >= b_orb);
}

#[test]
fn h4_cubical_trapezoid_corner_deficit_and_triad_skew_symmetry() {
    // 1. Exact shell sum s_1 = 89/9 vs 6-face trapezoid 87/9 -> corner deficit 2/9.
    let s1 = rat(6, 1) + rat(12, 4) + rat(8, 9);
    let trap1 = rat(6, 1) * (rat(1, 1) + rat(4, 8) + rat(4, 36));
    assert_eq!(s1, rat(89, 9));
    assert_eq!(trap1, rat(87, 9));
    assert_eq!(s1 - trap1, rat(2, 9));

    // 2. Asymmetric triad truncation: 3 solenoidal modes with h + l + m = 0
    //    h = (1, 0, 0), a_h = (0, 1, 0); l = (0, 1, 0), b_l = (0, 0, 1); m = (-1, -1, 0), c_m = (0, 0, 1).
    let (h, l, m) = ([1i64, 0, 0], [0i64, 1, 0], [-1i64, -1, 0]);
    let (a_h, b_l, c_m) = ([0i64, 1, 0], [0i64, 0, 1], [0i64, 0, 1]);
    assert_eq!(h[0] * a_h[0] + h[1] * a_h[1] + h[2] * a_h[2], 0);
    for d in 0..3 {
        assert_eq!(h[d] + l[d] + m[d], 0);
    }
    let term_bc = (a_h[0] * l[0] + a_h[1] * l[1] + a_h[2] * l[2])
        * (b_l[0] * c_m[0] + b_l[1] * c_m[1] + b_l[2] * c_m[2]);
    let term_cb = (a_h[0] * m[0] + a_h[1] * m[1] + a_h[2] * m[2])
        * (c_m[0] * b_l[0] + c_m[1] * b_l[1] + c_m[2] * b_l[2]);
    assert_eq!(term_bc, 1);
    assert_eq!(term_cb, -1);
    assert_eq!(term_bc + term_cb, 0);

    // Asymmetric filter retaining only triads whose second argument satisfies |k|^2 <= 1
    // keeps (h, l, m) (|l|^2 = 1) while dropping the swapped partner (h, m, l) (|m|^2 = 2),
    // breaking skew-symmetry (truncated sum = 1 != 0).
    let triad_terms = [(l, term_bc), (m, term_cb)];
    let asymmetric_filtered_sum: i64 = triad_terms
        .iter()
        .filter(|&&(arg2, _)| arg2[0] * arg2[0] + arg2[1] * arg2[1] + arg2[2] * arg2[2] <= 1)
        .map(|&(_, val)| val)
        .sum();
    assert_eq!(asymmetric_filtered_sum, 1);
    assert_ne!(asymmetric_filtered_sum, 0);
}

#[test]
fn h5_pressure_sign_gauge_subcritical_blowup_and_secular_bound() {
    // 1. Explicit 4-mode real solenoidal sign/gauge witness (scaled by 2):
    //    w_1(x) = 2 cos(2 pi x_1) cos(2 pi x_3), w_3(x) = 2 sin(2 pi x_1) sin(2 pi x_3).
    //    Compute bulk_mean, plane_avg, and signed centered pressure J_p (explicitly excluding k_1 = 0).
    let sign_modes = [
        ([1i64, 0, 1], [1i64, 0, -1]),
        ([-1, 0, -1], [1, 0, -1]),
        ([1, 0, -1], [1, 0, 1]),
        ([-1, 0, 1], [1, 0, 1]),
    ];
    for &(k, w) in &sign_modes {
        assert_eq!(k[0] * w[0] + k[1] * w[1] + k[2] * w[2], 0);
        assert!(
            sign_modes
                .iter()
                .any(|&(kk, ww)| kk == [-k[0], -k[1], -k[2]] && ww == w)
        );
    }
    let bulk_mean_scaled: i64 = sign_modes.iter().map(|&(_, w)| w[0] * w[0]).sum();
    let mut plane_avg_scaled = 0i64;
    let mut signed_jp_scaled = 0i64;
    for &(h, wh) in &sign_modes {
        for &(m, wm) in &sign_modes {
            let k = [h[0] + m[0], h[1] + m[1], h[2] + m[2]];
            if k[1] == 0 && k[2] == 0 {
                plane_avg_scaled += wh[0] * wm[0];
                // Exclude the zero mode k = (0, 0, 0) for mean-zero pressure!
                if k[0] != 0 {
                    let d1 = k[0] * wh[0] + k[1] * wh[1] + k[2] * wh[2];
                    let d2 = k[0] * wm[0] + k[1] * wm[1] + k[2] * wm[2];
                    assert_eq!((d1 * d2) % (k[0] * k[0]), 0);
                    signed_jp_scaled -= (d1 * d2) / (k[0] * k[0]);
                }
            }
        }
    }
    let bulk_mean = rat(bulk_mean_scaled, 4);
    let plane_avg = rat(plane_avg_scaled, 4);
    let signed_jp = rat(signed_jp_scaled, 4);
    assert_eq!(bulk_mean, rat(1, 1));
    assert_eq!(plane_avg, rat(2, 1));
    assert_eq!(signed_jp, &bulk_mean - &plane_avg);
    assert_eq!(signed_jp, rat(-1, 1));

    // 2. Explicit 2N-mode solenoidal Hermitian packet (N = 12) with direct Fourier convolution:
    //    modes +-(n, 0, N) with w_hat = (1/(2 sqrt N)) * (1, 0, -n/N); track scaled integer vectors
    //    (N, 0, -n) so every mode product divides by 4 N^3.
    let n_pkt: i64 = 12;
    let mut pkt_modes: Vec<([i64; 3], [i64; 3])> = Vec::with_capacity((2 * n_pkt) as usize);
    for m in 1..=n_pkt {
        pkt_modes.push(([m, 0, n_pkt], [n_pkt, 0, -m]));
        pkt_modes.push(([-m, 0, -n_pkt], [n_pkt, 0, -m]));
    }
    for &(k, w) in &pkt_modes {
        assert_eq!(k[0] * w[0] + k[1] * w[1] + k[2] * w[2], 0);
        assert!(
            pkt_modes
                .iter()
                .any(|&(kk, ww)| kk == [-k[0], -k[1], -k[2]] && ww == w)
        );
    }
    let r0_sq_num: i64 = pkt_modes
        .iter()
        .map(|&(_, w)| w[0] * w[0] + w[1] * w[1] + w[2] * w[2])
        .sum();
    let r0_sq = rat(r0_sq_num, 4 * n_pkt * n_pkt * n_pkt);
    assert!(r0_sq <= BigRational::one());

    let mut pkt_jp_num = BigRational::zero();
    let scale_den = rat(4 * n_pkt * n_pkt * n_pkt, 1);
    for &(h, wh) in &pkt_modes {
        for &(m, wm) in &pkt_modes {
            let k = [h[0] + m[0], h[1] + m[1], h[2] + m[2]];
            // Exclude zero mode k_1 = 0!
            if k[0] != 0 && k[1] == 0 && k[2] == 0 {
                let d1 = k[0] * wh[0] + k[1] * wh[1] + k[2] * wh[2];
                let d2 = k[0] * wm[0] + k[1] * wm[1] + k[2] * wm[2];
                pkt_jp_num -= rat(d1 * d2, k[0] * k[0]) / &scale_den;
            }
        }
    }
    assert_eq!(pkt_jp_num, rat(-(n_pkt - 1), 2));

    // 3a. Strict secular inequality fixture: b = [1, 1, 4], lambda = 4 -> sec_sum = 9/10 <= 1.
    let b = [1i64, 1, 4];
    let lam = rat(4, 1);
    let sec_sum: BigRational = b.iter().map(|&bi| rat(bi, 1) / (&lam + rat(bi, 1))).sum();
    assert_eq!(sec_sum, rat(9, 10));
    assert!(sec_sum <= BigRational::one());
    let sb = [1i64, 1, 2];
    let x = [2i64, -1, 3];
    let lin: i64 = sb.iter().zip(x.iter()).map(|(s, xi)| s * xi).sum();
    let diag: i64 = b.iter().zip(x.iter()).map(|(bi, xi)| bi * xi * xi).sum();
    let norm_sq: i64 = x.iter().map(|xi| xi * xi).sum();
    assert!(rat(lin * lin - diag, 1) <= &lam * rat(norm_sq, 1));

    // 3b. Exact rational secular attainment fixture: b = [1, 4] (sqrt(b) = [1, 2]), lambda = 2:
    //     sec_sum = 1/3 + 4/6 = 1 exactly, and attaining vector x_i = sqrt(b_i) / (lambda + b_i) = [1/3, 1/3]
    //     achieves EXACT equality (sum sqrt(b_i) x_i)^2 - sum b_i x_i^2 == lambda * sum x_i^2.
    let b_eq = [1i64, 4];
    let sb_eq = [1i64, 2];
    let lam_eq = rat(2, 1);
    let sec_eq: BigRational = b_eq
        .iter()
        .map(|&bi| rat(bi, 1) / (&lam_eq + rat(bi, 1)))
        .sum();
    assert_eq!(sec_eq, BigRational::one());
    let x_att: Vec<BigRational> = sb_eq
        .iter()
        .zip(b_eq.iter())
        .map(|(&s, &bi)| rat(s, 1) / (&lam_eq + rat(bi, 1)))
        .collect();
    let lin_att: BigRational = sb_eq
        .iter()
        .zip(x_att.iter())
        .map(|(&s, xi)| rat(s, 1) * xi)
        .sum();
    let diag_att: BigRational = b_eq
        .iter()
        .zip(x_att.iter())
        .map(|(&bi, xi)| rat(bi, 1) * xi * xi)
        .sum();
    let norm_att: BigRational = x_att.iter().map(|xi| xi * xi).sum();
    assert_eq!(&lin_att * &lin_att - diag_att, &lam_eq * norm_att);
}

#[test]
fn h6_high_tail_agmon_non_shrinkage_and_schur_test() {
    // 1. Pure high-tail shell 4 < |k|_inf <= 48 with resolvent weight f_k = 1 / (|k|^2 (1 + |k|^2/256)):
    //    exploit exact O_h symmetry (0 <= kx <= ky <= kz <= 48) and verify the multiplicity formula
    //    against brute-force enumeration on 4 < |k|_inf <= 8 first, then assert ratio > 0.288 > 0.149.
    let oh_mult = |kx: i32, ky: i32, kz: i32| -> f64 {
        let nz = (kx != 0) as u32 + (ky != 0) as u32 + (kz != 0) as u32;
        let perms = if kx == ky && ky == kz {
            1.0
        } else if kx == ky || ky == kz {
            3.0
        } else {
            6.0
        };
        perms * (1u32 << nz) as f64
    };

    // Sanity check: O_h-folded sum matches brute-force sum on 4 < |k|_inf <= 8.
    let mut brute_count = 0i64;
    for kx in -8i32..=8 {
        for ky in -8i32..=8 {
            for kz in -8i32..=8 {
                if kx.abs().max(ky.abs()).max(kz.abs()) > 4 {
                    brute_count += 1;
                }
            }
        }
    }
    let mut folded_count = 0i64;
    for kx in 0i32..=8 {
        for ky in kx..=8 {
            for kz in ky..=8 {
                if kz > 4 {
                    folded_count += oh_mult(kx, ky, kz) as i64;
                }
            }
        }
    }
    assert_eq!(brute_count, folded_count);

    let mut sum_f = 0.0f64;
    let mut sum_k2_f2 = 0.0f64;
    let mut sum_k4_f2 = 0.0f64;
    for kx in 0i32..=48 {
        for ky in kx..=48 {
            for kz in ky..=48 {
                if kz <= 4 {
                    continue;
                }
                let mult = oh_mult(kx, ky, kz);
                let k2 = (kx * kx + ky * ky + kz * kz) as f64;
                let fk = 1.0 / (k2 * (1.0 + k2 / 256.0));
                sum_f += mult * fk;
                sum_k2_f2 += mult * k2 * fk * fk;
                sum_k4_f2 += mult * k2 * k2 * fk * fk;
            }
        }
    }
    let ratio = sum_f
        / ((2.0 * std::f64::consts::PI).powf(1.5) * sum_k2_f2.powf(0.25) * sum_k4_f2.powf(0.25));
    assert!(
        ratio > 0.288,
        "expected high-tail Agmon ratio > 0.288 (well above 0.149), got {ratio}"
    );

    // 2. Exact rational symmetric Schur test on 3x3 nonnegative matrix with weights v = (1, 2, 3):
    let k = [[2i64, 1, 1], [1, 3, 2], [1, 2, 4]];
    let v = [1i64, 2, 3];
    // Row sums K v: [7, 13, 17]; ratios (K v)_i / v_i = [7, 13/2, 17/3] -> max = 7.
    let lam = rat(7, 1);
    for i in 0..3 {
        let row_sum: i64 = (0..3).map(|j| k[i][j] * v[j]).sum();
        assert!(rat(row_sum, v[i]) <= lam);
    }
    for x in [[1i64, 1, 1], [3, -2, 5], [0, 4, -7]] {
        let mut quad = 0i64;
        for i in 0..3 {
            for j in 0..3 {
                quad += k[i][j] * x[i] * x[j];
            }
        }
        let nsq: i64 = x.iter().map(|xi| xi * xi).sum();
        assert!(rat(quad, 1) <= &lam * rat(nsq, 1));
    }
}
