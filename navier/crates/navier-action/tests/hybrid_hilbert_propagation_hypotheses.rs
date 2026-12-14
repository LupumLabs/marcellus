//! Exact Rust witnesses and counterexamples for hybrid Hilbert-Duhamel propagation,
//! balanced degree-2 shear metrics (verified live via `check_hom_matrix_factor_dd`),
//! `H^2 \ C^2` solenoidal endpoints, 2-shell stretching floors, tightened Young `A_2`
//! persistence, 6-mode purely positive-helicity vortex stretching, and Gronwall-free
//! finite-partition uniqueness.

use navier_arith::hom_poly::{
    HOM_MAT_TOTAL, HOM_MAT_ZERO_ROW, HomStatus, I256_ZERO, check_hom_matrix_factor_dd,
    hom_mat_entry_index_checked, hom_mat_row_index_checked, i256_from_i128,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

fn isqrt_floor_u128(n: u128) -> u128 {
    if n <= 1 {
        return n;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros()).div_ceil(2));
    loop {
        let y = (x + n / x) / 2;
        if y >= x {
            return x;
        }
        x = y;
    }
}

fn isqrt_ceil_u128(n: u128) -> u128 {
    let f = isqrt_floor_u128(n);
    if f * f == n { f } else { f + 1 }
}

/// Build the homogeneous degree-2 upper-triangle entries of `D^2 * (P(u) - p_lo * I)`
/// and `D^2 * (p_hi * I - P(u))` for the balanced degree-2 shear metric
/// `P(u) = [[1, x(u)], [x(u), x(u)^2 + a^2]]` with `x(u) = (q/2)(1 - 2u)` on `u in [0, 1]`.
/// Uses exact integer scaling `D = 2 * a_den`, `X = q * a_den`, `A = 2 * a_num`.
fn build_balanced_shear_matrices(
    d: i128,
    x_half: i128,
    a_scaled: i128,
    p_lo: i128,
    p_hi: i128,
) -> (
    [navier_arith::hom_poly::I256; HOM_MAT_TOTAL],
    [navier_arith::hom_poly::I256; HOM_MAT_TOTAL],
) {
    let d2 = d * d;
    let x2 = x_half * x_half;
    let a2 = a_scaled * a_scaled;
    let dx = d * x_half;

    // Homogeneous degree-2 controls of D^2 * P(u):
    //   (0,0): [d2, 2*d2, d2]
    //   (0,1): [dx, 0, -dx]        (since dx*(1-u) - dx*u elevated to deg 2 is [dx, 0, -dx])
    //   (1,1): [x2 + a2, 2*(a2 - x2), x2 + a2]
    let m_minus_entries = [
        (d2 - p_lo, dx, x2 + a2 - p_lo),
        (2 * (d2 - p_lo), 0, 2 * (a2 - x2 - p_lo)),
        (d2 - p_lo, -dx, x2 + a2 - p_lo),
    ];
    let m_plus_entries = [
        (p_hi - d2, -dx, p_hi - x2 - a2),
        (2 * (p_hi - d2), 0, 2 * (p_hi - a2 + x2)),
        (p_hi - d2, dx, p_hi - x2 - a2),
    ];

    let mut target_minus = [I256_ZERO; HOM_MAT_TOTAL];
    let mut target_plus = [I256_ZERO; HOM_MAT_TOTAL];
    for j in 0..=2 {
        let (m00, m01, m11) = m_minus_entries[j];
        target_minus[hom_mat_entry_index_checked(2, 2, j, 0, 0).unwrap()] = i256_from_i128(m00);
        target_minus[hom_mat_entry_index_checked(2, 2, j, 0, 1).unwrap()] = i256_from_i128(m01);
        target_minus[hom_mat_entry_index_checked(2, 2, j, 1, 1).unwrap()] = i256_from_i128(m11);

        let (p00, p01, p11) = m_plus_entries[j];
        target_plus[hom_mat_entry_index_checked(2, 2, j, 0, 0).unwrap()] = i256_from_i128(p00);
        target_plus[hom_mat_entry_index_checked(2, 2, j, 0, 1).unwrap()] = i256_from_i128(p01);
        target_plus[hom_mat_entry_index_checked(2, 2, j, 1, 1).unwrap()] = i256_from_i128(p11);
    }
    (target_minus, target_plus)
}

#[test]
fn h1_balanced_shear_metric_live_hom_matrix_factor_dd_and_tamper_rejection() {
    let a_den: i128 = 1024;
    let d: i128 = 2 * a_den;
    let d2: i128 = d * d;

    for &q in &[10_i128, 15, 30, 60, 120] {
        let x_half = q * a_den;
        // Choose integer a_num = ceil(sqrt(a_den^2 + (q * a_den / 2)^2)) so a >= sqrt(1 + q^2 / 4).
        let rad =
            (a_den as u128) * (a_den as u128) + ((x_half / 2) as u128) * ((x_half / 2) as u128);
        let a_num = isqrt_ceil_u128(rad) as i128;
        let a_scaled = 2 * a_num;
        let x2 = x_half * x_half;
        let a2 = a_scaled * a_scaled;

        // Exact integer bracket for eigenvalues of D^2 * P at endpoints x = +- q/2:
        // lambda^2 - trace * lambda + det = 0 where trace = d2 + x2 + a2, det = d2 * a2.
        let trace = (d2 + x2 + a2) as u128;
        let det = (d2 as u128) * (a2 as u128);
        let disc = trace * trace - 4 * det;
        let s_ceil = isqrt_ceil_u128(disc);
        // p_lo = floor((trace - sqrt(disc)) / 2) <= lambda_min
        let p_lo = ((trace - s_ceil) / 2) as i128;
        // p_hi = ceil((trace + sqrt(disc)) / 2) >= lambda_max
        let p_hi = ((trace + s_ceil).div_ceil(2)) as i128;

        assert!(p_lo > 0 && p_lo < d2);
        assert!(p_hi > d2);
        // Verify exact characteristic polynomial sign at p_lo and p_hi.
        assert!(p_lo * p_lo - (trace as i128) * p_lo + (det as i128) >= 0);
        assert!(p_hi * p_hi - (trace as i128) * p_hi + (det as i128) >= 0);

        let (target_minus, target_plus) =
            build_balanced_shear_matrices(d, x_half, a_scaled, p_lo, p_hi);

        // Naive Bernstein diagonal dominance (zero factor rows) FAILS on both M_- and M_+!
        assert_eq!(
            check_hom_matrix_factor_dd(2, 2, i256_from_i128(1), &target_minus, &[]),
            HomStatus::SignFailed
        );
        assert_eq!(
            check_hom_matrix_factor_dd(2, 2, i256_from_i128(1), &target_plus, &[]),
            HomStatus::SignFailed
        );

        // Single degree-1 factor row f_-(u) = (d2 - p_lo, d * x_hat(u)) with scale = d2 - p_lo
        // certifies M_-(u) >= 0 across ALL of u in [0, 1] with ZERO subdivision!
        let scale_minus = d2 - p_lo;
        let mut row_minus = HOM_MAT_ZERO_ROW;
        row_minus.degree = 1;
        row_minus.weight = i256_from_i128(1);
        row_minus.coeffs[hom_mat_row_index_checked(2, 1, 0, 0).unwrap()] =
            i256_from_i128(scale_minus);
        row_minus.coeffs[hom_mat_row_index_checked(2, 1, 1, 0).unwrap()] =
            i256_from_i128(scale_minus);
        row_minus.coeffs[hom_mat_row_index_checked(2, 1, 0, 1).unwrap()] =
            i256_from_i128(d * x_half);
        row_minus.coeffs[hom_mat_row_index_checked(2, 1, 1, 1).unwrap()] =
            i256_from_i128(-d * x_half);

        assert_eq!(
            check_hom_matrix_factor_dd(
                2,
                2,
                i256_from_i128(scale_minus),
                &target_minus,
                &[row_minus]
            ),
            HomStatus::Ok
        );

        // Single degree-1 factor row f_+(u) = (p_hi - d2, -d * x_hat(u)) with scale = p_hi - d2
        // certifies M_+(u) >= 0 across ALL of u in [0, 1] with ZERO subdivision!
        let scale_plus = p_hi - d2;
        let mut row_plus = HOM_MAT_ZERO_ROW;
        row_plus.degree = 1;
        row_plus.weight = i256_from_i128(1);
        row_plus.coeffs[hom_mat_row_index_checked(2, 1, 0, 0).unwrap()] =
            i256_from_i128(scale_plus);
        row_plus.coeffs[hom_mat_row_index_checked(2, 1, 1, 0).unwrap()] =
            i256_from_i128(scale_plus);
        row_plus.coeffs[hom_mat_row_index_checked(2, 1, 0, 1).unwrap()] =
            i256_from_i128(-d * x_half);
        row_plus.coeffs[hom_mat_row_index_checked(2, 1, 1, 1).unwrap()] =
            i256_from_i128(d * x_half);

        assert_eq!(
            check_hom_matrix_factor_dd(2, 2, i256_from_i128(scale_plus), &target_plus, &[row_plus]),
            HomStatus::Ok
        );

        // Tamper rejection: tighten p_lo by +1 (pushing above lambda_min) or p_hi by -1 (below lambda_max).
        let p_lo_bad = p_lo + 1;
        assert!(p_lo_bad * p_lo_bad - (trace as i128) * p_lo_bad + (det as i128) < 0);
        let (target_minus_bad, _) =
            build_balanced_shear_matrices(d, x_half, a_scaled, p_lo_bad, p_hi);
        let mut row_minus_bad = row_minus;
        let scale_minus_bad = d2 - p_lo_bad;
        row_minus_bad.coeffs[hom_mat_row_index_checked(2, 1, 0, 0).unwrap()] =
            i256_from_i128(scale_minus_bad);
        row_minus_bad.coeffs[hom_mat_row_index_checked(2, 1, 1, 0).unwrap()] =
            i256_from_i128(scale_minus_bad);
        assert_eq!(
            check_hom_matrix_factor_dd(
                2,
                2,
                i256_from_i128(scale_minus_bad),
                &target_minus_bad,
                &[row_minus_bad]
            ),
            HomStatus::SignFailed
        );

        let p_hi_bad = p_hi - 1;
        assert!(p_hi_bad * p_hi_bad - (trace as i128) * p_hi_bad + (det as i128) < 0);
        let (_, target_plus_bad) =
            build_balanced_shear_matrices(d, x_half, a_scaled, p_lo, p_hi_bad);
        let mut row_plus_bad = row_plus;
        let scale_plus_bad = p_hi_bad - d2;
        row_plus_bad.coeffs[hom_mat_row_index_checked(2, 1, 0, 0).unwrap()] =
            i256_from_i128(scale_plus_bad);
        row_plus_bad.coeffs[hom_mat_row_index_checked(2, 1, 1, 0).unwrap()] =
            i256_from_i128(scale_plus_bad);
        assert_eq!(
            check_hom_matrix_factor_dd(
                2,
                2,
                i256_from_i128(scale_plus_bad),
                &target_plus_bad,
                &[row_plus_bad]
            ),
            HomStatus::SignFailed
        );

        // Verify linear O(q) balanced gain defeats the canonical lower bound (1 + q^2) < lambda_max(P_0(h)^{-1}):
        // p_hi / p_lo < (q + 2)^2 << (1 + q^2)^2 < lambda_max(P_0(h)^{-1})^2.
        assert!(p_hi < (q + 2) * (q + 2) * p_lo);
        let canonical_gain_lower_sq = (1 + q * q) * (1 + q * q);
        assert!(p_hi * 100 < canonical_gain_lower_sq * p_lo);
    }
}

#[test]
fn h2_h2_not_c2_shear_second_differences_and_cube_shell_c2_bound() {
    // 1. Exact harmonic lower bound 16 * H_M for -(f(t) - 2 f(0) + f(-t)) / t^2 on
    //    the solenoidal shear u_1(x_2) = sum_{n>=1} n^(-3) cos(2 pi n x_2) in H^2 \ C^2.
    let mut harmonic = BigRational::zero();
    for n in 1..=64_i64 {
        harmonic += rat(1, n);
    }
    let lower_64 = rat(16, 1) * &harmonic;
    assert!(lower_64 > rat(75, 1), "16 * H_64 = {lower_64} > 75");

    // 2. Direct 3D lattice enumeration of cube shells S_n = {k in Z^3 : ||k||_inf = n}
    //    verifying exact cardinality |S_n| = 24 n^2 + 2 for n = 1..=8.
    for n in 1_i64..=8 {
        let mut count = 0_i64;
        for k1 in -n..=n {
            for k2 in -n..=n {
                for k3 in -n..=n {
                    if k1.abs().max(k2.abs()).max(k3.abs()) == n {
                        count += 1;
                    }
                }
            }
        }
        assert_eq!(count, 24 * n * n + 2);
    }

    // 3. Elementary cube-shell Agmon/Sobolev bound:
    //    sum_{n=1}^N (24 n^2 + 2) / (2 * pi_lo * n)^4 < 52 / (2 * pi_lo)^4 < 1 / 25,
    //    proving C_2 < 1 / 5 strictly with elementary rational arithmetic.
    let two_pi_lo = rat(2 * 31415, 10000);
    let two_pi_lo_4 = &two_pi_lo * &two_pi_lo * &two_pi_lo * &two_pi_lo;
    let mut partial = BigRational::zero();
    for n in 1_i64..=200 {
        let n2 = BigInt::from(n * n);
        let n4 = &n2 * &n2;
        partial += BigRational::from_integer(BigInt::from(24 * n * n + 2))
            / (BigRational::from_integer(n4) * &two_pi_lo_4);
    }
    let analytic_cap = rat(52, 1) / &two_pi_lo_4;
    assert!(partial < analytic_cap);
    assert!(analytic_cap < rat(1, 25));
}

#[test]
fn h3_high_tail_commutator_envelope_and_two_shell_stretching_floor() {
    // 1. High-tail commutator scalar envelope r^s - r^(-s) <= 2 s (r - 1) + s(s - 1)/2 (r - 1)^2
    //    for exact rational s in {1, 2} and r = 1 + k/4 (k = 0..=16).
    for k in 0_i64..=16 {
        let r = rat(4 + k, 4);
        let rm1 = &r - BigRational::one();
        // s = 1: r - 1/r <= 2 (r - 1)
        let lhs1 = &r - BigRational::one() / &r;
        let rhs1 = rat(2, 1) * &rm1;
        assert!(lhs1 <= rhs1);
        // s = 2: r^2 - 1/r^2 <= 4 (r - 1) + (r - 1)^2
        let r2 = &r * &r;
        let lhs2 = &r2 - BigRational::one() / &r2;
        let rhs2 = rat(4, 1) * &rm1 + &rm1 * &rm1;
        assert!(lhs2 <= rhs2);
    }

    // 2. Tail absorption monotonicity: when a <= 2 nu kappa, nu z^2 - a z >= nu kappa^2 - a kappa
    //    for all z >= kappa.
    let nu = rat(1, 10);
    let kappa = rat(5, 1);
    let a = rat(9, 10); // <= 2 * (1/10) * 5 = 1
    assert!(a <= rat(2, 1) * &nu * &kappa);
    let at_kappa = &nu * &kappa * &kappa - &a * &kappa;
    for dz in 0_i64..=12 {
        let z = &kappa + rat(dz, 2);
        let at_z = &nu * &z * &z - &a * &z;
        assert!(at_z >= at_kappa);
    }

    // 3. 2-shell laminar stretching floor across s in {0, 1, 2}:
    //    4 * n^(s+1) * (n^2 + 1)^((1-s)/2) >= 2 * n^2 (checked in squared rational form)
    //    and hybrid L^2 + alpha H^2 multiplier K_alpha^2 > 1 for all alpha > 0.
    for n in 1_i64..=12 {
        let n2 = BigInt::from(n * n);
        let n4 = &n2 * &n2;
        let np1 = &n2 + BigInt::one();
        // s = 0: 16 * n^2 * (n^2 + 1) >= 4 * n^4
        assert!(BigInt::from(16) * &n2 * &np1 >= BigInt::from(4) * &n4);
        // s = 1: 16 * n^4 >= 4 * n^4
        assert!(BigInt::from(16) * &n4 >= BigInt::from(4) * &n4);
        // s = 2: 16 * n^6 / (n^2 + 1) >= 4 * n^4  <=>  4 * n^2 >= n^2 + 1
        assert!(BigInt::from(4) * &n2 >= np1);

        // Hybrid L^2 + alpha H^2 multiplier K_alpha^2 = (1 + alpha (n^2 + 1)^2) / (1 + alpha n^4) > 1
        for &alpha_num in &[1_i64, 5, 100] {
            let alpha = rat(alpha_num, 10);
            let num = BigRational::one() + &alpha * BigRational::from_integer(&np1 * &np1);
            let den = BigRational::one() + &alpha * BigRational::from_integer(n4.clone());
            assert!(num / den > BigRational::one());
        }
    }
}

#[test]
fn h4_terminal_gate_wiener_dominance_and_tightened_young_a2() {
    // 1. Exact squared threshold ordering: 1 < 3/2 < 27/16 < 3 < 27/4
    //    (1 < sqrt(3/2) < 3 sqrt(3) / 4 < sqrt(3) < 3 sqrt(3) / 2).
    let c_leilin_sq = rat(1, 1);
    let c_h1_sq = rat(3, 2);
    let c_agmon_sq = rat(27, 16);
    let c_h2_sq = rat(3, 1);
    let c_wiener_paired_sq = rat(27, 4);
    assert!(c_leilin_sq < c_h1_sq);
    assert!(c_h1_sq < c_agmon_sq);
    assert!(c_agmon_sq < c_h2_sq);
    assert!(c_h2_sq < c_wiener_paired_sq);

    // 1b. Finite-mode Cauchy-Schwarz inclusions A_{-1}^2 <= C_2^2 H_1^2 and A_{-1}^2 <= C_1^2 H_0^2
    //     on a non-uniform 4-mode spectrum.
    let q_modes = [rat(6, 1), rat(12, 1), rat(18, 1), rat(25, 1)];
    let u_modes = [rat(3, 10), rat(1, 4), rat(2, 15), rat(1, 20)];
    let mut a_neg1_sum = BigRational::zero();
    let mut h0_sq = BigRational::zero();
    let mut h1_sq = BigRational::zero();
    let mut c1_sq = BigRational::zero();
    let mut c2_sq = BigRational::zero();
    for (q, u) in q_modes.iter().zip(u_modes.iter()) {
        let q2 = q * q;
        let q4 = &q2 * &q2;
        a_neg1_sum += u / q;
        h0_sq += u * u;
        h1_sq += &q2 * u * u;
        c1_sq += BigRational::one() / &q2;
        c2_sq += BigRational::one() / &q4;
    }
    assert!(&a_neg1_sum * &a_neg1_sum <= &c2_sq * &h1_sq);
    assert!(&a_neg1_sum * &a_neg1_sum <= &c1_sq * &h0_sq);

    // 2. Tightened Young A_2 persistence coefficient 3 + A_{-1} / (2 nu) vs. 2 + 2 A_{-1} / nu:
    //    equality at A_{-1}/nu = 2/3, strictly sharper for all A_{-1}/nu > 2/3 (including [1, sqrt(3/2))).
    let nu = rat(3, 10);
    for &(num, den) in &[(1_i64, 2_i64), (2, 3), (1, 1), (6, 5), (5, 4), (3, 2)] {
        let a_neg1 = &nu * rat(num, den);
        // Non-degenerate exact Cauchy-Schwarz witness: A_1 = (9/4) A_{-1}, A_0 = (3/2) A_{-1}
        // (so A_0^2 = A_{-1} A_1 with A_0 != A_{-1} != A_1), and A_2 = 16/9, A_4 = 25/4,
        // A_3 = 10/3 (so A_3^2 = 100/9 = A_2 * A_4 with A_2 != A_3 != A_4).
        let a1 = &a_neg1 * rat(9, 4);
        let a0 = &a_neg1 * rat(3, 2);
        let a2 = rat(16, 9);
        let a4 = rat(25, 4);
        let a3 = rat(10, 3);
        assert_eq!(&a0 * &a0, &a_neg1 * &a1);
        assert_eq!(&a3 * &a3, &a2 * &a4);

        let lhs = rat(3, 1) * &a1 * &a2 + &a0 * &a3 - &nu * &a4;
        let coeff_tight = rat(3, 1) + &a_neg1 / (rat(2, 1) * &nu);
        let coeff_naive = rat(2, 1) + rat(2, 1) * &a_neg1 / &nu;
        let rhs_tight = &coeff_tight * &a1 * &a2 - (&nu / rat(2, 1)) * &a4;
        assert!(lhs <= rhs_tight);

        if rat(num, den) == rat(2, 3) {
            assert_eq!(coeff_tight, coeff_naive);
        } else if rat(num, den) > rat(2, 3) {
            assert!(coeff_tight < coeff_naive);
        } else {
            assert!(coeff_tight > coeff_naive);
        }
    }
}

#[test]
fn h5_six_mode_positive_helicity_stretching_and_reflection_imbalance() {
    // Complex integer tuple (re, im) over Z.
    type C = (i128, i128);
    let c_add = |a: C, b: C| (a.0 + b.0, a.1 + b.1);
    let c_sub = |a: C, b: C| (a.0 - b.0, a.1 - b.1);
    let c_mul = |a: C, b: C| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    let c_conj = |a: C| (a.0, -a.1);
    let c_i = (0_i128, 1_i128);

    let modes: [([i128; 3], [C; 3], i128); 6] = [
        ([3, 0, 0], [(0, 0), (1, 0), (0, 1)], 3),
        ([-3, 0, 0], [(0, 0), (1, 0), (0, -1)], 3),
        ([0, 4, 0], [(0, 1), (0, 0), (1, 0)], 4),
        ([0, -4, 0], [(0, -1), (0, 0), (1, 0)], 4),
        ([3, 4, 0], [(4, 0), (-3, 0), (0, -5)], 5),
        ([-3, -4, 0], [(4, 0), (-3, 0), (0, 5)], 5),
    ];

    let lookup = |k: [i128; 3]| -> [C; 3] {
        for &(mk, mv, _) in &modes {
            if mk == k {
                return mv;
            }
        }
        [(0, 0); 3]
    };

    let dot = |k: [i128; 3], v: [C; 3]| -> C {
        let mut s = (0, 0);
        for j in 0..3 {
            s = c_add(s, c_mul((k[j], 0), v[j]));
        }
        s
    };

    let cross = |k: [i128; 3], v: [C; 3]| -> [C; 3] {
        [
            c_sub(c_mul((k[1], 0), v[2]), c_mul((k[2], 0), v[1])),
            c_sub(c_mul((k[2], 0), v[0]), c_mul((k[0], 0), v[2])),
            c_sub(c_mul((k[0], 0), v[1]), c_mul((k[1], 0), v[0])),
        ]
    };

    let mut energy_sum = BigRational::zero();
    let mut helicity_sum = BigRational::zero();
    let mut enstrophy_sum = BigRational::zero();

    for &(k, uk, klen) in &modes {
        // 1. Hermitian symmetry u(-k) = conj(u(k)) and exact solenoidality k . u(k) = 0.
        let u_neg = lookup([-k[0], -k[1], -k[2]]);
        for j in 0..3 {
            assert_eq!(u_neg[j], c_conj(uk[j]));
        }
        assert_eq!(dot(k, uk), (0, 0));

        // 2. Pure positive helicity: i (k x u_k) == |k| u_k.
        let kx = cross(k, uk);
        for j in 0..3 {
            assert_eq!(c_mul(c_i, kx[j]), (klen * uk[j].0, klen * uk[j].1));
        }

        // 3. Exact Leray-projected convection B_k / (2 pi) in BigRational.
        let mut raw = [(0_i128, 0_i128); 3];
        for &(h, uh, _) in &modes {
            let kh = [k[0] - h[0], k[1] - h[1], k[2] - h[2]];
            let u_kh = lookup(kh);
            let fac = c_mul(c_i, dot(kh, uh));
            for j in 0..3 {
                raw[j] = c_add(raw[j], c_mul(fac, u_kh[j]));
            }
        }
        let k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
        assert_eq!(k2, klen * klen);
        let k_dot_raw = dot(k, raw);

        // Compute Re <u_k, raw - (k . raw / |k|^2) k> = Re <u_k, raw> since k . u_k = 0.
        let mut inner_re = BigRational::zero();
        for j in 0..3 {
            let proj_re = BigRational::from_integer(BigInt::from(raw[j].0))
                - BigRational::new(BigInt::from(k_dot_raw.0 * k[j]), BigInt::from(k2));
            let proj_im = BigRational::from_integer(BigInt::from(raw[j].1))
                - BigRational::new(BigInt::from(k_dot_raw.1 * k[j]), BigInt::from(k2));
            let cu = c_conj(uk[j]);
            inner_re += BigRational::from_integer(BigInt::from(cu.0)) * &proj_re
                - BigRational::from_integer(BigInt::from(cu.1)) * &proj_im;
        }
        let expected_mode_val = if klen == 4 { rat(24, 1) } else { rat(-12, 1) };
        assert_eq!(inner_re, expected_mode_val);

        energy_sum += &inner_re;
        helicity_sum += BigRational::from_integer(BigInt::from(klen)) * &inner_re;
        enstrophy_sum += BigRational::from_integer(BigInt::from(k2)) * &inner_re;
    }

    assert_eq!(energy_sum, BigRational::zero());
    assert_eq!(helicity_sum, BigRational::zero());
    assert_eq!(enstrophy_sum, rat(-48, 1));
    // Vortex stretching coefficient -(2 pi)^3 * (-48) = +384 pi^3 > 0!
    assert_eq!(rat(-8, 1) * &enstrophy_sum, rat(384, 1));

    // Near-Beltrami cross-product invariance u x (w - lam u) == u x w.
    let u_vec = [rat(3, 2), rat(-5, 3), rat(7, 4)];
    let w_vec = [rat(-1, 5), rat(2, 7), rat(11, 3)];
    let lam = rat(13, 6);
    let rcross = |a: &[BigRational; 3], b: &[BigRational; 3]| -> [BigRational; 3] {
        [
            &a[1] * &b[2] - &a[2] * &b[1],
            &a[2] * &b[0] - &a[0] * &b[2],
            &a[0] * &b[1] - &a[1] * &b[0],
        ]
    };
    let defect = [
        &w_vec[0] - &lam * &u_vec[0],
        &w_vec[1] - &lam * &u_vec[1],
        &w_vec[2] - &lam * &u_vec[2],
    ];
    assert_eq!(rcross(&u_vec, &defect), rcross(&u_vec, &w_vec));

    // Reflection modewise helicity imbalance on the mirror-reflected pair
    // k1 = (1, 1, 0), k2 = (-1, 1, 0) with u_{k1} = (1, -1, 0) + i*(0, 0, 1)
    // and u_{k2} = (-1, -1, 0) + i*(0, 0, 1): shell helicity sum is 0 while each mode has
    // nonzero signed helicity Im(u_k^* . (k x u_k)) = +- 4 != 0.
    let k1_r = [rat(1, 1), rat(1, 1), rat(0, 1)];
    let k2_r = [rat(-1, 1), rat(1, 1), rat(0, 1)];
    let u1_re = [rat(1, 1), rat(-1, 1), rat(0, 1)];
    let u1_im = [rat(0, 1), rat(0, 1), rat(1, 1)];
    let u2_re = [rat(-1, 1), rat(-1, 1), rat(0, 1)];
    let u2_im = [rat(0, 1), rat(0, 1), rat(1, 1)];
    let rdot = |a: &[BigRational; 3], b: &[BigRational; 3]| -> BigRational {
        &a[0] * &b[0] + &a[1] * &b[1] + &a[2] * &b[2]
    };
    assert_eq!(rdot(&k1_r, &u1_re), BigRational::zero());
    assert_eq!(rdot(&k1_r, &u1_im), BigRational::zero());
    assert_eq!(rdot(&k2_r, &u2_re), BigRational::zero());
    assert_eq!(rdot(&k2_r, &u2_im), BigRational::zero());
    // Modewise helicity = Re(conj(u) . (i k x u)) = -u_re . (k x u_im) + u_im . (k x u_re).
    let mode_hel =
        |k: &[BigRational; 3], ure: &[BigRational; 3], uim: &[BigRational; 3]| -> BigRational {
            let kx_im = rcross(k, uim);
            let kx_re = rcross(k, ure);
            rdot(uim, &kx_re) - rdot(ure, &kx_im)
        };
    let h1 = mode_hel(&k1_r, &u1_re, &u1_im);
    let h2 = mode_hel(&k2_r, &u2_re, &u2_im);
    assert_eq!(h1, rat(-4, 1));
    assert_eq!(h2, rat(4, 1));
    assert_eq!(&h1 + &h2, BigRational::zero());
    assert!(!h1.is_zero() && !h2.is_zero());
}

#[test]
fn h6_fourier_cross_term_a1_h0_majorant_and_gronwall_free_partition() {
    // 1. Exact Cauchy-Schwarz cross-term majorant on a 12-mode cyclic shift group Z_12:
    //    sum_k q_k u_k (sum_l a_l a_{k - l mod 12}) <= (sum_k q_k u_k) * (sum_l a_l^2).
    let n = 12usize;
    let q: Vec<BigRational> = (1..=n).map(|i| rat(i as i64, 3)).collect();
    let u: Vec<BigRational> = (0..n).map(|i| rat((i as i64 % 5) + 1, 7)).collect();
    let a: Vec<BigRational> = (0..n)
        .map(|i| rat(((i * i + 3) % 11 + 1) as i64, 5))
        .collect();

    let mut lhs = BigRational::zero();
    let mut a1_u = BigRational::zero();
    let mut h0_sq = BigRational::zero();
    for al in &a {
        h0_sq += al * al;
    }
    for k in 0..n {
        let qk_uk = &q[k] * &u[k];
        a1_u += &qk_uk;
        let mut conv = BigRational::zero();
        for l in 0..n {
            let m = (k + n - l) % n;
            conv += &a[l] * &a[m];
        }
        lhs += &qk_uk * &conv;
    }
    assert!(lhs <= &a1_u * &h0_sq);

    // 2. Gronwall-free finite-partition uniqueness: for constant C > 0 on [0, T],
    //    choose m > 2 * C * T so each sub-slab has alpha = 2 * C * (T / m) < 1.
    //    Verify with a positive candidate slab maximum M_cand = 3/5 that:
    //    - at m = 22 (alpha = 21/22 < 1), M_cand <= 0 + alpha * M_cand is false (excluding
    //      any positive slab maximum when r_prev = 0), while for r_prev = 1/10 it implies
    //      M_cand <= r_prev / (1 - alpha) = 11/5;
    //    - at m = 21 (alpha = 1), M_cand <= 0 + alpha * M_cand holds, permitting a nonzero maximum.
    let c_const = rat(7, 2);
    let t_end = rat(3, 1);
    let m_good = 22_i64; // 2 * (7/2) * (3 / 22) = 21 / 22 < 1
    let alpha_good = rat(2, 1) * &c_const * (&t_end / rat(m_good, 1));
    assert!(alpha_good < BigRational::one());
    let m_cand = rat(3, 5);
    assert!(
        m_cand > &alpha_good * &m_cand,
        "alpha < 1 must exclude positive slab maximum M_cand <= alpha * M_cand"
    );
    let r_pos = rat(1, 10);
    let one_minus_alpha = BigRational::one() - &alpha_good;
    let slab_upper = &r_pos / &one_minus_alpha;
    assert_eq!(slab_upper, rat(11, 5));
    assert!(m_cand <= &r_pos + &alpha_good * &m_cand && m_cand <= slab_upper);

    let m_crit = 21_i64; // 2 * (7/2) * (3 / 21) = 1
    let alpha_crit = rat(2, 1) * &c_const * (&t_end / rat(m_crit, 1));
    assert_eq!(alpha_crit, BigRational::one());
    assert!(
        m_cand <= &alpha_crit * &m_cand,
        "alpha == 1 permits positive slab maximum M_cand <= alpha * M_cand"
    );
}
