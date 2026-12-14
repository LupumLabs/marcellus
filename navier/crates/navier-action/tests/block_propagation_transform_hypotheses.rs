//! Executable exact-rational, finite-field, and live `hom_poly` verification companion to
//! `proofs/Navier/BlockPropagationTransformHypotheses.lean`.

use navier_arith::hom_poly::{
    HOM_COEFF_SLOTS, HomPoly, HomStatus, I256, I256_ZERO, hom_add_aligned, hom_controls_nonneg,
    hom_controls_positive, hom_mul, hom_wronskian,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn i256_from_i64(v: i64) -> I256 {
    if v == 0 {
        I256_ZERO
    } else {
        I256 {
            negative: v < 0,
            limbs: [v.unsigned_abs(), 0, 0, 0],
        }
    }
}

fn poly_from_i64(coeffs: &[i64]) -> HomPoly {
    let mut out = HomPoly {
        degree: coeffs.len() - 1,
        coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
    };
    for (i, &c) in coeffs.iter().enumerate() {
        out.coeffs[i] = i256_from_i64(c);
    }
    out
}

fn mat2_mul(a: [[BigRational; 2]; 2], b: [[BigRational; 2]; 2]) -> [[BigRational; 2]; 2] {
    let zero = BigRational::zero();
    let mut c = [[zero.clone(), zero.clone()], [zero.clone(), zero.clone()]];
    for i in 0..2 {
        for j in 0..2 {
            c[i][j] = &a[i][0] * &b[0][j] + &a[i][1] * &b[1][j];
        }
    }
    c
}

fn mat2_transpose(a: [[BigRational; 2]; 2]) -> [[BigRational; 2]; 2] {
    [
        [a[0][0].clone(), a[1][0].clone()],
        [a[0][1].clone(), a[1][1].clone()],
    ]
}

#[test]
fn h1_gram_lyapunov_nonnormal_shear_and_wrapping_loss() {
    // 1. Denominator-free Gram-Lyapunov identity (I1): G^T = G, G A = K, P = G T G.
    let g = [[rat(5, 1), rat(2, 1)], [rat(2, 1), rat(3, 1)]];
    let t = [[rat(4, 1), rat(-1, 1)], [rat(-1, 1), rat(2, 1)]];
    let t_prime = [[rat(1, 2), rat(1, 3)], [rat(1, 3), rat(-1, 4)]];
    let a = [[rat(1, 5), rat(3, 7)], [rat(-2, 5), rat(4, 7)]];
    let k = mat2_mul(g.clone(), a.clone());
    let p = mat2_mul(mat2_mul(g.clone(), t.clone()), g.clone());

    let lhs_a = mat2_mul(mat2_transpose(a.clone()), p.clone());
    let lhs_b = mat2_mul(p.clone(), a.clone());
    let rhs_a = mat2_mul(mat2_mul(mat2_transpose(k.clone()), t.clone()), g.clone());
    let rhs_b = mat2_mul(mat2_mul(g.clone(), t.clone()), k.clone());
    let g_tp_g = mat2_mul(mat2_mul(g.clone(), t_prime.clone()), g.clone());
    for i in 0..2 {
        for j in 0..2 {
            assert_eq!(
                &g_tp_g[i][j] + &lhs_a[i][j] + &lhs_b[i][j],
                &g_tp_g[i][j] + &rhs_a[i][j] + &rhs_b[i][j]
            );
        }
    }

    // Forcing metric y^T P y = r^T T r for r = G y.
    let y = [rat(3, 2), rat(-5, 3)];
    let r = [
        &g[0][0] * &y[0] + &g[0][1] * &y[1],
        &g[1][0] * &y[0] + &g[1][1] * &y[1],
    ];
    let py = [
        &p[0][0] * &y[0] + &p[0][1] * &y[1],
        &p[1][0] * &y[0] + &p[1][1] * &y[1],
    ];
    let tr = [
        &t[0][0] * &r[0] + &t[0][1] * &r[1],
        &t[1][0] * &r[0] + &t[1][1] * &r[1],
    ];
    assert_eq!(
        &y[0] * &py[0] + &y[1] * &py[1],
        &r[0] * &tr[0] + &r[1] * &tr[1]
    );

    // 2. Non-normal 2x2 shear: P'(t) + A^T P(t) + P(t) A == 0 and Y^T P Y == I.
    let k_s = rat(7, 2);
    let tau = rat(3, 5);
    let a_s = [
        [BigRational::zero(), k_s.clone()],
        [BigRational::zero(), BigRational::zero()],
    ];
    let y_s = [
        [BigRational::one(), &k_s * &tau],
        [BigRational::zero(), BigRational::one()],
    ];
    let p_s = [
        [BigRational::one(), -(&k_s * &tau)],
        [
            -(&k_s * &tau),
            BigRational::one() + &k_s * &k_s * &tau * &tau,
        ],
    ];
    let p_sp = [
        [BigRational::zero(), -&k_s],
        [-&k_s, rat(2, 1) * &k_s * &k_s * &tau],
    ];
    let at_p = mat2_mul(mat2_transpose(a_s.clone()), p_s.clone());
    let p_a = mat2_mul(p_s.clone(), a_s.clone());
    let yt_p_y = mat2_mul(
        mat2_mul(mat2_transpose(y_s.clone()), p_s.clone()),
        y_s.clone(),
    );
    for i in 0..2 {
        for j in 0..2 {
            assert_eq!(&p_sp[i][j] + &at_p[i][j] + &p_a[i][j], BigRational::zero());
            let expected = if i == j {
                BigRational::one()
            } else {
                BigRational::zero()
            };
            assert_eq!(yt_p_y[i][j], expected);
        }
    }

    // 3. Shear-pair wrapping loss S(q) * S(-q) == I vs Frobenius^2 == 2 + q^2.
    let q = rat(60, 1);
    let s_pos = [
        [BigRational::one(), q.clone()],
        [BigRational::zero(), BigRational::one()],
    ];
    let s_neg = [
        [BigRational::one(), -&q],
        [BigRational::zero(), BigRational::one()],
    ];
    let prod = mat2_mul(s_pos.clone(), s_neg.clone());
    assert_eq!(prod[0][0], BigRational::one());
    assert_eq!(prod[0][1], BigRational::zero());
    assert_eq!(prod[1][0], BigRational::zero());
    assert_eq!(prod[1][1], BigRational::one());
    let frob_sq: BigRational = s_pos
        .iter()
        .flat_map(|row| row.iter())
        .map(|entry| entry * entry)
        .sum();
    assert_eq!(frob_sq, rat(3602, 1));
}

#[test]
fn h2_wiener_shear_transport_peak_and_rational_exp_sandwich() {
    // 1. Viscous Wiener shear rate n - mu * n^2 peaks at 1 / (4 * mu) = R / 4.
    let mu = rat(1, 1600);
    let n_opt = rat(800, 1);
    let peak = &n_opt - &mu * &n_opt * &n_opt;
    assert_eq!(peak, rat(400, 1));
    for n in [1_i64, 100, 799, 800, 801, 1599] {
        let nr = rat(n, 1);
        let rate = &nr - &mu * &nr * &nr;
        assert!(rate > BigRational::zero());
        assert!(rate <= peak);
    }

    // 2. Exact rational Taylor sandwich for exp(x) on 0 <= x < n + 2.
    let x = rat(3, 2);
    let n = 10_usize;
    let mut lower = BigRational::zero();
    let mut x_pow = BigRational::one();
    let mut fact = BigInt::one();
    for k in 0..=n {
        if k > 0 {
            x_pow *= &x;
            fact *= BigInt::from(k);
        }
        lower += &x_pow / BigRational::from_integer(fact.clone());
    }
    let next_term = (&x_pow * &x) / BigRational::from_integer(&fact * BigInt::from(n + 1));
    let n2 = BigRational::from_integer(BigInt::from(n + 2));
    let upper = &lower + &next_term * (&n2 / (&n2 - &x));
    let exp_f64 = 1.5_f64.exp();
    let lo_f64 = lower.numer().to_string().parse::<f64>().unwrap()
        / lower.denom().to_string().parse::<f64>().unwrap();
    let hi_f64 = upper.numer().to_string().parse::<f64>().unwrap()
        / upper.denom().to_string().parse::<f64>().unwrap();
    assert!(lo_f64 <= exp_f64 && exp_f64 <= hi_f64);
    assert!(hi_f64 - lo_f64 < 1e-5);
}

#[test]
fn h3_folded_modular_aliasing_at_4n_and_stress_sector_parity() {
    // Over F_65537 (p = 2^16 + 1), g = 3 is a primitive root.
    // Choose Q = 16 (L = 4 Q = 64), so 8 Q = 128 divides p - 1 = 65536.
    const P: u64 = 65_537;
    let pow_mod = |mut base: u64, mut exp: u64| -> u64 {
        let mut acc = 1u64;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = (acc * base) % P;
            }
            base = (base * base) % P;
            exp >>= 1;
        }
        acc
    };
    let q = 16u64;
    let zeta = pow_mod(3, (P - 1) / (8 * q));
    let zeta_inv = pow_mod(zeta, P - 2);
    assert_eq!((zeta * zeta_inv) % P, 1);
    assert_eq!(pow_mod(zeta, 4 * q), P - 1);

    // Midpoint aliasing: C((2 n + 1) * 2 Q) == 0 for every midpoint n = 0..Q.
    for n in 0..q {
        let exp = (2 * n + 1) * (2 * q);
        let c_val = (pow_mod(zeta, exp) + pow_mod(zeta_inv, exp)) % P;
        assert_eq!(c_val, 0);
    }

    // Strict padding: mode k = 2 Q - 1 < 2 Q does NOT identically vanish on midpoints.
    let non_zero_midpoints = (0..q)
        .filter(|&n| {
            let exp = (2 * n + 1) * (2 * q - 1);
            (pow_mod(zeta, exp) + pow_mod(zeta_inv, exp)) % P != 0
        })
        .count();
    assert_eq!(non_zero_midpoints, q as usize);

    // Reflected midpoint-sector stress multiplication in the product ring F_P x F_P:
    // represent each sector by its pair of values `(v_x, v_{-x})` at reflected points, where
    // the genuine ring automorphism `refl(a, b) = (b, a)` swaps coordinates (fixing even pairs
    // `(e, e)` and negating odd pairs `(o, -o)`). Verify the exact parity of pointwise products.
    let neg = |x: u64| (P - (x % P)) % P;
    let mul = |a: u64, b: u64| ((a as u128 * b as u128) % (P as u128)) as u64;
    let add = |a: u64, b: u64| (a + b) % P;
    let pair_add = |x: (u64, u64), y: (u64, u64)| (add(x.0, y.0), add(x.1, y.1));
    let pair_mul = |x: (u64, u64), y: (u64, u64)| (mul(x.0, y.0), mul(x.1, y.1));
    let pair_neg = |x: (u64, u64)| (neg(x.0), neg(x.1));
    let refl = |x: (u64, u64)| (x.1, x.0);

    let samples: [(u64, u64, u64, u64); 3] = [
        (7, 11, 13, 17),
        (123_456, 654_321, 987_654, 321_987),
        (P - 5, 42, 19, P - 23),
    ];
    for (eu_raw, ou_raw, ev_raw, ov_raw) in samples {
        let eu_s = eu_raw % P;
        let ou_s = ou_raw % P;
        let ev_s = ev_raw % P;
        let ov_s = ov_raw % P;
        let eu = (eu_s, eu_s);
        let ou = (ou_s, neg(ou_s));
        let ev = (ev_s, ev_s);
        let ov = (ov_s, neg(ov_s));
        // Confirm nontrivial reflection automorphism satisfies the Lean theorem hypotheses:
        assert_eq!(refl(eu), eu);
        assert_eq!(refl(ev), ev);
        assert_eq!(refl(ou), pair_neg(ou));
        assert_eq!(refl(ov), pair_neg(ov));
        assert_ne!(refl(ou), ou);

        let u_pair = pair_add(eu, ou);
        let v_pair = pair_add(ev, ov);
        let prod = pair_mul(u_pair, v_pair);
        let even_chan = pair_add(pair_mul(eu, ev), pair_mul(ou, ov));
        let odd_chan = pair_add(pair_mul(eu, ov), pair_mul(ou, ev));
        assert_eq!(prod, pair_add(even_chan, odd_chan));
        assert_eq!(refl(even_chan), even_chan);
        assert_eq!(refl(odd_chan), pair_neg(odd_chan));
        assert_eq!(refl(prod), pair_mul(refl(u_pair), refl(v_pair)));
        assert_eq!(refl(prod), pair_add(even_chan, pair_neg(odd_chan)));
    }

    // Checkerboard annihilator & half-period shift sign flip on all-odd modes.
    for k1 in -3_i64..=3 {
        for k2 in -3_i64..=3 {
            for k3 in -3_i64..=3 {
                let even_pairs = (k1 + k2) % 2 == 0 && (k1 + k3) % 2 == 0 && (k2 + k3) % 2 == 0;
                let same_parity =
                    k1.rem_euclid(2) == k2.rem_euclid(2) && k2.rem_euclid(2) == k3.rem_euclid(2);
                assert_eq!(even_pairs, same_parity);
                if k1.rem_euclid(2) == 1 && k2.rem_euclid(2) == 1 && k3.rem_euclid(2) == 1 {
                    assert_eq!((k1 + k2 + k3).rem_euclid(2), 1);
                }
            }
        }
    }
}

#[test]
fn h4_rational_slab_live_hom_wronskian_and_supersolution_check() {
    // 1. Live `hom_wronskian(P, Q)` on degree-1 P(u) = (1 - u) + 3 u (coeffs [1, 3])
    //    and degree-2 Q(u) = 2 (1 - u)^2 + 3 u (1 - u) + 4 u^2 (coeffs [2, 3, 4]).
    //    Verify `hom_wronskian(P, Q) = P'(u) Q(u) - P(u) Q'(u)` pointwise at u = 0, 1/4, 1/2, 3/4, 1.
    let p = poly_from_i64(&[1, 3]);
    let q = poly_from_i64(&[2, 3, 4]);
    assert_eq!(hom_controls_positive(&q), HomStatus::Ok);
    let w_res = hom_wronskian(&p, &q);
    assert_eq!(w_res.status, HomStatus::Ok);
    let w = w_res.poly;
    assert_eq!(w.degree, 2);

    // Evaluate unnormalized homogeneous polynomial sum c_k u^k (1 - u)^(d - k) at u = 0, 1/2, 1.
    let eval_hom = |poly: &HomPoly, u: &BigRational| -> BigRational {
        let one_minus_u = BigRational::one() - u;
        let mut acc = BigRational::zero();
        for k in 0..=poly.degree {
            let c = poly.coeffs[k];
            assert_eq!(
                &c.limbs[1..4],
                &[0, 0, 0],
                "unexpected high limb in eval_hom"
            );
            let mag = BigInt::from(c.limbs[0]);
            let ci = if c.negative { -mag } else { mag };
            let mut term = BigRational::from_integer(ci);
            for _ in 0..k {
                term *= u;
            }
            for _ in 0..(poly.degree - k) {
                term *= &one_minus_u;
            }
            acc += term;
        }
        acc
    };

    // Exact analytic P(u) = 1 + 2 u, P'(u) = 2; Q(u) = 2 - u + 3 u^2, Q'(u) = -1 + 6 u.
    // Check Q(u) P'(u) - P(u) Q'(u) = (2 - u + 3 u^2)*2 - (1 + 2 u)*(-1 + 6 u) = 5 - 6 u - 6 u^2.
    for num in 0..=4 {
        let u = rat(num, 4);
        let pv = BigRational::one() + rat(2, 1) * &u;
        let dpv = rat(2, 1);
        let qv = rat(2, 1) - &u + rat(3, 1) * &u * &u;
        let dqv = rat(-1, 1) + rat(6, 1) * &u;
        assert_eq!(eval_hom(&p, &u), pv);
        assert_eq!(eval_hom(&q, &u), qv);
        // `hom_wronskian(f, g)` computes `f' g - f g'`.
        let expected_wronskian = &dpv * &qv - &pv * &dqv;
        assert_eq!(eval_hom(&w, &u), expected_wronskian);
    }

    // 1b. Boundary & error tests on live `hom_wronskian`:
    //     degree-(0, 0) constants have identically zero Wronskian; invalid degree fails cleanly.
    let c0 = poly_from_i64(&[7]);
    let c1 = poly_from_i64(&[11]);
    let w_const = hom_wronskian(&c0, &c1);
    assert_eq!(w_const.status, HomStatus::Ok);
    assert_eq!(w_const.poly.degree, 0);
    assert_eq!(eval_hom(&w_const.poly, &rat(1, 2)), BigRational::zero());

    let mut bad_deg = poly_from_i64(&[1, 2]);
    bad_deg.degree = navier_arith::hom_poly::HOM_MAX_DEGREE + 1;
    assert_eq!(hom_wronskian(&bad_deg, &q).status, HomStatus::InvalidDegree);

    // 2. Differential supersolution check with nonzero residual slack `Q^4 (8 g)^2 - 64 S`:
    //    Q(u) = 2 - u + 3 u^2 = 3(u - 1/6)^2 + 23/12 >= 23/12 > 0 on [0, 1] (controls `[2, 3, 4]`),
    //    b(u) = 1 + u, a = 1/4, c = 1/8, so
    //      8 g(u) = 8 * (b'(u) - a b(u) - c b(u)^2) = 5 - 4 u - u^2 = 5(1-u)^2 + 6 u(1-u) + 0 u^2.
    //    Build `cap(u) = Q(u)^4 * (8 g(u))^2` directly via live `hom_mul` (degree 12) and test
    //    `cap - S_scaled` via live `hom_add_aligned` at exact cap equality, below cap, and above cap.
    assert_eq!(hom_controls_positive(&q), HomStatus::Ok);
    let g_poly = poly_from_i64(&[5, 6, 0]); // 8 g(u) = 5(1-u)^2 + 6 u(1-u) + 0 u^2 = 5 - 4u - u^2
    let q2 = hom_mul(&q, &q);
    assert_eq!(q2.status, HomStatus::Ok);
    let q4 = hom_mul(&q2.poly, &q2.poly);
    assert_eq!(q4.status, HomStatus::Ok);
    let g2 = hom_mul(&g_poly, &g_poly);
    assert_eq!(g2.status, HomStatus::Ok);
    let cap = hom_mul(&q4.poly, &g2.poly);
    assert_eq!(cap.status, HomStatus::Ok);
    assert_eq!(cap.poly.degree, 12);
    for num in 0..=4 {
        let u = rat(num, 4);
        let b_u = BigRational::one() + &u;
        let eight_g = rat(8, 1) * (BigRational::one() - &b_u * rat(1, 4) - &b_u * &b_u * rat(1, 8));
        assert_eq!(eval_hom(&g_poly, &u), eight_g);
        let qv = rat(2, 1) - &u + rat(3, 1) * &u * &u;
        let expected_cap = &qv * &qv * &qv * &qv * &eight_g * &eight_g;
        assert_eq!(eval_hom(&cap.poly, &u), expected_cap);
    }
    assert_eq!(hom_controls_nonneg(&g_poly), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&g_poly), HomStatus::SignFailed);
    assert_eq!(hom_controls_nonneg(&cap.poly), HomStatus::Ok);

    // Nonzero forcing S_eq = cap (exact equality -> slack identically zero: nonneg Ok, positive SignFailed).
    let slack_eq = hom_add_aligned(&cap.poly, i256_from_i64(1), &cap.poly, i256_from_i64(-1));
    assert_eq!(slack_eq.status, HomStatus::Ok);
    assert_eq!(hom_controls_nonneg(&slack_eq.poly), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&slack_eq.poly), HomStatus::SignFailed);

    // Nonzero forcing S_over = cap + 1 (exceeds cap everywhere -> slack = -1 -> nonneg SignFailed).
    let one_const = poly_from_i64(&[1]);
    let s_over = hom_add_aligned(&cap.poly, i256_from_i64(1), &one_const, i256_from_i64(1));
    assert_eq!(s_over.status, HomStatus::Ok);
    let slack_over = hom_add_aligned(&cap.poly, i256_from_i64(1), &s_over.poly, i256_from_i64(-1));
    assert_eq!(slack_over.status, HomStatus::Ok);
    assert_eq!(hom_controls_nonneg(&slack_over.poly), HomStatus::SignFailed);

    // Omitting Q^4 (using only g^2 against S_mid = 2 * g^2 <= Q^4 * g^2) fails `g^2 - S_mid >= 0`,
    // while the true denominator-weighted `Q^4 g^2 - 2 g^2` passes `hom_controls_nonneg`.
    let slack_missing_q4 = hom_add_aligned(&g2.poly, i256_from_i64(1), &g2.poly, i256_from_i64(-2));
    assert_eq!(slack_missing_q4.status, HomStatus::Ok);
    assert_eq!(
        hom_controls_nonneg(&slack_missing_q4.poly),
        HomStatus::SignFailed
    );
    let slack_with_q4 = hom_add_aligned(&cap.poly, i256_from_i64(1), &g2.poly, i256_from_i64(-2));
    assert_eq!(slack_with_q4.status, HomStatus::Ok);
    assert_eq!(hom_controls_nonneg(&slack_with_q4.poly), HomStatus::Ok);
}

#[test]
fn h5_symmetry_obstructions_gauss_cvp_dwr_and_switched_shadowing() {
    // 1. Homochiral negative-helicity leak derived directly from the triad vectors:
    //    k = (1, 0, 0), l = (0, 2, 0), p = k + l = (1, 2, 0),
    //    a = (0, 1, i), b = (i, 0, 1).
    let k = [1i64, 0, 0];
    let l = [0i64, 2, 0];
    let p_vec = [k[0] + l[0], k[1] + l[1], k[2] + l[2]];
    assert_eq!(p_vec, [1, 2, 0]);
    // Represent complex entries as (re, im):
    let a = [(0i64, 0i64), (1, 0), (0, 1)];
    let b = [(0i64, 1i64), (0, 0), (1, 0)];
    let c_mul = |x: (i64, i64), y: (i64, i64)| (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0);
    let c_add = |x: (i64, i64), y: (i64, i64)| (x.0 + y.0, x.1 + y.1);
    let dot_real = |v: [i64; 3], z: [(i64, i64); 3]| {
        (
            v[0] * z[0].0 + v[1] * z[1].0 + v[2] * z[2].0,
            v[0] * z[0].1 + v[1] * z[1].1 + v[2] * z[2].1,
        )
    };
    assert_eq!(dot_real(k, a), (0, 0));
    assert_eq!(dot_real(l, b), (0, 0));
    let a_dot_l = dot_real(l, a);
    let b_dot_k = dot_real(k, b);
    assert_eq!(a_dot_l, (2, 0));
    assert_eq!(b_dot_k, (0, 1));
    // F = i * ((a . l) * b + (b . k) * a) = (-2, -1, i).
    let f_vec: [(i64, i64); 3] = std::array::from_fn(|j| {
        let sum = c_add(c_mul(a_dot_l, b[j]), c_mul(b_dot_k, a[j]));
        c_mul((0, 1), sum)
    });
    assert_eq!(f_vec, [(-2, 0), (-1, 0), (0, 1)]);
    // Unnormalized negative-helicity eigenvector at p = (1, 2, 0) (|p| = sqrt(5)):
    //   sqrt(2) * hm = (-2/sqrt(5), 1/sqrt(5), -i),
    //   sqrt(2) * <hm, F> = ( (-2)*(-2) + 1*(-1) ) / sqrt(5) + (i) * (i) = 3/sqrt(5) - 1,
    //   |<hm, F>|^2 = ( (3/sqrt(5) - 1)^2 ) / 2 = (14/5 - 6/sqrt(5)) / 2!
    let re_num = (-2) * f_vec[0].0 + f_vec[1].0; // 3 (divided by sqrt(5))
    let im_term = f_vec[2].1; // +1, with conj(-i) * i = i * i = -1 => real part -1
    assert_eq!(re_num, 3);
    assert_eq!(im_term, 1);
    let r_part = rat(re_num * re_num, 5) + rat(im_term * im_term, 1); // 9/5 + 1 = 14/5
    let cross_sq = rat(4 * re_num * re_num * im_term * im_term, 5); // (6 / sqrt(5))^2 = 36/5
    let leak_sq_diff = &r_part * &r_part - &cross_sq;
    assert_eq!(r_part, rat(14, 5));
    assert_eq!(leak_sq_diff, rat(16, 25));
    assert!(leak_sq_diff > BigRational::zero());

    // 2. Gauss orthogonal lattice on (1, 1, 1) vs naive Cartesian rounding at (49/100, 49/100, -98/100):
    //    rounding the first two coordinates to (0, 0) and solving k3 = -(k1 + k2) = 0 gives (0, 0, 0).
    let z = [rat(49, 100), rat(49, 100), rat(-98, 100)];
    let v_cart = [
        BigRational::zero(),
        BigRational::zero(),
        BigRational::zero(),
    ];
    let v_cvp = [rat(0, 1), rat(1, 1), rat(-1, 1)];
    assert_eq!(&v_cart[0] + &v_cart[1] + &v_cart[2], BigRational::zero());
    assert_eq!(&v_cvp[0] + &v_cvp[1] + &v_cvp[2], BigRational::zero());
    let err_cart: BigRational = (0..3)
        .map(|i| (&z[i] - &v_cart[i]) * (&z[i] - &v_cart[i]))
        .sum();
    let err_cvp: BigRational = (0..3)
        .map(|i| (&z[i] - &v_cvp[i]) * (&z[i] - &v_cvp[i]))
        .sum();
    assert_eq!(err_cart, rat(7203, 5000));
    assert_eq!(err_cvp, rat(2503, 5000));
    assert!(err_cvp < err_cart);

    // 3. DWR quadratic-remainder counterexample y(T) = eps^2 * (e^(2 lam T) - e^(-lam T)) / (3 lam).
    let lam = 2.0_f64;
    let eps = 1.0e-3_f64;
    let t = 5.0_f64;
    let y_t = eps * eps * ((2.0 * lam * t).exp() - (-(lam * t)).exp()) / (3.0 * lam);
    assert!(y_t > 80.0);

    // 4. Switched scalar shadowing blowup: x(2L) - x(0) = 2 * (e^L - 1) for every x0.
    let l = 10.0_f64;
    let min_endpoint = l.exp() - 1.0;
    for x0 in [-1.0e5_f64, -min_endpoint, 0.0, 1.0, 1.0e5] {
        let x_l = 1.0 + (x0 - 1.0) * (-l).exp();
        let x_2l = -1.0 + (x_l + 1.0) * l.exp();
        assert!(((x_2l - x0) - 2.0 * min_endpoint).abs() <= 1e-8 * (x0.abs() + min_endpoint));
        assert!(x0.abs().max(x_2l.abs()) >= min_endpoint - 1e-8);
    }
}
