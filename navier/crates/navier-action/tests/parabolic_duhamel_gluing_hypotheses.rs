//! Executable exact-rational and numerical verification companion to
//! `proofs/Navier/ParabolicDuhamelGluingHypotheses.lean`.

use navier_arith::hom_poly::{
    HOM_COEFF_SLOTS, HomPoly, HomStatus, I256, I256_ZERO, hom_controls_nonneg,
    hom_controls_positive,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

#[test]
fn h1_heat_sobolev_gevrey_gain_vs_short_time_and_backward_blowup() {
    let e = 1.0_f64.exp();

    // 1. Sharp Sobolev peak attainment r^s * exp(-nu * t * r^2) <= (s / (2 * e * nu * t))^(s/2).
    for &(nu, t, s) in &[(0.25_f64, 0.5, 2.0), (0.1, 0.2, 3.0), (1.0, 0.05, 5.0)] {
        let r_star = (s / (2.0 * nu * t)).sqrt();
        let bound = (s / (2.0 * e * nu * t)).powf(s / 2.0);
        let at_star = r_star.powf(s) * (-(nu * t * r_star * r_star)).exp();
        assert!((at_star - bound).abs() <= 1e-12 * bound.max(1.0));
        for mult in [0.25_f64, 0.5, 0.9, 1.1, 2.0, 4.0] {
            let r = r_star * mult;
            let val = r.powf(s) * (-(nu * t * r * r)).exp();
            assert!(val <= bound * (1.0 + 1e-12));
        }
    }

    // 2. Sharp Gevrey-analytic gain exp(c * sqrt(nu * t) * r - nu * t * r^2) <= exp(c^2 / 4).
    for &(nu, t, c) in &[(0.5_f64, 0.5_f64, 2.0_f64), (0.1, 0.4, 3.5)] {
        let bound = (c * c / 4.0).exp();
        let r_star = c / (2.0 * (nu * t).sqrt());
        let at_star = (c * (nu * t).sqrt() * r_star - nu * t * r_star * r_star).exp();
        assert!((at_star - bound).abs() <= 1e-12 * bound);
        for mult in [0.0_f64, 0.5, 1.5, 3.0] {
            let r = r_star * mult;
            let val = (c * (nu * t).sqrt() * r - nu * t * r * r).exp();
            assert!(val <= bound * (1.0 + 1e-12));
        }
    }

    // 3. Refutation of uniform-in-time smoothing as t -> 0+.
    let nu = 0.1_f64;
    let s = 2.0_f64;
    let target_c = 1.0e4_f64;
    let k = ((e * target_c).sqrt().ceil() as u64) + 1;
    let t = 1.0 / (nu * (k as f64) * (k as f64));
    let val = (k as f64).powf(s) * (-(nu * t * (k as f64) * (k as f64))).exp();
    assert!(val > target_c);

    // 4. Backward heat Hadamard ill-posedness at inhomogeneous Sobolev order m = 4:
    //    enforce amp * (1 + k^2)^(m/2) <= eps (and hence homogeneous amp * k^m <= eps).
    let eps = 1.0e-9_f64;
    let m = 4_i32;
    let k_back = 40.0_f64;
    let t_back = 0.5_f64;
    let inhom_weight = (1.0 + k_back * k_back).powf((m as f64) / 2.0);
    let amp = eps / inhom_weight;
    assert!(amp * inhom_weight <= eps * (1.0 + 1e-12));
    assert!(amp * k_back.powi(m) <= eps);
    let backward_l2 = amp * (nu * t_back * k_back * k_back).exp();
    assert!(backward_l2 > 1.0e12);
}

#[test]
fn h2_lei_lin_bilinear_exact_constant_trapping_basin_and_bochner_swap_trap() {
    // 1. Exact rational Lei-Lin bilinear inequality on Pythagorean wavevectors (exact integer |k|).
    let spectrum: [([i64; 3], i64, BigRational, BigRational); 6] = [
        ([3, 4, 0], 5, rat(2, 3), rat(5, 7)),
        ([0, 3, 4], 5, rat(1, 2), rat(3, 5)),
        ([1, 2, 2], 3, rat(4, 5), rat(1, 3)),
        ([-1, 2, 2], 3, rat(3, 4), rat(2, 9)),
        ([2, 3, 6], 7, rat(7, 11), rat(5, 6)),
        ([-2, 3, 6], 7, rat(1, 5), rat(4, 7)),
    ];
    for &(k, norm_k, _, _) in &spectrum {
        assert_eq!(k[0] * k[0] + k[1] * k[1] + k[2] * k[2], norm_k * norm_k);
    }

    let mut double_sum = BigRational::zero();
    for (_, _, a_p, _) in &spectrum {
        for (_, _, _, b_q) in &spectrum {
            double_sum += a_p * b_q;
        }
    }
    let chi_neg = |use_a: bool| -> BigRational {
        spectrum
            .iter()
            .map(|(_, w, a, b)| {
                let v = if use_a { a } else { b };
                v / BigRational::from_integer(BigInt::from(*w))
            })
            .sum()
    };
    let chi_pos = |use_a: bool| -> BigRational {
        spectrum
            .iter()
            .map(|(_, w, a, b)| {
                let v = if use_a { a } else { b };
                v * BigRational::from_integer(BigInt::from(*w))
            })
            .sum()
    };
    let rhs = (chi_pos(true) * chi_neg(false) + chi_neg(true) * chi_pos(false)) * rat(1, 2);
    assert!(double_sum <= rhs);

    // Exact equality when all modes lie on a single shell |k| = 5.
    let single_shell = [rat(2, 3), rat(1, 2), rat(5, 7)];
    let s_a: BigRational = single_shell.iter().cloned().sum();
    let s_neg: BigRational = single_shell.iter().map(|v| v * rat(1, 5)).sum();
    let s_pos: BigRational = single_shell.iter().map(|v| v * rat(5, 1)).sum();
    assert_eq!(&s_a * &s_a, &s_neg * &s_pos);

    // 2. Supercritical Riccati blowup at T* = (1 / nu) * ln(E0 / (E0 - nu)) for E0 = 2 > nu = 1.
    let nu = 1.0_f64;
    let e0 = 2.0_f64;
    let t_star = (1.0 / nu) * (e0 / (e0 - nu)).ln();
    assert!((t_star - 2.0_f64.ln()).abs() < 1e-12);
    let e_near = (nu * e0) / (e0 - (e0 - nu) * (nu * (t_star - 1e-6)).exp());
    assert!(e_near > 1.0e5);

    // 3. Exact Fubini integral <= 1 / nu vs. naive Bochner supremum logarithmic divergence.
    let t_horizon = 1.0_f64;
    let r = 10.0_f64;
    let fubini = (1.0 - (-(nu * t_horizon * r * r)).exp()) / nu;
    assert!(fubini <= 1.0 / nu);
    let e = 1.0_f64.exp();
    let delta = t_horizon * (-(e * nu * 25.0)).exp();
    let naive_bochner = (1.0 / (e * nu)) * (t_horizon / delta).ln();
    assert!((naive_bochner - 25.0).abs() < 1e-12);
}

#[test]
fn h3_quadratic_banach_contraction_vs_saddle_node_threshold() {
    // 1. Subcritical 4 * K * r0 = 3/4 < 1: exact rational fixed point R = 1/2, q = 1/2.
    let k = rat(1, 2);
    let r0 = rat(3, 8);
    assert!(&rat(4, 1) * &k * &r0 < BigRational::one());
    let r_star = rat(1, 2);
    assert_eq!(&r0 + &k * &r_star * &r_star, r_star);
    let q = &rat(2, 1) * &k * &r_star;
    assert_eq!(q, rat(1, 2));

    let mut x = BigRational::zero();
    let mut q_pow = BigRational::one();
    for _ in 0..8 {
        let err = &r_star - &x;
        let geo_bound = &q_pow * &r0 / (BigRational::one() - &q);
        assert!(err <= geo_bound);
        x = &r0 + &k * &x * &x;
        q_pow *= &q;
    }

    // 2. Supercritical 4 * K * r0 = 5/4 > 1: minimum of K x^2 - x + r0 is 1/8 > 0.
    let r0_super = rat(5, 8);
    assert!(&rat(4, 1) * &k * &r0_super > BigRational::one());
    for num in -20..=20 {
        let xv = rat(num, 10);
        let residual = &r0_super + &k * &xv * &xv - &xv;
        assert!(residual >= rat(1, 8));
    }

    // 3. Critical saddle-node 4 * K * r0 = 1: exact rational Picard iterates satisfy
    //    1 / (2 * K) - x_n >= 1 / (2 * K * (n + 1)).
    let r0_crit = rat(1, 2);
    let x_star = rat(1, 1);
    let mut xc = BigRational::zero();
    for n in 0..=10_i64 {
        let gap = &x_star - &xc;
        let lb = rat(1, n + 1);
        assert!(gap >= lb, "saddle-node gap violated at n={n}");
        xc = &r0_crit + &k * &xc * &xc;
    }
}

#[test]
fn h4_multi_slab_telescoping_gluing_lei_lin_handoff_and_additive_refutation() {
    // 1. Exact M = 6 heterogeneous multi-slab telescoping identity.
    let g = [
        rat(3, 4),
        rat(5, 4),
        rat(2, 3),
        rat(1, 2),
        rat(4, 5),
        rat(3, 5),
    ];
    let delta = [
        rat(1, 100),
        rat(3, 200),
        rat(1, 50),
        rat(1, 80),
        rat(1, 120),
        rat(1, 150),
    ];
    let e0 = rat(1, 10);
    let mut e_rec = e0.clone();
    for i in 0..g.len() {
        e_rec = &g[i] * &e_rec + &delta[i];
    }

    let prod_all: BigRational = g.iter().cloned().product();
    let mut tele = &prod_all * &e0;
    for i in 0..g.len() {
        let tail_prod: BigRational = g[(i + 1)..].iter().cloned().product();
        tele += &tail_prod * &delta[i];
    }
    assert_eq!(e_rec, tele);

    // 2. Finite-slab handoff into Lei-Lin basin w_M + e_M < nu, certified via live hom_poly.
    let nu = rat(1, 1);
    let w_m = rat(1, 2);
    let margin = &nu - &w_m - &e_rec;
    assert!(margin > BigRational::zero());

    // Scale margin numerator into a strictly positive constant degree-1 Bernstein HomPoly.
    let margin_num = margin.numer().to_string().parse::<u64>().unwrap();
    let mut margin_poly = HomPoly {
        degree: 1,
        coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
    };
    margin_poly.coeffs[0] = I256 {
        negative: false,
        limbs: [margin_num, 0, 0, 0],
    };
    margin_poly.coeffs[1] = I256 {
        negative: false,
        limbs: [margin_num, 0, 0, 0],
    };
    assert_eq!(hom_controls_nonneg(&margin_poly), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&margin_poly), HomStatus::Ok);

    // Zero-margin boundary `w_M = nu - e_M` recomputed through the same scalar margin path
    // yields a constant-zero HomPoly that passes nonnegativity and fails strict positivity.
    let w_m_zero = &nu - &e_rec;
    let zero_margin = &nu - &w_m_zero - &e_rec;
    assert_eq!(zero_margin, BigRational::zero());
    let zero_num = zero_margin.numer().to_string().parse::<u64>().unwrap();
    assert_eq!(zero_num, 0);
    let mut zero_margin_poly = HomPoly {
        degree: 1,
        coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
    };
    zero_margin_poly.coeffs[0] = I256 {
        negative: false,
        limbs: [zero_num, 0, 0, 0],
    };
    zero_margin_poly.coeffs[1] = I256 {
        negative: false,
        limbs: [zero_num, 0, 0, 0],
    };
    assert_eq!(hom_controls_nonneg(&zero_margin_poly), HomStatus::Ok);
    assert_eq!(
        hom_controls_positive(&zero_margin_poly),
        HomStatus::SignFailed
    );

    // 3. Uniform contractive-slab corridor bound.
    let rho = rat(3, 4);
    let dbar = rat(1, 100);
    let mut eu = e0.clone();
    let mut rho_pow = BigRational::one();
    for _ in 0..12 {
        let bound = &rho_pow * &e0 + &dbar / (BigRational::one() - &rho);
        assert!(eu <= bound);
        eu = &rho * &eu + &dbar;
        rho_pow *= &rho;
    }

    // 4. 2-slab refutation of naive unweighted defect summation: zero initial error e_0 = 0,
    //    unit slab-0 defect delta_0 = 1, delta_1 = 0, and slab-1 gain g_1 = 2 yields propagated
    //    error e_2 = 2 > 1 = e_0 + delta_0 + delta_1.
    let g_bad = [rat(1, 1), rat(2, 1)];
    let delta_bad = [BigRational::one(), BigRational::zero()];
    let mut e_bad = BigRational::zero();
    for i in 0..2 {
        e_bad = &g_bad[i] * &e_bad + &delta_bad[i];
    }
    let naive_sum = BigRational::zero() + &delta_bad[0] + &delta_bad[1];
    assert_eq!(e_bad, rat(2, 1));
    assert_eq!(naive_sum, BigRational::one());
    assert!(e_bad > naive_sum);
}

#[test]
fn h5_parabolic_bootstrap_gronwall_uniqueness_and_peano_non_uniqueness() {
    // 1. Exact rational N = 5 parabolic bootstrap recurrence with theta = 1.
    let n = 5_i64;
    let t_horizon = rat(2, 3);
    let h = &t_horizon / rat(n, 1);
    let c: [BigRational; 5] = [rat(1, 2), rat(1, 1), rat(3, 2), rat(2, 1), rat(5, 2)];
    let s0 = rat(7, 10);
    let mut s_val = s0.clone();
    for ck in &c {
        s_val = ck * (BigRational::one() / &h) * &s_val;
    }
    let prod_c: BigRational = c.iter().cloned().product();
    let n_over_t = rat(n, 1) / &t_horizon;
    let mut n_over_t_pow = BigRational::one();
    for _ in 0..n {
        n_over_t_pow *= &n_over_t;
    }
    assert_eq!(s_val, &prod_c * &n_over_t_pow * &s0);

    // 2. Delayed Peano family y_{t0}(t) = if t <= t0 { 0 } else { (t - t0)^2 }:
    //    satisfies exact algebraic ODE y'(t) >= 0 and (y'(t))^2 == 4 * y(t) everywhere.
    //    Compare the same pair (y_zero = 0 vs. y_b = peano(t0_b, t)) across the seam t0_b = 1:
    //    they agree identically on [0, 1] and diverge strictly at t_probe = 2.
    let peano = |t0: &BigRational, t: &BigRational| -> (BigRational, BigRational) {
        if t <= t0 {
            (BigRational::zero(), BigRational::zero())
        } else {
            let dt = t - t0;
            (&dt * &dt, rat(2, 1) * &dt)
        }
    };
    let t0_a = BigRational::zero();
    let t0_b = BigRational::one();
    for num in 0..=20 {
        let tv = rat(num, 5);
        for t0 in [&t0_a, &t0_b] {
            let (y, dy) = peano(t0, &tv);
            assert!(dy >= BigRational::zero());
            assert_eq!(&dy * &dy, rat(4, 1) * &y);
        }
        if tv <= t0_b {
            let y_zero = BigRational::zero();
            let (y_b, _) = peano(&t0_b, &tv);
            assert_eq!(y_zero, y_b);
        }
    }
    let t_probe = rat(2, 1);
    let y_zero_probe = BigRational::zero();
    let (y_b_probe, dy_b_probe) = peano(&t0_b, &t_probe);
    assert!(dy_b_probe >= BigRational::zero());
    assert_eq!(&dy_b_probe * &dy_b_probe, rat(4, 1) * &y_b_probe);
    assert_eq!(y_b_probe, rat(1, 1));
    assert_ne!(y_b_probe, y_zero_probe);
    // Also verify the distinct t0_a = 0 branch diverges strictly from y_b at t_probe = 2.
    assert_eq!(peano(&t0_a, &t_probe).0, rat(4, 1));
    assert_ne!(peano(&t0_a, &t_probe).0, y_b_probe);
}
