//! Exact Gaussian-integer and rational Fourier-mode witnesses for
//! `proofs/Navier/FluidConservationWeakStrongHypotheses.lean` (H1-H5).

use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
struct CInt {
    re: i128,
    im: i128,
}

impl CInt {
    const ZERO: Self = Self { re: 0, im: 0 };
    const ONE: Self = Self { re: 1, im: 0 };
    const I: Self = Self { re: 0, im: 1 };

    fn new(re: i128, im: i128) -> Self {
        Self { re, im }
    }

    fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }

    fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }

    fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }

    fn neg(self) -> Self {
        Self {
            re: -self.re,
            im: -self.im,
        }
    }
}

type KVec = [i64; 3];
type CVec = [CInt; 3];
type Field = BTreeMap<KVec, CVec>;

fn neg_k(k: KVec) -> KVec {
    [-k[0], -k[1], -k[2]]
}

fn sub_k(a: KVec, b: KVec) -> KVec {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}

fn conj_vec(v: CVec) -> CVec {
    [v[0].conj(), v[1].conj(), v[2].conj()]
}

fn k_dot(k: KVec, v: CVec) -> CInt {
    let mut acc = CInt::ZERO;
    for i in 0..3 {
        acc = acc.add(CInt::new(k[i] as i128, 0).mul(v[i]));
    }
    acc
}

fn cross_z(k: KVec, v: CVec) -> CVec {
    let k0 = CInt::new(k[0] as i128, 0);
    let k1 = CInt::new(k[1] as i128, 0);
    let k2 = CInt::new(k[2] as i128, 0);
    [
        k1.mul(v[2]).sub(k2.mul(v[1])),
        k2.mul(v[0]).sub(k0.mul(v[2])),
        k0.mul(v[1]).sub(k1.mul(v[0])),
    ]
}

fn herm_inner(a: CVec, b: CVec) -> CInt {
    let mut acc = CInt::ZERO;
    for i in 0..3 {
        acc = acc.add(a[i].mul(b[i].conj()));
    }
    acc
}

/// Pure `I * (k x u_k)` vorticity mode (omitting the positive scalar factor `2 * pi`).
fn curl_mode_unit(k: KVec, u_k: CVec) -> CVec {
    let cr = cross_z(k, u_k);
    [CInt::I.mul(cr[0]), CInt::I.mul(cr[1]), CInt::I.mul(cr[2])]
}

/// Exact normalized trilinear form `sum_{k, l in S} I * (l . u_{k-l}) * <v_l, w_k>`
/// (omitting the positive scalar factor `2 * pi`).
fn trilinear_unit(u: &Field, v: &Field, w: &Field) -> CInt {
    let mut acc = CInt::ZERO;
    for (&k, &wk) in w {
        for (&l, &vl) in v {
            let diff = sub_k(k, l);
            if let Some(&ud) = u.get(&diff) {
                let term = CInt::I.mul(k_dot(l, ud)).mul(herm_inner(vl, wk));
                acc = acc.add(term);
            }
        }
    }
    acc
}

fn insert_hermitian(field: &mut Field, k: KVec, val: CVec) {
    field.insert(k, val);
    field.insert(neg_k(k), conj_vec(val));
}

fn assert_hermitian_and_solenoidal(field: &Field) {
    for (&k, &v) in field {
        let neg = field.get(&neg_k(k)).expect("symmetric support required");
        assert_eq!(*neg, conj_vec(v), "Hermitian symmetry failed at {k:?}");
        assert_eq!(k_dot(k, v), CInt::ZERO, "solenoidality failed at {k:?}");
    }
}

#[test]
fn h1_galerkin_skew_symmetry_and_non_solenoidal_counterexample() {
    // 1) Multi-mode 3D Hermitian solenoidal velocity u with arbitrary distinct complex fields v, w:
    //    exact skew-symmetry T(u, v, w) + conj(T(u, w, v)) == 0 and Re T(u, v, v) == 0.
    let mut u = Field::new();
    insert_hermitian(&mut u, [1, 0, 0], [CInt::ZERO, CInt::ONE, CInt::I]);
    insert_hermitian(&mut u, [0, 1, 0], [CInt::ONE, CInt::ZERO, CInt::new(2, -1)]);
    insert_hermitian(
        &mut u,
        [1, 1, 0],
        [CInt::new(1, 2), CInt::new(-1, -2), CInt::new(3, 1)],
    );
    insert_hermitian(
        &mut u,
        [1, -1, 1],
        [CInt::new(2, 0), CInt::new(1, 1), CInt::new(-1, 1)],
    );
    assert_hermitian_and_solenoidal(&u);

    let mut v = Field::new();
    insert_hermitian(
        &mut v,
        [1, 0, 0],
        [CInt::new(3, -1), CInt::new(2, 4), CInt::new(-1, 2)],
    );
    insert_hermitian(
        &mut v,
        [0, 1, 0],
        [CInt::new(-2, 1), CInt::new(1, 3), CInt::new(4, 0)],
    );
    insert_hermitian(
        &mut v,
        [1, 1, 0],
        [CInt::new(1, -2), CInt::new(5, 1), CInt::new(0, 3)],
    );

    let mut w = Field::new();
    insert_hermitian(
        &mut w,
        [1, 0, 0],
        [CInt::new(-1, 2), CInt::new(0, -3), CInt::new(2, 1)],
    );
    insert_hermitian(
        &mut w,
        [0, 1, 0],
        [CInt::new(4, -2), CInt::new(3, 1), CInt::new(-2, 5)],
    );
    insert_hermitian(
        &mut w,
        [1, 1, 0],
        [CInt::new(2, 3), CInt::new(-4, 0), CInt::new(1, -1)],
    );

    let t_uvw = trilinear_unit(&u, &v, &w);
    let t_uwv = trilinear_unit(&u, &w, &v);
    assert_eq!(t_uvw.add(t_uwv.conj()), CInt::ZERO);
    assert_eq!(trilinear_unit(&u, &v, &v).re, 0);
    assert_eq!(trilinear_unit(&u, &u, &u).re, 0);

    // 1b) Non-Hermitian complex test fields (v_nh, w_nh) with nonzero imaginary trilinear value,
    //     distinguishing conjugate skew-symmetry T(u, v, w) + conj(T(u, w, v)) == 0 from
    //     ordinary skew-symmetry T(u, v, w) + T(u, w, v) == 0.
    let mut v_nh = Field::new();
    v_nh.insert([1, 0, 0], [CInt::new(1, 0), CInt::new(2, 1), CInt::ZERO]);
    let mut w_nh = Field::new();
    w_nh.insert([1, 1, 0], [CInt::new(1, 0), CInt::ZERO, CInt::ZERO]);
    let t_uvw_nh = trilinear_unit(&u, &v_nh, &w_nh);
    let t_uwv_nh = trilinear_unit(&u, &w_nh, &v_nh);
    assert_ne!(
        t_uvw_nh.im, 0,
        "non-Hermitian fixture must have nonzero imaginary trilinear value"
    );
    assert_ne!(
        t_uvw_nh.add(t_uwv_nh),
        CInt::ZERO,
        "ordinary skew-symmetry must fail when Im T != 0"
    );
    assert_eq!(
        t_uvw_nh.add(t_uwv_nh.conj()),
        CInt::ZERO,
        "conjugate skew-symmetry must hold for arbitrary complex fields"
    );
    assert_eq!(trilinear_unit(&u, &v_nh, &v_nh).re, 0);

    // 2) Counterexample: drop solenoidality on u(±e1) = (±I, 0, 0).
    //    Re T(u, v, v) = 2 * (2 * pi) = 4 * pi (unit factor = 2 != 0).
    let mut u_bad = Field::new();
    insert_hermitian(&mut u_bad, [1, 0, 0], [CInt::I, CInt::ZERO, CInt::ZERO]);
    assert_ne!(k_dot([1, 0, 0], u_bad[&[1, 0, 0]]), CInt::ZERO);
    let mut v_bad = Field::new();
    insert_hermitian(&mut v_bad, [1, 0, 0], [CInt::ONE, CInt::ZERO, CInt::ZERO]);
    insert_hermitian(&mut v_bad, [2, 0, 0], [CInt::ONE, CInt::ZERO, CInt::ZERO]);
    assert_eq!(trilinear_unit(&u_bad, &v_bad, &v_bad).re, 2);
}

#[test]
fn h2_planar_2d_zero_stretching_vs_3d_solenoidal_positive_stretching() {
    // 1) 2D planar solenoidal field: k_3 == 0 and u_3 == 0 => stretching is identically 0.
    let mut u2d = Field::new();
    insert_hermitian(
        &mut u2d,
        [1, 0, 0],
        [CInt::ZERO, CInt::new(2, 1), CInt::ZERO],
    );
    insert_hermitian(
        &mut u2d,
        [0, 1, 0],
        [CInt::new(-1, 3), CInt::ZERO, CInt::ZERO],
    );
    insert_hermitian(
        &mut u2d,
        [1, 1, 0],
        [CInt::new(1, -2), CInt::new(-1, 2), CInt::ZERO],
    );
    assert_hermitian_and_solenoidal(&u2d);
    let om2d: Field = u2d
        .iter()
        .map(|(&k, &v)| (k, curl_mode_unit(k, v)))
        .collect();
    for (&k, &om) in &om2d {
        assert_eq!(
            om[0],
            CInt::ZERO,
            "2D vorticity x-component must vanish at {k:?}"
        );
        assert_eq!(
            om[1],
            CInt::ZERO,
            "2D vorticity y-component must vanish at {k:?}"
        );
    }
    assert_eq!(trilinear_unit(&om2d, &u2d, &om2d), CInt::ZERO);

    // 2) 3D solenoidal triad counterexample: ±(1,0,0), ±(0,1,0), ±(1,1,0).
    //    Energy production == 0, helicity production == 0, vortex stretching == +2 * (2*pi)^3 > 0.
    let mut u3d = Field::new();
    insert_hermitian(&mut u3d, [1, 0, 0], [CInt::ZERO, CInt::ONE, CInt::I]);
    insert_hermitian(&mut u3d, [0, 1, 0], [CInt::ONE, CInt::ZERO, CInt::ONE]);
    insert_hermitian(
        &mut u3d,
        [1, 1, 0],
        [CInt::ONE, CInt::new(-1, 0), CInt::ONE],
    );
    assert_hermitian_and_solenoidal(&u3d);
    let om3d: Field = u3d
        .iter()
        .map(|(&k, &v)| (k, curl_mode_unit(k, v)))
        .collect();
    assert_eq!(trilinear_unit(&u3d, &u3d, &u3d).re, 0);
    assert_eq!(trilinear_unit(&u3d, &u3d, &om3d), CInt::ZERO);
    // Unit stretching equals +2; restoring (2*pi)^3 gives +16 * pi^3 > 0.
    assert_eq!(trilinear_unit(&om3d, &u3d, &om3d).re, 2);
}

#[test]
fn h3_inviscid_helicity_conservation_and_beltrami_viscous_increase() {
    // 1) Inviscid helicity conservation holds identically in C for any symmetric-support Hermitian
    //    3D field (even with 4 independent non-collinear modes and arbitrary non-solenoidal modes).
    let mut u = Field::new();
    insert_hermitian(
        &mut u,
        [1, 0, 0],
        [CInt::new(2, 1), CInt::new(-1, 3), CInt::new(0, 2)],
    );
    insert_hermitian(
        &mut u,
        [0, 1, 0],
        [CInt::new(1, -2), CInt::new(3, 0), CInt::new(-2, 1)],
    );
    insert_hermitian(
        &mut u,
        [1, 1, 0],
        [CInt::new(-3, 1), CInt::new(2, 2), CInt::new(1, -4)],
    );
    insert_hermitian(
        &mut u,
        [1, -1, 1],
        [CInt::new(1, 0), CInt::new(2, -1), CInt::new(-1, 3)],
    );
    let om: Field = u.iter().map(|(&k, &v)| (k, curl_mode_unit(k, v))).collect();
    assert_eq!(trilinear_unit(&u, &u, &om), CInt::ZERO);

    // 2) Opposite-helicity Beltrami eigenmodes:
    //    k1 = (1, 0, 0), ePlus = (0, 1, I) => I * (k1 x ePlus) = +1 * ePlus.
    //    k2 = (2, 0, 0), eMinus = (0, 1, -I) => I * (k2 x eMinus) = -2 * eMinus.
    let k1 = [1, 0, 0];
    let k2 = [2, 0, 0];
    let e_plus = [CInt::ZERO, CInt::ONE, CInt::I];
    let e_minus = [CInt::ZERO, CInt::ONE, CInt::I.neg()];
    assert_eq!(k_dot(k1, e_plus), CInt::ZERO);
    assert_eq!(k_dot(k2, e_minus), CInt::ZERO);
    assert_eq!(curl_mode_unit(k1, e_plus), e_plus);
    assert_eq!(
        curl_mode_unit(k2, e_minus),
        [
            e_minus[0].mul(CInt::new(-2, 0)),
            e_minus[1].mul(CInt::new(-2, 0)),
            e_minus[2].mul(CInt::new(-2, 0)),
        ]
    );

    // Construct the 4-mode Hermitian solenoidal Beltrami superposition u_beltrami(0)
    // with amplitude 3 on ±k1 and amplitude 2 on ±k2.
    let scale = |s: i128, v: CVec| -> CVec {
        [
            v[0].mul(CInt::new(s, 0)),
            v[1].mul(CInt::new(s, 0)),
            v[2].mul(CInt::new(s, 0)),
        ]
    };
    let mut u_beltrami = Field::new();
    insert_hermitian(&mut u_beltrami, k1, scale(3, e_plus));
    insert_hermitian(&mut u_beltrami, k2, scale(2, e_minus));
    assert_eq!(u_beltrami.len(), 4);
    assert_hermitian_and_solenoidal(&u_beltrami);

    // Exact vanishing of nonlinear convection: for every active mode l and every target mode k,
    // k_dot(l, u(k - l)) == 0 because every mode in u_beltrami has u_0 = 0 while l_1 = l_2 = 0.
    let zero_vec = [CInt::ZERO; 3];
    for &k in u_beltrami.keys() {
        for &l in u_beltrami.keys() {
            let diff = [k[0] - l[0], k[1] - l[1], k[2] - l[2]];
            let u_diff = u_beltrami.get(&diff).copied().unwrap_or(zero_vec);
            assert_eq!(k_dot(l, u_diff), CInt::ZERO);
        }
    }
    assert_eq!(
        trilinear_unit(&u_beltrami, &u_beltrami, &u_beltrami),
        CInt::ZERO
    );

    // Compute H(0) / (2*pi) and H'(0) / (2*pi * 4*pi^2 * nu) directly by summing over the modes:
    //   H(0) / (2*pi) = sum_k Re <u_k, curl_unit_k u>
    //   H'(0) / (8*pi^3 * nu) = sum_k (-2 * |k|^2) * Re <u_k, curl_unit_k u>
    let mut h0_scaled: i128 = 0;
    let mut h_prime0_scaled: i128 = 0;
    for (&k, &uk) in &u_beltrami {
        let om_k = curl_mode_unit(k, uk);
        let mode_hel = herm_inner(uk, om_k);
        assert_eq!(mode_hel.im, 0);
        let k_sq = i128::from(k[0] * k[0] + k[1] * k[1] + k[2] * k[2]);
        h0_scaled += mode_hel.re;
        h_prime0_scaled += -2 * k_sq * mode_hel.re;
    }
    assert_eq!(h0_scaled, 4);
    assert_eq!(h_prime0_scaled, 184);
    assert!(h0_scaled > 0 && h_prime0_scaled > 0);

    // Evaluate the exact viscous heat-decay solution u(t) directly from the 4 modes at small t > 0
    // and verify H(t) > H(0) strictly under viscosity nu = 1.
    let nu = 1.0_f64;
    let pi = std::f64::consts::PI;
    let eval_helicity = |t: f64| -> f64 {
        let mut h = 0.0_f64;
        for (&k, &uk) in &u_beltrami {
            let k_sq = (k[0] * k[0] + k[1] * k[1] + k[2] * k[2]) as f64;
            let decay = (-4.0 * pi * pi * k_sq * nu * t).exp();
            let om_k = curl_mode_unit(k, uk);
            let mode_hel_0 = herm_inner(uk, om_k).re as f64;
            h += 2.0 * pi * mode_hel_0 * decay * decay;
        }
        h
    };
    let h_at_0 = eval_helicity(0.0);
    let h_at_small_t = eval_helicity(1.0e-4);
    assert!((h_at_0 - 8.0 * pi).abs() < 1.0e-12);
    assert!(h_at_small_t > h_at_0);
    let fd_slope = (eval_helicity(1.0e-7) - h_at_0) / 1.0e-7;
    let exact_slope = 1472.0 * pi.powi(3) * nu;
    assert!((fd_slope - exact_slope).abs() / exact_slope < 1.0e-4);
}

#[test]
fn h1b_h4_and_h5_dynamical_witnesses_for_blowup_weak_strong_and_bkm_sharpness() {
    // H1b: Standalone scalar blowup ODE E'(t) = c * E(t)^(3/2) blows up at
    //      T* = 2 / (c * sqrt(E0)), with E(t) = (E0^(-1/2) - c * t / 2)^(-2).
    let c_e = 1.5_f64;
    let e0 = 4.0_f64;
    let t_star_e = 2.0 / (c_e * e0.sqrt());
    let eval_e = |t: f64| -> f64 {
        let denom = e0.sqrt().recip() - 0.5 * c_e * t;
        1.0 / (denom * denom)
    };
    let eps = 1.0e-7;
    for &frac in &[0.1, 0.4, 0.75, 0.9] {
        let t = frac * t_star_e;
        let e_t = eval_e(t);
        let de_dt = (eval_e(t + eps) - eval_e(t - eps)) / (2.0 * eps);
        let rhs = c_e * e_t.powf(1.5);
        assert!((de_dt - rhs).abs() / rhs < 1.0e-6);
    }
    assert!(eval_e(0.9995 * t_star_e) > 1.0e6 * e0);

    // H4a: Leray-Hopf relative-energy Gronwall bound R(t) <= R(0) * exp(int_0^t 2 * C(s) ds)
    //      tested on a nontrivial time-varying C(s) = 0.5 + s with exact saturating solution
    //      R_sat(t) = R0 * exp(t + t^2) and strictly dissipative solution R_sub(t) = R0 * exp(0.5 * t).
    let r0 = 0.25_f64;
    let gronwall_ceiling = |t: f64| r0 * (t + t * t).exp();
    let r_sub = |t: f64| r0 * (0.5 * t).exp();
    for step in 1..=20 {
        let t = (step as f64) * 0.1;
        // Verify integral inequality R_sub(t) <= R0 + int_0^t 2*(0.5 + s)*R_sub(s) ds
        // using composite Simpson quadrature, and verify R_sub(t) <= gronwall_ceiling(t).
        let n = 200;
        let h = t / (n as f64);
        let mut integral = 0.0_f64;
        for i in 0..=n {
            let s = (i as f64) * h;
            let w = if i == 0 || i == n {
                1.0
            } else if i % 2 == 1 {
                4.0
            } else {
                2.0
            };
            integral += w * 2.0 * (0.5 + s) * r_sub(s);
        }
        integral *= h / 3.0;
        assert!(r_sub(t) <= r0 + integral + 1.0e-12);
        assert!(r_sub(t) <= gronwall_ceiling(t) + 1.0e-12);
    }

    // H4b: Scalar relative-energy delayed-injection example R(t) = max(0, t - t0)^2 starts at
    //      R(0) = 0, solves the non-Lipschitz scalar ODE R'(t) = 2 * sqrt(R(t)) alongside the zero
    //      branch, and violates the scalar Gronwall integral inequality
    //      R(t) <= R(0) + int_0^t 2 * C * R(s) ds at small t > t0 for any fixed C >= 0.
    let t0 = 1.0_f64;
    let eval_r = |t: f64| -> f64 {
        let d = (t - t0).max(0.0);
        d * d
    };
    assert_eq!(eval_r(0.0), 0.0);
    assert_eq!(eval_r(0.5 * t0), 0.0);
    assert_eq!(eval_r(t0), 0.0);
    for &t in &[1.25_f64, 1.5, 2.0, 3.0] {
        let dr = (eval_r(t + eps) - eval_r(t - eps)) / (2.0 * eps);
        let expected_dr = 2.0 * eval_r(t).sqrt();
        assert!((dr - expected_dr).abs() < 1.0e-6);
    }
    let c_const = 2.0_f64;
    let t_viol = t0 + 0.2;
    let lhs_r = eval_r(t_viol);
    let rhs_int = 2.0 * c_const * (t_viol - t0).powi(3) / 3.0;
    assert!(lhs_r > eval_r(0.0) + rhs_int);

    // H5a: BKM exponential continuation Z'(t) <= M(t) * Z(t) -> Z(t) <= Z0 * exp(int_0^t M(s) ds)
    //      and exact cubic Bernoulli enstrophy ODE Z'(t) = C * Z(t)^3 - d * Z(t):
    //      - Trapping regime C * Z0^2 < d: exact solution
    //        Z(t) = Z0 / sqrt((C * Z0^2 / d) + (1 - C * Z0^2 / d) * exp(2 * d * t))
    //        decays strictly below Z0 * exp(-(d - C * Z0^2) * t).
    //      - Inviscid regime d = 0: Z(t) = Z0 / sqrt(1 - 2 * C * Z0^2 * t) satisfies Z' = C * Z^3
    //        and blows up at T* = 1 / (2 * C * Z0^2).
    let c_z = 2.0_f64;
    let z0 = 1.0_f64;
    let d_z = 3.0_f64;
    assert!(c_z * z0 * z0 < d_z);
    let ratio = c_z * z0 * z0 / d_z;
    let z_trapped = |t: f64| -> f64 { z0 / (ratio + (1.0 - ratio) * (2.0 * d_z * t).exp()).sqrt() };
    for step in 1..=20 {
        let t = (step as f64) * 0.1;
        let zt = z_trapped(t);
        let dzt = (z_trapped(t + eps) - z_trapped(t - eps)) / (2.0 * eps);
        let ode_rhs = c_z * zt.powi(3) - d_z * zt;
        assert!((dzt - ode_rhs).abs() < 1.0e-5);
        let exp_env = z0 * (-(d_z - c_z * z0 * z0) * t).exp();
        assert!(zt <= exp_env + 1.0e-12);
    }

    let t_star_z = 1.0 / (2.0 * c_z * z0 * z0);
    let z_inviscid = |t: f64| -> f64 { z0 / (1.0 - 2.0 * c_z * z0 * z0 * t).sqrt() };
    for &frac in &[0.1, 0.5, 0.75, 0.9] {
        let t = frac * t_star_z;
        let zt = z_inviscid(t);
        let dzt = (z_inviscid(t + eps) - z_inviscid(t - eps)) / (2.0 * eps);
        let ode_rhs = c_z * zt.powi(3);
        assert!((dzt - ode_rhs).abs() / ode_rhs < 1.0e-5);
    }
    assert!(z_inviscid(0.9999 * t_star_z) > 99.0 * z0);

    // H5b: Scalar subcritical L^p integrability obstruction on omega(t) = (T - t)^(-1) for
    //      multiple p in (0, 1): composite Simpson quadrature of int_0^t (T - s)^(-p) ds matches
    //      (T^(1-p) - (T - t)^(1-p)) / (1 - p) <= T^(1-p) / (1 - p) while omega(t) -> +infty.
    let cap_t = 1.0_f64;
    let t_near = 1.0 - 1.0e-4;
    let omega_near = 1.0 / (cap_t - t_near);
    assert!(omega_near >= 9999.0);
    for &p in &[0.25_f64, 0.5, 0.75] {
        let ceiling = cap_t.powf(1.0 - p) / (1.0 - p);
        let exact_int = (cap_t.powf(1.0 - p) - (cap_t - t_near).powf(1.0 - p)) / (1.0 - p);
        // Integrate via substitution u = (T - s)^(1 - p) or composite Simpson on [0, t_near]
        // Split [0, 0.99] and [0.99, t_near] so Simpson resolves the boundary layer accurately.
        let simpson = |a: f64, b: f64, n: usize| -> f64 {
            let h = (b - a) / (n as f64);
            let mut sum = 0.0_f64;
            for i in 0..=n {
                let s = a + (i as f64) * h;
                let w = if i == 0 || i == n {
                    1.0
                } else if i % 2 == 1 {
                    4.0
                } else {
                    2.0
                };
                sum += w * (cap_t - s).powf(-p);
            }
            sum * h / 3.0
        };
        let num_int = simpson(0.0, 0.99, 2000) + simpson(0.99, t_near, 4000);
        assert!((num_int - exact_int).abs() / exact_int < 1.0e-5);
        assert!(exact_int < ceiling);
    }
}
