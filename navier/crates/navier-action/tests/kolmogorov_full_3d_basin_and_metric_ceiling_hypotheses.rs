//! Exact rational, fixed-width `u128`, lattice-symmetry, and symbolic companion tests for
//! `KolmogorovFull3DBasinAndMetricCeilingHypotheses.lean`.

use num_bigint::BigInt;
use num_rational::BigRational;
use std::f64::consts::PI;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn cleared_half_box_num(p: u128, d: u128) -> u128 {
    let t1 = 250 * d * d * (2 * d + p);
    let t2 = 500 * p * p * d;
    let t3 = 4 * p * p * p + 5 * p * p * d;
    t1.max(t2).max(t3)
}

fn cleared_cube_num(p: u128, d: u128) -> u128 {
    let t1 = 8 * d * d * d;
    let t2 = 4 * d * d * (d + 2 * p);
    let t3 = 4 * p * p * d;
    let t4 = 2 * p * p * p + p * p * d;
    t1.max(t2).max(t3).max(t4)
}

fn half_box_metric_weight(r: &BigRational) -> BigRational {
    let t1 = rat(1, 1) + r / rat(2, 1);
    let t2 = r * r;
    let t3 = r * r * r / rat(125, 1) + r * r / rat(100, 1);
    t1.max(t2).max(t3)
}

fn cube_metric_weight(r: &BigRational) -> BigRational {
    let t1 = rat(2, 1);
    let t2 = rat(1, 1) + rat(2, 1) * r;
    let t3 = r * r;
    let t4 = r * r * r / rat(2, 1) + r * r / rat(4, 1);
    t1.max(t2).max(t3).max(t4)
}

/// Division-free strict `u128` Kolmogorov radius predicate matching the Lean theorem
/// for both half-box and unit-cube geometries and `factor in [1, 100]` (`100` energy / `25` direct).
fn kolmogorov_radius_strict_u128(
    half_box: bool,
    p: u128,
    d: u128,
    u: u128,
    v: u128,
    factor: u128,
) -> bool {
    let cap = 1u128 << 20;
    assert!(1 <= d && d <= p && p <= cap);
    assert!(1 <= u && u <= cap && 1 <= v && v <= cap);
    assert!((1..=100).contains(&factor));
    let (num, den) = if half_box {
        (cleared_half_box_num(p, d), 500 * d * d * d)
    } else {
        (cleared_cube_num(p, d), 4 * d * d * d)
    };
    let lhs = 17u128
        .checked_mul(num)
        .and_then(|x| x.checked_mul(u))
        .expect("LHS fits < 2^96");
    let rhs = factor
        .checked_mul(den)
        .and_then(|x| x.checked_mul(v))
        .expect("RHS fits < 2^96");
    assert!(lhs < (1u128 << 96) && rhs < (1u128 << 96));
    lhs < rhs
}

#[test]
fn kolmogorov_half_box_cube_exact_radii_and_eta_sharpening() {
    // 1. Universal half-box lattice residuals across beta in 0..=10 (tight at beta = 1).
    for beta in 0_i64..=10 {
        let t = beta * beta;
        let r1 = (t + 4) * (t + 4) * (t + 3) - 100 * t;
        let r2 = (t + 4) * (t + 4) * (t + 4) * (t + 3) - 500 * t;
        assert_eq!(r1, t * (t - 4) * (t + 15) + 48);
        assert_eq!(
            r2,
            t * t * t * t + 15 * t * t * t + 84 * t * t - 292 * t + 192
        );
        assert!(r1 >= 0 && r2 >= 0);
        if beta == 1 {
            assert_eq!(r1, 0);
            assert_eq!(r2, 0);
        }
    }

    // 2. Exact rational clearing + division-free `u128` boundary acceptance/rejection
    //    covering BOTH energy (`factor = 100`) and direct Banach (`factor = 25`), BOTH
    //    geometries, and non-unit denominators `d = 4` across the `R = 495/4` transition.
    let cases = [
        (true, 1u128, 1u128, 100u128, 200u128, 51u128),
        (true, 1, 1, 25, 50, 51),
        (true, 10, 1, 100, 1, 17),
        (true, 10, 1, 25, 1, 68),
        (true, 50, 1, 100, 1, 425),
        (true, 100, 1, 100, 1, 1700),
        (true, 495, 4, 100, 64, 166_617), // Exact reduced quadratic-to-cubic transition R = 495/4
        (false, 1, 1, 100, 100, 51),
        (false, 1, 1, 25, 25, 51),
        (false, 10, 1, 100, 4, 357),
        (false, 10, 1, 25, 1, 357),
        (false, 50, 1, 100, 4, 42925),
    ];
    for (half_box, p, d, factor, rad_num, rad_den) in cases {
        let r = rat(p as i64, d as i64);
        let m = if half_box {
            half_box_metric_weight(&r)
        } else {
            cube_metric_weight(&r)
        };
        let expected_rad = rat(factor as i64, 17) / &m;
        assert_eq!(expected_rad, rat(rad_num as i64, rad_den as i64));
        if rad_num <= (1 << 20) && rad_den < (1 << 20) {
            assert!(!kolmogorov_radius_strict_u128(
                half_box, p, d, rad_num, rad_den, factor
            ));
            assert!(kolmogorov_radius_strict_u128(
                half_box,
                p,
                d,
                rad_num,
                rad_den + 1,
                factor
            ));
        }
    }
    // Check `R = 495/4` vs `R = 496/4 = 124` directly in rational arithmetic:
    assert_eq!(
        half_box_metric_weight(&rat(495, 4)),
        rat(495, 4) * rat(495, 4)
    );
    assert!(half_box_metric_weight(&rat(496, 4)) > rat(124, 1) * rat(124, 1));
    // Division-free `u128` discriminator at `p = 496, d = 4, u = 1, factor = 100`:
    // quadratic-only `R^2` would falsely accept `v = 2619`, while the true cubic branch
    // `R^3/125 + R^2/100` rejects `v = 2619` and first accepts `v = 2620`.
    assert!(kolmogorov_radius_strict_u128(true, 495, 4, 1, 2619, 100));
    assert!(!kolmogorov_radius_strict_u128(true, 496, 4, 1, 2619, 100));
    assert!(kolmogorov_radius_strict_u128(true, 496, 4, 1, 2620, 100));

    // 3. Overflow stress tests at max `p = d = 2^20` AND max cubic `p = 2^20, d = 1` (< 2^96).
    let cap = 1u128 << 20;
    assert!(kolmogorov_radius_strict_u128(true, cap, cap, cap, cap, 100));
    assert!(kolmogorov_radius_strict_u128(
        false, cap, cap, cap, cap, 100
    ));
    assert!(!kolmogorov_radius_strict_u128(true, cap, 1, cap, cap, 100));
    assert!(!kolmogorov_radius_strict_u128(false, cap, 1, cap, cap, 100));
    assert!(!kolmogorov_radius_strict_u128(true, cap, 1, cap, cap, 25));

    // 4. H1b: `eta`-sharpening gains (`32/27` ~ +18.52% at `eta = 2/3`, `27/16` = +68.75% at `eta = 1/2`)
    //    and exact zero-margin cube exceptional tightness at `eta = 1, c = R^2/8, g1 = gm1 = 1, f = R/2`.
    let eta_quad = rat(2, 3);
    let eta_cub = rat(1, 2);
    assert_eq!(
        &eta_quad * (rat(2, 1) - &eta_quad) * (rat(2, 1) - &eta_quad),
        rat(32, 27)
    );
    assert_eq!(
        &eta_cub * (rat(2, 1) - &eta_cub) * (rat(2, 1) - &eta_cub) * (rat(2, 1) - &eta_cub),
        rat(27, 16)
    );
    let r_ex = rat(50, 1);
    let f_ex = &r_ex / rat(2, 1);
    let c_ex = &r_ex * &r_ex / rat(8, 1);
    assert_eq!(
        (&r_ex / rat(2, 1)) * &f_ex * rat(2, 1),
        &f_ex * &f_ex + &c_ex * rat(2, 1)
    );

    // 5. H1d: Linear lift-up peaks `s_steady(ln 2) = R/4` and `s_decay(1/2) = R/(2*e)`.
    let r_f = 50.0_f64;
    let tau_s = 2.0_f64.ln();
    let s_steady = r_f * ((-tau_s).exp() - (-2.0 * tau_s).exp());
    let s_decay = r_f * 0.5 * (-1.0_f64).exp();
    assert!((s_steady - r_f / 4.0).abs() < 1e-13);
    assert!((s_decay - r_f / (2.0 * 1.0_f64.exp())).abs() < 1e-13);
}

#[test]
fn h6_bridge_h4_divergence_and_nonlinear_tube_refutations() {
    // 1. H2a: Finite 3D cube-shell quartic sum `sum_{j=1}^50 (24 j^2 + 2) / j^4 <= 152/3 < 64`.
    let mut quartic_sum = rat(0, 1);
    for j in 1..=50_i64 {
        let j2 = j * j;
        quartic_sum += rat(24 * j2 + 2, j2 * j2);
    }
    assert!(quartic_sum <= rat(152, 3));
    assert!(rat(152, 3) < rat(64, 1));

    // 2. H2b: Dyadic shell-by-shell `H^4` vs modewise `A_2` supremum witness (`k = 3`, 8 dyadic
    //    blocks, shells `j = 1..255`): active shell `H^4` squared norm `<= 26 / (m + 1)^2`,
    //    while modewise `A_2` supremum sum exceeds `12 * (1 + k / 2) = 30`.
    let k = 3usize;
    let mut a2_sup_sum = rat(0, 1);
    for m in 0..(1usize << k) {
        let mut block_a2 = rat(0, 1);
        for j in (1u64 << m)..(1u64 << (m + 1)) {
            let j_r = BigRational::from_integer(BigInt::from(j));
            let m1 = rat((m + 1) as i64, 1);
            let shell_card = rat(24, 1) * &j_r * &j_r + rat(2, 1);
            let j5 = &j_r * &j_r * &j_r * &j_r * &j_r;
            let amp = rat(1, 1) / (&j5 * &m1);
            let h4_sq = &shell_card * &j5 * &j_r * &j_r * &j_r * &amp * &amp;
            assert!(h4_sq <= rat(26, 1) / (&m1 * &m1));
            block_a2 += &shell_card * &j_r * &j_r * &amp;
        }
        assert!(block_a2 >= rat(12, (m + 1) as i64));
        a2_sup_sum += block_a2;
    }
    assert!(a2_sup_sum >= rat(12 * (2 + k as i64), 2));

    // 3. H2c: Single-mode `H^1`-vs-`H^2` streak spectral-weight gap.
    let (eps, q) = (rat(1, 10), rat(628, 100));
    for n in [1_i64, 10, 100] {
        let qn = &q * rat(n, 1);
        let a = &eps / &qn;
        let h1_sq = &qn * &qn * &a * &a / rat(2, 1);
        let h2_sq = &qn * &qn * &qn * &qn * &a * &a / rat(2, 1);
        assert_eq!(h1_sq, &eps * &eps / rat(2, 1));
        assert_eq!(h2_sq, &qn * &qn * &eps * &eps / rat(2, 1));
    }

    // 4. H3a: Active-shell deviation floor `h >= (G^2 - 1)/(G^2 + 1)` and local tube bound `r <= 2A/G`.
    let g = rat(10, 1);
    let h_min = (&g * &g - rat(1, 1)) / (&g * &g + rat(1, 1));
    assert_eq!(h_min, rat(99, 101));
    assert_eq!((rat(1, 1) + &h_min) / (rat(1, 1) - &h_min), &g * &g);
    let (b_rem, a_out, r_in) = (rat(2, 1), rat(5, 1), rat(1, 1));
    assert!(&b_rem * &r_in <= &g / rat(2, 1));
    assert!(r_in <= rat(2, 1) * &a_out / &g);

    // 5. H3b: Exact closed-form `x' = x - x^3` stays inside `|flow(t, x0)| <= 1` at `t = 20`
    //    where linear propagator `exp(20) > 4.8e8`.
    let t = 20.0_f64;
    let x0 = 0.5_f64;
    let flow = (t.exp() * x0) / (1.0 + ((2.0 * t).exp() - 1.0) * x0 * x0).sqrt();
    assert!(flow.abs() <= 1.0 && flow > 0.999999);
    assert!(t.exp() > 4.0e8);

    // 6. H3c: 2D quadratic energy-conserving system `x' = a x - x y`, `y' = x^2 - b y`:
    //    verify exact energy cancellation, shifted Lyapunov identity, and RK4 trajectory trapping.
    let (a_p, b_p) = (2.0_f64, 1.0_f64);
    let c_p = a_p + b_p;
    let (mut x, mut y) = (0.25_f64, 0.1_f64);
    let v0 = x * x + (y - c_p) * (y - c_p);
    let dt = 0.002_f64;
    for step in 1..=2000 {
        let deriv = |xx: f64, yy: f64| (a_p * xx - xx * yy, xx * xx - b_p * yy);
        let (k1x, k1y) = deriv(x, y);
        let (k2x, k2y) = deriv(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y);
        let (k3x, k3y) = deriv(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y);
        let (k4x, k4y) = deriv(x + dt * k3x, y + dt * k3y);
        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        y += (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
        let t_now = (step as f64) * dt;
        let vt = x * x + (y - c_p) * (y - c_p);
        let env = c_p * c_p + (-b_p * t_now).exp() * (v0 - c_p * c_p);
        assert!(
            vt <= env + 1e-6,
            "shifted Lyapunov envelope violated at t={t_now}: {vt} > {env}"
        );
    }

    // 7. H3d: Frozen-vs-rotating frame instability: `A0 + J` has positive eigenvalue `(-3 + sqrt(13)) / 2`.
    let lam_pos = (-3.0 + 13.0_f64.sqrt()) / 2.0;
    let v = [3.0_f64, (13.0_f64.sqrt() - 1.0) / 2.0];
    assert!(lam_pos > 0.302);
    assert!(((-v[0] + 3.0 * v[1]) - lam_pos * v[0]).abs() < 1e-14);
    assert!(((v[0] - 2.0 * v[1]) - lam_pos * v[1]).abs() < 1e-14);

    // 8. H3e part 1: Exact 3D quadrature of Beltrami cross-projection average `= 1/4 != 0`.
    let n = 16usize;
    let mut avg = 0.0_f64;
    for ix in 0..n {
        let x = 2.0 * PI * (ix as f64) / (n as f64);
        for iy in 0..n {
            let y = 2.0 * PI * (iy as f64) / (n as f64);
            for iz in 0..n {
                let z = 2.0 * PI * (iz as f64) / (n as f64);
                let v0 = z.sin() + y.cos();
                let v2 = y.sin() + x.cos();
                let f1 = -z.sin() * x.cos();
                let v_grad_f_1 = v0 * (z.sin() * x.sin()) + v2 * (-z.cos() * x.cos());
                let f_grad_v_2 = f1 * y.cos();
                avg += v_grad_f_1 * x.sin() + f_grad_v_2 * x.cos();
            }
        }
    }
    avg /= (n * n * n) as f64;
    assert!(
        (avg - 0.25).abs() < 1e-14,
        "Beltrami cross-projection average must equal 1/4, got {avg}"
    );

    // 9. H3e part 2: Exact ABC strain tensor at `q*x = q*y = q*z = 3*pi/4` (`||S(1,1,1)|| = sqrt(2)*q*||(1,1,1)||`).
    let theta = 3.0 * PI / 4.0;
    let s_off = 0.5 * (theta.cos() - theta.sin()); // -1 / sqrt(2) in `q` units
    let sv = [2.0 * s_off, 2.0 * s_off, 2.0 * s_off];
    let ratio_sq = (sv[0] * sv[0] + sv[1] * sv[1] + sv[2] * sv[2]) / 3.0;
    assert!((ratio_sq - 2.0).abs() < 1e-14);

    // 10. H3e part 3: First-principles `O_24` shifted-ABC character computation on spherical `0 < |k|^2 <= 169`:
    //     enumerate all integer wavevectors `k` with `0 < |k|^2 <= 169` and compute exact fixed-mode traces
    //     for one representative of each of the 5 `O_24` conjugacy classes `(E, 8 C_3, 3 C_2, 6 C_4, 6 C_2')`!
    //     Shifted-ABC generators (quarter-period units `b in Z_4^3`):
    //     - `E`:    `k -> (kx, ky, kz)`,       `b = (0, 0, 0)`, trace on `k^perp` = `+2`
    //     - `C_3`:  `k -> (ky, kz, kx)`,       `b = (0, 0, 0)`, fixed `kx=ky=kz`, rot trace = `0` -> on `k^perp` = `-1`
    //     - `C_2`:  `k -> (-kx, -ky, kz)`,     `b = (0, 2, 2)`, fixed `kx=ky=0`, rot trace = `-1` -> on `k^perp` = `-2`, phase `(-1)^kz`
    //     - `C_4`:  `k -> (-ky, kx, kz)`,      `b = (1, 1, 3)`, fixed `kx=ky=0`, rot trace = `+1` -> on `k^perp` = `0`
    //     - `C_2'`: `g(x,y,z) = (3/4 - y, 3/4 - x, 3/4 - z)` with `A = [[0,-1,0],[-1,0,0],[0,0,-1]]`,
    //       `b = (3, 3, 3)`, fixed `ky = -kx, kz = 0`, phase `+1`, trace on `k^perp` = `-2`.
    //       And on `k = (m, -m, 0)` fixed by `A = [[0,-1,0],[-1,0,0],[0,0,-1]]`, `b . k = 3*m + 3*(-m) = 0 (mod 4)`, phase = `+1`,
    //       and `tr(A) = -1`, eigenvalue on `k` is `+1`, so trace on `k^perp` is `tr(A) - 1 = -2`!
    //     Count modes on `0 < kx^2 + ky^2 + kz^2 <= 169`:
    let mut chi_e = 0_i64;
    let mut chi_c3 = 0_i64;
    let mut chi_c2 = 0_i64;
    let chi_c4 = 0_i64; // trace on `k^perp` of 90-deg rotation around `k` is `2 cos(pi/2) = 0`
    let mut chi_c2p = 0_i64;
    for kx in -13_i64..=13 {
        for ky in -13_i64..=13 {
            for kz in -13_i64..=13 {
                let norm2 = kx * kx + ky * ky + kz * kz;
                if norm2 == 0 || norm2 > 169 {
                    continue;
                }
                chi_e += 2;
                if kx == ky && ky == kz {
                    // `C_3` fixes `(m, m, m)`, `b = 0`, phase `+1`, trace on `k^perp` = `tr(A) - 1 = 0 - 1 = -1`.
                    chi_c3 -= 1;
                }
                if kx == 0 && ky == 0 {
                    // `C_2` = `r^2`: `r(x,y,z) = (1/4 - y, 1/4 + x, z - 1/4)`, so `r^2(x,y,z) = (-x, 1/2 - y, z - 1/2)`,
                    // `b = (0, 2, 2)`, on `k = (0, 0, kz)`: phase = `(-1)^kz`, trace on `k^perp` = `-2`.
                    let phase = if kz % 2 == 0 { 1 } else { -1 };
                    chi_c2 += -2 * phase;
                }
                if ky == -kx && kz == 0 {
                    // `C_2'` fixes `(m, -m, 0)`, `b = (3, 3, 3)`, `b . k = 0`, phase `+1`, trace on `k^perp` = `-2`.
                    chi_c2p -= 2;
                }
            }
        }
    }
    assert_eq!(
        (chi_e, chi_c3, chi_c2, chi_c4, chi_c2p),
        (18_340, -14, 4, 0, -36)
    );
    let m_triv = (chi_e + 8 * chi_c3 + 3 * chi_c2 + 6 * chi_c4 + 6 * chi_c2p) / 24;
    let m_sign = (chi_e + 8 * chi_c3 + 3 * chi_c2 - 6 * chi_c4 - 6 * chi_c2p) / 24;
    let m_2d = (2 * chi_e - 8 * chi_c3 + 6 * chi_c2) / 24;
    let m_rot = (3 * chi_e - 3 * chi_c2 + 6 * chi_c4 - 6 * chi_c2p) / 24;
    let m_other3 = (3 * chi_e - 3 * chi_c2 - 6 * chi_c4 + 6 * chi_c2p) / 24;
    assert_eq!(
        (m_triv, m_sign, m_2d, m_rot, m_other3),
        (751, 769, 1534, 2301, 2283)
    );
    assert_eq!(m_triv + m_sign + 2 * m_2d + 3 * m_rot + 3 * m_other3, chi_e);
}
