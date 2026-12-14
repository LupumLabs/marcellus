//! Executable exact-arithmetic falsification and live-kernel bridge tests mirroring
//! `proofs/Navier/ContinuumBridgeHypotheses.lean` and `proofs/Navier/HomPolyCapture/Refinement.lean`:
//!
//! 1. H1: Asymmetric Galerkin `H^{-1}` `O(kappa_N^{-4})` tail gain vs. `L^2`-tail `O(kappa_N^{-2})`
//!    refutation and explicit time-dependent escaping-mode field failing `C_t H^2` at `t = 1`.
//! 2. H2: Dyadic-block `s = 3/2` tangential viscous shear-stress trace sharpness and 3D `s = 7/2`
//!    classical-PDE sharpness counterexamples (`|k|^7 <= 47 * (2^{j+1})^7`) vs. `s = 1` (`> 1/2`)
//!    1D fiber Cauchy-Schwarz plane-trace bound.
//! 3. H3: Explicit 24-mode `B = 1` solenoidal half-square trial field refuting full-plane per-area
//!    pressure constants, legacy `1/2`-factor seam hazard against live
//!    `check_mixed_dual_terminal_bound`, and exact stationary Taylor-Green traction `J = nu - 1/32`.
//! 4. H4: Agmon rounding-order trap (`2 * 418322^2 > 3 * 341558^2`), `R = 4` vs. `R = 8`
//!    `O_h`-folded head + Peano/Basel/zeta(4) tail literal Wiener dyadic clearance, and exact
//!    4th-derivative Peano bounds (`|f_xxxx| <= 72`, `|f_xxyy| <= 24`) checked against finite
//!    differences.
//! 5. H5: Live extracted `hom_poly::kernel` verification of non-canonical `-0` rejection,
//!    4-product single-column `u128` overflow vs. row-wise `mac_fits`, and end-to-end
//!    Bernstein positivity on `hom_controls_nonneg` / `hom_controls_positive`.

use navier_arith::hom_poly::kernel::{
    HOM_COEFF_SLOTS, HomPoly, HomStatus, I256, I256_ZERO, MixedDualBoundInput,
    check_mixed_dual_terminal_bound, hom_controls_nonneg, hom_controls_positive, i256_is_canonical,
    i256_mag_is_zero, i256_neg, mul_mag4_full,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(n: i128, d: i128) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn tent_bump(n: u32, t: f64) -> f64 {
    let r = 2.0f64.powi(-((n as i32) + 2));
    let mid = 1.0 - 3.0 * r;
    (1.0 - (t - mid).abs() / r).max(0.0)
}

#[test]
fn h1_asymmetric_galerkin_tail_gain_and_escaping_mode_obstruction() {
    // 1) For every cutoff N >= 0, kappa_N = 2 pi (N + 1) > 6, so H^{-1} tail gain
    //    kappa_N^{-4} strictly beats L^2-only tail kappa_N^{-2} by kappa_N^2 > 39x.
    for n in [0usize, 1, 4, 8, 16, 32] {
        let kappa = 2.0 * std::f64::consts::PI * ((n + 1) as f64);
        let h_minus_one = kappa.powi(-4);
        let l2_only = kappa.powi(-2);
        assert!(h_minus_one * 39.0 < l2_only);
    }

    // 2) Explicit time-dependent escaping-mode field on [0, 1] using disjoint tent bumps on
    //    (1 - 2^{-n}, 1 - 2^{-(n+1)}) with peak amplitude omega_n^{-2} and zero value at t = 1:
    //    uniformly bounded in H^2 (||w(t)||_{H^2}^2 <= 1), continuous in L^2 at t = 1, yet
    //    ||w(m_n) - w(1)||_{H^2}^2 = 1 for midpoints m_n -> 1^-.
    let modes = 24u32;
    let eval_norms = |t: f64| -> (f64, f64) {
        let mut l2_sq = 0.0;
        let mut h2_sq = 0.0;
        let mut active = 0usize;
        for n in 0..modes {
            let bump = tent_bump(n, t);
            if bump > 0.0 {
                active += 1;
            }
            let omega = 2.0 * std::f64::consts::PI * ((n + 1) as f64);
            let amp = bump * omega.powi(-2);
            l2_sq += amp * amp;
            h2_sq += omega.powi(4) * amp * amp;
        }
        assert!(active <= 1, "disjoint tent supports overlap at t = {t}");
        (l2_sq, h2_sq)
    };

    assert_eq!(eval_norms(1.0), (0.0, 0.0));
    let mut prev_l2_sq = f64::INFINITY;
    for n in 0..modes {
        let r = 2.0f64.powi(-((n as i32) + 2));
        let mid = 1.0 - 3.0 * r;
        let (l2_sq, h2_sq) = eval_norms(mid);
        assert!(l2_sq < prev_l2_sq);
        assert!(l2_sq < ((n + 1) as f64).powi(-4));
        assert!((h2_sq - 1.0).abs() < 1e-12);
        // Halfway up the tent ramp: still <= 1 in H^2 and strictly smaller in L^2.
        let (l2_half, h2_half) = eval_norms(mid + 0.5 * r);
        assert!(h2_half <= 1.0 + 1e-12);
        assert!((h2_half - 0.25).abs() < 1e-12);
        assert!(l2_half < l2_sq);
        prev_l2_sq = l2_sq;
    }
}

#[test]
fn h2_dyadic_trace_h32_and_classical_h72_sharpness_vs_fiber_trace() {
    // 1) Dyadic-block 1D solenoidal shear u = (0, u_2(x_1), 0) at s = 3/2:
    //    div u = 0 and normal-normal viscous stress 2 nu du_1/dx_1 = 0 identically, while
    //    H^{3/2} squared norm <= 1 uniformly in M and the tangential viscous shear-stress trace
    //    (nu du_2/dx_1 at x_1 = 0, scaled by 1 / (2 pi nu)) grows as (1/4) H_M -> +infty.
    let mut h32_sq = BigRational::zero();
    let mut trace_lb = BigRational::zero();
    let mut harmonic = BigRational::zero();
    for j in 0..40u32 {
        let jp1 = BigInt::from(j + 1);
        let two_j = BigInt::from(1u8) << j;
        let two_jp1 = BigInt::from(1u8) << (j + 1);
        let two_2jp1 = BigInt::from(1u8) << (2 * (j + 1));
        let amp = BigRational::new(BigInt::one(), &jp1 * &two_2jp1);
        let block_h32 =
            BigRational::from_integer(&two_j * &two_jp1 * &two_jp1 * &two_jp1) * &amp * &amp;
        let block_trace = BigRational::from_integer(&two_j * &two_j) * &amp;
        h32_sq += block_h32;
        trace_lb += block_trace;
        harmonic += BigRational::new(BigInt::one(), jp1);
    }
    assert!(h32_sq <= BigRational::one());
    assert_eq!(trace_lb, rat(1, 4) * &harmonic);
    assert!(trace_lb > BigRational::one(), "trace must grow past 1");

    // 2) Dyadic-cube 3D solenoidal witness at s = 7/2: on Q_j = [2^j, 2^{j+1})^3,
    //    |k|^2 <= 3 * 2^{2(j+1)} so |k|^7 <= 3^{7/2} * 2^{7(j+1)} < 47 * 2^{7(j+1)}
    //    since 3^7 = 2187 < 2209 = 47^2. With polarization factor k_2 / 2^{j+1} >= 1/2,
    //    H^{7/2} squared norm <= 47/4 uniformly in M, while the explicit j = 0 block
    //    {(1, 1, 1)} contributes 1^2 * (1/2) * (1/32) = 1/64 and the full harmonic lower
    //    bound grows as (1/64) H_M -> +infty.
    assert!(3u64.pow(7) < 47u64.pow(2));
    // Verify the explicit j = 0 single-mode block Q_0 = {(1, 1, 1)}:
    let c0 = rat(1, 32);
    let block0_d2 = rat(1, 1) * rat(1, 2) * &c0;
    assert_eq!(block0_d2, rat(1, 64));

    let mut h72_sq = BigRational::zero();
    let mut d2_lb = BigRational::zero();
    for j in 0..40u32 {
        let jp1 = BigInt::from(j + 1);
        let two_j = BigInt::from(1u8) << j;
        let two_3j = BigInt::from(1u8) << (3 * j);
        let two_jp1 = BigInt::from(1u8) << (j + 1);
        let two_7jp1 = two_jp1.pow(7);
        let two_5jp1 = BigInt::from(1u8) << (5 * (j + 1));
        let amp = BigRational::new(BigInt::one(), &jp1 * &two_5jp1);
        h72_sq += BigRational::from_integer(&two_3j * BigInt::from(47u8) * two_7jp1) * &amp * &amp;
        // Include the polarization lower bound k_2 / 2^{j+1} >= 1/2 matching Lean's `coneSecondDerivCoeff`.
        d2_lb += BigRational::from_integer(&two_3j * &two_j * &two_j) * rat(1, 2) * &amp;
    }
    assert!(h72_sq <= rat(47, 4));
    assert_eq!(d2_lb, rat(1, 64) * &harmonic);

    // 3) Positive 1D fiber trace weight bound at s = 1 (> 1/2): sum_{n=1}^N 1/(1 + n^2) <= 3/2.
    let mut weight = BigRational::zero();
    for n in 1..=200i128 {
        weight += rat(1, 1 + n * n);
    }
    assert!(weight < rat(3, 2));
}

#[test]
fn h3_proper_patch_counterexample_legacy_half_hazard_and_taylor_green() {
    // 1) Explicit 24-mode B = 1 solenoidal real trial field on [-1, 1]^3 \ {0}:
    //    w_hat(h) = i (h_3, 0, -h_1) / |h|^6, scaled by 216 so every mode vector is an exact
    //    integer triple v(h) = (216 / |h|^6) * (h_3, 0, -h_1).
    let mut modes: Vec<([i64; 3], [i64; 3], i64)> = Vec::new();
    for h1 in -1i64..=1 {
        for h2 in -1i64..=1 {
            for h3 in -1i64..=1 {
                let r2 = h1 * h1 + h2 * h2 + h3 * h3;
                if r2 == 0 {
                    continue;
                }
                let scale = 216 / (r2 * r2 * r2);
                let v = [h3 * scale, 0, -h1 * scale];
                if v != [0, 0, 0] {
                    // Solenoidal: h . v(h) = 0 identically.
                    assert_eq!(h1 * v[0] + h2 * v[1] + h3 * v[2], 0);
                    modes.push(([h1, h2, h3], v, r2));
                }
            }
        }
    }
    assert_eq!(modes.len(), 24);
    // Hermitian symmetry for purely imaginary w_hat(h) = i v(h): v(-h) = -v(h).
    for &(h, v, _) in &modes {
        let neg_h = [-h[0], -h[1], -h[2]];
        let neg_v = [-v[0], -v[1], -v[2]];
        assert!(modes.iter().any(|&(hh, vv, _)| hh == neg_h && vv == neg_v));
    }

    let mut e1_s: i128 = 0;
    let mut e2_s: i128 = 0;
    for &(_, v, r2) in &modes {
        let v_sq = i128::from(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
        e1_s += i128::from(r2) * v_sq;
        e2_s += i128::from(r2 * r2) * v_sq;
    }
    assert_eq!(e1_s, 213_024);
    assert_eq!(e2_s, 242_496);

    // Exact per-area average on x_1 = 0, [-1/4, 1/4]^2:
    //   p_hat_scaled(k) = (1 / |k|^2) sum_{h + m = k} (k . v(h)) (k . v(m)),
    //   sinc(0) = 1, sinc(+-1) = 2 / pi, sinc(+-2) = 0.
    // All contributing k have |k_1| <= 2 and |k_2|, |k_3| <= 1, so |k|^2 divides 60.
    let mut c60 = [0i128; 3];
    for &(h, vh, _) in &modes {
        for &(m, vm, _) in &modes {
            let k = [h[0] + m[0], h[1] + m[1], h[2] + m[2]];
            let k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
            if k2 == 0 {
                continue;
            }
            let sinc_factor = |n: i64| -> (i128, usize) {
                match n.abs() {
                    0 => (1, 0),
                    1 => (2, 1),
                    _ => (0, 0),
                }
            };
            let (f2, p2) = sinc_factor(k[1]);
            let (f3, p3) = sinc_factor(k[2]);
            if f2 == 0 || f3 == 0 {
                continue;
            }
            assert_eq!(60 % k2, 0);
            let dot1 = i128::from(k[0] * vh[0] + k[1] * vh[1] + k[2] * vh[2]);
            let dot2 = i128::from(k[0] * vm[0] + k[1] * vm[1] + k[2] * vm[2]);
            c60[p2 + p3] += dot1 * dot2 * f2 * f3 * i128::from(60 / k2);
        }
    }
    assert_eq!(c60, [-3_212_400, -33_001_344, -21_219_840]);

    let pi = std::f64::consts::PI;
    let avg_p_scaled = (c60[0] as f64 + (c60[1] as f64) / pi + (c60[2] as f64) / (pi * pi)) / 60.0;
    let ratio_22 = avg_p_scaled.abs() / (16.0 * pi.powi(4) * (e2_s as f64));
    let ratio_12 = avg_p_scaled.abs() / (8.0 * pi.powi(3) * ((e1_s as f64) * (e2_s as f64)).sqrt());
    assert!(ratio_22 > 385_296.0 / 1e9, "ratio_22 = {ratio_22}");
    assert!(ratio_12 > 298_380.0 / 1e8, "ratio_12 = {ratio_12}");

    // 2) Live Tier-1 `check_mixed_dual_terminal_bound` seam hazard check against an explicit
    //    6-mode solenoidal real full-plane witness:
    //      u_1(x) = (1 + (1/2) cos(2 pi x_1)) cos(2 pi x_2),
    //      u_2(x) = (1/2) sin(2 pi x_1) sin(2 pi x_2),  u_3(x) = 0.
    //    Its exact Fourier coefficients (scaled by 8) are strictly solenoidal and Hermitian,
    //    giving |p_bar(0)| / E_2 = 9 / (256 pi^4) ~= 0.00036091, which strictly exceeds the
    //    rounded grid-20 pressure budget `203 / 2^20 ~= 0.00019360` accepted when an un-doubled
    //    per-area constant `p_coeff = 385296 / 10^9` is passed into the legacy `(A / 2)` slot.
    let six_modes = [
        ([0i64, 1, 0], [4i64, 0, 0]),
        ([0, -1, 0], [4, 0, 0]),
        ([1, 1, 0], [1, -1, 0]),
        ([1, -1, 0], [1, 1, 0]),
        ([-1, 1, 0], [1, 1, 0]),
        ([-1, -1, 0], [1, -1, 0]),
    ];
    for &(k, w) in &six_modes {
        assert_eq!(k[0] * w[0] + k[1] * w[1] + k[2] * w[2], 0);
        assert!(
            six_modes
                .iter()
                .any(|&(kk, ww)| kk == [-k[0], -k[1], -k[2]] && ww == w)
        );
    }
    let mut six_e2_s = 0i64;
    for &(k, w) in &six_modes {
        let k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
        let w2 = w[0] * w[0] + w[1] * w[1] + w[2] * w[2];
        six_e2_s += k2 * k2 * w2;
    }
    let mut six_p_s = 0i64;
    for &(h, wh) in &six_modes {
        for &(m, wm) in &six_modes {
            let k = [h[0] + m[0], h[1] + m[1], h[2] + m[2]];
            if k[0] != 0 && k[1] == 0 && k[2] == 0 {
                let d1 = k[0] * wh[0] + k[1] * wh[1] + k[2] * wh[2];
                let d2 = k[0] * wm[0] + k[1] * wm[1] + k[2] * wm[2];
                assert_eq!((d1 * d2) % (k[0] * k[0]), 0);
                six_p_s -= (d1 * d2) / (k[0] * k[0]);
            }
        }
    }
    assert_eq!(six_e2_s, 64);
    assert_eq!(six_p_s, -36);
    let six_ratio = (six_p_s.abs() as f64) / ((2.0 * pi).powi(4) * (six_e2_s as f64));

    let grid_shift = 20u32;
    let one_scaled = 1u128 << grid_shift;
    let rounded_half_budget = 203u128; // ceil((1/2) * (385296 / 10^9) * 2^20) = 203
    assert!(rat(1, 2) * rat(385_296, 1_000_000_000) < rat(203, 1 << 20));
    assert!((rounded_half_budget as f64) / (one_scaled as f64) < six_ratio);
    let undoubled = MixedDualBoundInput {
        grid_shift,
        r0: one_scaled,
        r1: one_scaled,
        r2: one_scaled,
        alpha0: 1,
        alpha1: 1,
        alpha2: 1,
        dual_sq_num: 1,
        dual_sq_den: 1,
        e_lin: 4 * one_scaled,
        area_g_num: 1,
        area_g_den: 1,
        p_coeff_num: 385_296,
        p_coeff_den: 1_000_000_000,
        e_p: rounded_half_budget,
        e_tot: 4 * one_scaled + rounded_half_budget,
        use_agmon_branch: false,
    };
    assert_eq!(check_mixed_dual_terminal_bound(&undoubled), HomStatus::Ok);
    let doubled = MixedDualBoundInput {
        p_coeff_num: 2 * 385_296,
        ..undoubled
    };
    assert_eq!(
        check_mixed_dual_terminal_bound(&doubled),
        HomStatus::BracketFailed
    );

    // 3) Stationary Taylor-Green physical normalization control on x1 = 0, [0, 1/4] x [0, 1/2]:
    //    p(x) = +(1/4)(cos(4 pi x1) + cos(4 pi x2)), du1/dx1(0, x2, x3) = 2 pi cos(2 pi x2).
    //    Composite Simpson quadrature of tau_11 = -p + 2 nu (du1/dx1) must equal nu - 1/32.
    let nu = 0.075f64;
    let eval_tau11 = |x2: f64| {
        let p_val = 0.25 * (1.0 + (4.0 * std::f64::consts::PI * x2).cos());
        let du1_dx1 = 2.0 * std::f64::consts::PI * (2.0 * std::f64::consts::PI * x2).cos();
        -p_val + 2.0 * nu * du1_dx1
    };
    let n_quad = 1024usize; // even for Simpson's rule
    let h2 = 0.25 / (n_quad as f64);
    let mut sum = eval_tau11(0.0) + eval_tau11(0.25);
    for i in 1..n_quad {
        let w = if i % 2 == 0 { 2.0 } else { 4.0 };
        sum += w * eval_tau11((i as f64) * h2);
    }
    let surface_traction = 0.5 * (h2 / 3.0) * sum;
    assert!((surface_traction - (nu - 1.0 / 32.0)).abs() < 1e-12);
}

#[test]
fn h4_agmon_rounding_trap_peano_bounds_and_radius_eight_oh_head() {
    // 1) Agmon rounding-order trap: 2 * 418322^2 > 3 * 341558^2.
    let c_wa: u128 = 418_322;
    let c_a_sol: u128 = 341_558;
    assert!(2 * c_wa * c_wa > 3 * c_a_sol * c_a_sol);

    // 2) Exact O_h-folded finite head sums at R = 4 and R = 8 at scale 2^96 match Lean certificates.
    let scale = BigInt::one() << 96u32;
    let compute_oh_head = |radius: u64| -> (usize, u64, BigInt) {
        let mut count = 0usize;
        let mut total_lattice_points = 0u64;
        let mut units = BigInt::zero();
        for a in 1u64..=radius {
            for b in 0..=a {
                for c in 0..=b {
                    let perms: u64 = if a == c {
                        1
                    } else if a == b || b == c {
                        3
                    } else {
                        6
                    };
                    let signs: u64 = (if a == 0 { 1 } else { 2 })
                        * (if b == 0 { 1 } else { 2 })
                        * (if c == 0 { 1 } else { 2 });
                    let w = perms * signs;
                    let q = a * a + b * b + c * c;
                    let d = BigInt::from(q * q);
                    let cap = (BigInt::from(w) * &scale + &d - BigInt::one()) / &d;
                    units += cap;
                    count += 1;
                    total_lattice_points += w;
                }
            }
        }
        (count, total_lattice_points, units)
    };

    let (count4, pts4, units4) = compute_oh_head(4);
    assert_eq!(count4, 34);
    assert_eq!(pts4, 9u64.pow(3) - 1);
    assert_eq!(units4.to_string(), "1126996622988227724373821668977");

    let (count8, pts8, units8) = compute_oh_head(8);
    assert_eq!(count8, 164);
    assert_eq!(pts8, 17u64.pow(3) - 1);
    assert_eq!(
        units8.to_string(),
        "1212628198831260052284700122471",
        "radius-8 O_h-folded unit sum must match Lean kernel certificate bit-for-bit"
    );

    // 3) Derived R = 4 failure vs. R = 8 clearance using N = 6 alternating-series brackets for
    //    I = int_0^1 (2 + t^2)^{-1} dt and Basel/zeta(4)/Peano tail.
    let i_partial = |m: usize| -> BigRational {
        let mut acc = BigRational::zero();
        for k in 0..m {
            let num = if k % 2 == 0 {
                BigInt::one()
            } else {
                -BigInt::one()
            };
            let den = (BigInt::one() << (k + 1)) * BigInt::from((2 * k + 1) as u64);
            acc += BigRational::new(num, den);
        }
        acc
    };
    let i_lo = i_partial(12);
    let i_hi = i_partial(13);
    let pi_lo = rat(31_415_926_535, 10_000_000_000);
    let pi_hi = rat(31_415_926_536, 10_000_000_000);
    let tail_upper = |radius: usize, pi_for_p2: &BigRational, pi_for_p4: &BigRational| {
        let mut h2 = BigRational::zero();
        let mut h4 = BigRational::zero();
        for n in 1..=radius {
            let n_i = i128::try_from(n).unwrap();
            h2 += rat(1, n_i * n_i);
            h4 += rat(1, n_i * n_i * n_i * n_i);
        }
        let p2 = pi_for_p2 * pi_for_p2 / BigInt::from(6u8) - h2;
        let p4 = pi_for_p4.pow(4) / BigInt::from(90u8) - h4;
        let r_mid = BigRational::new(BigInt::from(2 * radius + 1), BigInt::from(2u8));
        let p6_hi = rat(1, 5) / r_mid.pow(5);
        rat(24, 1) * &i_hi * p2 + (-rat(1, 2) - rat(3, 2) * &i_lo) * p4 + rat(44, 5) * p6_hi
    };
    let head4_hi = BigRational::new(units4, scale.clone());
    let head8_hi = BigRational::new(units8, scale);
    let z4_bound_lo = head4_hi + tail_upper(4, &pi_lo, &pi_hi);
    let z8_bound_hi = head8_hi + tail_upper(8, &pi_hi, &pi_lo);
    let cw2_lo = (rat(4, 1) * &pi_lo * &pi_lo * rat(107_996, 1_048_576)).pow(2);
    let cw2_hi = (rat(4, 1) * &pi_hi * &pi_hi * rat(107_996, 1_048_576)).pow(2);
    let sol_lo = (rat(4, 1) * &pi_lo * &pi_lo * rat(88_179, 1_048_576)).pow(2);
    assert!(z8_bound_hi < cw2_lo);
    assert!(rat(2, 3) * &z8_bound_hi < sol_lo);
    assert!(z4_bound_lo > cw2_hi);

    // 4) Exact 4th partial derivatives of f(x, y) = (1 + x^2 + y^2)^{-2} on [0, 1]^2:
    //    check exact values at (0, 0), bounds |f_xxxx| <= 72, |f_xxyy| <= 24, and central
    //    finite-difference agreement on interior grid points.
    let peano_f = |x: f64, y: f64| -> f64 {
        let s = 1.0 + x * x + y * y;
        1.0 / (s * s)
    };
    let peano_f_xxxx = |x: f64, y: f64| -> f64 {
        let a = x * x;
        let b = y * y;
        let s = 1.0 + a + b;
        24.0 * (3.0 * (1.0 + b).powi(2) - 42.0 * a * (1.0 + b) + 35.0 * a * a) / s.powi(6)
    };
    let peano_f_xxyy = |x: f64, y: f64| -> f64 {
        let a = x * x;
        let b = y * y;
        let s = 1.0 + a + b;
        24.0 * (1.0 - 6.0 * a - 6.0 * b - 7.0 * a * a - 7.0 * b * b + 66.0 * a * b) / s.powi(6)
    };
    assert!((peano_f_xxxx(0.0, 0.0) - 72.0).abs() < 1e-12);
    assert!((peano_f_xxyy(0.0, 0.0) - 24.0).abs() < 1e-12);

    for ix in 0..=20 {
        let x = (ix as f64) / 20.0;
        for iy in 0..=20 {
            let y = (iy as f64) / 20.0;
            assert!(peano_f_xxxx(x, y).abs() <= 72.0 + 1e-12);
            assert!(peano_f_xxyy(x, y).abs() <= 24.0 + 1e-12);
        }
    }

    // Central 4th-order finite-difference verification of both closed forms.
    let h = 1e-3f64;
    for &(x, y) in &[(0.0, 0.0), (0.25, 0.5), (0.6, 0.3), (0.8, 0.7)] {
        let fd_xxxx = (peano_f(x - 2.0 * h, y) - 4.0 * peano_f(x - h, y) + 6.0 * peano_f(x, y)
            - 4.0 * peano_f(x + h, y)
            + peano_f(x + 2.0 * h, y))
            / h.powi(4);
        let fd_xxyy = (peano_f(x - h, y - h) - 2.0 * peano_f(x, y - h) + peano_f(x + h, y - h)
            - 2.0 * (peano_f(x - h, y) - 2.0 * peano_f(x, y) + peano_f(x + h, y))
            + peano_f(x - h, y + h)
            - 2.0 * peano_f(x, y + h)
            + peano_f(x + h, y + h))
            / h.powi(4);
        assert!(
            (fd_xxxx - peano_f_xxxx(x, y)).abs() < 1e-3,
            "fd_xxxx={fd_xxxx} vs exact={}",
            peano_f_xxxx(x, y)
        );
        assert!(
            (fd_xxyy - peano_f_xxyy(x, y)).abs() < 1e-3,
            "fd_xxyy={fd_xxyy} vs exact={}",
            peano_f_xxyy(x, y)
        );
    }
}

#[test]
fn h5_fixed_width_refinement_hazards_and_live_hom_poly_end_to_end() {
    // 1) Non-canonical negative zero is rejected by `i256_is_canonical` and `hom_controls_nonneg`,
    //    while `i256_neg` normalizes zero cleanly.
    let neg_zero = I256 {
        negative: true,
        limbs: [0, 0, 0, 0],
    };
    assert!(i256_mag_is_zero(neg_zero));
    assert!(!i256_is_canonical(neg_zero));
    assert_eq!(i256_neg(neg_zero), I256_ZERO);

    let mut bad_poly = HomPoly {
        degree: 0,
        coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
    };
    bad_poly.coeffs[0] = neg_zero;
    assert_eq!(hom_controls_nonneg(&bad_poly), HomStatus::InvalidWord);

    // 2) Valid strictly positive degree-2 Bernstein polynomial passes both live kernels
    //    whose end-to-end continuum soundness is proved in `HomPolyCapture/Refinement.lean`.
    let mut pos_poly = HomPoly {
        degree: 2,
        coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
    };
    pos_poly.coeffs[0] = I256 {
        negative: false,
        limbs: [3, 0, 0, 0],
    };
    pos_poly.coeffs[1] = I256_ZERO;
    pos_poly.coeffs[2] = I256 {
        negative: false,
        limbs: [5, 0, 0, 0],
    };
    assert_eq!(hom_controls_nonneg(&pos_poly), HomStatus::Ok);
    assert_eq!(hom_controls_positive(&pos_poly), HomStatus::Ok);

    // 2b) Boundary-zero polynomials distinguish `hom_controls_nonneg` (accepts zero endpoints)
    //     from `hom_controls_positive` (requires both endpoints strictly positive).
    let mut zero_left_poly = HomPoly {
        degree: 2,
        coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
    };
    zero_left_poly.coeffs[0] = I256_ZERO;
    zero_left_poly.coeffs[1] = I256_ZERO;
    zero_left_poly.coeffs[2] = I256 {
        negative: false,
        limbs: [5, 0, 0, 0],
    };
    assert_eq!(hom_controls_nonneg(&zero_left_poly), HomStatus::Ok);
    assert_eq!(
        hom_controls_positive(&zero_left_poly),
        HomStatus::SignFailed
    );

    let mut zero_right_poly = HomPoly {
        degree: 2,
        coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
    };
    zero_right_poly.coeffs[0] = I256 {
        negative: false,
        limbs: [3, 0, 0, 0],
    };
    zero_right_poly.coeffs[1] = I256_ZERO;
    zero_right_poly.coeffs[2] = I256_ZERO;
    assert_eq!(hom_controls_nonneg(&zero_right_poly), HomStatus::Ok);
    assert_eq!(
        hom_controls_positive(&zero_right_poly),
        HomStatus::SignFailed
    );

    // 2c) Interior-negative fixture `[3, -20, 5]`: positive endpoints yet evaluates to `-3` at
    //     `u = 1/2`, catching any checker that only inspects endpoints.
    let mut interior_neg_poly = HomPoly {
        degree: 2,
        coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
    };
    interior_neg_poly.coeffs[0] = I256 {
        negative: false,
        limbs: [3, 0, 0, 0],
    };
    interior_neg_poly.coeffs[1] = I256 {
        negative: true,
        limbs: [20, 0, 0, 0],
    };
    interior_neg_poly.coeffs[2] = I256 {
        negative: false,
        limbs: [5, 0, 0, 0],
    };
    assert_eq!(
        hom_controls_nonneg(&interior_neg_poly),
        HomStatus::SignFailed
    );
    assert_eq!(
        hom_controls_positive(&interior_neg_poly),
        HomStatus::SignFailed
    );

    // 3) 4-product single-column u128 overflow vs. live row-wise `mul_mag4_full`.
    let max64 = BigInt::from(u64::MAX);
    let two_128 = BigInt::one() << 128u32;
    assert!(BigInt::from(4u8) * &max64 * &max64 >= two_128);
    assert!(&max64 * &max64 + &max64 + &max64 == &two_128 - BigInt::one());

    let max256_limbs = [u64::MAX; 4];
    let prod_limbs = mul_mag4_full(max256_limbs, max256_limbs);
    let mut reconstructed = BigInt::zero();
    for (i, &limb) in prod_limbs.iter().enumerate() {
        reconstructed += BigInt::from(limb) << (64 * i);
    }
    let expected_max256 = (BigInt::one() << 256u32) - BigInt::one();
    assert_eq!(reconstructed, &expected_max256 * &expected_max256);
    assert_eq!(
        prod_limbs,
        [1, 0, 0, 0, u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX]
    );
}
