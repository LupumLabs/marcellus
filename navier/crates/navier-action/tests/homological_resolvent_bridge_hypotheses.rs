//! Exact rational and matrix companions for `HomologicalResolventBridgeHypotheses.lean`.

use num_bigint::BigInt;
use num_rational::BigRational;

fn frob_sq3(a: &[[BigRational; 3]; 3]) -> BigRational {
    let mut sum = BigRational::from_integer(BigInt::from(0));
    for row in a {
        for x in row {
            sum += x * x;
        }
    }
    sum
}

fn tr_mul3(a: &[[BigRational; 3]; 3], b: &[[BigRational; 3]; 3]) -> BigRational {
    let mut sum = BigRational::from_integer(BigInt::from(0));
    for i in 0..3 {
        for j in 0..3 {
            sum += &a[i][j] * &b[j][i];
        }
    }
    sum
}

fn sym_quad3(c: &[[BigRational; 3]; 3]) -> [[BigRational; 3]; 3] {
    let z = BigRational::from_integer(BigInt::from(0));
    let mut m = [
        [z.clone(), z.clone(), z.clone()],
        [z.clone(), z.clone(), z.clone()],
        [z.clone(), z.clone(), z],
    ];
    for i in 0..3 {
        for (j, slot) in m[i].iter_mut().enumerate() {
            let mut acc = BigRational::from_integer(BigInt::from(0));
            for (k, c_k) in c.iter().enumerate() {
                acc += &c_k[i] * &c_k[j] + &c[i][k] * &c[j][k];
            }
            *slot = acc;
        }
    }
    m
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

#[test]
fn trace_free_3d_polynomial_identity_and_counterexample() {
    // Non-diagonal trace-free `C = Q + [a]_x` and symmetric trace-free `S`.
    let q11 = rat(3, 2);
    let q22 = rat(-5, 4);
    let q33 = -(&q11 + &q22);
    let q12 = rat(2, 3);
    let q13 = rat(-1, 5);
    let q23 = rat(4, 7);
    let (a1, a2, a3) = (rat(1, 2), rat(-3, 4), rat(5, 6));

    let c = [
        [q11.clone(), &q12 - &a3, &q13 + &a2],
        [&q12 + &a3, q22.clone(), &q23 - &a1],
        [&q13 - &a2, &q23 + &a1, q33.clone()],
    ];
    let r = frob_sq3(&c);
    let m = sym_quad3(&c);
    let two_thirds_r = rat(2, 3) * &r;
    let mut dev = m.clone();
    for (i, row) in dev.iter_mut().enumerate() {
        row[i] -= &two_thirds_r;
    }
    let qa0 = &q11 * &a1 + &q12 * &a2 + &q13 * &a3;
    let qa1 = &q12 * &a1 + &q22 * &a2 + &q23 * &a3;
    let qa2 = &q13 * &a1 + &q23 * &a2 + &q33 * &a3;
    let qa_sq = &qa0 * &qa0 + &qa1 * &qa1 + &qa2 * &qa2;
    assert_eq!(
        frob_sq3(&dev),
        rat(2, 3) * &r * &r - rat(8, 1) * &qa_sq,
        "exact 3D trace-free polynomial identity must hold"
    );

    let s = [
        [rat(2, 1), rat(1, 3), rat(-1, 2)],
        [rat(1, 3), rat(-1, 2), rat(2, 5)],
        [rat(-1, 2), rat(2, 5), rat(-3, 2)],
    ];
    let tr = tr_mul3(&s, &m);
    assert!(
        &tr * &tr <= rat(2, 3) * frob_sq3(&s) * &r * &r,
        "squared trace contraction bound must hold for trace-free C"
    );

    // Refutation when `tr(C) != 0`: `S = diag(2, -1, -1)`, `C = diag(1, 0, 0)` gives `16 > 4`.
    let z = rat(0, 1);
    let s_ref = [
        [rat(2, 1), z.clone(), z.clone()],
        [z.clone(), rat(-1, 1), z.clone()],
        [z.clone(), z.clone(), rat(-1, 1)],
    ];
    let c_ref = [
        [rat(1, 1), z.clone(), z.clone()],
        [z.clone(), z.clone(), z.clone()],
        [z.clone(), z.clone(), z],
    ];
    let tr_ref = tr_mul3(&s_ref, &sym_quad3(&c_ref));
    let r_ref = frob_sq3(&c_ref);
    assert_eq!(tr_ref, rat(4, 1));
    assert_eq!(rat(2, 3) * frob_sq3(&s_ref) * &r_ref * &r_ref, rat(4, 1));
    assert!(&tr_ref * &tr_ref > rat(2, 3) * frob_sq3(&s_ref) * &r_ref * &r_ref);

    // Refutation H1d: divergence-free complex shear `U(x) = I * cos(2*pi*x_2) * e_1`
    // (`Uhat(0, ±1, 0) = (I/2, 0, 0)`) and divergence-free perturbation
    // `w(x) = (e^{2*pi*I*x_1} + e^{2*pi*I*(x_1 + x_2)}) * e_3`
    // (`what(1, 0, 0) = what(1, 1, 0) = (0, 0, 1)`) satisfy `k . Uhat(k) = 0` and
    // `k . what(k) = 0` everywhere, yet `Re <(U . nabla) w, w> / pi = -2 != 0`.
    let k1 = [1_i64, 0, 0];
    let k2 = [1_i64, 1, 0];
    let e2p = [0_i64, 1, 0];
    let e2m = [0_i64, -1, 0];
    let uhat_im = |k: [i64; 3], i: usize| -> BigRational {
        if (k == e2p || k == e2m) && i == 0 {
            rat(1, 2)
        } else {
            rat(0, 1)
        }
    };
    let what_re = |k: [i64; 3], i: usize| -> BigRational {
        if (k == k1 || k == k2) && i == 2 {
            rat(1, 1)
        } else {
            rat(0, 1)
        }
    };
    // Verify 3D modewise solenoidality `k . Uhat(k) = 0` and `k . what(k) = 0`.
    for k in [k1, k2, e2p, e2m] {
        let mut div_u = rat(0, 1);
        let mut div_w = rat(0, 1);
        for j in 0..3 {
            div_u += rat(k[j], 1) * uhat_im(k, j);
            div_w += rat(k[j], 1) * what_re(k, j);
        }
        assert_eq!(div_u, rat(0, 1), "U must be solenoidal at {k:?}");
        assert_eq!(div_w, rat(0, 1), "w must be solenoidal at {k:?}");
    }
    let mut pairing_over_pi = rat(0, 1);
    for k in [k1, k2] {
        for i in 0..3 {
            let mut conv_ki = rat(0, 1);
            for l in [k1, k2] {
                let diff = [k[0] - l[0], k[1] - l[1], k[2] - l[2]];
                let mut u_dot_ql = rat(0, 1);
                for (j, &l_j) in l.iter().enumerate() {
                    // `(I * uhat_im) * (I * 2 * l_j * pi) = -(2 * l_j * pi) * uhat_im`.
                    u_dot_ql += -rat(2 * l_j, 1) * uhat_im(diff, j);
                }
                conv_ki += u_dot_ql * what_re(l, i);
            }
            pairing_over_pi += conv_ki * what_re(k, i);
        }
    }
    assert_eq!(pairing_over_pi, rat(-2, 1));
}

#[test]
fn half_abc_three_branch_energy_bridge_including_negative_band() {
    // Exact cross-multiplied integer verification across all three branches of canonical half-ABC:
    // Branch 1 (`115 <= n <= 130`): `C_n^2 = 52 / (n/50 - 137/60)^2 = 4680000 / (6n - 685)^2`.
    // Branch 2a (`131 <= n <= 222`): `12 * h_hi + 6 * (89/20 - n/50) * (6 / (n/50 - 49/20)) <= C_hi^2`
    //   with `6 / (n/50 - 49/20) <= h_hi^2`.
    // Branch 2b (`223 <= n <= 255`): unsigned move of the negative `(89/20 - n/50)` term to LHS!
    // Branch 3 (`n >= 256`): `C_n^2 = 6 / (n/50 - 89/20) = 600 / (2n - 445)`.

    // Branch 1: `n = 115` (`C_115^2 = 187200 <= 433^2`) and `n = 130` (`<= 23^2`).
    for (n, c_hi) in [(115_i64, rat(433, 1)), (130, rat(23, 1))] {
        let num = BigInt::from(4_680_000_i64);
        let den = BigInt::from(6 * n - 685).pow(2);
        let c_sq = BigRational::new(num, den);
        assert!(c_sq <= &c_hi * &c_hi, "branch 1 failed at n={n}");
    }

    // Branch 2a and 2b (explicitly covering `223 <= n <= 255` where `445 - 2n < 0`):
    let branch2_cases = [
        (159_i64, rat(287, 100), rat(10, 1)),
        (200, rat(197, 100), rat(6, 1)),
        (215, rat(181, 100), rat(5, 1)),
        (230, rat(168, 100), rat(9, 2)),
        (255, rat(151, 100), rat(10, 3)),
    ];
    for (n, h_hi, c_hi) in branch2_cases {
        let h_sq = rat(600, 2 * n - 245);
        assert!(h_sq <= &h_hi * &h_hi, "h_hi bracket failed at n={n}");
        if 445 >= 2 * n {
            let rhs = rat(12, 1) * &h_hi + rat(6 * (445 - 2 * n), 100) * &h_sq;
            assert!(rhs <= &c_hi * &c_hi, "branch 2a failed at n={n}");
        } else {
            // Unsigned rearrangement: `12 * h_hi <= C_hi^2 + 6 * (2n - 445) / 100 * h_sq`.
            let lhs = rat(12, 1) * &h_hi;
            let rhs = &c_hi * &c_hi + rat(6 * (2 * n - 445), 100) * &h_sq;
            assert!(lhs <= rhs, "branch 2b unsigned check failed at n={n}");
        }
    }

    // Compare `C_bridge(215)^2 <= 25` against exact standalone direct coercivity `C_dir(215)^2 = 120^2`:
    // At `n = 215`, `z - gamma_1 + nu * kappa^2 = (215/50 - 89/20 + 1/6) * pi = (1/60) * pi`,
    // so `C_dir(215)^2 = (2*pi)^2 / ((1/60)*pi)^2 = 120^2 = 14400`.
    let d1_over_pi_215 = rat(215, 50) - rat(89, 20) + rat(1, 6);
    assert_eq!(d1_over_pi_215, rat(1, 60));
    let c_dir_sq_215 = rat(4, 1) / (&d1_over_pi_215 * &d1_over_pi_215);
    assert_eq!(c_dir_sq_215, rat(14_400, 1));
    assert!(rat(25, 1) < c_dir_sq_215);

    // Branch 3: `n = 256` (`<= 3^2`) and `n = 300` (`<= 2^2`).
    for (n, c_hi) in [(256_i64, rat(3, 1)), (300, rat(2, 1))] {
        let c_sq = rat(600, 2 * n - 445);
        assert!(c_sq <= &c_hi * &c_hi, "branch 3 failed at n={n}");
    }

    // Stokes-Neumann right-preconditioned `H^1` boundary: fails at `n = 2153`, passes at `n = 2154`.
    let check_neumann_lt_one = |n: i64| -> bool {
        let rem = rat(1, 1) - rat(450 * 3, 3 * n + 25);
        rem > rat(0, 1) && rat(1350, n) < &rem * &rem
    };
    assert!(!check_neumann_lt_one(115));
    assert!(!check_neumann_lt_one(300));
    assert!(!check_neumann_lt_one(2153));
    assert!(check_neumann_lt_one(2154));
}

#[test]
fn cube_shell_l2_and_one_shrink_majorant_chain() {
    // Verify finite 3D cube-shell quartic sum `sum_{j=1}^50 (24 j^2 + 2) / (2 * pi_lo * j)^4`
    // is below the closed-form uniform cap `(152 / 3) / (2 * pi_lo)^4 < (181 / 1000)^2`.
    let pi_lo = rat(314_159, 100_000);
    let two_pi = rat(2, 1) * &pi_lo;
    let two_pi_4 = &two_pi * &two_pi * &two_pi * &two_pi;
    let mut shell_sum = rat(0, 1);
    for j in 1..=50_i64 {
        let j2 = j * j;
        let j4 = j2 * j2;
        shell_sum += rat(24 * j2 + 2, j4) / &two_pi_4;
    }
    let l2_sq_hi = rat(152, 3) / &two_pi_4;
    let target = rat(181, 1000);
    assert!(shell_sum <= l2_sq_hi);
    assert!(l2_sq_hi < &target * &target);

    // Exact finite one-shrink derivative sum identity and bound:
    // `(1 - sigma)^2 * sum_{n=0}^N n * sigma^n = sigma - (N + 1) * sigma^{N+1} + N * sigma^{N+2} <= sigma`.
    let sigma = rat(4, 5);
    let one_minus_s = rat(1, 1) - &sigma;
    let mut sum = rat(0, 1);
    let mut pow = rat(1, 1);
    let n_max = 25_i64;
    for n in 0..=n_max {
        sum += rat(n, 1) * &pow;
        pow *= &sigma;
    }
    // `pow == sigma^(n_max + 1)` on loop exit.
    let expected_identity = &sigma - rat(n_max + 1, 1) * &pow + rat(n_max, 1) * &pow * &sigma;
    assert_eq!(&one_minus_s * &one_minus_s * &sum, expected_identity);
    assert!(sum <= &sigma / (&one_minus_s * &one_minus_s));

    // One-shrink Hilbert-chart-to-Wiener majorant chain `(V0, G0, V1, V2)` dominates `(A0, A1, A2)`.
    let (nu, q, l2, k_norm, f0, lam) = (
        rat(1, 75),
        rat(628, 100),
        rat(181, 1000),
        rat(5, 1),
        rat(1, 10),
        rat(1, 16),
    );
    let dt_weight = &sigma / (&one_minus_s * &one_minus_s);
    let v0 = &l2 * &k_norm;
    let g0 = &f0 + &lam * &l2 * &k_norm * &dt_weight;
    let v1 = (&g0 / &q + &v0 * &v0) / &nu;
    let v2 = (&g0 + &v0 * &v1) / &nu;

    let a0 = rat(4, 5) * &v0;
    let dt0 = &lam * &l2 * &k_norm * &sum;
    assert!(dt0 <= &lam * &l2 * &k_norm * &dt_weight);
    let a1 = ((&f0 + &dt0) / &q + &a0 * &a0) / &nu;
    let a2 = ((&f0 + &dt0) + &a0 * &a1) / &nu;
    assert!(a0 <= v0 && a1 <= v1 && a2 <= v2);
}
