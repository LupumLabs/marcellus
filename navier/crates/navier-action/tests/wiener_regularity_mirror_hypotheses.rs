//! Exact arithmetic and kernel-replay companions for `WienerRegularityMirrorHypotheses.lean`.

use navier_arith::hom_poly::{HomStatus, check_radii_polynomial_contraction};
use num_bigint::BigInt;
use num_rational::BigRational;

/// Pure BigInt mirror of `radiiContractionMirror` matching the Lean 4 shift-safe mirror.
fn radii_contraction_mirror_bigint(y: u128, z1: u128, z2: u128, r: u128, grid_shift: u32) -> bool {
    if r == 0 {
        return false;
    }
    let scale = BigInt::from(1u8) << grid_shift;
    let y = BigInt::from(y);
    let z1 = BigInt::from(z1);
    let z2 = BigInt::from(z2);
    let r = BigInt::from(r);
    let lhs_ball = &y * &scale * &scale + &z1 * &r * &scale + &z2 * &r * &r;
    let rhs_ball = &r * &scale * &scale;
    let lhs_lip = &z1 * &scale + BigInt::from(2u8) * &z2 * &r;
    let rhs_lip = &scale * &scale;
    lhs_ball <= rhs_ball && lhs_lip < rhs_lip
}

#[test]
fn cauchy_schwarz_young_full_basin_and_naive_upper_basin_refutation() {
    // Explicit 3-mode positive spectrum with `nu = 1`, `B = A_{-1} = 2 * nu`
    // (strictly inside the sharp paired basin `2 < 3*sqrt(3)/2` yet above `nu = 1`).
    let nu = BigRational::from_integer(BigInt::from(1));
    let freqs = [1_i64, 2, 5];
    let weights = [
        BigRational::new(BigInt::from(1), BigInt::from(1)),
        BigRational::new(BigInt::from(1), BigInt::from(1)),
        BigRational::new(BigInt::from(5), BigInt::from(2)),
    ];
    let norm = |p: i32| -> BigRational {
        freqs
            .iter()
            .zip(weights.iter())
            .map(|(&q, w)| {
                let q_r = BigRational::from_integer(BigInt::from(q));
                let factor = if p >= 0 {
                    q_r.pow(p)
                } else {
                    BigRational::from_integer(BigInt::from(1)) / q_r.pow(-p)
                };
                factor * w
            })
            .sum()
    };
    let a_neg1 = norm(-1);
    let a_0 = norm(0);
    let a_1 = norm(1);
    let a_2 = norm(2);
    let a_3 = norm(3);
    let a_4 = norm(4);

    assert_eq!(a_neg1, BigRational::from_integer(BigInt::from(2)));
    assert!(&a_0 * &a_0 <= &a_neg1 * &a_1);
    assert!(&a_3 * &a_3 <= &a_2 * &a_4);
    let two = BigRational::from_integer(BigInt::from(2));
    let rhs = (&a_neg1 / (&two * &nu)) * &a_1 * &a_2 + (&nu / &two) * &a_4;
    assert!(&a_0 * &a_3 <= rhs);
    assert!(a_neg1 > nu);

    // Explicit 1-frequency spectrum (`q = 1`, `w = 2 * nu`) with `A_{-1} = 2 * nu`:
    // naive absorption `A_0 * A_3 <= nu * A_4` FAILS strictly (`4 > 2`), whereas
    // Cauchy-Schwarz + Young still closes (`4 <= (2/2) * 2 * 2 + (1/2) * 2 = 5`).
    let single_a = &two * &nu; // A_{-1} = A_0 = A_1 = A_2 = A_3 = A_4 = 2 * nu at q = 1
    assert!(&single_a * &single_a > &nu * &single_a);
    let single_young_rhs =
        (&single_a / (&two * &nu)) * &single_a * &single_a + (&nu / &two) * &single_a;
    assert!(&single_a * &single_a <= single_young_rhs);
}

#[test]
fn double_incompressibility_pressure_a3_and_regularity_counterexamples() {
    // Evaluate the solenoidal triad bound directly from vectors `p`, `l`, `a_p`, `a_l`.
    let dot = |u: [f64; 3], v: [f64; 3]| u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
    let norm = |u: [f64; 3]| dot(u, u).sqrt();
    let p = [1.0_f64, 0.0, 0.0];
    let a_p = [0.0_f64, 1.0, 0.0];
    let l = [0.0_f64, 2.0, 0.0];
    let a_l = [1.0_f64, 0.0, 0.0];
    assert_eq!(dot(p, a_p), 0.0);
    assert_eq!(dot(l, a_l), 0.0);
    let k = [p[0] + l[0], p[1] + l[1], p[2] + l[2]];
    let k_norm = norm(k);
    let lhs = k_norm.powi(3) * (dot(k, a_p) * dot(k, a_l)).abs() / (k_norm * k_norm);
    let rhs = (norm(p).powi(2) * norm(a_p)) * (norm(l) * norm(a_l))
        + (norm(p) * norm(a_p)) * (norm(l).powi(2) * norm(a_l));
    assert!(lhs <= rhs);

    // Heat-shear `n^{-4}` counterexample: `A_2` partial sum bounded by `8 * pi^2`,
    // while the `A_2`-weighted time-derivative sum equals `16 * pi^4 * nu * N` (divergent).
    let nu = 1.0_f64;
    let pi = std::f64::consts::PI;
    for n_max in [1_usize, 10, 100] {
        let mut a2_sum = 0.0_f64;
        let mut dt_c2_sum = 0.0_f64;
        for n in 1..=n_max {
            let q = 2.0 * pi * (n as f64);
            let a0 = 1.0 / (n as f64).powi(4);
            a2_sum += q * q * a0;
            dt_c2_sum += q * q * (nu * q * q * a0);
        }
        assert!(a2_sum <= 8.0 * pi * pi + 1e-11);
        let exact_dt = 16.0 * pi.powi(4) * nu * (n_max as f64);
        assert!((dt_c2_sum - exact_dt).abs() / exact_dt < 1e-12);
    }

    // Cube-shell exact counting and quartic tail bound `<= 26 / R`:
    for r in [1_u64, 2, 5, 10] {
        assert!(r * (r + 1) * (2 * r + 1).pow(3) <= 54 * r.pow(5));
        let mut tail = BigRational::from_integer(BigInt::from(0));
        for n in (r + 1)..=(r + 20) {
            assert_eq!((2 * n + 1).pow(3) - (2 * n - 1).pow(3), 24 * n * n + 2);
            tail += BigRational::new(BigInt::from(24 * n * n + 2), BigInt::from(n.pow(4)));
        }
        let bound = BigRational::new(BigInt::from(26), BigInt::from(r));
        assert!(tail <= bound);
    }
}

#[test]
fn radii_contraction_mirror_agrees_with_rust_kernel_across_g128_witnesses() {
    let cases = [
        (
            1u128 << 122,
            1u128 << 126,
            1u128 << 125,
            1u128 << 124,
            128u32,
            true,
        ),
        // Exact self-map equality (`Y = 3/32, Z1 = 1/2, Z2 = 1/2, R = 1/4`:
        // `Y + Z1*R + Z2*R^2 = 1/4 == R` and `Z1 + 2*Z2*R = 3/4 < 1`), shared with Lean.
        (
            3u128 << 123,
            1u128 << 127,
            1u128 << 127,
            1u128 << 126,
            128u32,
            true,
        ),
        // Strict-contraction boundary (`Y = 0, Z1 = 1/2, Z2 = 1/2, R = 1/2`:
        // `3/8 <= 1/2` holds while `Z1 + 2*Z2*R = 1` fails), shared with Lean.
        (
            0u128,
            1u128 << 127,
            1u128 << 127,
            1u128 << 127,
            128u32,
            false,
        ),
        // Contraction `Z1 + 2*Z2*R = 1/4 + 2*(1/8)*(1/16) < 1` passes,
        // while ball self-map `Y + Z1*R + Z2*R^2 > R` fails (`Y = 1/8 > R = 1/16`).
        (
            1u128 << 125,
            1u128 << 126,
            1u128 << 125,
            1u128 << 124,
            128u32,
            false,
        ),
        (1u128, 4u128, 4u128, 4u128, 4u32, true),
        (0u128, 1u128, 0u128, 1u128, 0u32, false),
        (0u128, 0u128, 0u128, 0u128, 4u32, false),
    ];
    for (y, z1, z2, r, g, expected) in cases {
        let mirror = radii_contraction_mirror_bigint(y, z1, z2, r, g);
        let kernel = check_radii_polynomial_contraction(y, z1, z2, r, g) == HomStatus::Ok;
        assert_eq!(mirror, expected, "mirror mismatch on G={g}");
        assert_eq!(kernel, expected, "kernel mismatch on G={g}");
    }
}
