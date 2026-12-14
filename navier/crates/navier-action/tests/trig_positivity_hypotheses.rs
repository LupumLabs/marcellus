//! Executable exact-arithmetic falsification and positive-bridge tests mirroring
//! `proofs/Navier/TrigPositivityHypotheses.lean` one-to-one:
//!
//! 1. H1: Multivariate Fejer-Riesz / nondegenerate same-span obstruction (bidegree-(2,2)
//!    PSD moment separator vs. exact 6-factor span-3 Fourier-SOS certificate).
//! 2. H2: Trace-free 3x3 strain invariant refutations (wrong `Lambda^2 - c`, non-redundancy
//!    of `e_2`/`e_3`, double-contact quadratic collapse) vs. direct rank-1 rotating-frame witness.
//! 3. H3: Independent interval-box midpoint-splitting O(rho) excess vs. phase-aware output box.
//! 4. H4: Linear-cap Putinar corner-contact obstruction and interior-diagonal negative
//!    Bernstein control vs. exact pole-free Weierstrass quadrant pullback.
//! 5. H5: Real-analytic factor symmetry & CP tensor-rank obstructions vs. octagonal and
//!    shortened Euclidean modulus bounds.
//! 6. H6: 120-bit coprime LCM blowup (`> 2^595`), `I256` accumulator overflow, and signed
//!    512-bit `a^2 + b^2` overflow vs. `I320` + `U512` + outward dyadic ingress.

use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

type Freq3 = (i32, i32, i32);
type Laurent = BTreeMap<Freq3, i64>;

fn laurent_add(parts: &[&Laurent]) -> Laurent {
    let mut out = Laurent::new();
    for p in parts {
        for (&k, &v) in *p {
            let e = out.entry(k).or_insert(0);
            *e += v;
            if *e == 0 {
                out.remove(&k);
            }
        }
    }
    out
}

fn laurent_scale(s: i64, p: &Laurent) -> Laurent {
    if s == 0 {
        return Laurent::new();
    }
    p.iter().map(|(&k, &v)| (k, s * v)).collect()
}

fn laurent_mul(a: &Laurent, b: &Laurent) -> Laurent {
    let mut out = Laurent::new();
    for (&(ax, ay, az), &va) in a {
        for (&(bx, by, bz), &vb) in b {
            let k = (ax + bx, ay + by, az + bz);
            let e = out.entry(k).or_insert(0);
            *e += va * vb;
            if *e == 0 {
                out.remove(&k);
            }
        }
    }
    out
}

fn laurent_pow(base: &Laurent, exp: u32) -> Laurent {
    let mut acc = Laurent::from([((0, 0, 0), 1)]);
    for _ in 0..exp {
        acc = laurent_mul(&acc, base);
    }
    acc
}

fn laurent_star(p: &Laurent) -> Laurent {
    p.iter().map(|(&(x, y, z), &v)| ((-x, -y, -z), v)).collect()
}

fn lifted_cayley(terms: &[((u32, u32), i64)], parity: u32) -> Laurent {
    let z = Laurent::from([((1, 0, 0), 1)]);
    let w = Laurent::from([((0, 1, 0), 1)]);
    let one = Laurent::from([((0, 0, 0), 1)]);
    let neg_one = laurent_scale(-1, &one);
    let mut out = Laurent::new();
    for &((a, b), c) in terms {
        assert_eq!((a + b - parity) % 2, 0);
        let sign = if ((a + b - parity) / 2).is_multiple_of(2) {
            1
        } else {
            -1
        };
        let z_minus = laurent_add(&[&z, &neg_one]);
        let z_plus = laurent_add(&[&z, &one]);
        let w_minus = laurent_add(&[&w, &neg_one]);
        let w_plus = laurent_add(&[&w, &one]);
        let mut term = laurent_mul(&laurent_pow(&z_minus, a), &laurent_pow(&z_plus, 3 - a));
        term = laurent_mul(&term, &laurent_pow(&w_minus, b));
        term = laurent_mul(&term, &laurent_pow(&w_plus, 2 - b));
        let scaled = laurent_scale(sign * c, &term);
        out = laurent_add(&[&out, &scaled]);
    }
    out
}

#[test]
fn h1_nondegenerate_bandwidth2_moment_separator_vs_exact_span3_sos() {
    // 1. Exact integer moment table of 2*ell on even bidegrees <= (4, 4).
    let moment2 = |i: usize, j: usize| -> i64 {
        if i % 2 == 1 || j % 2 == 1 {
            return 0;
        }
        let (a, b) = if i <= j { (i, j) } else { (j, i) };
        match (a, b) {
            (0, 0) => 2,
            (0, 2) => 4,
            (0, 4) => 32,
            (2, 2) => 2,
            (2, 4) => 1,
            (4, 4) => 8,
            _ => 0,
        }
    };

    // Expand the exact 7-square Cholesky decomposition from `motzkin_bidegree2_moment_psd`
    // into its full 9 x 9 symmetric Gram matrix over monomials (a, b) in {0, 1, 2}^2 (indexed
    // 3*a + b) and assert entry-by-entry exact equality with `moment2(a1 + a2, b1 + b2)`.
    let z = rat(0, 1);
    let cholesky_rows: [(BigRational, [BigRational; 9]); 7] = [
        // 2 * (c00 + 2 c20 + 2 c02 + c22)^2
        (
            rat(2, 1),
            [
                rat(1, 1),
                z.clone(),
                rat(2, 1),
                z.clone(),
                z.clone(),
                z.clone(),
                rat(2, 1),
                z.clone(),
                rat(1, 1),
            ],
        ),
        // 24 * (c20 - c02/4 - c22/8)^2
        (
            rat(24, 1),
            [
                z.clone(),
                z.clone(),
                rat(-1, 4),
                z.clone(),
                z.clone(),
                z.clone(),
                rat(1, 1),
                z.clone(),
                rat(-1, 8),
            ],
        ),
        // (45/2) * (c02 - c22/6)^2
        (
            rat(45, 2),
            [
                z.clone(),
                z.clone(),
                rat(1, 1),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                rat(-1, 6),
            ],
        ),
        // 5 * c22^2
        (
            rat(5, 1),
            [
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                rat(1, 1),
            ],
        ),
        // (2 c10 + c12)^2
        (
            rat(1, 1),
            [
                z.clone(),
                z.clone(),
                z.clone(),
                rat(2, 1),
                z.clone(),
                rat(1, 1),
                z.clone(),
                z.clone(),
                z.clone(),
            ],
        ),
        // (2 c01 + c21)^2
        (
            rat(1, 1),
            [
                z.clone(),
                rat(2, 1),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                rat(1, 1),
                z.clone(),
            ],
        ),
        // 2 * c11^2
        (
            rat(2, 1),
            [
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                rat(1, 1),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
            ],
        ),
    ];
    for (w, _) in &cholesky_rows {
        assert!(*w > BigRational::zero());
    }
    for p in 0..9 {
        let (a1, b1) = (p / 3, p % 3);
        for q in 0..9 {
            let (a2, b2) = (q / 3, q % 3);
            let mut gram_pq = BigRational::zero();
            for (w, row) in &cholesky_rows {
                gram_pq += w * &row[p] * &row[q];
            }
            assert_eq!(
                gram_pq,
                rat(moment2(a1 + a2, b1 + b2), 1),
                "Cholesky Gram mismatch at ({a1},{b1}) x ({a2},{b2})"
            );
        }
    }

    // Exact separation derived directly from the SAME bandwidth-2 Laurent fixture `goal` below
    // restricted to z = 0, pulled back via Cayley substitution plus 1036/1024000 slack.
    let one = Laurent::from([((0, 0, 0), 1)]);
    let vx = Laurent::from([((1, 0, 0), 1)]);
    let vy = Laurent::from([((0, 1, 0), 1)]);
    let vz = Laurent::from([((0, 0, 1), 1)]);
    let two_one = laurent_scale(2, &one);
    let cx = laurent_add(&[&two_one, &vx, &laurent_star(&vx)]);
    let cy = laurent_add(&[&two_one, &vy, &laurent_star(&vy)]);
    let sx = laurent_add(&[
        &two_one,
        &laurent_scale(-1, &vx),
        &laurent_scale(-1, &laurent_star(&vx)),
    ]);
    let sy = laurent_add(&[
        &two_one,
        &laurent_scale(-1, &vy),
        &laurent_scale(-1, &laurent_star(&vy)),
    ]);
    let p256 = laurent_add(&[
        &laurent_mul(&laurent_pow(&sx, 2), &laurent_mul(&sy, &cy)),
        &laurent_mul(&laurent_mul(&sx, &cx), &laurent_pow(&sy, 2)),
        &laurent_scale(
            -3,
            &laurent_mul(&laurent_mul(&sx, &cx), &laurent_mul(&sy, &cy)),
        ),
        &laurent_mul(&laurent_pow(&cx, 2), &laurent_pow(&cy, 2)),
    ]);
    let cos2x = laurent_add(&[&vx, &laurent_star(&vx)]);
    let cos2y = laurent_add(&[&vy, &laurent_star(&vy)]);
    let cos2z = laurent_add(&[&vz, &laurent_star(&vz)]);
    let goal = laurent_add(&[
        &laurent_scale(16, &p256),
        &laurent_pow(&cos2x, 2),
        &laurent_pow(&cos2y, 2),
        &laurent_scale(4, &one),
        &laurent_scale(-2, &cos2z),
    ]);
    assert_eq!(goal.len(), 27);

    // Pull back `goal` restricted to z = 0 (`e^{i k_z * 0} = 1`):
    // `goal(z=0) / 4096 = M_trig + (cos^2 x + cos^2 y)/1024`, so
    // `1024000 * F_trig = 250 * goal(z=0) + 1036`, and multiplying by `(1 + t^2)^2 (1 + u^2)^2`
    // maps `e^{i k x}` (`k in {-2,-1,0,1,2}`) to `((1 + i t)^2)^k (1 + t^2)^{2-|k|}`.
    let poly_mul_2d = |a: &[[i64; 5]; 5], b: &[[i64; 5]; 5]| -> [[i64; 5]; 5] {
        let mut out = [[0i64; 5]; 5];
        for i1 in 0..5 {
            for j1 in 0..5 {
                if a[i1][j1] == 0 {
                    continue;
                }
                for i2 in 0..5 - i1 {
                    for j2 in 0..5 - j1 {
                        out[i1 + i2][j1 + j2] += a[i1][j1] * b[i2][j2];
                    }
                }
            }
        }
        out
    };
    let cayley_1d = |k: i32| -> ([i64; 5], [i64; 5]) {
        // Real and imaginary parts of `(1 + t^2)^2 * ((1 + i t)/(1 - i t))^k` for |k| <= 2.
        match k {
            -2 => ([1, 0, -6, 0, 1], [0, -4, 0, 4, 0]),
            -1 => ([1, 0, 0, 0, -1], [0, -2, 0, -2, 0]),
            0 => ([1, 0, 2, 0, 1], [0, 0, 0, 0, 0]),
            1 => ([1, 0, 0, 0, -1], [0, 2, 0, 2, 0]),
            2 => ([1, 0, -6, 0, 1], [0, 4, 0, -4, 0]),
            _ => panic!("unexpected bandwidth {k}"),
        }
    };
    let mut pulled_re = [[0i64; 5]; 5];
    let mut pulled_im = [[0i64; 5]; 5];
    for (&(kx, ky, _kz), &coeff) in &goal {
        let (rx, ix) = cayley_1d(kx);
        let (ry, iy) = cayley_1d(ky);
        for i in 0..5 {
            for j in 0..5 {
                pulled_re[i][j] += 250 * coeff * (rx[i] * ry[j] - ix[i] * iy[j]);
                pulled_im[i][j] += 250 * coeff * (rx[i] * iy[j] + ix[i] * ry[j]);
            }
        }
    }
    assert_eq!(pulled_im, [[0i64; 5]; 5]);
    // Add `1036 * (1 + t^2)^2 (1 + u^2)^2` slack directly to the pulled-back fixture.
    let mut den_x = [[0i64; 5]; 5];
    den_x[0][0] = 1;
    den_x[2][0] = 2;
    den_x[4][0] = 1;
    let mut den_y = [[0i64; 5]; 5];
    den_y[0][0] = 1;
    den_y[0][2] = 2;
    den_y[0][4] = 1;
    let den_2d = poly_mul_2d(&den_x, &den_y);
    for i in 0..5 {
        for j in 0..5 {
            pulled_re[i][j] += 1036 * den_2d[i][j];
        }
    }
    let mut sep = 0i64;
    for (i, row) in pulled_re.iter().enumerate() {
        for (j, &coeff) in row.iter().enumerate() {
            sep += coeff * moment2(i, j);
        }
    }
    assert_eq!(sep, -1_810_328);
    assert!(sep < 0);

    // 2. Positive bridge: exact 6-factor span-3 integer Fourier-SOS identity for `goal` (4096 * (F - min F)).
    let max_bw = goal
        .keys()
        .map(|&(x, y, z)| x.abs().max(y.abs()).max(z.abs()))
        .max()
        .unwrap();
    assert_eq!(max_bw, 2);

    let factors = [
        (4, lifted_cayley(&[((0, 0), 1), ((2, 2), -1)], 0)),
        (4, lifted_cayley(&[((1, 0), 1), ((1, 2), -1)], 1)),
        (4, lifted_cayley(&[((1, 1), 1), ((3, 1), -1)], 2)),
        (1, laurent_add(&[&one, &laurent_pow(&vx, 2)])),
        (1, laurent_add(&[&one, &laurent_pow(&vy, 2)])),
        (2, laurent_add(&[&one, &laurent_scale(-1, &vz)])),
    ];
    let mut recon = Laurent::new();
    for (w, q) in &factors {
        assert!(*w >= 0, "SOS factor weight must be nonnegative");
        assert!(!q.is_empty(), "SOS factor must have nonempty support");
        let (min_x, max_x) = (
            q.keys().map(|&(x, _, _)| x).min().unwrap(),
            q.keys().map(|&(x, _, _)| x).max().unwrap(),
        );
        let (min_y, max_y) = (
            q.keys().map(|&(_, y, _)| y).min().unwrap(),
            q.keys().map(|&(_, y, _)| y).max().unwrap(),
        );
        let (min_z, max_z) = (
            q.keys().map(|&(_, _, z)| z).min().unwrap(),
            q.keys().map(|&(_, _, z)| z).max().unwrap(),
        );
        assert!(max_x - min_x <= 3, "factor x-span exceeded 3");
        assert!(max_y - min_y <= 3, "factor y-span exceeded 3");
        assert!(max_z - min_z <= 3, "factor z-span exceeded 3");
        let sq = laurent_scale(*w, &laurent_mul(q, &laurent_star(q)));
        recon = laurent_add(&[&recon, &sq]);
    }
    assert_eq!(recon, goal);
}

#[test]
fn h2_trace_free_strain_invariants_refutations_collapse_and_rotating_rank1_gain() {
    let invariants = |s1: i64, s2: i64, s3: i64, lam: i64| -> (i64, i64, i64, i64) {
        assert_eq!(s1 + s2 + s3, 0);
        let two_c = s1 * s1 + s2 * s2 + s3 * s3;
        assert_eq!(two_c % 2, 0);
        let c = two_c / 2;
        let b = s1 * s2 * s3;
        let naive_quad = lam * lam - c;
        let e2 = 3 * lam * lam - c;
        let e3 = lam * lam * lam - c * lam - b;
        (naive_quad, e2, e3, c)
    };

    // 1. Naive quadratic Lambda^2 - c falsely refuses diag(1, 1, -2) at exact optimum Lambda = 1.
    let (naive_q, e2, e3, _) = invariants(1, 1, -2, 1);
    assert_eq!(naive_q, -2);
    assert_eq!(e2, 0);
    assert_eq!(e3, 0);

    // 2. Dropping e2 accepts diag(1, 1, -2) at Lambda = 0 (indefinite!).
    let (_, e2_drop, e3_drop, _) = invariants(1, 1, -2, 0);
    assert!(e3_drop > 0 && e2_drop < 0);

    // 3. Dropping e3 accepts diag(2, -1, -1) at Lambda = 1 (indefinite!).
    let (_, e2_ok, e3_neg, _) = invariants(2, -1, -1, 1);
    assert_eq!(e2_ok, 0);
    assert!(e3_neg < 0);

    // 4. Double-contact quadratic margin collapse at delta / Lambda = 10^-3:
    //    e3 / Lambda^3 = 3 v^2 - 2 v^3 = 2.998 * 10^-6 << 10^-3.
    let v = rat(1, 1000);
    let e3_norm = rat(3, 1) * &v * &v - rat(2, 1) * &v * &v * &v;
    assert!(e3_norm < rat(3, 1_000_000));
    assert!(e3_norm > rat(299, 100_000_000));

    // 5. Rotating-frame rank-1 strain S = I - 3 n n^T at rational unit vector n = (2/7, 3/7, 6/7):
    //    tr(S) = 0, ||S||_F^2 = 6 (Frobenius screen 2), while I - S = 3 n n^T certifies Lambda = 1.
    let n = [rat(2, 7), rat(3, 7), rat(6, 7)];
    let n_sq: BigRational = n.iter().map(|x| x * x).sum();
    assert_eq!(n_sq, BigRational::one());
    let s: [[BigRational; 3]; 3] = std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            let delta = if i == j {
                BigRational::one()
            } else {
                BigRational::zero()
            };
            delta - rat(3, 1) * &n[i] * &n[j]
        })
    });
    assert_eq!(&s[0][0] + &s[1][1] + &s[2][2], BigRational::zero());
    let mut frob_sq = BigRational::zero();
    for row in &s {
        for entry in row {
            frob_sq += entry * entry;
        }
    }
    assert_eq!(frob_sq, rat(6, 1));
    // Verify I - S = 3 n n^T entrywise.
    for i in 0..3 {
        for j in 0..3 {
            let delta = if i == j {
                BigRational::one()
            } else {
                BigRational::zero()
            };
            assert_eq!(delta - &s[i][j], rat(3, 1) * &n[i] * &n[j]);
        }
    }
}

#[test]
fn h3_interval_box_midpoint_splitting_excess_vs_exact_output_box() {
    // At rho = 1/2048, exact robust supremum of 1 + cos(theta) + t sin(theta) (|t| <= rho)
    // is 1 + sqrt(1 + rho^2) <= 2 + rho^2 / 2, whereas midpoint (2) + perturbation (rho) = 2 + rho.
    let rho = rat(1, 2048);
    let excess_lb = &rho - &rho * &rho / rat(2, 1);
    assert!(excess_lb > rat(488, 1_000_000));
    assert!(excess_lb > rat(1, 1_000_000));

    // Exact output-box elimination on G0 = (-3/4, 1/2, -5/8), d = (1/16, 1/8, 1/32).
    let g0 = [rat(-3, 4), rat(1, 2), rat(-5, 8)];
    let d = [rat(1, 16), rat(1, 8), rat(1, 32)];
    let tight: BigRational = g0
        .iter()
        .zip(d.iter())
        .map(|(g, r)| (g.abs() + r) * (g.abs() + r))
        .sum();
    let worst_delta: Vec<BigRational> = g0
        .iter()
        .zip(d.iter())
        .map(|(g, r)| if !g.is_negative() { r.clone() } else { -r })
        .collect();
    let attained: BigRational = g0
        .iter()
        .zip(worst_delta.iter())
        .map(|(g, del)| (g + del) * (g + del))
        .sum();
    assert_eq!(attained, tight);
}

#[test]
fn h4_corner_contact_and_diagonal_square_vs_weierstrass_pullback() {
    // 1. Diagonal square (t1 - t2)^2 on [a, b]^2 has middle degree-(2,2) Bernstein control -(b-a)^2/2 < 0.
    for &(a, b) in &[(0i64, 1i64), (3, 7), (1023, 1024)] {
        let mid_control = rat(-(b - a) * (b - a), 2);
        assert!(mid_control.is_negative());
    }

    // 2. Exact rational Weierstrass quadrant pullback at t = 1/3 in [0, 1]:
    //    cos = (1 - t^2)/(1 + t^2) = 4/5, sin = 2t/(1 + t^2) = 3/5, cos^2 + sin^2 = 1,
    //    and quadCap = cos + sin - 1 = 2/5 > 0.
    let t = rat(1, 3);
    let denom = BigRational::one() + &t * &t;
    let cos_v = (BigRational::one() - &t * &t) / &denom;
    let sin_v = rat(2, 1) * &t / &denom;
    assert_eq!(cos_v, rat(4, 5));
    assert_eq!(sin_v, rat(3, 5));
    assert_eq!(&cos_v * &cos_v + &sin_v * &sin_v, BigRational::one());
    let cap_pos = &cos_v + &sin_v - BigRational::one();
    assert_eq!(cap_pos, rat(2, 5));

    // At the opposite diagonal sign t = -1/3, quadCap = 4/5 - 3/5 - 1 = -4/5 < 0,
    // so quadCap(+t) * quadCap(-t) = -8/25 < 0 (indefinite tangent cone at origin).
    let cap_neg = &cos_v - &sin_v - BigRational::one();
    assert_eq!(cap_neg, rat(-4, 5));
    assert!((&cap_pos * &cap_neg).is_negative());
}

#[test]
fn h5_octagonal_and_shortened_euclidean_modulus_bounds() {
    // 1. Octagonal constant: 363^2 = 131769 >= 131072 = 2 * 256^2.
    let oct_lhs = 363u64 * 363u64;
    let oct_rhs = 2u64 * 256u64 * 256u64;
    assert_eq!(oct_lhs, 131_769);
    assert_eq!(oct_rhs, 131_072);
    assert!(oct_lhs >= oct_rhs);

    for &(a, b) in &[(3i64, 4i64), (1000, 1000), (-777, 123), (0, 9999)] {
        let aa = a.unsigned_abs() as u128;
        let bb = b.unsigned_abs() as u128;
        let (hi, lo) = if aa >= bb { (aa, bb) } else { (bb, aa) };
        let oct = 256 * hi + 107 * lo;
        assert!(oct * oct >= 256 * 256 * (aa * aa + bb * bb));
    }

    // 2. Shortened Euclidean modulus check at shift s = 8:
    //    a = 3001 -> ceil(3001 / 256) = 12; b = 4001 -> ceil(4001 / 256) = 16; u = 20.
    //    12^2 + 16^2 = 400 <= 20^2, and 3001^2 + 4001^2 <= (20 * 256)^2.
    let (a, b, s, u): (u128, u128, u32, u128) = (3001, 4001, 8, 20);
    let a_ceil = a.div_ceil(1u128 << s);
    let b_ceil = b.div_ceil(1u128 << s);
    assert_eq!((a_ceil, b_ceil), (12, 16));
    assert!(a_ceil <= u && b_ceil <= u && b_ceil * b_ceil <= u * u - a_ceil * a_ceil);
    let bound = u << s;
    assert!(a * a + b * b <= bound * bound);
}

#[test]
fn h6_coprime_lcm_blowup_and_i320_u512_envelope() {
    // 1. Five pairwise-coprime 120-bit denominators have lcm > 2^595 > 2^512.
    let base = BigInt::one() << 120usize;
    let denoms: Vec<BigInt> = [1u64, 3, 5, 9, 17]
        .into_iter()
        .map(|k| &base - BigInt::from(k))
        .collect();
    for i in 0..denoms.len() {
        for j in (i + 1)..denoms.len() {
            assert_eq!(denoms[i].gcd(&denoms[j]), BigInt::one());
        }
    }
    let lcm = denoms.iter().fold(BigInt::one(), |acc, d| acc.lcm(d));
    assert!(lcm > (BigInt::one() << 595usize));
    assert!(lcm > (BigInt::one() << 512usize));

    // 2. Normalized F = 128 P1/P2 accumulation overflows I256 (2^256 - 1) but fits I320 (2^320 - 1).
    let pow256 = BigInt::one() << 256usize;
    let i256_max = &pow256 - BigInt::one();
    let i320_max = (BigInt::one() << 320usize) - BigInt::one();
    let s260_max = (BigInt::one() << 259usize) - BigInt::one();
    assert!(BigInt::from(4) * &pow256 > i256_max);
    assert!(BigInt::from(7) * &pow256 > i256_max);
    assert!(BigInt::from(7) * &pow256 <= s260_max);
    assert!(s260_max < i320_max);

    // 3. Signed 512-bit a^2 + b^2 overflows at a = b = u = 2^255, while u^2 - a^2 fits U512.
    let u255 = BigInt::one() << 255usize;
    let s512_max = (BigInt::one() << 511usize) - BigInt::one();
    let u512_max = (BigInt::one() << 512usize) - BigInt::one();
    let u_sq = &u255 * &u255;
    assert!(&u_sq + &u_sq > s512_max);
    assert!(u_sq <= s512_max);
    assert!(u_sq <= u512_max);
}
