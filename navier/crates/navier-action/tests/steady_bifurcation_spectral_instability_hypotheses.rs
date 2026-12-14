//! Exact Rust witnesses and counterexamples for 3D steady bifurcations, certified spectral
//! instability, PLU determinant-sign homotopy, nonlinear Lyapunov escape, Grenier order-2
//! resonance, split-`l^1` harmonic-mixing column obstruction `1450 / 2013`, asymmetric Schur test,
//! and deterministic Freivalds failure, including live `check_radii_polynomial_contraction`
//! scalar radii-polynomial replay of three fixed Taylor-Green tuples (with upstream bounds assumed).

use navier_arith::hom_poly::{HomStatus, check_radii_polynomial_contraction};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Guarded alternating-series Machin `atan(1 / q)` rational bracket requiring `even_len % 2 == 0`.
/// Rejects odd lengths cleanly so the lower/upper alternating signs are always invariant.
fn guarded_atan_reciprocal_bracket(
    q: i64,
    even_len: usize,
) -> Result<(BigRational, BigRational), &'static str> {
    if q < 2 {
        return Err("q must be >= 2");
    }
    if even_len == 0 || !even_len.is_multiple_of(2) {
        return Err("even_len must be a positive even integer");
    }
    let q_big = BigInt::from(q);
    let q2 = &q_big * &q_big;
    let mut pow_q = q_big.clone();
    let mut partial = BigRational::zero();
    for k in 0..even_len {
        let term = BigRational::new(BigInt::one(), BigInt::from((2 * k + 1) as i64) * &pow_q);
        if k % 2 == 0 {
            partial += term;
        } else {
            partial -= term;
        }
        pow_q *= &q2;
    }
    // After an even number of terms, the next omitted term (+ 1 / ((2*even_len + 1) * q^(2*even_len+1)))
    // is strictly positive, so `partial < atan(1/q) < partial + next_term`.
    let next_term = BigRational::new(
        BigInt::one(),
        BigInt::from((2 * even_len + 1) as i64) * &pow_q,
    );
    let hi = &partial + &next_term;
    Ok((partial, hi))
}

#[test]
fn h1_live_radii_polynomial_taylor_green_certs_leray_l1_and_stokes_obstruction() {
    // 1. Live Aeneas-refined `check_radii_polynomial_contraction` scalar replay at
    //    `grid_shift = 40` on three Taylor-Green steady-state fixture tuples (replaying only
    //    the scalar radii-polynomial inequalities, not the upstream PDE residual bounds).
    let g = 40u32;
    let z2 = 3_u128 << 38; // 3/4 * 2^40

    // (a) R = 15 (nu = 1/15, 152 modes, cube radius 4):
    //     Y = 79864 / 2^40, Z1 = 1030766098362 / 2^40, Z2 = 3/4, r = 2^(-19) = 2^21 / 2^40.
    assert_eq!(
        check_radii_polynomial_contraction(79_864, 1_030_766_098_362, z2, 1_u128 << 21, g),
        HomStatus::Ok
    );
    // Tampering Z1 past invariance margin fails cleanly.
    assert_eq!(
        check_radii_polynomial_contraction(79_864, 1_u128 << 40, z2, 1_u128 << 21, g),
        HomStatus::BracketFailed
    );
    // Strict contraction boundary: on grid 2^-2, (y, z1, z2, r) = (0, 2, 4, 1) satisfies
    // invariance (0 + (1/2)*(1/4) + 1*(1/16) = 3/16 <= 1/4) while hitting Z1 + 2*Z2*r = 1,
    // exercising the strict contraction check independently of invariance.
    assert_eq!(
        check_radii_polynomial_contraction(0, 2, 4, 1, 2),
        HomStatus::BracketFailed
    );

    // (b) Small radius-3 witness (80 modes):
    //     Y = 109003 / 2^36 = (109003 << 4) / 2^40,
    //     Z1 = 425419853109 / 2^39 = (425419853109 << 1) / 2^40,
    //     Z2 = 3/4, r = 2^(-17) = 2^23 / 2^40.
    assert_eq!(
        check_radii_polynomial_contraction(
            109_003_u128 << 4,
            425_419_853_109_u128 << 1,
            z2,
            1_u128 << 23,
            g
        ),
        HomStatus::Ok
    );

    // (c) Smaller forcing witness (152 modes):
    //     Y = 3975 / 2^37 = (3975 << 3) / 2^40,
    //     Z1 = 850842269583 / 2^40,
    //     Z2 = 3/4, r = 2^(-22) = 2^18 / 2^40.
    assert_eq!(
        check_radii_polynomial_contraction(3_975_u128 << 3, 850_842_269_583, z2, 1_u128 << 18, g),
        HomStatus::Ok
    );

    // 2. Guarded Machin pi bracket: odd lengths rejected, even length 10 certifies
    //    3.14159265 < pi < 3.14159266.
    assert!(guarded_atan_reciprocal_bracket(5, 0).is_err());
    assert!(guarded_atan_reciprocal_bracket(5, 7).is_err());
    let (a5_lo, a5_hi) = guarded_atan_reciprocal_bracket(5, 10).unwrap();
    let (a239_lo, a239_hi) = guarded_atan_reciprocal_bracket(239, 4).unwrap();
    let pi_lo = rat(16, 1) * &a5_lo - rat(4, 1) * &a239_hi;
    let pi_hi = rat(16, 1) * &a5_hi - rat(4, 1) * &a239_lo;
    assert!(pi_lo > rat(314_159_265, 100_000_000));
    assert!(pi_hi < rat(314_159_266, 100_000_000));

    // 3. Sharp Leray l^1 column norm across all nonzero integer wavevectors in [-4, 4]^3:
    //    every column l^1 norm is strictly below 3/2 (and <= (1 + sqrt 3)/2 < 1.3661).
    let upper = rat(13_661, 10_000);
    for k0 in -4_i64..=4 {
        for k1 in -4_i64..=4 {
            for k2 in -4_i64..=4 {
                let ksq = k0 * k0 + k1 * k1 + k2 * k2;
                if ksq == 0 {
                    continue;
                }
                let col0 = rat(k1 * k1 + k2 * k2 + k0.abs() * (k1.abs() + k2.abs()), ksq);
                assert!(col0 < upper);
                assert!(col0 < rat(3, 2));
            }
        }
    }

    // 4. Pure-Stokes cutoff-independent obstruction: (1/2) * (128/129)^3 < 49/100.
    let obs = rat(1, 2) * rat(128, 129) * rat(128, 129) * rat(128, 129);
    assert!(obs > rat(488, 1000) && obs < rat(489, 1000));
}

#[test]
fn h2_plu_det_homotopy_abc_coercivity_jordan_singularity_and_tail_obstructions() {
    // 1. Concrete 3x3 PLU determinant-sign homotopy:
    //    B = [[4, 1, 0], [1, 5, 1], [0, 1, 6]], exact det(B) = 110 > 0.
    //    Perturbed PLU factorization F = P * L * V with det(F) > 0 and approximate inverse C
    //    verifying ||I - C B||_inf <= 1/4 and ||C||_inf * ||F - B||_inf <= 1/4.
    let mat_mul = |a: &[[BigRational; 3]; 3], b: &[[BigRational; 3]; 3]| -> [[BigRational; 3]; 3] {
        let mut out = std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
        for i in 0..3 {
            for j in 0..3 {
                let mut s = BigRational::zero();
                for k in 0..3 {
                    s += &a[i][k] * &b[k][j];
                }
                out[i][j] = s;
            }
        }
        out
    };
    let inf_norm = |m: &[[BigRational; 3]; 3]| -> BigRational {
        m.iter()
            .map(|row| row.iter().map(|x| x.abs()).sum::<BigRational>())
            .max()
            .unwrap()
    };

    let b = [
        [rat(4, 1), rat(1, 1), rat(0, 1)],
        [rat(1, 1), rat(5, 1), rat(1, 1)],
        [rat(0, 1), rat(1, 1), rat(6, 1)],
    ];
    // Approximate inverse C = exact B^{-1} rounded to 1/1000 precision.
    // Exact B^{-1} = (1/110) * [[29, -6, 1], [-6, 24, -4], [1, -4, 19]].
    let c = [
        [rat(264, 1000), rat(-55, 1000), rat(9, 1000)],
        [rat(-55, 1000), rat(218, 1000), rat(-36, 1000)],
        [rat(9, 1000), rat(-36, 1000), rat(173, 1000)],
    ];
    // Unit lower L and upper V approximating LU of B (P = I):
    // exact L = [[1, 0, 0], [1/4, 1, 0], [0, 4/19, 1]], V = [[4, 1, 0], [0, 19/4, 1], [0, 0, 110/19]].
    let l = [
        [rat(1, 1), rat(0, 1), rat(0, 1)],
        [rat(1, 4), rat(1, 1), rat(0, 1)],
        [rat(0, 1), rat(21, 100), rat(1, 1)],
    ];
    let v = [
        [rat(4, 1), rat(1, 1), rat(0, 1)],
        [rat(0, 1), rat(19, 4), rat(1, 1)],
        [rat(0, 1), rat(0, 1), rat(579, 100)],
    ];
    let f = mat_mul(&l, &v);
    let cb = mat_mul(&c, &b);
    let mut i_minus_cb = std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
    let mut f_minus_b = std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
    for i in 0..3 {
        for j in 0..3 {
            let id = if i == j {
                BigRational::one()
            } else {
                BigRational::zero()
            };
            i_minus_cb[i][j] = id - &cb[i][j];
            f_minus_b[i][j] = &f[i][j] - &b[i][j];
        }
    }
    assert!(inf_norm(&i_minus_cb) <= rat(1, 4));
    assert!(inf_norm(&c) * inf_norm(&f_minus_b) <= rat(1, 4));
    // Product of diagonal entries of V is strictly positive -> det(B) > 0 certified!
    let det_v = &v[0][0] * &v[1][1] * &v[2][2];
    assert!(det_v > BigRational::zero());

    // 2. Traceless 3x3 strain coercivity sharpness at diag(1, 1, -2) and half-ABC bound 3/2 < (49/40)^2.
    //    For symmetric traceless S = [[s00, s01, s02], [s01, s11, s12], [s02, s12, -(s00+s11)]]
    //    and vector v = (v0, v1, v2): (v^T S v)^2 <= (2/3) * ||S||_F^2 * |v|^4,
    //    strictly attained at S = diag(1, 1, -2), v = (0, 0, 1).
    let check_traceless_coercivity = |s: [[BigRational; 3]; 3], v: [BigRational; 3]| {
        assert_eq!(&s[0][0] + &s[1][1] + &s[2][2], BigRational::zero());
        let mut quad = BigRational::zero();
        let mut frob_sq = BigRational::zero();
        for i in 0..3 {
            for j in 0..3 {
                assert_eq!(s[i][j], s[j][i]);
                quad += &v[i] * &s[i][j] * &v[j];
                frob_sq += &s[i][j] * &s[i][j];
            }
        }
        let v_norm_sq = &v[0] * &v[0] + &v[1] * &v[1] + &v[2] * &v[2];
        let lhs = &quad * &quad;
        let rhs = rat(2, 3) * &frob_sq * &v_norm_sq * &v_norm_sq;
        (lhs, rhs)
    };
    let s_att = [
        [rat(1, 1), rat(0, 1), rat(0, 1)],
        [rat(0, 1), rat(1, 1), rat(0, 1)],
        [rat(0, 1), rat(0, 1), rat(-2, 1)],
    ];
    let (att_lhs, att_rhs) = check_traceless_coercivity(s_att, [rat(0, 1), rat(0, 1), rat(1, 1)]);
    assert_eq!(att_lhs, att_rhs);
    assert_eq!(att_lhs, rat(4, 1));
    let s_gen = [
        [rat(2, 3), rat(-1, 2), rat(3, 5)],
        [rat(-1, 2), rat(-1, 4), rat(2, 7)],
        [rat(3, 5), rat(2, 7), rat(-5, 12)],
    ];
    let (gen_lhs, gen_rhs) = check_traceless_coercivity(s_gen, [rat(3, 2), rat(-2, 5), rat(7, 3)]);
    assert!(gen_lhs <= gen_rhs);
    assert!(rat(3, 2) < rat(49, 40) * rat(49, 40));

    // 2b. 2x2 Jordan block bordered eigenpair Jacobian [[0, 1, -1], [0, 0, 0], [1, c1, 0]]
    //     has identically zero determinant for every normalization c1.
    let det3 = |m: &[[BigRational; 3]; 3]| -> BigRational {
        &m[0][0] * (&m[1][1] * &m[2][2] - &m[1][2] * &m[2][1])
            - &m[0][1] * (&m[1][0] * &m[2][2] - &m[1][2] * &m[2][0])
            + &m[0][2] * (&m[1][0] * &m[2][1] - &m[1][1] * &m[2][0])
    };
    for &c1_num in &[-5_i64, -1, 0, 1, 7] {
        let j_bord = [
            [rat(0, 1), rat(1, 1), rat(-1, 1)],
            [rat(0, 1), rat(0, 1), rat(0, 1)],
            [rat(1, 1), rat(c1_num, 3), rat(0, 1)],
        ];
        assert_eq!(det3(&j_bord), BigRational::zero());
    }

    // 3. Equal-ABC Euclidean diagonal-tail obstructions computed directly from
    //    (R * m) / (m^2 + 9 + R / 2) + (R * m) / (m^2 + 5 + R / 2) * (1 - 2 / (m^2 + 5)).
    let equal_abc_tail_ratio = |r_num: i64, m_num: i64| -> BigRational {
        let r = rat(r_num, 1);
        let m = rat(m_num, 1);
        let m2 = &m * &m;
        let rm = &r * &m;
        let half_r = &r / rat(2, 1);
        let term1 = &rm / (&m2 + rat(9, 1) + &half_r);
        let term2 = (&rm / (&m2 + rat(5, 1) + &half_r))
            * (BigRational::one() - rat(2, 1) / (&m2 + rat(5, 1)));
        term1 + term2
    };
    let ratio_15_29 = equal_abc_tail_ratio(15, 29);
    let ratio_20_39 = equal_abc_tail_ratio(20, 39);
    assert_eq!(ratio_15_29, rat(83_855_878, 82_555_641));
    assert_eq!(ratio_20_39, rat(544_479, 537_152));
    assert!(ratio_15_29 > BigRational::one());
    assert!(ratio_20_39 > BigRational::one());
}

#[test]
fn h3_discrete_nonlinear_escape_and_grenier_order2_resonance() {
    // 1. Concrete 2D discrete-time map Phi(x, y) = (2 x +/- (1/4) x^2, (1/2) y + (1/4) x^2):
    //    r = 2, b = 2 < r^2 = 4, M_A = 1, C = 1/2, E_const = 4*1*(1/2)/(4-2) = 1,
    //    eta = 1/2, uniform escape threshold eta / (4 r) = 1/16.
    //    Test both assisting (+1/4 x^2) and opposing (-1/4 x^2) quadratic signs across eps <= 1/16.
    let escape_threshold = rat(1, 16);
    for &quad_sign in &[1_i64, -1_i64] {
        for &pow_neg in &[4_u32, 6, 8, 10] {
            let eps = BigRational::new(BigInt::one(), BigInt::from(1_i64 << pow_neg));
            assert!(eps <= escape_threshold);
            let mut x = eps.clone();
            let mut y = BigRational::zero();
            let mut escaped_step = None;
            for step in 0..32 {
                if x.abs() > escape_threshold || y.abs() > escape_threshold {
                    escaped_step = Some(step);
                    break;
                }
                let x2_quarter = &x * &x * rat(1, 4);
                let next_x = rat(2, 1) * &x + rat(quad_sign, 1) * &x2_quarter;
                let next_y = rat(1, 2) * &y + &x2_quarter;
                x = next_x;
                y = next_y;
            }
            let step = escaped_step.expect("orbit must escape uniform radius 1/16");
            assert!(
                step >= 1,
                "eps = 2^-{pow_neg} starts inside 1/16 and must take >= 1 step to escape"
            );
        }
    }

    // 2. Exact Grenier order-2 dyadic resonance: x_{n+1} = 2 x_n, y_{n+1} = 4 y_n + x_n^2
    //    starting from (2^-N, 0) reaches x_N = 1 and y_N = N / 4 exactly.
    for n_exp in [4_usize, 8, 12, 20] {
        let mut x = BigRational::new(BigInt::one(), BigInt::from(1_i64 << n_exp));
        let mut y = BigRational::zero();
        for _ in 0..n_exp {
            let next_x = rat(2, 1) * &x;
            let next_y = rat(4, 1) * &y + &x * &x;
            x = next_x;
            y = next_y;
        }
        assert_eq!(x, BigRational::one());
        assert_eq!(y, rat(n_exp as i64, 4));
    }
}

#[test]
fn h4_h5_harmonic_mixing_1450_over_2013_asymmetric_schur_and_freivalds() {
    // 1. Exact 16-term harmonic-mixing column sum at p = (2, 0, 0), v = (0, 1, 0), m = 0.
    let mut z1_at_1 = BigRational::zero();
    for s1 in [-1_i64, 1] {
        for s2 in [-1_i64, 1] {
            for s3 in [-1_i64, 1] {
                let k = [2 + s1, s2, s3];
                let ksq = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
                let bs = [-s1, s2, 0];
                let k_dot_b = k[0] * bs[0] + k[1] * bs[1];
                let k_dot_v = k[1];
                let w = [k_dot_v * bs[0], k_dot_b + k_dot_v * bs[1], 0];
                let k_dot_w = k[0] * w[0] + k[1] * w[1];
                let l1_proj: BigRational = (0..3)
                    .map(|j| {
                        (BigRational::from_integer(BigInt::from(w[j])) - rat(k_dot_w * k[j], ksq))
                            .abs()
                    })
                    .sum();
                for _n_sign in [-1_i64, 1] {
                    let mult = rat(ksq + 1, ksq * ksq + 1);
                    z1_at_1 += &l1_proj * rat(1, 16) * &mult;
                }
            }
        }
    }
    assert_eq!(z1_at_1, rat(1450, 2013));

    // 2. Asymmetric Schur test ||E v||_2^2 <= ||E||_inf * ||E||_1 * ||v||_2^2 on a 2x3 matrix.
    let e = [
        [rat(3, 1), rat(-1, 2), rat(2, 1)],
        [rat(-4, 1), rat(5, 1), rat(-1, 1)],
    ];
    let r_max = e
        .iter()
        .map(|row| row.iter().map(|x| x.abs()).sum::<BigRational>())
        .max()
        .unwrap();
    let c_max = (0..3).map(|j| e[0][j].abs() + e[1][j].abs()).max().unwrap();
    let v = [rat(2, 1), rat(-3, 1), rat(5, 1)];
    let ev_sq: BigRational = (0..2)
        .map(|i| {
            let s: BigRational = (0..3).map(|j| &e[i][j] * &v[j]).sum();
            &s * &s
        })
        .sum();
    let v_sq: BigRational = v.iter().map(|x| x * x).sum();
    assert!(ev_sq <= &r_max * &c_max * &v_sq);

    // 3. Deterministic non-spanning Freivalds rank-1 annihilator:
    //    probes p1 = (1, 0, 1), p2 = (0, 1, 1) are both annihilated by w = (1, 1, -1) != 0,
    //    so nonzero rank-1 error E = u w^T passes both probes identically!
    let probes = [[1_i64, 0, 1], [0, 1, 1]];
    let u = [3_i64, -2, 5];
    let w = [1_i64, 1, -1];
    let mut err_mat = [[0_i64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            err_mat[i][j] = u[i] * w[j];
        }
    }
    assert_ne!(err_mat, [[0; 3]; 3]);
    for probe in &probes {
        for row in &err_mat {
            let dot: i64 = (0..3).map(|j| row[j] * probe[j]).sum();
            assert_eq!(dot, 0);
        }
    }
}
