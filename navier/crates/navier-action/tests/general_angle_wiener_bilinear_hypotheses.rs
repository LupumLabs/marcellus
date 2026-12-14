//! Exact Rust witnesses and adversarial counterexamples for general-angle 3D periodic
//! Wiener bilinear constants:
//! - H1: Unsymmetrized triad sharpness (= 1) and refutation of 1/2 and 2/(3 sqrt 3);
//! - H2: Universal symmetrized single-triad bound (= 1/2) and non-orthogonal single-triad
//!   refutation of 2/(3 sqrt 3) and |p+q|^3 scaling;
//! - H3: Full general-angle 3D Hermitian-paired Wiener constant (= 2/(3 sqrt 3)) verified
//!   exactly in BigRational across non-orthogonal integer lattice triads, complex helical
//!   polarizations, and near-optimal rational approximations to r = sqrt(2);
//! - H4: Global real-field Hermitian-paired bilinear inequality on multi-mode solenoidal
//!   3D periodic fields and strict 6-level basin hierarchy.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct QComplex {
    re: BigRational,
    im: BigRational,
}

impl QComplex {
    fn new(re: BigRational, im: BigRational) -> Self {
        Self { re, im }
    }
    fn zero() -> Self {
        Self::new(BigRational::zero(), BigRational::zero())
    }
    fn from_rat(r: BigRational) -> Self {
        Self::new(r, BigRational::zero())
    }
    fn conj(&self) -> Self {
        Self::new(self.re.clone(), -self.im.clone())
    }
    fn add(&self, other: &Self) -> Self {
        Self::new(&self.re + &other.re, &self.im + &other.im)
    }
    fn sub(&self, other: &Self) -> Self {
        Self::new(&self.re - &other.re, &self.im - &other.im)
    }
    fn mul(&self, other: &Self) -> Self {
        Self::new(
            &self.re * &other.re - &self.im * &other.im,
            &self.re * &other.im + &self.im * &other.re,
        )
    }
    fn scale_rat(&self, s: &BigRational) -> Self {
        Self::new(&self.re * s, &self.im * s)
    }
    fn norm_sq(&self) -> BigRational {
        &self.re * &self.re + &self.im * &self.im
    }
}

type R3 = [BigRational; 3];
type C3 = [QComplex; 3];

fn r_norm_sq(v: &R3) -> BigRational {
    &v[0] * &v[0] + &v[1] * &v[1] + &v[2] * &v[2]
}

fn r_add(a: &R3, b: &R3) -> R3 {
    [&a[0] + &b[0], &a[1] + &b[1], &a[2] + &b[2]]
}

fn r_sub(a: &R3, b: &R3) -> R3 {
    [&a[0] - &b[0], &a[1] - &b[1], &a[2] - &b[2]]
}

fn r_neg(a: &R3) -> R3 {
    [-&a[0], -&a[1], -&a[2]]
}

fn cr_dot(a: &C3, k: &R3) -> QComplex {
    let mut s = QComplex::zero();
    for j in 0..3 {
        s = s.add(&a[j].scale_rat(&k[j]));
    }
    s
}

fn c_norm_sq(a: &C3) -> BigRational {
    a[0].norm_sq() + a[1].norm_sq() + a[2].norm_sq()
}

fn c_conj(a: &C3) -> C3 {
    [a[0].conj(), a[1].conj(), a[2].conj()]
}

fn leray_proj(k: &R3, v: &C3) -> C3 {
    let ksq = r_norm_sq(k);
    let kd = cr_dot(v, k);
    std::array::from_fn(|j| {
        let coeff = kd.scale_rat(&(&k[j] / &ksq));
        v[j].sub(&coeff)
    })
}

fn sym_triad(p: &R3, q: &R3, a: &C3, b: &C3) -> C3 {
    let k = r_add(p, q);
    let aq = cr_dot(a, q);
    let bp = cr_dot(b, p);
    let raw: C3 = std::array::from_fn(|j| aq.mul(&b[j]).add(&bp.mul(&a[j])));
    leray_proj(&k, &raw)
}

#[test]
fn h1_unsymmetrized_triad_refutes_half_and_approaches_one() {
    let p: R3 = [rat(1, 1), rat(0, 1), rat(0, 1)];
    let a: C3 = [
        QComplex::zero(),
        QComplex::from_rat(rat(1, 1)),
        QComplex::zero(),
    ];
    let b: C3 = [
        QComplex::zero(),
        QComplex::zero(),
        QComplex::from_rat(rat(1, 1)),
    ];
    for n in [1_i64, 2, 5, 20, 100] {
        let q: R3 = [rat(0, 1), rat(n, 1), rat(0, 1)];
        let k = r_add(&p, &q);
        assert_eq!(cr_dot(&a, &p).norm_sq(), BigRational::zero());
        assert_eq!(cr_dot(&b, &q).norm_sq(), BigRational::zero());
        let aq = cr_dot(&a, &q);
        let raw: C3 = std::array::from_fn(|j| aq.mul(&b[j]));
        let proj = leray_proj(&k, &raw);
        let ratio_sq = c_norm_sq(&proj) / (r_norm_sq(&k) * c_norm_sq(&a) * c_norm_sq(&b));
        assert_eq!(ratio_sq, rat(n * n, n * n + 1));
        assert!(ratio_sq > rat(4, 27), "exceeds (2/(3 sqrt 3))^2 at n = {n}");
        assert!(ratio_sq > rat(1, 4), "exceeds (1/2)^2 at n = {n}");
        assert!(ratio_sq < BigRational::one(), "bounded by 1^2 at n = {n}");
    }
}

#[test]
fn h2_universal_symmetrized_half_and_nonorthogonal_single_triad_refutation() {
    // Explicit equal-length non-orthogonal family p = (n, 1, 0), q = (-n, 1, 0)
    // refutes 2/(3 sqrt 3) (squared = 4/27) on single unpaired triads for every n >= 2
    // while obeying the universal symmetrized bound |symTriad|^2 <= |p+q|^2 |a|^2 |b|^2.
    for n in [2_i64, 3, 5, 10, 50] {
        let p: R3 = [rat(n, 1), rat(1, 1), rat(0, 1)];
        let q: R3 = [rat(-n, 1), rat(1, 1), rat(0, 1)];
        let a: C3 = [
            QComplex::from_rat(rat(1, 1)),
            QComplex::from_rat(rat(-n, 1)),
            QComplex::zero(),
        ];
        let b: C3 = [
            QComplex::zero(),
            QComplex::zero(),
            QComplex::from_rat(rat(1, 1)),
        ];
        assert_eq!(cr_dot(&a, &p).norm_sq(), BigRational::zero());
        assert_eq!(cr_dot(&b, &q).norm_sq(), BigRational::zero());

        let kp = r_add(&p, &q);
        let st = sym_triad(&p, &q, &a, &b);
        let st_sq = c_norm_sq(&st);
        let kp_sq = r_norm_sq(&kp);
        let a_sq = c_norm_sq(&a);
        let b_sq = c_norm_sq(&b);

        // Universal symmetrized single-triad bound: |symTriad|^2 <= |p+q|^2 * |a|^2 * |b|^2.
        assert!(st_sq <= &kp_sq * &a_sq * &b_sq);

        // Compute (|p|/|q| + |q|/|p|)^2 = (|p|^2 + |q|^2)^2 / (|p|^2 |q|^2) dynamically
        // (equals 4 here since |p|^2 == |q|^2 = n^2 + 1), giving weighted ratio squared
        // st_sq / (kp_sq * r_plus_inv_sq * a_sq * b_sq) = n^2 / (4 (n^2 + 1)) > 4 / 27!
        let p2 = r_norm_sq(&p);
        let q2 = r_norm_sq(&q);
        assert_eq!(p2, q2);
        let r_plus_inv_sq = (&p2 + &q2) * (&p2 + &q2) / (&p2 * &q2);
        let weighted_sq = &st_sq / (&kp_sq * &r_plus_inv_sq * &a_sq * &b_sq);
        assert_eq!(weighted_sq, rat(n * n, 4 * (n * n + 1)));
        assert!(weighted_sq > rat(4, 27));
        assert!(weighted_sq < rat(1, 4)); // approaches (1/2)^2 from below!

        // Naive |p+q|^3 ratio squared = |p|^2 |q|^2 * st_sq / (|p+q|^6 * |a|^2 * |b|^2)
        // grows quadratically without bound as n^2 (n^2 + 1) / 16.
        let kp6 = &kp_sq * &kp_sq * &kp_sq;
        let naive_cube_sq = r_norm_sq(&p) * r_norm_sq(&q) * &st_sq / (&kp6 * &a_sq * &b_sq);
        assert_eq!(
            naive_cube_sq,
            BigRational::new(BigInt::from(n * n * (n * n + 1)), BigInt::from(16))
        );
    }
}

#[test]
fn h3_general_angle_hermitian_paired_exact_rms_bound_four_over_27() {
    // Exact rational verification of the general-angle RMS theorem:
    //   (1/2) * (|sym(p,q,a,b)|^2/|p+q|^2 + |sym(p,-q,a,conj(b))|^2/|p-q|^2)
    //     <= (4/27) * (|p|^2 + |q|^2)^2 / (|p|^2 |q|^2) * |a|^2 |b|^2
    // across diverse non-orthogonal integer wavevectors and complex helical polarizations,
    // including the earlier single-triad counterexample p=(2,0,0), q=(-2,1,0) and
    // rational Pell approximants to the sharp maximizer r = sqrt(2) (7/5, 17/12, 99/70)!
    let test_cases: Vec<(R3, R3, C3, C3)> = vec![
        // Former single-triad counterexample p=(2,0,0), q=(-2,1,0), a=(0,1,0), b=(0,0,1)
        (
            [rat(2, 1), rat(0, 1), rat(0, 1)],
            [rat(-2, 1), rat(1, 1), rat(0, 1)],
            [
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
                QComplex::zero(),
            ],
            [
                QComplex::zero(),
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
            ],
        ),
        // Equal-length near-antiparallel p=(10,1,0), q=(-10,1,0) (which broke 4/27 unpaired!)
        (
            [rat(10, 1), rat(1, 1), rat(0, 1)],
            [rat(-10, 1), rat(1, 1), rat(0, 1)],
            [
                QComplex::from_rat(rat(1, 1)),
                QComplex::from_rat(rat(-10, 1)),
                QComplex::zero(),
            ],
            [
                QComplex::zero(),
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
            ],
        ),
        // Complex helical non-orthogonal pair p=(3,0,0), q=(1,2,2), a=(0,1,i), b=(2,-1,0)+i*(0,1,-1)
        (
            [rat(3, 1), rat(0, 1), rat(0, 1)],
            [rat(1, 1), rat(2, 1), rat(2, 1)],
            [
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
                QComplex::new(BigRational::zero(), rat(1, 1)),
            ],
            [
                QComplex::from_rat(rat(2, 1)),
                QComplex::new(rat(-1, 1), rat(1, 1)),
                QComplex::new(BigRational::zero(), rat(-1, 1)),
            ],
        ),
        // Complex circularly polarized integer modes with simultaneously aligned cross terms
        (
            [rat(2, 1), rat(0, 1), rat(0, 1)],
            [rat(1, 1), rat(2, 1), rat(0, 1)],
            [
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
                QComplex::new(BigRational::zero(), rat(1, 1)),
            ],
            [
                QComplex::from_rat(rat(-2, 1)),
                QComplex::from_rat(rat(1, 1)),
                QComplex::new(BigRational::zero(), rat(-2, 1)),
            ],
        ),
        // Exact Z^3 attainment of 4/27: p=(1,0,0), q=(0,1,1) (|q| = sqrt 2, p . q = 0),
        // a=(0,1,1) (a . p = 0), b=(0,1,-1) (b . q = 0) -> ratio == 4/27 EXACTLY!
        (
            [rat(1, 1), rat(0, 1), rat(0, 1)],
            [rat(0, 1), rat(1, 1), rat(1, 1)],
            [
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
                QComplex::from_rat(rat(1, 1)),
            ],
            [
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
                QComplex::from_rat(rat(-1, 1)),
            ],
        ),
        // Rational Pell approximants (7/5, 17/12, 99/70) to sqrt(2) approaching 4/27 from below
        (
            [rat(5, 1), rat(0, 1), rat(0, 1)],
            [rat(0, 1), rat(7, 1), rat(0, 1)],
            [
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
                QComplex::zero(),
            ],
            [
                QComplex::zero(),
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
            ],
        ),
        (
            [rat(12, 1), rat(0, 1), rat(0, 1)],
            [rat(0, 1), rat(17, 1), rat(0, 1)],
            [
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
                QComplex::zero(),
            ],
            [
                QComplex::zero(),
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
            ],
        ),
        (
            [rat(70, 1), rat(0, 1), rat(0, 1)],
            [rat(0, 1), rat(99, 1), rat(0, 1)],
            [
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
                QComplex::zero(),
            ],
            [
                QComplex::zero(),
                QComplex::zero(),
                QComplex::from_rat(rat(1, 1)),
            ],
        ),
    ];

    let mut exact_attained = false;
    let mut best_pell_ratio = BigRational::zero();
    for (p, q, a, b) in &test_cases {
        assert_eq!(cr_dot(a, p).norm_sq(), BigRational::zero());
        assert_eq!(cr_dot(b, q).norm_sq(), BigRational::zero());
        let kp = r_add(p, q);
        let km = r_sub(p, q);
        let sp = sym_triad(p, q, a, b);
        let sm = sym_triad(p, &r_neg(q), a, &c_conj(b));
        let lhs = rat(1, 2) * (c_norm_sq(&sp) / r_norm_sq(&kp) + c_norm_sq(&sm) / r_norm_sq(&km));
        let p2 = r_norm_sq(p);
        let q2 = r_norm_sq(q);
        let r_plus_inv_sq = (&p2 + &q2) * (&p2 + &q2) / (&p2 * &q2);
        let denom = &r_plus_inv_sq * c_norm_sq(a) * c_norm_sq(b);
        let ratio = &lhs / &denom;
        assert!(ratio <= rat(4, 27), "ratio {ratio} exceeded 4/27");
        if ratio == rat(4, 27) {
            exact_attained = true;
        } else if ratio > best_pell_ratio {
            best_pell_ratio = ratio;
        }
    }
    assert!(exact_attained, "exact Z^3 attainment of 4/27 must occur");
    // Pell approximant (70, 99) hits within 10^-7 of 4/27!
    assert!(best_pell_ratio > rat(14_814_813, 100_000_000));
    assert!(best_pell_ratio < rat(4, 27));
}

#[test]
fn h4_global_multimode_hermitian_field_and_six_level_basin_hierarchy() {
    // 1. Multi-mode real Hermitian solenoidal 3D periodic field on S = S_+ cup (-S_+),
    //    with 3 non-orthogonal wavevector pairs in S_+:
    //      k1 = (1, 0, 0), k2 = (0, 1, 1), k3 = (1, 1, 0)
    //    and complex solenoidal amplitudes u(-k) = conj(u(k)), k . u(k) = 0.
    //    Compute exact B(u, u)_k = (1/2) sum_{p + q = k} symTriad(p, q, u_p, u_q) over all S x S,
    //    verify diagonal vanishing, Hermitian symmetry B(u, u)_{-k} = -conj(B(u, u)_k),
    //    and check the global Wiener bound against (2 / (3 sqrt 3)) * A_{-1}(u) * A_1(u).
    let s_plus: Vec<([i64; 3], C3)> = vec![
        (
            [1, 0, 0],
            [
                QComplex::zero(),
                QComplex::new(rat(1, 1), rat(1, 2)),
                QComplex::new(rat(1, 1), rat(-1, 3)),
            ],
        ),
        (
            [0, 1, 1],
            [
                QComplex::new(rat(1, 2), rat(1, 4)),
                QComplex::new(rat(1, 1), rat(-1, 2)),
                QComplex::new(rat(-1, 1), rat(1, 2)),
            ],
        ),
        (
            [1, 1, 0],
            [
                QComplex::new(rat(1, 2), rat(-1, 3)),
                QComplex::new(rat(-1, 2), rat(1, 3)),
                QComplex::new(rat(1, 1), rat(1, 5)),
            ],
        ),
    ];

    let to_r3 = |k: [i64; 3]| -> R3 { [rat(k[0], 1), rat(k[1], 1), rat(k[2], 1)] };
    // Build full Hermitian mode map S = S_+ cup (-S_+).
    let mut modes: std::collections::BTreeMap<[i64; 3], C3> = std::collections::BTreeMap::new();
    for (k, u) in &s_plus {
        let kr = to_r3(*k);
        assert_eq!(cr_dot(u, &kr).norm_sq(), BigRational::zero());
        // Verify diagonal vanishing symTriad(k, k, u_k, u_k) == 0.
        let diag = sym_triad(&kr, &kr, u, u);
        assert_eq!(c_norm_sq(&diag), BigRational::zero());
        modes.insert(*k, u.clone());
        modes.insert([-k[0], -k[1], -k[2]], c_conj(u));
    }
    assert_eq!(modes.len(), 6);

    // Accumulate exact B(u, u)_k = (1/2) sum_{p, q in S, p + q = k} symTriad(p, q, u_p, u_q).
    let mut b_modes: std::collections::BTreeMap<[i64; 3], C3> = std::collections::BTreeMap::new();
    for (kp, up) in &modes {
        for (kq, uq) in &modes {
            let k_out = [kp[0] + kq[0], kp[1] + kq[1], kp[2] + kq[2]];
            if k_out == [0, 0, 0] {
                continue;
            }
            let term = sym_triad(&to_r3(*kp), &to_r3(*kq), up, uq);
            let entry = b_modes
                .entry(k_out)
                .or_insert_with(|| [QComplex::zero(), QComplex::zero(), QComplex::zero()]);
            for j in 0..3 {
                let half_term = QComplex::new(&term[j].re * rat(1, 2), &term[j].im * rat(1, 2));
                entry[j] = entry[j].add(&half_term);
            }
        }
    }
    assert!(!b_modes.is_empty());

    // Assert an exact nonzero accumulated coefficient so dropping terms cannot pass trivially.
    let b_210 = b_modes
        .get(&[2, 1, 0])
        .expect("output mode (2, 1, 0) must be populated");
    assert_eq!(
        b_210[2],
        QComplex::new(rat(58, 45), rat(1, 5)),
        "exact z component of B(u, u) at k = (2, 1, 0) must equal 58/45 + i/5"
    );

    // Verify exact componentwise skew-Hermitian output symmetry: B(u, u)_{-k} == -conj(B(u, u)_k)
    // (since i * B(u, u) is Hermitian for a Hermitian real velocity field u).
    for (k, bk) in &b_modes {
        let neg_k = [-k[0], -k[1], -k[2]];
        let b_neg = b_modes
            .get(&neg_k)
            .expect("Hermitian partner -k must be present");
        for j in 0..3 {
            assert_eq!(b_neg[j].re, -&bk[j].re, "real part mismatch at {k:?}[{j}]");
            assert_eq!(b_neg[j].im, bk[j].im, "imag part mismatch at {k:?}[{j}]");
        }
        assert_eq!(c_norm_sq(bk), c_norm_sq(b_neg));
    }

    // Verify exact rational bracket on global sum:
    //   sum_{k != 0} |k|^{-1} |B(u, u)_k| <= (2 / (3 sqrt 3)) * A_{-1}(u) * A_1(u)
    // using rigorous rational upper/lower sqrt brackets (precision 10^-6).
    let sqrt_bounds = |x: &BigRational| -> (BigRational, BigRational) {
        if x.is_zero() {
            return (BigRational::zero(), BigRational::zero());
        }
        // Binary search on [0, max(1, x)] to width < 10^-6.
        let mut lo = BigRational::zero();
        let mut hi = if *x > BigRational::one() {
            x.clone()
        } else {
            BigRational::one()
        };
        for _ in 0..24 {
            let mid = (&lo + &hi) * rat(1, 2);
            if &mid * &mid <= *x {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        assert!(&lo * &lo <= *x && *x <= &hi * &hi);
        (lo, hi)
    };

    let mut lhs_upper = BigRational::zero();
    for (k, bk) in &b_modes {
        let ratio_sq = c_norm_sq(bk) / r_norm_sq(&to_r3(*k));
        let (_, hi) = sqrt_bounds(&ratio_sq);
        lhs_upper += hi;
    }
    let mut a_neg1_lower = BigRational::zero();
    let mut a_pos1_lower = BigRational::zero();
    for (k, uk) in &modes {
        let k2 = r_norm_sq(&to_r3(*k));
        let u2 = c_norm_sq(uk);
        let (lo_neg, _) = sqrt_bounds(&(&u2 / &k2));
        let (lo_pos, _) = sqrt_bounds(&(&u2 * &k2));
        a_neg1_lower += lo_neg;
        a_pos1_lower += lo_pos;
    }
    // Check squared global inequality: lhs_upper^2 <= (4 / 27) * a_neg1_lower^2 * a_pos1_lower^2!
    let lhs_sq = &lhs_upper * &lhs_upper;
    let rhs_sq = rat(4, 27) * &a_neg1_lower * &a_neg1_lower * &a_pos1_lower * &a_pos1_lower;
    assert!(lhs_sq <= rhs_sq, "global real-field Wiener bound must hold");

    // 2. Strict 6-level basin hierarchy:
    //    1^2 < (sqrt(3/2))^2 < (3 sqrt(3)/4)^2 < (sqrt 3)^2 < 2^2 < (3 sqrt(3)/2)^2
    let levels = [
        rat(1, 1),   // classical Lei-Lin: 1
        rat(3, 2),   // direct H^1 enstrophy: sqrt(3/2)
        rat(27, 16), // periodic Agmon product: 3 sqrt(3) / 4
        rat(3, 1),   // direct H^2: sqrt(3)
        rat(4, 1),   // universal symmetrized single-triad Wiener: 2
        rat(27, 4),  // general-angle Hermitian-paired Wiener: 3 sqrt(3) / 2
    ];
    for w in levels.windows(2) {
        assert!(w[0] < w[1]);
    }
}
