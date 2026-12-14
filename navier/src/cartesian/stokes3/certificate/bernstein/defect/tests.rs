#![allow(
    clippy::needless_range_loop,
    reason = "index loops mirror the formulas"
)]

use super::super::super::tests::{big, problem, r};
use super::super::{
    BERNSTEIN_DEGREE, BERNSTEIN_SCHEMA, BernsteinBounds, BernsteinReferenceData, ControlScale,
    PhysicalSupport, initial,
};
use super::kernel::{
    BINOMIAL6, BINOMIAL12, CONTROLS, EMPTY, Frame, SLOTS, TERMS, Wide, Workspace, abs64, abs128,
    convolve, derivative, elevation,
};
use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;
use std::num::NonZeroU64;

type Q = CertificateRational;

const RADIUS: u32 = 7;

/// `Wide` as `i128`; the test values fit.
fn narrow(value: Wide) -> i128 {
    let limbs = value.magnitude();
    assert!(limbs[2] == 0 && limbs[3] == 0 && limbs[1] >> 63 == 0);
    let magnitude = (i128::from(limbs[1]) << 64) | i128::from(limbs[0]);
    if value.is_negative() {
        -magnitude
    } else {
        magnitude
    }
}

/// `C(12, j)` times the degree-12 coefficients of `(sum a_i B_i)(sum b_k B_k)`,
/// through the kernel's [`convolve`].
fn product(a: &[i64; CONTROLS], b: &[i64; CONTROLS]) -> [Wide; TERMS] {
    let mut d = [0_i128; CONTROLS];
    let mut y = [0_i128; 3 * CONTROLS];
    for k in 0..CONTROLS {
        d[k] = BINOMIAL6[k] * i128::from(a[k]);
        y[3 * k] = BINOMIAL6[k] * i128::from(b[k]);
    }
    let (mut positive, mut negative) = ([[0_u64; 4]; SLOTS], [[0_u64; 4]; SLOTS]);
    convolve(&d, &y, 0, &mut positive, &mut negative);
    std::array::from_fn(|j| Wide::difference(positive[3 * j], negative[3 * j]))
}

/// `w^n B_k^n(u/w) = C(n, k) u^k (w - u)^(n - k)`, without the binomial.
fn power(u: i128, w: i128, k: usize, n: usize) -> i128 {
    u.pow(k as u32) * (w - u).pow((n - k) as u32)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    /// `w^12 (p q)(u/w) = (w^6 p(u/w)) (w^6 q(u/w))`, exactly: the product
    /// coefficients evaluate to the product of evaluations.
    #[test]
    fn product_coefficients_evaluate_to_the_product(
        a in proptest::array::uniform7(-(1_i64 << 20)..(1 << 20)),
        b in proptest::array::uniform7(-(1_i64 << 20)..(1 << 20)),
        w in 1_i128..=64,
        fraction in 0.0_f64..=1.0,
    ) {
        let u = (fraction * w as f64).floor() as i128;
        let z = product(&a, &b);
        let mut left = 0_i128;
        for (j, coefficient) in z.iter().enumerate() {
            left += narrow(*coefficient) * power(u, w, j, 12);
        }
        let evaluate = |c: &[i64; CONTROLS]| -> i128 {
            (0..CONTROLS).map(|k| BINOMIAL6[k] * i128::from(c[k]) * power(u, w, k, 6)).sum()
        };
        prop_assert_eq!(left, evaluate(&a) * evaluate(&b));
    }

    /// Elevation keeps the polynomial; the derivative coefficients evaluate
    /// to `p'/6`, checked against the monomial derivative.
    #[test]
    fn elevation_and_derivative_evaluate_exactly(
        m in proptest::array::uniform7(-(1_i128 << 30)..(1 << 30)),
        w in 1_i128..=64,
        fraction in 0.0_f64..=1.0,
    ) {
        let u = (fraction * w as f64).floor() as i128;
        let (e, t) = (elevation(&m), derivative(&m));
        let at = |c: &[i128], n: usize| -> i128 {
            (0..c.len()).map(|j| c[j] * power(u, w, j, n)).sum()
        };
        let p: i128 = (0..CONTROLS).map(|k| BINOMIAL6[k] * m[k] * power(u, w, k, 6)).sum();
        prop_assert_eq!(at(&e, 12), w.pow(6) * p);
        // Monomial coefficients of p(s) = sum_k C(6, k) m_k s^k (1 - s)^(6 - k).
        let mut monomial = [0_i128; 7];
        for k in 0..CONTROLS {
            for i in 0..=(6 - k) {
                let sign = if i % 2 == 0 { 1 } else { -1 };
                monomial[k + i] += BINOMIAL6[k] * m[k] * binomial(6 - k, i) * sign;
            }
        }
        // w^5 p'(u/w) = sum_n n a_n u^(n - 1) w^(6 - n).
        let slope: i128 = (1..7).map(|n| n as i128 * monomial[n] * u.pow(n as u32 - 1) * w.pow(6 - n as u32)).sum();
        prop_assert_eq!(6 * at(&t, 12), w.pow(7) * slope);
    }

    /// `||sum_k B_k(s) r_k||_2 <= max_k ||r_k||_2` at sampled `s`, squared and
    /// scaled by `w^24`.
    #[test]
    fn the_convexity_bound_dominates_samples(
        seed in proptest::collection::vec(-(1_i128 << 10)..(1 << 10), 3 * TERMS),
        w in 1_i128..=16,
        fraction in 0.0_f64..=1.0,
    ) {
        let u = (fraction * w as f64).floor() as i128;
        let mut value = [0_i128; 3];
        let mut largest = 0_i128;
        for k in 0..TERMS {
            let basis = BINOMIAL12[k] * power(u, w, k, 12);
            let mut square = 0;
            for a in 0..3 {
                value[a] += basis * seed[3 * k + a];
                square += seed[3 * k + a].pow(2);
            }
            largest = largest.max(square);
        }
        let sample: i128 = value.iter().map(|x| x * x).sum();
        prop_assert!(sample <= largest * w.pow(24));
    }
}

fn binomial(n: usize, k: usize) -> i128 {
    (0..k).fold(1, |acc, i| acc * (n - i) as i128 / (i + 1) as i128)
}

#[test]
fn the_product_of_extreme_controls_is_exact() {
    // sum_(i + k = j) C(6, i) C(6, k) M^2 = C(12, j) M^2 by Vandermonde.
    for m in [i64::MAX, i64::MIN] {
        let z = product(&[m; CONTROLS], &[m; CONTROLS]);
        for (j, coefficient) in z.iter().enumerate() {
            let expected = BigInt::from(BINOMIAL12[j]) * BigInt::from(m) * BigInt::from(m);
            let limbs = coefficient.magnitude();
            let mut got = BigInt::from(0);
            for limb in limbs.iter().rev() {
                got = (got << 64) + BigInt::from(*limb);
            }
            assert!(!coefficient.is_negative());
            assert_eq!(got, expected, "j = {j}");
        }
    }
}

/// `Wide` as a signed `BigInt`.
fn signed(value: Wide) -> BigInt {
    let mut magnitude = BigInt::from(0);
    for limb in value.magnitude().iter().rev() {
        magnitude = (magnitude << 64) + BigInt::from(*limb);
    }
    if value.is_negative() {
        -magnitude
    } else {
        magnitude
    }
}

#[test]
fn signs_are_exact_at_the_word_boundaries() {
    for x in [i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX] {
        assert_eq!(abs64(x), x.unsigned_abs());
    }
    for x in [i128::MIN, i128::MIN + 1, -1, 0, 1, i128::MAX] {
        assert_eq!(abs128(x), x.unsigned_abs());
        let wide = Wide::from_i128(x);
        assert_eq!(signed(wide.negate()), -BigInt::from(x));
        assert_eq!(wide.negate().negate(), wide);
        for f in [i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX] {
            assert_eq!(
                signed(wide.times(f)),
                BigInt::from(x) * BigInt::from(f),
                "{x} {f}"
            );
        }
    }
    // i128::MIN times i128::MIN, i128::MAX and -1, split by sign.
    let mut d = [0_i128; CONTROLS];
    d[0] = i128::MIN;
    let mut y = [0_i128; 3 * CONTROLS];
    y[..3].copy_from_slice(&[i128::MIN, i128::MAX, -1]);
    let (mut positive, mut negative) = ([[0_u64; 4]; SLOTS], [[0_u64; 4]; SLOTS]);
    convolve(&d, &y, 0, &mut positive, &mut negative);
    for a in 0..3 {
        assert_eq!(
            signed(Wide::difference(positive[a], negative[a])),
            BigInt::from(i128::MIN) * BigInt::from(y[a])
        );
    }
    assert_eq!(negative[0], [0; 4]);
    assert_eq!(positive[1], [0; 4]);
}

/// Two rows `p = (1, 0, 0)`, `q = (0, 1, 0)` with unit waves and constant
/// controls `b_p = (0, 2, 3)`, `b_q = (5, 0, 7)`.
fn two_modes() -> (Frame, Workspace) {
    let frame = Frame::new(&[[1, 0, 0], [0, 1, 0]], [1, 1, 1], 8).unwrap();
    let mut work = Workspace::new(&frame);
    let rows = [[0, 2, 3], [5, 0, 7]];
    let controls: Vec<[i64; 3]> = (0..CONTROLS).flat_map(|_| rows).collect();
    super::kernel::cell(&frame, &controls, &[[0; 3]; 2], &mut work).unwrap();
    (frame, work)
}

#[test]
fn the_two_mode_convolution_matches_the_hand_computation() {
    let (frame, work) = two_modes();
    // Outputs p, q, p + q, p - q; 2p and 2q are parallel pairs.
    let mut outputs = frame.outputs().to_vec();
    outputs.sort_unstable();
    assert_eq!(outputs, vec![[0, 1, 0], [1, -1, 0], [1, 0, 0], [1, 1, 0]]);
    assert_eq!(frame.pair_count(), 4);
    // p + q: (n_q . b_p) b_q + (n_p . b_q) b_p = 2 b_q + 5 b_p = (10, 10, 29),
    // and |n|^2 Pi z = 2 z - n (n . z) = (0, 0, 58).
    // p - q: (n_-q . b_p) b_-q + (n_p . b_-q) b_p = 2 b_q - 5 b_p = (10, -10, -1),
    // and 2 z - n (n . z) = (0, 0, -2).
    let expected = [([1, 1, 0], [0, 0, 58]), ([1, -1, 0], [0, 0, -2])];
    for (l, vector) in expected {
        let o = frame.index().get(&l).unwrap();
        assert_eq!(frame.output_rows()[o], EMPTY);
        for j in 0..TERMS {
            for a in 0..3 {
                let slot = work.convection()[o * SLOTS + 3 * j + a];
                assert_eq!(narrow(slot), BINOMIAL12[j] * vector[a], "{l:?} j {j} a {a}");
                assert_eq!(work.linear()[o * SLOTS + 3 * j + a], [0, 0]);
            }
        }
    }
    // The support rows carry no convection and, constant with U = 0,
    // T = 0 and E = C(12, j) m.
    for (row, (l, m)) in [([1, 0, 0], [0, 2, 3]), ([0, 1, 0], [5, 0, 7])]
        .into_iter()
        .enumerate()
    {
        let o = frame.index().get(&l).unwrap();
        assert_eq!(frame.output_rows()[o] as usize, row);
        for j in 0..TERMS {
            for a in 0..3 {
                let slot = o * SLOTS + 3 * j + a;
                assert_eq!(work.convection()[slot], Wide::ZERO);
                assert_eq!(work.linear()[slot], [0, BINOMIAL12[j] * m[a]]);
            }
        }
    }
}

#[test]
fn the_box_index_finds_exactly_the_outputs() {
    let (frame, _) = two_modes();
    let index = frame.index();
    // Reach 2 on the first two axes, 0 on the third.
    assert_eq!(index.points(), 25);
    for (o, l) in frame.outputs().iter().enumerate() {
        assert_eq!(index.get(l), Some(o));
        assert_eq!(index.position(l).map(|p| p < 25), Some(true));
    }
    assert_eq!(index.get(&[2, 0, 0]), None);
    assert_eq!(index.get(&[-1, 0, 0]), None);
    assert_eq!(index.position(&[3, 0, 0]), None);
    assert_eq!(index.position(&[0, 0, 1]), None);
    let positions: std::collections::BTreeSet<_> = (-2..=2)
        .flat_map(|x| (-2..=2).map(move |y| index.position(&[x, y, 0]).unwrap()))
        .collect();
    assert_eq!(positions.len(), 25);
}

#[test]
fn word_and_work_bounds_refuse_before_any_cell() {
    let rows = [[1, 0, 0], [0, 1, 0]];
    assert_eq!(
        Frame::new(&rows, [1 << 40, 1, 1], 8),
        Err(CertificateRefusal::Capacity)
    );
    assert_eq!(
        Frame::new(&rows, [1, 1, 1], 1),
        Err(CertificateRefusal::Capacity)
    );
    assert_eq!(
        Frame::new(&[], [1, 1, 1], 8),
        Err(CertificateRefusal::BernsteinShape)
    );
    assert_eq!(
        Frame::new(&[[1 << 12, 0, 0], [0, 1 << 12, 0]], [1, 1, 1], 8),
        Err(CertificateRefusal::Capacity)
    );
    let (frame, mut work) = two_modes();
    assert_eq!(
        super::kernel::cell(&frame, &[[0; 3]; 13], &[[0; 3]; 2], &mut work),
        Err(CertificateRefusal::BernsteinShape)
    );
}

fn scale() -> ControlScale {
    ControlScale::new(-8, NonZeroU64::new(25).unwrap()).unwrap()
}

/// The constant curve `v(t) = U` on `cells >= 4` cells of width `1/20`, with
/// its own norm bounds.
fn constant(cells: u32) -> BernsteinReference {
    let problem = problem();
    let support = PhysicalSupport::new(&problem, RADIUS).unwrap();
    let datum = initial(&problem, &support, scale()).unwrap();
    let zero = BernsteinBounds {
        velocity: Q::zero(),
        derivative: Q::zero(),
        base: Q::zero(),
    };
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem: problem.id().as_bytes().to_vec(),
        support: RADIUS,
        cells,
        width: r(1, 20),
        horizon: r(i128::from(cells), 20),
        analytic_radius: r(1, 50),
        scale: scale(),
        modes: support.frequencies().to_vec(),
        controls: datum.repeat(BERNSTEIN_DEGREE * cells as usize + 1),
        bounds: vec![zero; cells as usize],
        defects: vec![Q::zero(); cells as usize],
        digest: [7; 32],
    };
    data.digest = data.record_digest().unwrap();
    data.bounds = BernsteinReference::new(&problem, data.clone())
        .unwrap()
        .cell_bounds()
        .unwrap();
    data.digest = data.record_digest().unwrap();
    BernsteinReference::new(&problem, data).unwrap()
}

/// `||Pi B(U, U)||_2^2 / pi^2`, exactly, from the packed datum: the defect of
/// the constant curve.
fn datum_defect_over_pi_squared(reference: &BernsteinReference) -> BigRational {
    let support = reference.support();
    let rows = support.frequencies().len();
    let datum = &reference.cell_controls(0).unwrap()[..rows];
    let unit = big(&reference.scale().value(1).unwrap());
    let mut signed = Vec::new();
    for (row, m) in datum.iter().enumerate() {
        if *m != [0; 3] {
            let (l, n) = (support.frequencies()[row], support.waves()[row]);
            signed.push((l, n, m.map(BigInt::from)));
            signed.push((l.map(|x| -x), n.map(|x| -x), m.map(|x| -BigInt::from(x))));
        }
    }
    let mut sums: std::collections::BTreeMap<[i64; 3], ([i64; 3], [BigInt; 3])> =
        std::collections::BTreeMap::new();
    for (lp, _, bp) in &signed {
        for (lq, nq, bq) in &signed {
            let l: [i64; 3] = std::array::from_fn(|a| lp[a] + lq[a]);
            if !l.iter().find(|x| **x != 0).is_some_and(|x| *x > 0) {
                continue;
            }
            let n = support.scale().wave(l).unwrap();
            let dot: BigInt = (0..3).map(|a| BigInt::from(nq[a]) * &bp[a]).sum();
            let entry = sums
                .entry(l)
                .or_insert((n, std::array::from_fn(|_| BigInt::from(0))));
            for a in 0..3 {
                entry.1[a] += &dot * &bq[a];
            }
        }
    }
    // r_l = (pi/D) sigma^2 Pi z, so |r_l|^2 / pi^2 = sigma^4/D^2 |Pi z|^2.
    let d = BigRational::from_integer(support.wave_denominator().into());
    let mut total = BigRational::from_integer(0.into());
    for (n, z) in sums.values() {
        let norm: BigInt = n.iter().map(|x| BigInt::from(x * x)).sum();
        if norm == BigInt::from(0) {
            continue;
        }
        let along: BigInt = (0..3).map(|a| BigInt::from(n[a]) * &z[a]).sum();
        for a in 0..3 {
            let projected =
                BigRational::new(&norm * &z[a] - BigInt::from(n[a]) * &along, norm.clone());
            total += &projected * &projected;
        }
    }
    let volume = BigRational::from_integer(30.into());
    BigRational::from_integer(2.into()) * volume * unit.pow(4) / (&d * &d) * total
}

#[test]
fn the_constant_curve_has_the_steady_defect_on_every_cell() {
    let reference = constant(4);
    let defect = BernsteinDefect::new(&reference).unwrap();
    assert_eq!(defect.residual_support(), 14);
    let bounds: Vec<_> = (0..4)
        .map(|cell| defect.cell_bound(cell).unwrap())
        .collect();
    assert!(bounds.iter().all(|bound| *bound == bounds[0]));
    assert_eq!(
        defect.cell_bound(4),
        Err(CertificateRefusal::BernsteinDefectShape)
    );
    // v_t = 0 and nu A (v - U) = 0, so r = Pi B(U, U) at every s; the
    // coefficients are equal, the convexity bound is exact, and only the
    // enclosure separates eps_up^2 from pi^2 times the exact rational.
    let exact = datum_defect_over_pi_squared(&reference);
    assert!(exact > BigRational::from_integer(0.into()));
    let pi_hi = BigRational::new(314159265358979323847_i128.into(), BigInt::from(10).pow(20));
    let square = big(&bounds[0]).pow(2);
    let target = &pi_hi * &pi_hi * &exact;
    assert!(square >= target);
    let slack = BigRational::new(1.into(), BigInt::from(10).pow(30));
    assert!((&square - &target) / &target < slack, "{}", square / target);
}

#[test]
fn the_defect_check_binds_the_supplied_eps() {
    let reference = constant(4);
    let bound = BernsteinDefect::new(&reference)
        .unwrap()
        .cell_bound(0)
        .unwrap();
    let supplied = vec![bound.clone(); 4];
    let certificate = check_bernstein_defect(&reference, &supplied).unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(certificate.reference(), &reference.certify().unwrap());
    assert_eq!(certificate.residual_support(), 14);
    assert_eq!(certificate.cells()[1].bound(), &bound);
    assert_eq!(certificate.cells()[1].accepted(), &bound);
    assert_eq!(certificate.tail_allowance(14), Some(Q::zero()));
    assert_eq!(certificate.tail_allowance(68), Some(Q::zero()));
    assert_eq!(certificate.tail_allowance(13), None);
    assert!(certificate.signed_outputs() > reference.support().signed_count());
    assert_eq!(
        check_bernstein_defect(&reference, &supplied[..2]),
        Err(CertificateRefusal::BernsteinDefectShape)
    );
    let mut altered = supplied.clone();
    altered[2] = bound.negate();
    assert_eq!(
        check_bernstein_defect(&reference, &altered),
        Err(CertificateRefusal::NegativeOperand)
    );
    altered[2] = bound.subtract(&r(1, 1 << 100)).unwrap();
    altered[1] = altered[2].clone();
    assert_eq!(
        check_bernstein_defect(&reference, &altered),
        Err(CertificateRefusal::BernsteinDefectExceeded { cell: 1 })
    );
}

/// On the constant curve `T = E = 0` and every coefficient is `C(12, j)`
/// times `Pi B(U, U)`, so `2 |T| sigma^4/D^2 S_ZZ/C(12, j)^2` is the
/// independent exact defect over `pi^2` at every `j`.
#[test]
fn the_constant_curve_sums_are_the_steady_defect_exactly() {
    let reference = constant(4);
    let defect = BernsteinDefect::new(&reference).unwrap();
    let exact = datum_defect_over_pi_squared(&reference);
    let unit = big(&reference.scale().value(1).unwrap());
    let d = BigRational::from_integer(reference.support().wave_denominator().into());
    let weight = BigRational::from_integer(60.into()) * unit.pow(4) / (&d * &d);
    let zero = BigRational::from_integer(0.into());
    let sums = defect.cell_sums(3).unwrap();
    for (term, c) in sums.terms().iter().zip(BINOMIAL12) {
        let square = BigRational::from_integer((c * c).into());
        assert_eq!(&weight * &term[0] / square, exact);
        assert!(term[1..].iter().all(|x| *x == zero));
    }
    assert_eq!(sums, defect.cell_sums(0).unwrap());
    assert_eq!(
        defect.cell_sums(4),
        Err(CertificateRefusal::BernsteinDefectShape)
    );
}
