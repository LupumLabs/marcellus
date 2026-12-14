use super::super::tests::{big, from_big, other_problem, problem, r, surface};
use super::super::verdict::SupplierEvidence;
use super::interval::dot_upper;
use super::screen::vector_mode_upper;
use super::*;
use crate::cartesian::Axis3;
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

/// The fixture problem's terminal time.
fn time() -> CertificateRational {
    r(1, 5)
}

fn zeros() -> [CertificateRational; 3] {
    std::array::from_fn(|_| CertificateRational::zero())
}

fn rep(mode: Mode) -> PositiveRepresentative {
    PositiveRepresentative::new(mode).unwrap()
}

fn coefficient(re: [(i128, u128); 3], im: [(i128, u128); 3]) -> ComplexCoefficient {
    ComplexCoefficient {
        re: re.map(|(n, d)| r(n, d)),
        im: im.map(|(n, d)| r(n, d)),
    }
}

fn dyadic(k: u32) -> BigRational {
    BigRational::new(1.into(), BigInt::from(1) << k)
}

fn reference_entries(g: &ComplexCoefficient) -> [BigRational; 3] {
    let dot = |x: &[CertificateRational; 3], y: &[CertificateRational; 3]| {
        x.iter()
            .zip(y)
            .map(|(a, b)| big(a) * big(b))
            .fold(BigRational::from_integer(0.into()), |s, t| s + t)
    };
    [dot(&g.re, &g.re), dot(&g.re, &g.im), dot(&g.im, &g.im)]
}

/// Whether `m <= 2 sqrt(lambda_max)` for the closed form, without roots:
/// `t = m^2/4 - (a + c)/2` satisfies `t < 0` or `t^2 <= disc`.
fn at_most_mode_maximum(m: &BigRational, g: &ComplexCoefficient) -> bool {
    let [a, b, c] = reference_entries(g);
    let two = BigRational::from_integer(2.into());
    let t = m * m / BigRational::from_integer(4.into()) - (&a + &c) / &two;
    let half = (&a - &c) / &two;
    let disc = &half * &half + &b * &b;
    t < BigRational::from_integer(0.into()) || &t * &t <= disc
}

fn at_least_mode_maximum(m: &BigRational, g: &ComplexCoefficient) -> bool {
    let [a, b, c] = reference_entries(g);
    let two = BigRational::from_integer(2.into());
    let t = m * m / BigRational::from_integer(4.into()) - (&a + &c) / &two;
    let half = (&a - &c) / &two;
    let disc = &half * &half + &b * &b;
    t >= BigRational::from_integer(0.into()) && &t * &t >= disc
}

fn to_f64(x: &BigRational) -> f64 {
    let scale = BigInt::from(1) << 200;
    let n = (x * BigRational::from_integer(scale)).to_integer();
    n.to_string().parse::<f64>().unwrap() * 2f64.powi(-200)
}

#[test]
fn representatives_and_polynomial_refusals() {
    for mode in [[0, 0, 0], [-1, 2, 0], [0, -1, 5], [0, 0, -3]] {
        assert_eq!(
            PositiveRepresentative::new(mode),
            Err(CertificateRefusal::NonPositiveRepresentative { mode })
        );
    }
    assert_eq!(rep([1, -5, -7]).mode(), [1, -5, -7]);
    assert_eq!(rep([0, 0, 1]).mode(), [0, 0, 1]);
    let g = ComplexCoefficient::zero;
    assert_eq!(
        Polynomial::new(
            Axis3::X,
            time(),
            [1, 1, 1],
            zeros(),
            vec![(rep([0, 1, 0]), g()), (rep([0, 1, 0]), g())]
        ),
        Err(CertificateRefusal::DuplicateMode { mode: [0, 1, 0] })
    );
    assert_eq!(
        Polynomial::new(
            Axis3::X,
            time(),
            [1, 1, 1],
            zeros(),
            vec![(rep([1, -2, 0]), g())]
        ),
        Err(CertificateRefusal::DegreeExceeded { mode: [1, -2, 0] })
    );
    let wide = from_big(&BigRational::new(1.into(), (BigInt::from(1) << 256) + 1));
    let mut c = g();
    c.im[2] = wide.clone();
    assert_eq!(
        Polynomial::new(
            Axis3::X,
            time(),
            [1, 0, 0],
            zeros(),
            vec![(rep([1, 0, 0]), c)]
        ),
        Err(CertificateRefusal::OperandWidth)
    );
    let zero = [
        wide,
        CertificateRational::zero(),
        CertificateRational::zero(),
    ];
    assert_eq!(
        Polynomial::new(Axis3::X, time(), [0, 0, 0], zero, vec![]),
        Err(CertificateRefusal::OperandWidth)
    );
    let p = Polynomial::new(
        Axis3::X,
        time(),
        [2, 1, 0],
        zeros(),
        vec![(rep([2, 0, 0]), g()), (rep([0, 1, 0]), g())],
    )
    .unwrap();
    let order: Vec<_> = p.modes().iter().map(|(m, _)| m.mode()).collect();
    assert_eq!(order, [[0, 1, 0], [2, 0, 0]]);
    assert_eq!(
        Screens::evaluate(&p, SUPREMUM_PRECISION_BITS + 1),
        Err(CertificateRefusal::ScreenPrecision)
    );
    assert!(Screens::evaluate(&p, SUPREMUM_PRECISION_BITS).is_ok());
}

fn provenance(
    axis: Axis3,
    tau: (i128, u128),
    ball: (i128, u128),
    eta: (i128, u128),
) -> RoomProvenance {
    RoomProvenance {
        surface: surface(&problem(), axis),
        tolerance: r(tau.0, tau.1),
        ball: r(ball.0, ball.1),
        eta: r(eta.0, eta.1),
        evidence: SupplierEvidence::Admitted,
    }
}

#[test]
fn room_refusals_and_value() {
    let room = Room::new(
        &problem(),
        provenance(
            Axis3::X,
            (1, 500),
            (18543441, 25000000000),
            (51, 10_u128.pow(11)),
        ),
    )
    .unwrap();
    assert_eq!(room.value(), &r(25165237, 20000000000));
    assert_eq!(room.physical_threshold(), &r(274173815, 100000000000));
    assert_eq!((room.axis(), room.time()), (Axis3::X, &time()));
    let refused = |p| Room::new(&problem(), p).unwrap_err();
    let x = |tau, ball, eta| provenance(Axis3::X, tau, ball, eta);
    assert_eq!(
        refused(x((1, 500), (1, 1000), (1, 1000))),
        CertificateRefusal::NonPositiveRoom
    );
    assert_eq!(
        refused(x((0, 1), (0, 1), (0, 1))),
        CertificateRefusal::NonPositiveTolerance
    );
    assert_eq!(
        refused(x((1, 2), (-1, 9), (0, 1))),
        CertificateRefusal::NegativeRadius
    );
    assert_eq!(
        refused(x((1, 2), (0, 1), (-1, 9))),
        CertificateRefusal::NegativeRadius
    );
    assert_eq!(
        Room::new(&other_problem(), x((1, 2), (0, 1), (0, 1))),
        Err(CertificateRefusal::ProblemMismatch)
    );
    assert_eq!(
        Polynomial::new(
            Axis3::X,
            CertificateRational::zero(),
            [0; 3],
            zeros(),
            vec![]
        ),
        Err(CertificateRefusal::NonPositiveTime)
    );
}

#[test]
fn identities_must_agree() {
    let at = |axis, time| Polynomial::new(axis, time, [0; 3], zeros(), vec![]).unwrap();
    let x_fine = at(Axis3::X, time());
    let y_coarse = at(Axis3::Y, time());
    let x_late = at(Axis3::X, r(3, 32));
    for refused in [
        Polynomial::combine(&x_fine, &y_coarse),
        Polynomial::difference(&x_fine, &y_coarse),
    ] {
        assert_eq!(refused, Err(CertificateRefusal::AxisMismatch));
    }
    for refused in [
        Polynomial::combine(&x_fine, &x_late),
        Polynomial::difference(&x_late, &x_fine),
    ] {
        assert_eq!(refused, Err(CertificateRefusal::TimeMismatch));
    }
    let room = |axis| Room::new(&problem(), provenance(axis, (1, 2), (0, 1), (0, 1))).unwrap();
    let screens = |p: &Polynomial| Screens::evaluate(p, 16).unwrap();
    assert_eq!(
        screens(&x_fine).judge(&room(Axis3::Y)),
        Err(CertificateRefusal::AxisMismatch)
    );
    assert_eq!(
        screens(&x_late).judge(&room(Axis3::X)),
        Err(CertificateRefusal::TimeMismatch)
    );
    let verdict = screens(&x_fine).judge(&room(Axis3::X)).unwrap();
    assert_eq!(verdict.judgment(), ScreenJudgment::RoomSuccess);
    assert_eq!(verdict.room(), &room(Axis3::X));
    assert_eq!(verdict.precision(), 16);
    assert!(verdict.best_upper().is_zero() && verdict.rms_squared().is_zero());
    assert_eq!(verdict.evidence(), SupplierEvidence::Conditional);
    assert_eq!(verdict.physical().torus(), TorusStatus::Unjudged);
    assert_eq!(verdict.physical().native(), NativeStatus::Success);
}

#[test]
fn dyadic_roots_refuse_negative_and_oversized_input() {
    let negative = r(-1, 3);
    assert_eq!(
        negative.sqrt_lower_dyadic(8),
        Err(CertificateRefusal::NegativeOperand)
    );
    assert_eq!(
        negative.sqrt_upper_dyadic(8),
        Err(CertificateRefusal::NegativeOperand)
    );
    let two = r(2, 1);
    for precision in [u32::MAX, u32::MAX / 2 + 1, 5121, 5120] {
        assert_eq!(
            two.sqrt_lower_dyadic(precision),
            Err(CertificateRefusal::Capacity)
        );
        assert_eq!(
            two.sqrt_upper_dyadic(precision),
            Err(CertificateRefusal::Capacity)
        );
    }
}

#[test]
fn difference_and_combine_are_exact() {
    let a = Polynomial::new(
        Axis3::X,
        time(),
        [1, 1, 0],
        [r(1, 2), r(-1, 3), r(0, 1)],
        vec![
            (
                rep([1, 0, 0]),
                coefficient([(1, 4), (0, 1), (2, 1)], [(0, 1), (-1, 8), (0, 1)]),
            ),
            (
                rep([0, 1, 0]),
                coefficient([(3, 1), (0, 1), (0, 1)], [(1, 1), (0, 1), (5, 7)]),
            ),
        ],
    )
    .unwrap();
    let b = Polynomial::new(
        Axis3::X,
        time(),
        [0, 1, 2],
        [r(1, 4), r(0, 1), r(1, 1)],
        vec![
            (
                rep([0, 1, 0]),
                coefficient([(1, 1), (0, 1), (0, 1)], [(1, 1), (1, 2), (0, 1)]),
            ),
            (
                rep([0, 0, 2]),
                coefficient([(0, 1), (0, 1), (1, 3)], [(0, 1), (0, 1), (0, 1)]),
            ),
        ],
    )
    .unwrap();
    let d = Polynomial::difference(&a, &b).unwrap();
    assert_eq!(d.degree(), [1, 1, 2]);
    assert_eq!(d.zero(), &[r(1, 4), r(-1, 3), r(-1, 1)]);
    let modes: Vec<_> = d.modes().iter().map(|(m, _)| m.mode()).collect();
    assert_eq!(modes, [[0, 0, 2], [0, 1, 0], [1, 0, 0]]);
    assert_eq!(
        d.modes()[0].1,
        coefficient([(0, 1), (0, 1), (-1, 3)], [(0, 1); 3])
    );
    assert_eq!(
        d.modes()[1].1,
        coefficient([(2, 1), (0, 1), (0, 1)], [(0, 1), (-1, 2), (5, 7)])
    );
    assert_eq!(d.modes()[2].1, a.modes()[1].1);
    let c = Polynomial::combine(&a, &b).unwrap();
    assert_eq!(c.zero(), &[r(7, 12), r(-4, 9), r(-1, 3)]);
    assert_eq!(
        c.modes()[0].1,
        coefficient([(0, 1), (0, 1), (-1, 9)], [(0, 1); 3])
    );
    assert_eq!(
        c.modes()[1].1,
        coefficient([(11, 3), (0, 1), (0, 1)], [(1, 1), (-1, 6), (20, 21)])
    );
    assert_eq!(
        c.modes()[2].1,
        coefficient([(1, 3), (0, 1), (8, 3)], [(0, 1), (-1, 6), (0, 1)])
    );
    // Two coprime 256-bit denominators give a 513-bit result.
    let p = |den: BigInt| {
        let x = from_big(&BigRational::new(1.into(), den));
        Polynomial::new(
            Axis3::X,
            time(),
            [0, 0, 0],
            [x, CertificateRational::zero(), CertificateRational::zero()],
            vec![],
        )
        .unwrap()
    };
    let top = BigInt::from(1) << 255;
    assert_eq!(
        Polynomial::combine(&p(&top + 1), &p(&top + 3)),
        Err(CertificateRefusal::OperandWidth)
    );
}

#[test]
fn component_triangle_can_beat_the_vector_triangle() {
    // Two real modes on orthogonal axes: vector 2 + 2 = 4, component ||(2, 2, 0)||.
    let p = Polynomial::new(
        Axis3::X,
        time(),
        [1, 1, 0],
        zeros(),
        vec![
            (
                rep([1, 0, 0]),
                coefficient([(1, 1), (0, 1), (0, 1)], [(0, 1); 3]),
            ),
            (
                rep([0, 1, 0]),
                coefficient([(0, 1), (1, 1), (0, 1)], [(0, 1); 3]),
            ),
        ],
    )
    .unwrap();
    let s = Screens::evaluate(&p, 64).unwrap();
    assert_eq!(s.vector_triangle_upper(), &r(4, 1));
    assert!(big(s.component_triangle_upper()) < BigRational::from_integer(3.into()));
    assert_eq!(s.best_upper(), s.component_triangle_upper());
    assert_eq!(s.rms_squared(), &r(4, 1));
}

fn nonnegative() -> impl Strategy<Value = BigRational> {
    (
        proptest::collection::vec(any::<u64>(), 1..5),
        1_u64..,
        0_u32..200,
    )
        .prop_map(|(limbs, d, shift)| {
            let n = limbs
                .iter()
                .fold(BigInt::from(0), |acc, &l| (acc << 64) + BigInt::from(l));
            BigRational::new(n, BigInt::from(d) << shift)
        })
}

fn small_coefficient() -> impl Strategy<Value = ComplexCoefficient> {
    let part = (-1000_i128..1000, 1_u128..60);
    proptest::array::uniform6(part)
        .prop_map(|v| coefficient([v[0], v[1], v[2]], [v[3], v[4], v[5]]))
}

proptest! {
    #[test]
    fn sqrt_dyadic_bounds_are_dual_and_tight(x in nonnegative(), k in 0_u32..160) {
        let value = from_big(&x);
        let lo = big(&value.sqrt_lower_dyadic(k).unwrap());
        let hi = big(&value.sqrt_upper_dyadic(k).unwrap());
        let unit = dyadic(k);
        prop_assert!(&lo * &lo <= x && x <= &hi * &hi);
        prop_assert!((&lo + &unit) * (&lo + &unit) > x);
        prop_assert!(hi == lo || hi == &lo + &unit);
        prop_assert_eq!(hi == lo, &lo * &lo == x);
        if hi > BigRational::from_integer(0.into()) {
            prop_assert!((&hi - &unit) * (&hi - &unit) < x);
        }
        prop_assert!((&hi / &unit).is_integer() && (&lo / &unit).is_integer());
    }

    #[test]
    fn gram_mode_upper_matches_the_closed_form(g in small_coefficient(), k in 8_u32..96) {
        let m = big(&vector_mode_upper(&g, k).unwrap());
        prop_assert!(at_least_mode_maximum(&m, &g));
        let slack = BigRational::from_integer(6.into()) * dyadic(k);
        let below = (&m - &slack).max(BigRational::from_integer(0.into()));
        prop_assert!(at_most_mode_maximum(&below, &g));
        // Diagnostic: a dense sample of 2 ||Re(g e^(i theta))|| never exceeds it.
        let re = g.re.each_ref().map(|x| to_f64(&big(x)));
        let im = g.im.each_ref().map(|x| to_f64(&big(x)));
        let samples = 4096;
        let sampled = (0..samples).map(|s| {
            let theta = std::f64::consts::TAU * f64::from(s) / f64::from(samples);
            let (sin, cos) = theta.sin_cos();
            2.0 * (0..3).map(|j| (re[j] * cos - im[j] * sin).powi(2)).sum::<f64>().sqrt()
        }).fold(0.0, f64::max);
        let upper = to_f64(&m);
        prop_assert!(sampled <= upper * (1.0 + 1e-12) + 1e-300);
        prop_assert!(sampled >= upper * (1.0 - 1e-5) - 6.0 * to_f64(&dyadic(k)));
    }

    #[test]
    fn combine_is_fine_plus_a_third_of_the_difference(
        f in small_coefficient(), c in small_coefficient(), z in proptest::array::uniform3(-50_i128..50),
    ) {
        let poly = |g: &ComplexCoefficient, z: i128| Polynomial::new(
            Axis3::X,
            time(),
            [1, 1, 1], [r(z, 7), r(-z, 11), r(1, 3)], vec![(rep([1, -1, 0]), g.clone())],
        ).unwrap();
        let (fine, coarse) = (poly(&f, z[0]), poly(&c, z[1]));
        let combined = Polynomial::combine(&fine, &coarse).unwrap();
        let difference = Polynomial::difference(&fine, &coarse).unwrap();
        let three = BigRational::from_integer(3.into());
        let check = |x: &CertificateRational, f: &CertificateRational, d: &CertificateRational| {
            big(x) == big(f) + big(d) / &three
        };
        for j in 0..3 {
            prop_assert!(check(&combined.zero()[j], &fine.zero()[j], &difference.zero()[j]));
            let (cm, fm, dm) = (&combined.modes()[0].1, &fine.modes()[0].1, &difference.modes()[0].1);
            prop_assert!(check(&cm.re[j], &fm.re[j], &dm.re[j]));
            prop_assert!(check(&cm.im[j], &fm.im[j], &dm.im[j]));
            prop_assert_eq!(big(&dm.im[j]), big(&fm.im[j]) - big(&coarse.modes()[0].1.im[j]));
        }
    }

    #[test]
    fn single_mode_vector_triangle_is_at_most_the_component_triangle(g in small_coefficient()) {
        let p = Polynomial::new(Axis3::X, time(), [2, 0, 0], zeros(), vec![(rep([2, 0, 0]), g)]).unwrap();
        let s = Screens::evaluate(&p, 64).unwrap();
        let slack = BigRational::from_integer(6.into()) * dyadic(64);
        prop_assert!(big(s.vector_triangle_upper()) <= big(s.component_triangle_upper()) + slack);
    }
}

fn interval(lo: (i128, u128), hi: (i128, u128)) -> Interval {
    Interval::new(r(lo.0, lo.1), r(hi.0, hi.1)).unwrap()
}

fn circle() -> Polynomial {
    Polynomial::new(
        Axis3::X,
        time(),
        [1, 0, 0],
        zeros(),
        vec![(
            rep([1, 0, 0]),
            coefficient([(1, 2), (0, 1), (0, 1)], [(0, 1), (-1, 2), (0, 1)]),
        )],
    )
    .unwrap()
}

fn status(
    p: &Polynomial,
    tau: (i128, u128),
    ball: (i128, u128),
    eta: (i128, u128),
) -> PhysicalStatus {
    let room = Room::new(&problem(), provenance(Axis3::X, tau, ball, eta)).unwrap();
    Screens::evaluate(p, 64)
        .unwrap()
        .judge(&room)
        .unwrap()
        .physical()
}

#[test]
fn intervals_refuse_inversion_and_bound_magnitudes() {
    assert_eq!(
        Interval::new(r(1, 2), r(1, 3)),
        Err(CertificateRefusal::InvertedInterval)
    );
    let mut g = BoxCoefficient::zero();
    g.re = [
        interval((-1, 3), (1, 2)),
        interval((-3, 4), (-1, 5)),
        interval((2, 7), (5, 7)),
    ];
    let lowers: Vec<_> = g.re.iter().map(|x| x.magnitude_lower().unwrap()).collect();
    let uppers: Vec<_> = g.re.iter().map(|x| x.magnitude_upper().unwrap()).collect();
    assert_eq!(lowers, [r(0, 1), r(1, 5), r(2, 7)]);
    assert_eq!(uppers, [r(1, 2), r(3, 4), r(5, 7)]);
    assert!(g.re[0].contains_zero() && !g.re[1].contains_zero());
    assert_eq!(g.re[1].negate(), interval((1, 5), (3, 4)));
    assert_eq!(Interval::point(r(2, 3)).lo(), Interval::point(r(2, 3)).hi());
    // `|b|` from the interval of the sum: re = ([1, 2], [1, 2], 0), im =
    // ([1, 1], [-1, -1], 0) gives [-1, 1], not the magnitude product 4.
    g.re = [
        interval((1, 1), (2, 1)),
        interval((1, 1), (2, 1)),
        Interval::point(r(0, 1)),
    ];
    g.im = [
        Interval::point(r(1, 1)),
        Interval::point(r(-1, 1)),
        Interval::point(r(0, 1)),
    ];
    assert_eq!(dot_upper(&g.re, &g.im), Ok(r(1, 1)));
    let wide = from_big(&BigRational::new(1.into(), (BigInt::from(1) << 256) + 1));
    g.im[2] = Interval::new(CertificateRational::zero(), wide).unwrap();
    assert_eq!(
        BoxPolynomial::new(
            Axis3::X,
            time(),
            [1, 0, 0],
            g.re.clone(),
            vec![(rep([1, 0, 0]), g)]
        ),
        Err(CertificateRefusal::OperandWidth)
    );
}

/// `49 M^2/(49 M^2 - 242 n^2)` for one coordinate.
fn t4(n: u32) -> CertificateRational {
    NormingFactor::new([n, 0, 0]).unwrap().factors()[0].clone()
}

#[test]
fn native_norming_factor_is_exact_and_refuses_wide_bands() {
    let fine = NormingFactor::new([8, 9, 10]).unwrap();
    assert_eq!(
        fine.factors(),
        &[
            r(903890459190861234225, 903890459190861218737),
            r(100432273243429026025, 100432273243429023847),
            r(36155618367634449369, 36155618367634448401),
        ]
    );
    let lambda: BigRational = "3282198849043743862235398257379052899566117473261665841000625/\
                               3282198849043743646942087236035013749713171521343024785788839"
        .parse()
        .unwrap();
    assert_eq!(big(fine.value()), lambda);
    let one = BigRational::from_integer(1.into());
    let excess = |band| big(NormingFactor::new(band).unwrap().value()) - &one;
    let bound = BigRational::new(7.into(), BigInt::from(10).pow(17));
    for band in [[8, 9, 10], [4, 4, 5]] {
        let e = excess(band);
        assert!(
            e > BigRational::from_integer(0.into()) && e < bound,
            "{band:?}"
        );
    }
    let coarse = excess([16, 18, 20]);
    assert!(coarse > bound && coarse < BigRational::new(3.into(), BigInt::from(10).pow(16)));
    assert_eq!(t4(0), r(1, 1));
    assert_eq!(fine.degree(), [8, 9, 10]);
    // 242 n^2 < 49 M^2 holds through n = 1932636681 and implies 2 n < M.
    let m = u32::try_from(NATIVE_GRID).unwrap();
    assert!(!t4(1932636681).is_negative());
    for degree in [[1932636682, 0, 0], [0, 1 << 31, 0], [0, 0, m]] {
        assert_eq!(
            NormingFactor::new(degree),
            Err(CertificateRefusal::NativeBand { degree })
        );
    }
    let wide = Polynomial::new(Axis3::X, time(), [0, 1 << 31, 0], zeros(), vec![]).unwrap();
    let room = Room::new(&problem(), provenance(Axis3::X, (1, 2), (0, 1), (0, 1))).unwrap();
    assert_eq!(
        Screens::evaluate(&wide, 16).unwrap().judge(&room),
        Err(CertificateRefusal::NativeBand {
            degree: [0, 1 << 31, 0]
        })
    );
}

#[test]
fn physical_status_separates_torus_and_native() {
    let p = circle();
    // B and eta zero: both fail, as the room is refuted.
    let s = status(&p, (1, 2), (0, 1), (0, 1));
    assert_eq!(
        (s.torus(), s.native()),
        (
            TorusStatus::FailureSomewhere,
            NativeStatus::FailureSomewhere
        )
    );
    // A refuted room, r = 1/4 < R_G = 1 <= tau + B: no physical failure.
    let room = Room::new(&problem(), provenance(Axis3::X, (3, 4), (1, 2), (0, 1))).unwrap();
    let verdict = Screens::evaluate(&p, 64).unwrap().judge(&room).unwrap();
    assert_eq!(verdict.judgment(), ScreenJudgment::RoomRefuted);
    assert_eq!(room.torus_threshold(), &r(5, 4));
    assert_eq!(
        (verdict.physical().torus(), verdict.physical().native()),
        (TorusStatus::Unjudged, NativeStatus::Unjudged)
    );
    // tau + B = 9/10 < 1 <= tau + B + eta: the torus fails, native is open.
    let s = status(&p, (3, 5), (3, 10), (1, 5));
    assert_eq!(
        (s.torus(), s.native()),
        (TorusStatus::FailureSomewhere, NativeStatus::Unjudged)
    );
    // tau = 1/Lambda_M exactly: R_G = tau Lambda_M, so the strict native test
    // fails while the torus one holds; Lambda_M is never rounded to one.
    let lambda = t4(1);
    assert_eq!(lambda, r(903890459190861234225, 903890459190861233983));
    let tau = (903890459190861233983, 903890459190861234225);
    assert_eq!(r(tau.0, tau.1).multiply(&lambda), Ok(r(1, 1)));
    let s = status(&p, tau, (0, 1), (0, 1));
    assert_eq!(
        (s.torus(), s.native()),
        (TorusStatus::FailureSomewhere, NativeStatus::Unjudged)
    );
    let room = Room::new(&problem(), provenance(Axis3::X, (1, 1), (0, 1), (0, 1))).unwrap();
    let verdict = Screens::evaluate(&p, 64).unwrap().judge(&room).unwrap();
    assert_eq!(verdict.judgment(), ScreenJudgment::RoomSuccess);
    assert_eq!(verdict.physical().native(), NativeStatus::Success);
    assert_eq!(
        verdict.norming_factor(),
        &NormingFactor::new([1, 0, 0]).unwrap()
    );
    assert_eq!(
        (room.tolerance(), room.ball(), room.eta()),
        (&r(1, 1), &r(0, 1), &r(0, 1))
    );
}

fn flags() -> SupplierFlags {
    SupplierFlags {
        coefficients_enclose_g: true,
        actual_g_is_conjugate_symmetric: true,
        unlisted_coefficients_are_exact_zero: true,
        b_bounds_f_minus_f_core_on_full_torus: true,
        eta_bounds_c_pair_minus_e_on_native_domain: true,
    }
}

/// `n/d`.
type Endpoint = (i128, u128);
type Bounds = (Endpoint, Endpoint);
/// Widths `n/d` below and above a point.
type Widths = [((u64, u64), (u64, u64)); 6];

fn row(mode: Mode, re: Interval, im: Interval) -> SymmetricRow {
    let mut vector = BoxCoefficient::zero();
    vector.re[1] = re;
    vector.im[1] = im;
    SymmetricRow { mode, vector }
}

/// Rows of `(mode, re_y, im_y)`, built on the heap.
fn rows(spec: &[(Mode, Endpoint, Endpoint, Endpoint, Endpoint)]) -> Vec<SymmetricRow> {
    spec.iter()
        .map(|&(mode, a, b, c, d)| row(mode, interval(a, b), interval(c, d)))
        .collect()
}

fn fold(rows: &[SymmetricRow]) -> Result<FoldedSpectrum, CertificateRefusal> {
    fold_symmetric_rows(Axis3::X, time(), [1, 1, 1], rows, flags())
}

const A: Bounds = ((1, 9), (1, 7));
const B: Bounds = ((-1, 3), (1, 5));
const NEG_B: Bounds = ((-1, 5), (1, 3));

#[test]
fn fold_keeps_the_positive_boxes() {
    let input = rows(&[
        ([0, -1, 1], A.0, A.1, NEG_B.0, NEG_B.1),
        ([0, 0, 0], A.0, A.1, (-1, 9), (0, 1)),
        ([0, 1, -1], A.0, A.1, B.0, B.1),
    ]);
    let folded = fold(&input).unwrap();
    assert_eq!(folded.evidence(), SupplierEvidence::Conditional);
    let p = folded.polynomial();
    assert_eq!(p.zero(), &input[1].vector.re);
    assert_eq!(p.modes().len(), 1);
    assert_eq!(p.modes()[0].0, rep([0, 1, -1]));
    assert_eq!(p.modes()[0].1, input[2].vector);
    assert!(fold(&[]).unwrap().polynomial().modes().is_empty());
}

#[test]
fn fold_refuses_unpaired_and_unconjugated_rows() {
    let refused = |spec: &[_]| fold(&rows(spec)).map(|_| ()).unwrap_err();
    assert_eq!(
        refused(&[([0, 1, -1], A.0, A.1, B.0, B.1)]),
        CertificateRefusal::UnpairedMode { mode: [0, 1, -1] }
    );
    assert_eq!(
        refused(&[([0, -1, 1], A.0, A.1, B.0, B.1)]),
        CertificateRefusal::UnpairedMode { mode: [0, -1, 1] }
    );
    assert_eq!(
        refused(&[
            ([0, 1, -1], A.0, A.1, B.0, B.1),
            ([0, -1, 1], A.0, A.1, B.0, B.1)
        ]),
        CertificateRefusal::ConjugateMismatch { mode: [0, 1, -1] }
    );
    assert_eq!(
        refused(&[([0, 0, 0], A.0, A.1, A.0, A.1)]),
        CertificateRefusal::ConjugateMismatch { mode: [0, 0, 0] }
    );
    assert_eq!(
        refused(&[
            ([0, 1, -1], A.0, A.1, B.0, B.1),
            ([0, -1, 1], A.0, A.1, NEG_B.0, NEG_B.1),
            ([0, 1, -1], A.0, A.1, B.0, B.1),
        ]),
        CertificateRefusal::DuplicateMode { mode: [0, 1, -1] }
    );
    assert_eq!(
        refused(&[
            ([2, 0, 0], A.0, A.1, B.0, B.1),
            ([-2, 0, 0], A.0, A.1, NEG_B.0, NEG_B.1)
        ]),
        CertificateRefusal::DegreeExceeded { mode: [2, 0, 0] }
    );
    assert_eq!(
        refused(&[([i32::MIN, 0, 0], A.0, A.1, B.0, B.1)]),
        CertificateRefusal::DegreeExceeded {
            mode: [i32::MIN, 0, 0]
        }
    );
}

#[test]
fn fold_refuses_undeclared_suppliers_and_wide_bands() {
    let mut missing = flags();
    missing.eta_bounds_c_pair_minus_e_on_native_domain = false;
    assert_eq!(
        fold_symmetric_rows(Axis3::X, time(), [1, 1, 1], &[], missing).map(|_| ()),
        Err(CertificateRefusal::UndeclaredSupplier)
    );
    assert_eq!(
        fold_symmetric_rows(Axis3::X, time(), [1 << 31, 1, 1], &[], flags()).map(|_| ()),
        Err(CertificateRefusal::NativeBand {
            degree: [1 << 31, 1, 1]
        })
    );
}

fn point_polynomial() -> impl Strategy<Value = Polynomial> {
    let modes = proptest::collection::btree_map(
        proptest::array::uniform3(-2_i32..=2),
        small_coefficient(),
        0..5,
    );
    let zero = proptest::array::uniform3((-1000_i128..1000, 1_u128..60));
    (zero, modes).prop_map(|(zero, modes)| {
        let modes = modes
            .into_iter()
            .filter_map(|(l, g)| Some((PositiveRepresentative::new(l).ok()?, g)))
            .collect();
        Polynomial::new(
            Axis3::X,
            time(),
            [2, 2, 2],
            zero.map(|(n, d)| r(n, d)),
            modes,
        )
        .unwrap()
    })
}

/// A box around `x`: `[x - w, x + v]`, widths zero a third of the time.
fn around(x: &CertificateRational, w: (u64, u64), v: (u64, u64)) -> Interval {
    let width =
        |(n, d): (u64, u64)| big(&r(i128::from(n % 3).min(1) * i128::from(n), u128::from(d)));
    Interval::new(
        from_big(&(big(x) - width(w))),
        from_big(&(big(x) + width(v))),
    )
    .unwrap()
}

fn enclose(g: &ComplexCoefficient, widths: &Widths) -> BoxCoefficient {
    let b = |x: &[CertificateRational; 3], o: usize| -> [Interval; 3] {
        std::array::from_fn(|j| around(&x[j], widths[o + j].0, widths[o + j].1))
    };
    BoxCoefficient {
        re: b(&g.re, 0),
        im: b(&g.im, 3),
    }
}

fn widths() -> impl Strategy<Value = Widths> {
    let w = || (0_u64..100, 1_u64..50);
    proptest::array::uniform6((w(), w()))
}

/// A vertex of `x` by `choice`, cycled: `lo`, `hi`, or zero when `x`
/// contains it (else `lo`).
fn vertex(x: &Interval, choice: u8) -> CertificateRational {
    match choice {
        1 => x.hi().clone(),
        2 if x.contains_zero() => CertificateRational::zero(),
        _ => x.lo().clone(),
    }
}

fn pick(choices: &[u8], i: usize) -> u8 {
    choices[i % choices.len()]
}

fn corner_coefficient(g: &BoxCoefficient, choices: &[u8], offset: usize) -> ComplexCoefficient {
    ComplexCoefficient {
        re: std::array::from_fn(|j| vertex(&g.re[j], pick(choices, offset + j))),
        im: std::array::from_fn(|j| vertex(&g.im[j], pick(choices, offset + 3 + j))),
    }
}

/// The point polynomial at one corner of every coordinate box.
fn corner_polynomial(b: &BoxPolynomial, choices: &[u8]) -> Polynomial {
    let zero = std::array::from_fn(|j| vertex(&b.zero()[j], pick(choices, j)));
    let modes = b
        .modes()
        .iter()
        .enumerate()
        .map(|(m, (l, g))| (*l, corner_coefficient(g, choices, 3 + 6 * m)))
        .collect();
    Polynomial::new(b.axis(), b.time().clone(), b.degree(), zero, modes).unwrap()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn degenerate_boxes_reproduce_the_point_screens(p in point_polynomial(), k in 8_u32..96) {
        let point = Screens::evaluate(&p, k).unwrap();
        let boxed = Screens::evaluate_box(&p.to_box(), k).unwrap();
        prop_assert_eq!(boxed.rms_squared(), point.rms_squared());
        prop_assert_eq!(boxed.vector_triangle_upper(), point.vector_triangle_upper());
        prop_assert_eq!(boxed.component_triangle_upper(), point.component_triangle_upper());
        prop_assert_eq!(boxed, point);
    }

    #[test]
    fn box_rms_is_below_every_enclosed_point(
        p in point_polynomial(), zw in widths(), mw in proptest::collection::vec(widths(), 5),
        choices in proptest::collection::vec(0_u8..3, 33),
    ) {
        let zero = std::array::from_fn(|j| around(&p.zero()[j], zw[j].0, zw[j].1));
        let modes = p.modes().iter().zip(&mw).map(|((l, g), w)| (*l, enclose(g, w))).collect();
        let b = BoxPolynomial::new(Axis3::X, time(), [2, 2, 2], zero, modes).unwrap();
        let lower = big(Screens::evaluate_box(&b, 32).unwrap().rms_squared());
        prop_assert!(lower <= big(Screens::evaluate(&p, 32).unwrap().rms_squared()));
        for choose in [&[0_u8][..], &[1], &[2], &choices] {
            let corner = corner_polynomial(&b, choose);
            prop_assert!(lower <= big(Screens::evaluate(&corner, 32).unwrap().rms_squared()));
        }
    }

    #[test]
    fn box_triangles_exceed_every_enclosed_point(
        g in small_coefficient(), w in widths(), k in 8_u32..96,
        choices in proptest::collection::vec(0_u8..3, 6),
    ) {
        let zero = std::array::from_fn(|_| Interval::point(r(0, 1)));
        let boxed = enclose(&g, &w);
        let b = BoxPolynomial::new(Axis3::X, time(), [1, 0, 0], zero, vec![(rep([1, 0, 0]), boxed.clone())]).unwrap();
        let s = Screens::evaluate_box(&b, k).unwrap();
        let (vector, component) = (big(s.vector_triangle_upper()), big(s.component_triangle_upper()));
        let corners = [&[0_u8][..], &[1], &[2], &choices].map(|c| corner_coefficient(&boxed, c, 0));
        for point in std::iter::once(&g).chain(&corners) {
            prop_assert!(at_least_mode_maximum(&vector, point));
            let [a, _, c] = reference_entries(point);
            prop_assert!(&component * &component >= BigRational::from_integer(4.into()) * (a + c));
        }
    }
}
