//! Supremum screens on worked examples and a synthetic circle, and box
//! screens on a synthetic sine.
//! See `docs/periodic-terminal-supremum.adoc` for the benchmark checks.
use super::terminal_verdict::{problem_at, surface, t};
use navier::cartesian::{
    Axis3, BoxCoefficient, CertificateRational, CertificateRefusal, ComplexCoefficient,
    ExactRational3, PositiveRepresentative, ScreenJudgment, ScreenNativeStatus, ScreenTorusStatus,
    SupplierEvidence, SupplierFlags, SupremumInterval, SupremumPolynomial, SupremumRoom,
    SupremumRoomProvenance, SupremumScreens, SymmetricRow, TerminalProblem3, fold_symmetric_rows,
};
use num_bigint::BigInt;
use num_rational::BigRational as R;
use proptest::prelude::*;
use std::collections::BTreeMap;

const PRECISION: u32 = 128;

fn q(n: i128, d: u128) -> CertificateRational {
    CertificateRational::new(n, d).unwrap()
}
fn big(x: &CertificateRational) -> R {
    x.to_string().parse().unwrap()
}
fn rational(n: i64, d: i64) -> R {
    R::new(n.into(), d.into())
}
fn unit() -> R {
    R::new(1.into(), BigInt::from(1) << PRECISION)
}
fn coefficient(re: [CertificateRational; 3], im: [CertificateRational; 3]) -> ComplexCoefficient {
    ComplexCoefficient { re, im }
}
fn zero3() -> [CertificateRational; 3] {
    std::array::from_fn(|_| CertificateRational::zero())
}
fn mode(l: [i32; 3]) -> PositiveRepresentative {
    PositiveRepresentative::new(l).unwrap()
}
/// The terminal fixture problem at time `n/d`, the case's age.
fn problem(n: i128, d: i128) -> TerminalProblem3 {
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    problem_at(q(1, 20), t(1, 7), q(n, d))
}
fn polynomial_at(
    axis: Axis3,
    age: (i128, u128),
    degree: [u32; 3],
    zero: [CertificateRational; 3],
    modes: Vec<(PositiveRepresentative, ComplexCoefficient)>,
) -> SupremumPolynomial {
    SupremumPolynomial::new(axis, q(age.0, age.1), degree, zero, modes).unwrap()
}
fn room(
    axis: Axis3,
    age: (i128, u128),
    tau: (i128, u128),
    ball: (i128, u128),
    eta: (i128, u128),
) -> SupremumRoom {
    let problem = problem(age.0, age.1 as i128);
    SupremumRoom::new(
        &problem,
        SupremumRoomProvenance {
            surface: surface(&problem, axis),
            tolerance: q(tau.0, tau.1),
            ball: q(ball.0, ball.1),
            eta: q(eta.0, eta.1),
            evidence: SupplierEvidence::Conditional,
        },
    )
    .unwrap()
}

/// `verified_tables.json` case `X, 3/32`: `ball` 18543441/25000000000, the
/// intake's `tau = 1/500` and `eta_uniform = 5.1e-10`; `room` 25165237/20000000000.
fn x_three_thirty_seconds() -> SupremumRoom {
    let r = room(
        Axis3::X,
        (3, 32),
        (1, 500),
        (18543441, 25000000000),
        (51, 100000000000),
    );
    assert_eq!(r.value(), &q(25165237, 20000000000));
    r
}

/// Off-grid peak `H(t) = w/3000 [1 + 2 cos 2 pi t - cos 4 pi t]`, `w = (3/5, 4/5, 0)`.
#[test]
fn off_grid_peak_is_undecided_against_the_x_room() {
    let w = |n: i128, d: u128| {
        [
            q(3 * n, 5 * d),
            q(4 * n, 5 * d),
            CertificateRational::zero(),
        ]
    };
    let h = polynomial_at(
        Axis3::X,
        (3, 32),
        [2, 0, 0],
        w(1, 3000),
        vec![
            (mode([1, 0, 0]), coefficient(w(1, 3000), zero3())),
            (mode([2, 0, 0]), coefficient(w(-1, 6000), zero3())),
        ],
    );
    let s = SupremumScreens::evaluate(&h, PRECISION).unwrap();
    assert_eq!(s.rms_squared(), &q(7, 18000000));
    // Each coefficient is real times w, so the triangle 1/750 is exact up to
    // the three roots; the adoc pins the observed value.
    let observed: BigInt = "453709822561251284617832809909024285".parse().unwrap();
    let triangle = R::from_integer(observed) * unit();
    assert!(triangle >= rational(1, 750));
    assert_eq!(big(s.vector_triangle_upper()), triangle);
    assert!(big(s.best_upper()) >= rational(1, 750) && big(s.best_upper()) <= triangle);
    // The true supremum 1/1200 lies between.
    let sup = rational(1, 1200);
    assert!(&sup * &sup >= big(s.rms_squared()) && sup < big(s.best_upper()));
    let x = x_three_thirty_seconds();
    assert_eq!(
        (x.tolerance(), x.ball(), x.eta()),
        (&q(1, 500), &q(18543441, 25000000000), &q(51, 100000000000))
    );
    assert_eq!(x.torus_threshold(), &q(68543441, 25000000000));
    let verdict = s.judge(&x).unwrap();
    assert_eq!(verdict.judgment(), ScreenJudgment::Undecided);
    assert_eq!(verdict.physical().torus(), ScreenTorusStatus::Unjudged);
    assert_eq!(verdict.physical().native(), ScreenNativeStatus::Unjudged);
    // The degenerate box gives the same verdict.
    let boxed = SupremumScreens::evaluate_box(&h.to_box(), PRECISION).unwrap();
    assert_eq!(boxed.judge(&x), Ok(verdict.clone()));
    assert_eq!(verdict.evidence(), SupplierEvidence::Conditional);
    assert_eq!(verdict.room(), &x_three_thirty_seconds());
    // The same polynomial against the Y room of the same age.
    let y = room(
        Axis3::Y,
        (3, 32),
        (1, 500),
        (18543441, 25000000000),
        (51, 100000000000),
    );
    assert_eq!(s.judge(&y), Err(CertificateRefusal::AxisMismatch));
}

/// Rotating vector `J = (cos 2 pi t, sin 2 pi t, 0)/1000`.
#[test]
fn rotating_vector_is_decided_by_the_gram_triangle_alone() {
    let j = polynomial_at(
        Axis3::X,
        (1, 16),
        [1, 0, 0],
        zero3(),
        vec![(
            mode([1, 0, 0]),
            coefficient(
                [q(1, 2000), q(0, 1), q(0, 1)],
                [q(0, 1), q(-1, 2000), q(0, 1)],
            ),
        )],
    );
    let s = SupremumScreens::evaluate(&j, PRECISION).unwrap();
    assert_eq!(s.rms_squared(), &q(1, 1000000));
    // The Gram maximum is the supremum 1/1000; the coefficient-norm and
    // component triangles give sqrt(2)/1000.
    let vector = big(s.vector_triangle_upper());
    assert!(vector >= rational(1, 1000));
    assert!(vector <= rational(1, 1000) + R::from_integer(6.into()) * unit());
    let component = big(s.component_triangle_upper());
    let two = rational(2, 1000000);
    assert!(&component * &component >= two);
    let below = &component - R::from_integer(4.into()) * unit();
    assert!(&below * &below < two);
    let room = room(Axis3::X, (1, 16), (1, 900), (0, 1), (0, 1));
    assert!(component > big(room.value()));
    assert_eq!(s.best_upper(), s.vector_triangle_upper());
    assert_eq!(
        s.judge(&room).unwrap().judgment(),
        ScreenJudgment::RoomSuccess
    );
}

/// spatial.mjs's synthetic circle (synthetic.mjs lines 38-41): `g_(1,0,0) =
/// (1/2, -i/2, 0)`, RMS and best upper exactly one, component above one.
#[test]
fn synthetic_circle_is_exact() {
    let circle = polynomial_at(
        Axis3::Y,
        (1, 16),
        [1, 0, 0],
        zero3(),
        vec![(
            mode([1, 0, 0]),
            coefficient([q(1, 2), q(0, 1), q(0, 1)], [q(0, 1), q(-1, 2), q(0, 1)]),
        )],
    );
    let s = SupremumScreens::evaluate(&circle, PRECISION).unwrap();
    assert_eq!(s.rms_squared(), &q(1, 1));
    assert_eq!(s.best_upper(), &q(1, 1));
    assert!(big(s.component_triangle_upper()) > rational(1, 1));
    let refuted = room(Axis3::Y, (1, 16), (1, 2), (0, 1), (0, 1));
    let verdict = s.judge(&refuted).unwrap();
    assert_eq!(verdict.judgment(), ScreenJudgment::RoomRefuted);
    // With B = eta = 0 the refuted room is also physical failure; a room
    // refuted only through B is not.
    assert_eq!(
        verdict.physical().torus(),
        ScreenTorusStatus::FailureSomewhere
    );
    assert_eq!(
        verdict.physical().native(),
        ScreenNativeStatus::FailureSomewhere
    );
    let through_ball = room(Axis3::Y, (1, 16), (3, 4), (1, 2), (0, 1));
    let verdict = s.judge(&through_ball).unwrap();
    assert_eq!(verdict.judgment(), ScreenJudgment::RoomRefuted);
    assert_eq!(verdict.physical().torus(), ScreenTorusStatus::Unjudged);
    assert_eq!(verdict.physical().native(), ScreenNativeStatus::Unjudged);
    assert_eq!(
        s.judge(&room(Axis3::Y, (1, 16), (1, 1), (0, 1), (0, 1)))
            .unwrap()
            .judgment(),
        ScreenJudgment::RoomSuccess
    );
}

/// Real unit modes on orthogonal axes: `R_G^2 = 4 = r^2` at `r = 2`, and
/// refutation is strict, so the screens leave the room undecided.
#[test]
fn rms_equal_to_the_room_is_undecided() {
    let real = |j: usize| {
        let mut re = zero3();
        re[j] = q(1, 1);
        coefficient(re, zero3())
    };
    let p = polynomial_at(
        Axis3::Z,
        (1, 16),
        [1, 1, 0],
        zero3(),
        vec![(mode([1, 0, 0]), real(0)), (mode([0, 1, 0]), real(1))],
    );
    let s = SupremumScreens::evaluate(&p, PRECISION).unwrap();
    assert_eq!(s.rms_squared(), &q(4, 1));
    let room = room(Axis3::Z, (1, 16), (2, 1), (0, 1), (0, 1));
    assert_eq!(room.value(), &q(2, 1));
    assert!(big(s.best_upper()) > rational(2, 1));
    assert_eq!(
        s.judge(&room).unwrap().judgment(),
        ScreenJudgment::Undecided
    );
}

fn point_box(x: CertificateRational) -> SupremumInterval {
    SupremumInterval::point(x)
}

/// `synthetic_sine_example.json`: rows `g_(+-4,0,0) = -+ i/500 e_x`, band
/// `(8, 9, 10)`, all five supplier flags true.
fn synthetic_sine_rows(im_x: [SupremumInterval; 2]) -> Vec<SymmetricRow> {
    let [minus, plus] = im_x;
    let row = |mode, im_x| {
        let mut vector = BoxCoefficient {
            re: std::array::from_fn(|_| point_box(CertificateRational::zero())),
            im: std::array::from_fn(|_| point_box(CertificateRational::zero())),
        };
        vector.im[0] = im_x;
        SymmetricRow { mode, vector }
    };
    vec![row([-4, 0, 0], minus), row([4, 0, 0], plus)]
}

fn suppliers() -> SupplierFlags {
    SupplierFlags {
        coefficients_enclose_g: true,
        actual_g_is_conjugate_symmetric: true,
        unlisted_coefficients_are_exact_zero: true,
        b_bounds_f_minus_f_core_on_full_torus: true,
        eta_bounds_c_pair_minus_e_on_native_domain: true,
    }
}

/// The bundle's `synthetic_sine_screen.json`: triangle `1/250` (here up to
/// the dyadic roots), RMS squared `1/125000`, and
/// `certified_failure_somewhere_conditional_on_suppliers` on both levels
/// at `B = eta = 0`, `tau = 1/500`; at `B = 1/1000` the full torus is open.
#[test]
fn synthetic_sine_fold_reproduces_the_bundle_screen() {
    let rows = synthetic_sine_rows([point_box(q(1, 500)), point_box(q(-1, 500))]);
    let folded = fold_symmetric_rows(Axis3::X, q(3, 32), [8, 9, 10], &rows, suppliers()).unwrap();
    assert_eq!(folded.evidence(), SupplierEvidence::Conditional);
    let s = SupremumScreens::evaluate_box(folded.polynomial(), PRECISION).unwrap();
    assert_eq!(s.rms_squared(), &q(1, 125000));
    let triangle = rational(1, 250);
    for upper in [s.vector_triangle_upper(), s.component_triangle_upper()] {
        let upper = big(upper);
        assert!(upper >= triangle && upper <= &triangle + R::from_integer(8.into()) * unit());
    }
    let verdict = s
        .judge(&room(Axis3::X, (3, 32), (1, 500), (0, 1), (0, 1)))
        .unwrap();
    assert_eq!(verdict.judgment(), ScreenJudgment::RoomRefuted);
    assert_eq!(
        verdict.physical().torus(),
        ScreenTorusStatus::FailureSomewhere
    );
    assert_eq!(
        verdict.physical().native(),
        ScreenNativeStatus::FailureSomewhere
    );
    assert_eq!(verdict.evidence(), SupplierEvidence::Conditional);
    let lambda: R = "3282198849043743862235398257379052899566117473261665841000625/\
                     3282198849043743646942087236035013749713171521343024785788839"
        .parse()
        .unwrap();
    assert_eq!(big(verdict.norming_factor().value()), lambda);
    let ball = s
        .judge(&room(Axis3::X, (3, 32), (1, 500), (1, 1000), (0, 1)))
        .unwrap();
    assert_eq!(ball.physical().torus(), ScreenTorusStatus::Unjudged);
    assert_eq!(ball.physical().native(), ScreenNativeStatus::Unjudged);
    // Widening the coefficient's interval across zero drops the RMS lower to
    // zero and keeps the uppers.
    let wide = |lo, hi| SupremumInterval::new(q(lo, 500), q(hi, 500)).unwrap();
    let rows = synthetic_sine_rows([wide(-1, 1), wide(-1, 1)]);
    let folded = fold_symmetric_rows(Axis3::X, q(3, 32), [8, 9, 10], &rows, suppliers()).unwrap();
    let widened = SupremumScreens::evaluate_box(folded.polynomial(), PRECISION).unwrap();
    assert!(widened.rms_squared().is_zero());
    assert_eq!(widened.best_upper(), s.best_upper());
    let mut unpaired = synthetic_sine_rows([point_box(q(1, 500)), point_box(q(1, 500))]);
    assert_eq!(
        fold_symmetric_rows(Axis3::X, q(3, 32), [8, 9, 10], &unpaired, suppliers()).map(|_| ()),
        Err(CertificateRefusal::ConjugateMismatch { mode: [4, 0, 0] })
    );
    unpaired.truncate(1);
    assert_eq!(
        fold_symmetric_rows(Axis3::X, q(3, 32), [8, 9, 10], &unpaired, suppliers()).map(|_| ()),
        Err(CertificateRefusal::UnpairedMode { mode: [-4, 0, 0] })
    );
}

/// `||G(x)||^2` at `x in (Z/4)^3`, where every phase is a power of `i`.
fn sampled_squared(p: &SupremumPolynomial, x: [i32; 3]) -> R {
    let mut value: [R; 3] = std::array::from_fn(|j| big(&p.zero()[j]));
    for (l, g) in p.modes() {
        let l = l.mode();
        let quarter = (0..3).map(|j| l[j] * x[j]).sum::<i32>().rem_euclid(4);
        let (cos, sin) = [(1, 0), (0, 1), (-1, 0), (0, -1)][quarter as usize];
        for (j, v) in value.iter_mut().enumerate() {
            let term = big(&g.re[j]) * R::from_integer(cos.into())
                - big(&g.im[j]) * R::from_integer(sin.into());
            *v += R::from_integer(2.into()) * term;
        }
    }
    value.iter().map(|v| v * v).sum()
}

fn polynomial() -> impl Strategy<Value = SupremumPolynomial> {
    let part = || (-200_i128..200, 1_u128..40).prop_map(|(n, d)| q(n, d));
    let vector = move || proptest::array::uniform3(part());
    let modes = proptest::collection::vec(
        (proptest::array::uniform3(-2_i32..=2), vector(), vector()),
        0..5,
    );
    (vector(), modes).prop_map(|(zero, modes)| {
        let unique: BTreeMap<_, _> = modes
            .into_iter()
            .filter_map(|(l, re, im)| {
                Some((PositiveRepresentative::new(l).ok()?, coefficient(re, im)))
            })
            .collect();
        polynomial_at(
            Axis3::Z,
            (3, 32),
            [2, 2, 2],
            zero,
            unique.into_iter().collect(),
        )
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn rms_is_below_the_best_upper(p in polynomial()) {
        let s = SupremumScreens::evaluate(&p, 64).unwrap();
        let (rms, vector, component, best) = (
            big(s.rms_squared()),
            big(s.vector_triangle_upper()),
            big(s.component_triangle_upper()),
            big(s.best_upper()),
        );
        prop_assert!(rms <= &best * &best);
        let lower = big(s.rms_lower());
        prop_assert!(&lower * &lower <= rms);
        prop_assert_eq!(best, vector.min(component));
    }

    #[test]
    fn best_upper_bounds_sampled_values(
        p in polynomial(),
        points in proptest::collection::vec(proptest::array::uniform3(0_i32..4), 1..6),
    ) {
        let best = big(SupremumScreens::evaluate(&p, 64).unwrap().best_upper());
        for x in points {
            prop_assert!(sampled_squared(&p, x) <= &best * &best);
        }
    }
}
