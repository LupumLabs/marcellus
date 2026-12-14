use super::super::super::super::problem::{AxisPressure3, TerminalProblem3};
use super::super::super::super::support::SupportLattice;
use super::super::super::super::tests::{big, problem, surface};
use super::*;
use crate::cartesian::{Axis3, ExactRational3, TurnSpan3};
use num_rational::BigRational;

fn rational(word: &str) -> BigRational {
    word.parse().unwrap()
}

fn with_axes(base: &TerminalProblem3, axis_pressure: [AxisPressure3; 3]) -> TerminalProblem3 {
    TerminalProblem3::new(
        base.lengths(),
        base.viscosity(),
        ExactRational3::new(1, 16).unwrap(),
        *base.modes(),
        axis_pressure,
        base.gauge(),
        base.forcing(),
        base.field_class(),
    )
    .unwrap()
}

fn fixture() -> TerminalProblem3 {
    let base = problem();
    with_axes(&base, *base.axis_pressure())
}

fn archived_fixture() -> (ExactRational3, [BigRational; 2], [ArchivedNormalMode; 31]) {
    let exact = |word: &str| {
        let (numerator, denominator) = word.split_once('/').unwrap();
        ExactRational3::new(numerator.parse().unwrap(), denominator.parse().unwrap()).unwrap()
    };
    let mut lines = include_str!("archived-second-normal.txt").lines();
    let duration = exact(lines.next().unwrap());
    let mut bounds = lines.next().unwrap().split_ascii_whitespace();
    let archive = std::array::from_fn(|_| rational(bounds.next().unwrap()));
    assert!(bounds.next().is_none());
    let rows = std::array::from_fn(|_| {
        let mut words = lines.next().unwrap().split_ascii_whitespace();
        let raw = std::array::from_fn(|_| words.next().unwrap().parse().unwrap());
        let coefficients =
            std::array::from_fn(|_| std::array::from_fn(|_| exact(words.next().unwrap())));
        assert!(words.next().is_none());
        ArchivedNormalMode { raw, coefficients }
    });
    assert!(lines.next().is_none());
    (duration, archive, rows)
}

#[test]
fn archived_second_slab_normal_contains_the_independent_signed_reference() {
    let problem = fixture();
    let positive = surface(&problem, Axis3::X);
    assert_eq!(problem.time(), ExactRational3::new(1, 16).unwrap());
    assert_eq!(big(positive.area()), rational("24/25"));
    let (duration, [archive_low, archive_high], rows) = archived_fixture();
    let signed = archived_signed_normal(&problem, &positive, duration, &rows).unwrap();
    assert_eq!(
        archived_signed_normal(&problem, &positive.reversed(), duration, &rows).unwrap(),
        [signed[1].negate(), signed[0].negate()]
    );
    let [lower, upper] = signed.each_ref().map(big);
    assert!(lower <= archive_low && archive_low <= archive_high && archive_high <= upper);
    let ceiling = rational("20020325/1000000000");
    assert!(upper < ceiling);
    let radius = CertificateRational::new(145, 1_000_000).unwrap();
    let linear = CertificateRational::new(863, 1000)
        .unwrap()
        .multiply(&radius)
        .unwrap();
    let quadratic = CertificateRational::new(12, 25)
        .unwrap()
        .multiply(&radius)
        .unwrap()
        .multiply(&radius)
        .unwrap();
    let widening = linear.add(&quadratic).unwrap();
    let oracle_radius = rational("145/1000000");
    assert_eq!(
        big(&widening),
        rational("863/1000") * &oracle_radius + rational("12/25") * &oracle_radius * &oracle_radius
    );
    let bounds = [
        signed[0].subtract(&widening).unwrap(),
        signed[1].add(&widening).unwrap(),
    ];
    let tolerance = TractionTolerance::new(CertificateRational::new(1, 500).unwrap()).unwrap();
    let fine_word = 0x3f96_b275_4766_98f2;
    let fine = compare_normal_word(fine_word, Axis3::X, &bounds, &tolerance).unwrap();
    assert_eq!(fine.word, fine_word);
    assert_eq!(fine.judgment, TerminalJudgment::LowerFailure);
    assert_eq!(fine.evidence, SupplierEvidence::Conditional);
    assert!(big(&fine.signed_error[0]) - rational("1/500") > rational("19668/1000000000"));
    let pair = compare_normal_word(0x3f94_adcc_b2bf_0136, Axis3::X, &bounds, &tolerance).unwrap();
    assert_eq!(pair.judgment, TerminalJudgment::Success);

    // The earlier single quadratic also fits the coarse ceiling, but it is
    // strictly below the archived interval and cannot supply this endpoint.
    let earlier = signed_normal(&DegreeTwo::new(&problem).unwrap(), &positive).unwrap();
    assert!(big(&earlier[1]) < lower && big(&earlier[1]) < ceiling);
}

#[test]
fn archived_signed_normal_refuses_other_inputs() {
    let problem = fixture();
    let positive = surface(&problem, Axis3::X);
    let (duration, _, mut rows) = archived_fixture();
    let mut axes = *problem.axis_pressure();
    axes[0] = AxisPressure3::new(ExactRational3::ZERO, axes[0].phase());
    let other = with_axes(&problem, axes);
    assert_eq!(
        archived_signed_normal(&other, &surface(&other, Axis3::X), duration, &rows),
        Err(CertificateRefusal::ProblemMismatch)
    );
    assert_eq!(
        archived_signed_normal(&problem, &surface(&problem, Axis3::Y), duration, &rows),
        Err(CertificateRefusal::SurfaceMismatch)
    );
    assert_eq!(
        archived_signed_normal(&problem, &positive, problem.time(), &rows),
        Err(CertificateRefusal::TimeMismatch)
    );
    rows.swap(0, 1);
    assert_eq!(
        archived_signed_normal(&problem, &positive, duration, &rows),
        Err(CertificateRefusal::ReferenceShape)
    );
    rows.swap(0, 1);
    rows[0].coefficients[0][0] = ExactRational3::integer(1);
    assert_eq!(
        archived_signed_normal(&problem, &positive, duration, &rows),
        Err(CertificateRefusal::Divergence { mode: 0 })
    );
}

#[test]
fn degree_two_signed_normal_matches_the_original_wrapped_patch() {
    let problem = fixture();
    let surface = surface(&problem, Axis3::X);
    let patch = surface.patch();
    assert_eq!(patch.starts()[0], RationalTurn3::new(9, 10).unwrap());
    assert_eq!(patch.starts()[1], RationalTurn3::new(22, 25).unwrap());
    assert_eq!(
        patch.spans(),
        [
            TurnSpan3::new(4, 15).unwrap(),
            TurnSpan3::new(6, 25).unwrap()
        ]
    );
    let normal = TerminalNormal::primary(&problem, &surface).unwrap();
    let [low, high] = &normal.proposal;
    eprintln!("STOCK_X_NORMAL_LO={low}\nSTOCK_X_NORMAL_HI={high}");
    let reference = DegreeTwo::new(&problem).unwrap();
    assert_eq!(
        signed_normal(&reference, &surface.reversed()).unwrap(),
        [high.negate(), low.negate()]
    );
    let [lower, upper] = &normal.bounds;
    assert!(at_most(low, high).unwrap());
    assert!(at_most(lower, upper).unwrap());
    let tolerance = TractionTolerance::new(CertificateRational::new(1, 500).unwrap()).unwrap();
    let words = |word| {
        CandidateWords::new(
            problem.id().clone(),
            surface.id().clone(),
            problem.time(),
            problem.gauge(),
            [word, f64::NAN.to_bits(), f64::INFINITY.to_bits()],
        )
    };
    // The archived pair and the prescribed-pressure-only control.
    let paired = normal
        .compare(&words(0x3f94_adcc_b2bf_0136), &tolerance)
        .unwrap();
    assert_eq!(paired.word, 0x3f94_adcc_b2bf_0136);
    assert_eq!(paired.judgment, TerminalJudgment::Success);
    assert_eq!(paired.evidence, SupplierEvidence::Conditional);
    assert!(at_most(&tolerance.value().negate(), &paired.signed_error[0]).unwrap());
    assert!(at_most(&paired.signed_error[1], tolerance.value()).unwrap());
    let control = normal
        .compare(&words(0x3fad_6e17_f530_a885), &tolerance)
        .unwrap();
    assert_eq!(control.word, 0x3fad_6e17_f530_a885);
    assert_eq!(control.judgment, TerminalJudgment::LowerFailure);
    assert!(!at_most(&control.signed_error[0], tolerance.value()).unwrap());
    let fine = normal
        .compare(&words(0x3f96_b275_4766_98f2), &tolerance)
        .unwrap();
    assert_eq!(fine.judgment, TerminalJudgment::ValidWide);
    assert!(matches!(
        normal.compare(&words(f64::NAN.to_bits()), &tolerance),
        Err(CertificateRefusal::NonfiniteWord {
            component: Axis3::X
        })
    ));
    let candidate = words(paired.word);
    assert!(matches!(
        normal.compare(&candidate.negated(), &tolerance),
        Err(CertificateRefusal::SurfaceMismatch)
    ));
    assert!(matches!(
        normal.compare(
            &CandidateWords::new(
                problem.id().clone(),
                surface.id().clone(),
                ExactRational3::new(3, 32).unwrap(),
                problem.gauge(),
                candidate.words(),
            ),
            &tolerance,
        ),
        Err(CertificateRefusal::TimeMismatch)
    ));

    // Independently generated exact report interval, coarsened outward.
    let [low, high] = [big(low), big(high)];
    assert!(rational("20013/1000000") <= low && low <= high && high <= rational("20014/1000000"));
    assert!(
        low <= rational("20013365941806/1000000000000000")
            && rational("20013365941807/1000000000000000") <= high
    );
}

#[test]
fn normal_comparison_respects_exact_tolerance_boundaries_on_both_sides() {
    let problem = fixture();
    let surface = surface(&problem, Axis3::X);
    let normal = TerminalNormal::primary(&problem, &surface).unwrap();
    let [lower, upper] = &normal.bounds;

    // Zero lies below the admitted interval and the archived pressure control lies above it.
    for (word, above) in [(0, false), (0x3fad_6e17_f530_a885, true)] {
        let centre = CertificateRational::from_binary64(word).unwrap();
        let (near, far) = if above {
            (
                centre.subtract(upper).unwrap(),
                centre.subtract(lower).unwrap(),
            )
        } else {
            (
                lower.subtract(&centre).unwrap(),
                upper.subtract(&centre).unwrap(),
            )
        };
        assert_eq!(
            near.compare(&CertificateRational::zero()).unwrap(),
            Ordering::Greater
        );
        assert_eq!(near.compare(&far).unwrap(), Ordering::Less);
        let signed_error = if above {
            [near.clone(), far.clone()]
        } else {
            [far.negate(), near.negate()]
        };
        let words = CandidateWords::new(
            problem.id().clone(),
            surface.id().clone(),
            problem.time(),
            problem.gauge(),
            [word, 0, 0],
        );

        let overlap = near.add(&far).unwrap().half().unwrap();
        let separated = near.half().unwrap();
        for (limit, expected) in [
            (far, TerminalJudgment::Success),
            (overlap, TerminalJudgment::ValidWide),
            (near, TerminalJudgment::ValidWide),
            (separated, TerminalJudgment::LowerFailure),
        ] {
            let tolerance = TractionTolerance::new(limit).unwrap();
            let verdict = normal.compare(&words, &tolerance).unwrap();
            assert_eq!(verdict.signed_error, signed_error);
            assert_eq!(verdict.judgment, expected, "word {word:#018x}");
        }
    }
}

#[test]
fn primary_normal_admission_binds_the_original_problem_and_orientation() {
    let problem = fixture();
    let stock = surface(&problem, Axis3::X);
    assert!(matches!(
        TerminalNormal::primary(&problem, &stock.reversed()),
        Err(NormalAdmissionError::Certificate(
            CertificateRefusal::SurfaceMismatch
        ))
    ));
    let mut terms = *problem.axis_pressure();
    terms[0] = AxisPressure3::new(ExactRational3::ZERO, terms[0].phase());
    let different = with_axes(&problem, terms);
    assert!(matches!(
        TerminalNormal::primary(&different, &surface(&different, Axis3::X)),
        Err(NormalAdmissionError::Certificate(
            CertificateRefusal::ProblemMismatch
        ))
    ));
    assert!(matches!(
        TerminalNormal::primary(&problem, &surface(&different, Axis3::X)),
        Err(NormalAdmissionError::Certificate(
            CertificateRefusal::ProblemMismatch
        ))
    ));
}

#[test]
fn each_finite_cap_is_checked_at_equality_and_above() {
    let time = ExactRational3::new(1, 16).unwrap();
    let q = |n, d| CertificateRational::new(n, d).unwrap();
    let zero = || std::array::from_fn(|_| CertificateRational::zero());
    let mut mass = zero();
    let mut first_moment = zero();
    mass[0] = q(818, 1000);
    first_moment[0] = q(3822, 1000);
    let defects = [
        q(152, 1 << 32),
        q(2824, 1 << 32),
        q(4704, 1000),
        q(548, 1000),
        q(494, 1000),
        q(0, 1),
        q(0, 1),
    ];
    check_finite_caps(&mass, &first_moment, &defects, time).unwrap();
    let step = q(1, 1 << 64);
    for index in 0..defects.len() {
        let mut raised = defects.clone();
        raised[index] = raised[index].add(&step).unwrap();
        assert_eq!(
            check_finite_caps(&mass, &first_moment, &raised, time),
            Err(CertificateRefusal::ReferenceBoundExceeded {
                cell: 0,
                which: ReferenceBound::Residual
            })
        );
    }
    let mut raised = mass.clone();
    raised[1] = step.clone();
    assert_eq!(
        check_finite_caps(&raised, &first_moment, &defects, time),
        Err(CertificateRefusal::ReferenceBoundExceeded {
            cell: 0,
            which: ReferenceBound::Velocity
        })
    );
    first_moment[1] = step;
    assert_eq!(
        check_finite_caps(&mass, &first_moment, &defects, time),
        Err(CertificateRefusal::ReferenceBoundExceeded {
            cell: 0,
            which: ReferenceBound::Derivative
        })
    );
}

#[test]
fn a_prescribed_axis_cosine_outside_the_lattice_changes_the_signed_value() {
    let problem = fixture();
    let mut terms = *problem.axis_pressure();
    let x = terms[0];
    terms[0] = AxisPressure3::new(ExactRational3::ZERO, x.phase());
    let missing = with_axes(&problem, terms);
    assert!(
        !SupportLattice::new(&problem, 6)
            .unwrap()
            .contains([1, 0, 0])
            .unwrap()
    );
    let reference = DegreeTwo::new(&problem).unwrap();
    let surface_of_problem = surface(&problem, Axis3::X);
    let mismatched = surface(&missing, Axis3::X);
    assert!(matches!(
        signed_normal(&reference, &mismatched),
        Err(CertificateRefusal::ProblemMismatch)
    ));
    let [lo, hi] = signed_normal(&reference, &surface_of_problem).unwrap();
    let [missing_lo, missing_hi] =
        signed_normal(&DegreeTwo::new(&missing).unwrap(), &mismatched).unwrap();
    // The omitted term is positive in the true traction at plane 7/20.
    let [lower, upper] = [big(&lo) - big(&missing_hi), big(&hi) - big(&missing_lo)];
    assert!(rational("68/1000") < lower && upper < rational("70/1000"));
}

#[test]
fn full_tangent_period_kills_an_independent_baseline_harmonic_exactly() {
    let problem = fixture();
    let mut terms = *problem.axis_pressure();
    let y = terms[1];
    terms[1] = AxisPressure3::new(ExactRational3::integer(23), y.phase());
    let changed = with_axes(&problem, terms);
    let stock = surface(&problem, Axis3::X).patch();
    let patch = PeriodicPatch3::new(
        stock.axis(),
        stock.orientation(),
        stock.plane(),
        stock.starts(),
        [TurnSpan3::full(), stock.spans()[1]],
    );
    let bound = |p| {
        signed_normal(
            &DegreeTwo::new(p).unwrap(),
            &SharpSurface3::new(p, patch).unwrap(),
        )
        .unwrap()
    };
    assert_eq!(bound(&problem), bound(&changed));
}
