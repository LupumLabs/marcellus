//! Terminal comparison boundary for the exact N4 fixture operands.
//!
//! The tests use the exact constants below. See
//! `docs/periodic-terminal-verdict.adoc` for the comparison.
use navier::cartesian::{
    Axis3, AxisPressure3, CERTIFICATE_LIMBS, CandidateWords, CentreBound, CentreJudgment,
    CertificateRational, CertificateRefusal, ExactDecimal, ExactRational3, FieldClass,
    ForcingConvention, GaugeRule, InitialSineMode3, PatchOrientation3, PeriodicPatch3,
    RationalTurn3, SharpSurface3, SupplierEvidence, TerminalJudgment, TerminalMode3,
    TerminalProblem3, TerminalVerdict, TractionTolerance, TruthEnclosure, TurnSpan3,
    compare_terminal,
};
use navier::reference::{NonZeroRegister, Register};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as R;
use proptest::prelude::*;

pub(super) const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

// results/terminal_N4_M20.json `positive_K`: the N4 finite instrument box.
#[rustfmt::skip]
pub(super) const POSITIVE_K: [[[&str; 2]; 3]; 3] = [
    [
        ["0.021053302200336010010938087275018584", "0.021053302200336010010938087275018585"],
        ["0.000753063841326014671919697970584465", "0.000753063841326014671919697970584466"],
        ["-0.024015876692498689052815721197551294", "-0.024015876692498689052815721197551293"],
    ],
    [
        ["0.033902514991978098217764815541937457", "0.033902514991978098217764815541937458"],
        ["0.149257563262760831154552341928158486", "0.149257563262760831154552341928158487"],
        ["-0.002094857298874468538475299177549540", "-0.002094857298874468538475299177549539"],
    ],
    [
        ["-0.000085586259878723674537375490528189", "-0.000085586259878723674537375490528188"],
        ["0.006666767353857488592571932872642674", "0.006666767353857488592571932872642675"],
        ["0.002486643798983987257672786484057919", "0.002486643798983987257672786484057920"],
    ],
];
// results/terminal_N4_M20.json `B_global`, spelled as the exact decimals of
// 642859494379990088173/10^24, 428572996253326725449/10^24, 25714379775199603527/10^23.
const B_GLOBAL: [&str; 3] = [
    "0.000642859494379990088173",
    "0.000428572996253326725449",
    "0.00025714379775199603527",
];
const B_GLOBAL_EXACT: [&str; 3] = [
    "642859494379990088173/1000000000000000000000000",
    "428572996253326725449/1000000000000000000000000",
    "25714379775199603527/100000000000000000000000",
];
// results/compact_summary.json `truth.*.words`, positive normals.
pub(super) const WORDS: [[u64; 3]; 3] = [
    [0x3f958eff31b167ed, 0x3f48ad2848ff7046, 0xbf98979e33ea8c38],
    [0x3fa15baba2490f67, 0x3fc31adf3072756f, 0xbf61293bf2d49ad7],
    [0xbf166f98bfa876ae, 0x3f7b4e9cbc13e660, 0x3f645edeb963d6e1],
];
// results/returned_centres_N4_M20.json `positive.*.candidate_judgment`
// `D_lo_squared_exact` and `D_hi_squared_exact`; `negative.*` is identical.
#[rustfmt::skip]
const SQUARES: [[&str; 2]; 3] = [
    ["1114890130268250369748372707673817118355833907142741/900719925474099200000000000000000000000000000000000000000000000000000000000000000000000", "5574450651341251860856356800691677461355885917561257/4503599627370496000000000000000000000000000000000000000000000000000000000000000000000000"],
    ["77503723532313099151080537530426993669144911389766769/1125899906842624000000000000000000000000000000000000000000000000000000000000000000000000", "77503723532313099170642496643153864755560037734790257/1125899906842624000000000000000000000000000000000000000000000000000000000000000000000000"],
    ["8506352352580787903460245358280933779608089745528189/57646075230342348800000000000000000000000000000000000000000000000000000000000000000000000", "42531761762903939753967879367967817367167224898906993/288230376151711744000000000000000000000000000000000000000000000000000000000000000000000000"],
];
// results/terminal_N4_M20.json `midpoint_global_test.*.half_diagonal_squared`.
const HALF_DIAGONAL_SQUARED: &str =
    "3/4000000000000000000000000000000000000000000000000000000000000000000000000";
// results/sharp_box_membership_adverse.json: constructed in-box X words and
// `comparison_against_N4_global_truth`.
const ADVERSE_WORDS: [u64; 3] = [0x3f979b589cf2cf47, 0x3f6688d7a5982347, 0xbf968bf347716f6f];
#[rustfmt::skip]
const ADVERSE_SQUARES: [&str; 2] = ["2698200844740848203606234155817415338057572385665709487061608699893044730876688029/225179981368524800000000000000000000000000000000000000000000000000000000000000000000000", "13491004223704241018031170779087090191183342530407259652373624147432617833478902033/1125899906842624000000000000000000000000000000000000000000000000000000000000000000000000"];
// independent/consumer_controls.json `supplied_*`: benchmark ball uppers and B - tau.
const SUPPLIED_B: [&str; 3] = ["0.006521726938", "0.004347817959", "0.002608690776"];
#[rustfmt::skip]
const SUPPLIED_EXCESS: [&str; 3] = ["2260863469/500000000000", "2347817959/1000000000000", "76086347/125000000000"];

pub(super) fn q(n: i128, d: i128) -> ExactRational3 {
    ExactRational3::new(n, d).unwrap()
}
pub(super) fn t(n: u32, d: u32) -> RationalTurn3 {
    RationalTurn3::new(n, d).unwrap()
}
fn r(n: i128, d: u128) -> CertificateRational {
    CertificateRational::new(n, d).unwrap()
}
pub(super) fn dec(text: &str) -> CertificateRational {
    ExactDecimal::parse(text).unwrap().into_rational()
}
fn word(value: u64) -> CertificateRational {
    CertificateRational::from_binary64(value).unwrap()
}
pub(super) fn big(value: &CertificateRational) -> R {
    value.to_string().parse().unwrap()
}
pub(super) fn from_big(value: &R) -> CertificateRational {
    let limbs = |n: &BigInt| {
        let mut out = [0_u64; CERTIFICATE_LIMBS];
        for (slot, digit) in out.iter_mut().zip(n.magnitude().to_u64_digits()) {
            *slot = digit;
        }
        Register::from_limbs(out)
    };
    CertificateRational::from_parts(
        value.numer().sign() == Sign::Minus,
        &limbs(value.numer()),
        &NonZeroRegister::new(limbs(value.denom())).unwrap(),
    )
}
/// A verdict without its identity: the judged surface and words differ
/// under negation, the decision and its operands do not.
fn decision(v: &TerminalVerdict) -> (TerminalJudgment, [CertificateRational; 4], SupplierEvidence) {
    let operands = [
        v.lower_squared(),
        v.upper_squared(),
        v.radius(),
        v.tolerance(),
    ];
    (v.judgment(), operands.map(Clone::clone), v.evidence())
}
fn tau() -> TractionTolerance {
    TractionTolerance::new(r(1, 500)).unwrap()
}

/// The fixture problem with the given viscosity and first phase.
#[rustfmt::skip]
pub(super) fn problem_with(viscosity: ExactRational3, first_phase: RationalTurn3) -> TerminalProblem3 {
    problem_at(viscosity, first_phase, q(1, 5))
}
/// The fixture at terminal time `time`.
#[rustfmt::skip]
pub(super) fn problem_at(viscosity: ExactRational3, first_phase: RationalTurn3, time: ExactRational3) -> TerminalProblem3 {
    let mode = |k, v, phi, p| TerminalMode3::new(InitialSineMode3::new(k, v, phi), p);
    TerminalProblem3::new(
        [q(2, 1), q(3, 1), q(5, 1)],
        viscosity,
        time,
        [
            mode([1, 1, 1], [q(1, 10), q(-3, 10), q(1, 4)], first_phase, q(1, 10)),
            mode([1, -1, 2], [q(1, 20), q(9, 40), q(1, 8)], t(2, 9), q(-7, 100)),
            mode([2, 1, -1], [q(1, 25), q(-3, 50), q(1, 10)], t(3, 11), q(1, 25)),
        ],
        [
            AxisPressure3::new(q(2, 25), t(1, 13)),
            AxisPressure3::new(q(3, 50), t(2, 17)),
            AxisPressure3::new(q(-1, 20), t(3, 19)),
        ],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap()
}
pub(super) fn problem() -> TerminalProblem3 {
    problem_with(q(1, 20), t(1, 7))
}
/// Plane 7/20, starts (9/10, 22/25), spans (4/15, 6/25), positive normal.
pub(super) fn surface(problem: &TerminalProblem3, axis: Axis3) -> SharpSurface3 {
    let patch = PeriodicPatch3::new(
        axis,
        PatchOrientation3::Positive,
        t(7, 20),
        [t(9, 10), t(22, 25)],
        [
            TurnSpan3::new(4, 15).unwrap(),
            TurnSpan3::new(6, 25).unwrap(),
        ],
    );
    SharpSurface3::new(problem, patch).unwrap()
}
pub(super) fn candidate(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
    words: [u64; 3],
) -> CandidateWords {
    CandidateWords::new(
        problem.id().clone(),
        surface.id().clone(),
        problem.time(),
        GaugeRule::MeanZero,
        words,
    )
}
fn global(problem: &TerminalProblem3, axis: usize) -> TruthEnclosure {
    TruthEnclosure::new(
        problem,
        &surface(problem, AXES[axis]),
        POSITIVE_K[axis].map(|[lo, hi]| [dec(lo), dec(hi)]),
        dec(B_GLOBAL[axis]),
        SupplierEvidence::Admitted,
    )
    .unwrap()
}
/// A point box at `at` on the positive X surface with ball `radius`.
fn point(
    problem: &TerminalProblem3,
    at: [CertificateRational; 3],
    radius: CertificateRational,
    evidence: SupplierEvidence,
) -> TruthEnclosure {
    TruthEnclosure::new(
        problem,
        &surface(problem, Axis3::X),
        at.map(|c| [c.clone(), c]),
        radius,
        evidence,
    )
    .unwrap()
}
#[test]
fn problem_and_surface_identity() {
    let first = problem();
    let second = problem();
    assert_eq!(first.id(), second.id());
    assert_eq!(first.id().as_bytes(), second.id().as_bytes());
    assert_ne!(first.id(), problem_with(q(1, 25), t(1, 7)).id());
    assert_ne!(first.id(), problem_with(q(1, 20), t(1, 8)).id());
    for (axis, area) in AXES.into_iter().zip(["24/25", "16/25", "48/125"]) {
        let positive = surface(&first, axis);
        assert_eq!(positive.area().to_string(), area);
        assert_eq!(
            positive.id().as_bytes(),
            surface(&second, axis).id().as_bytes()
        );
        assert_eq!(positive.problem(), first.id());
        let negative = positive.reversed();
        assert_eq!(negative.orientation(), PatchOrientation3::Negative);
        assert_ne!(negative.id(), positive.id());
        assert_eq!(negative.area(), positive.area());
        // Equal geometry and lengths on a problem differing only in nu.
        assert_ne!(
            surface(&problem_with(q(1, 25), t(1, 7)), axis).id(),
            positive.id()
        );
    }
}

fn assert_success(verdict: &TerminalVerdict, axis: usize) {
    assert_eq!(verdict.judgment(), TerminalJudgment::Success, "axis {axis}");
    assert_eq!(verdict.lower_squared().to_string(), SQUARES[axis][0]);
    assert_eq!(verdict.upper_squared().to_string(), SQUARES[axis][1]);
    assert_eq!(verdict.radius().to_string(), B_GLOBAL_EXACT[axis]);
    assert_eq!(verdict.tolerance().to_string(), "1/500");
    assert_eq!(verdict.evidence(), SupplierEvidence::Admitted);
}

#[test]
fn bundle_words_meet_tolerance_on_all_six_surfaces() {
    let p = problem();
    for (axis, returned) in WORDS.into_iter().enumerate() {
        let enclosure = global(&p, axis);
        let words = candidate(&p, enclosure.surface(), returned);
        let positive = compare_terminal(&enclosure, &words, &tau()).unwrap();
        assert_success(&positive, axis);
        let negated = words.negated();
        // returned_centres_N4_M20.json `negative.X.components[0]` is bf958eff31b167ed.
        assert_eq!(negated.words()[0], returned[0] ^ (1 << 63));
        let negative = compare_terminal(&enclosure.reversed(), &negated, &tau()).unwrap();
        assert_success(&negative, axis);
        assert_eq!(decision(&negative), decision(&positive));
        assert_eq!(negative.surface(), &positive.surface().reversed());
        assert_eq!(negative.words(), negated.words());
        let half = enclosure.half_diagonal_squared().unwrap();
        assert_eq!(half.to_string(), HALF_DIAGONAL_SQUARED);
        assert!(enclosure.midpoint_meets(&tau()).unwrap());
        assert!(enclosure.reversed().midpoint_meets(&tau()).unwrap());
    }
    eprintln!("STOKES3_TERMINAL_VERDICT six surfaces success, D_hi/D_lo match packet");
}

#[test]
fn consumer_controls() {
    let p = problem();
    let s = surface(&p, Axis3::X);
    let zero = candidate(&p, &s, [0; 3]);
    // Upper success: D_hi = 1/1250, B = 1/1000, and 1/1250 + 1/1000 = 9/5000 < 1/500.
    let near = point(
        &p,
        [r(-1, 1250), r(0, 1), r(0, 1)],
        r(1, 1000),
        SupplierEvidence::Admitted,
    );
    let verdict = compare_terminal(&near, &zero, &tau()).unwrap();
    assert_eq!(verdict.judgment(), TerminalJudgment::Success);
    assert_eq!(verdict.upper_squared(), &r(1, 1_562_500));
    // Lower failure: D_lo = 1/250, B = 1/1000, and 1/250 - 1/1000 = 3/1000 > 1/500.
    let far = point(
        &p,
        [r(-1, 250), r(0, 1), r(0, 1)],
        r(1, 1000),
        SupplierEvidence::Admitted,
    );
    let verdict = compare_terminal(&far, &zero, &tau()).unwrap();
    assert_eq!(verdict.judgment(), TerminalJudgment::LowerFailure);
    assert_eq!(verdict.lower_squared(), &r(1, 62_500));
    // Membership is no accuracy premise: K = [-1,1] x 0 x 0, B = 0, c = (1,0,0).
    let wide = TruthEnclosure::new(
        &p,
        &s,
        [[r(-1, 1), r(1, 1)], [r(0, 1), r(0, 1)], [r(0, 1), r(0, 1)]],
        r(0, 1),
        SupplierEvidence::Admitted,
    )
    .unwrap();
    let inside = candidate(&p, &s, [1.0_f64.to_bits(), 0, 0]);
    let verdict = compare_terminal(&wide, &inside, &tau()).unwrap();
    assert_eq!(verdict.judgment(), TerminalJudgment::ValidWide);
    assert_eq!(verdict.lower_squared(), &r(0, 1));
    assert_eq!(verdict.upper_squared(), &r(4, 1));
    assert_eq!(wide.half_diagonal_squared().unwrap(), r(1, 1));
    assert!(!wide.midpoint_meets(&tau()).unwrap());
    // Supplied benchmark balls exceed tau: no candidate, even the exact
    // finite centre, can succeed; conditional evidence is carried through.
    for ((supplied, expected), returned) in SUPPLIED_B.into_iter().zip(SUPPLIED_EXCESS).zip(WORDS) {
        let radius = dec(supplied);
        let excess = big(&radius) - big(tau().value());
        assert_eq!(excess.to_string(), expected);
        let at = returned.map(word);
        let enclosure = point(&p, at, radius, SupplierEvidence::Conditional);
        assert!(!enclosure.midpoint_meets(&tau()).unwrap());
        let verdict = compare_terminal(&enclosure, &candidate(&p, &s, returned), &tau()).unwrap();
        assert_eq!(verdict.judgment(), TerminalJudgment::ValidWide);
        assert_eq!(verdict.upper_squared(), &r(0, 1));
        assert_eq!(verdict.evidence(), SupplierEvidence::Conditional);
    }
}

#[test]
fn constructed_in_box_words_are_certified_lower_failures() {
    let p = problem();
    let enclosure = global(&p, 0);
    let words = candidate(&p, enclosure.surface(), ADVERSE_WORDS);
    let verdict = compare_terminal(&enclosure, &words, &tau()).unwrap();
    assert_eq!(verdict.judgment(), TerminalJudgment::LowerFailure);
    assert_eq!(verdict.lower_squared().to_string(), ADVERSE_SQUARES[0]);
    assert_eq!(verdict.upper_squared().to_string(), ADVERSE_SQUARES[1]);
    let negative = compare_terminal(&enclosure.reversed(), &words.negated(), &tau()).unwrap();
    assert_eq!(decision(&negative), decision(&verdict));
}

#[test]
fn refusals() {
    use CertificateRefusal as Refused;
    let p = problem();
    let enclosure = global(&p, 0);
    let s = enclosure.surface().clone();
    let judge = |words: &CandidateWords| compare_terminal(&enclosure, words, &tau()).unwrap_err();
    for (bad, component) in [
        (f64::NAN, Axis3::X),
        (f64::INFINITY, Axis3::Y),
        (f64::NEG_INFINITY, Axis3::Z),
    ] {
        let mut words = WORDS[0];
        words[component.index()] = bad.to_bits();
        assert_eq!(
            judge(&candidate(&p, &s, words)),
            Refused::NonfiniteWord { component }
        );
    }
    let other = problem_with(q(1, 25), t(1, 7));
    let claim = |problem: &TerminalProblem3, time| {
        CandidateWords::new(
            problem.id().clone(),
            s.id().clone(),
            time,
            GaugeRule::MeanZero,
            WORDS[0],
        )
    };
    assert_eq!(judge(&claim(&other, p.time())), Refused::ProblemMismatch);
    let words = candidate(&p, &s, WORDS[0]);
    assert_eq!(judge(&words.negated()), Refused::SurfaceMismatch);
    let reversed = compare_terminal(&enclosure.reversed(), &words, &tau());
    assert_eq!(reversed.unwrap_err(), Refused::SurfaceMismatch);
    // consumer_controls.json binary64_T: 3602879701896397/18014398509481984 is not 1/5.
    let late = claim(&p, q(3_602_879_701_896_397, 18_014_398_509_481_984));
    assert_eq!(judge(&late), Refused::TimeMismatch);
    let enclose = |surface: &SharpSurface3, bounds, radius| {
        TruthEnclosure::new(&p, surface, bounds, radius, SupplierEvidence::Admitted).unwrap_err()
    };
    let box_ = POSITIVE_K[0].map(|[lo, hi]| [dec(lo), dec(hi)]);
    let mut swapped = box_.clone();
    swapped[2].swap(0, 1);
    let z = Axis3::Z;
    assert_eq!(
        enclose(&s, swapped, dec(B_GLOBAL[0])),
        Refused::ReversedInterval { component: z }
    );
    assert_eq!(
        enclose(&s, box_.clone(), r(-1, 1000)),
        Refused::NegativeRadius
    );
    assert_eq!(
        enclose(&surface(&other, Axis3::X), box_, r(0, 1)),
        Refused::ProblemMismatch
    );
    for text in ["", "+-1", "1e-3", "0.", ".5"] {
        assert_eq!(
            ExactDecimal::parse(text).unwrap_err(),
            Refused::MalformedDecimal,
            "{text:?}"
        );
    }
    for tolerance in [r(0, 1), r(-1, 500)] {
        let refused = TractionTolerance::new(tolerance).unwrap_err();
        assert_eq!(refused, Refused::NonPositiveTolerance);
    }
}

#[test]
fn centre_bound_is_judged_directly() {
    let p = problem();
    let s = surface(&p, Axis3::X);
    let words = candidate(&p, &s, WORDS[0]);
    let meets = CentreBound::new(&p, &s, WORDS[0], r(9, 5000), SupplierEvidence::Admitted).unwrap();
    let verdict = meets.judge(&words, &tau()).unwrap();
    assert_eq!(verdict.judgment(), CentreJudgment::Success);
    assert_eq!(verdict.bound(), &r(9, 5000));
    assert_eq!(verdict.evidence(), SupplierEvidence::Admitted);
    let misses =
        CentreBound::new(&p, &s, WORDS[0], r(3, 1000), SupplierEvidence::Conditional).unwrap();
    let verdict = misses.judge(&words, &tau()).unwrap();
    assert_eq!(verdict.judgment(), CentreJudgment::ValidWide);
    assert_eq!(verdict.evidence(), SupplierEvidence::Conditional);
    // Reversal negates the centre and keeps the bound and the judgment.
    for bound in [&meets, &misses] {
        let reversed = bound.reversed().judge(&words.negated(), &tau()).unwrap();
        assert_eq!(
            reversed.judgment(),
            bound.judge(&words, &tau()).unwrap().judgment()
        );
    }
    // The bound is on the decoded centre: +0.0 and -0.0 agree.
    let zero = CentreBound::new(&p, &s, [0, 0, 0], r(1, 1000), SupplierEvidence::Admitted).unwrap();
    let signed_zero = candidate(&p, &s, [1 << 63, 0, 1 << 63]);
    assert_eq!(
        zero.judge(&signed_zero, &tau()).unwrap().judgment(),
        CentreJudgment::Success
    );
    // The bound covers exactly its own centre.
    let other = candidate(&p, &s, WORDS[1]);
    assert_eq!(
        meets.judge(&other, &tau()).unwrap_err(),
        CertificateRefusal::CentreMismatch
    );
    assert_eq!(
        meets.judge(&words.negated(), &tau()).unwrap_err(),
        CertificateRefusal::SurfaceMismatch
    );
    assert_eq!(
        CentreBound::new(
            &p,
            &s,
            [f64::NAN.to_bits(), 0, 0],
            r(0, 1),
            SupplierEvidence::Admitted
        )
        .unwrap_err(),
        CertificateRefusal::NonfiniteWord {
            component: Axis3::X
        }
    );
    assert_eq!(
        CentreBound::new(&p, &s, WORDS[0], r(-1, 1), SupplierEvidence::Admitted).unwrap_err(),
        CertificateRefusal::NegativeRadius
    );
}

#[test]
fn shrinking_the_ball_can_prove_a_lower_failure() {
    // Point box at the origin, candidate at distance 1, tau = 1/2. With B = 1 neither
    // side decides (tau - B < 0, D_lo = 1 <= tau + B); with B = 0, D_lo > tau + B.
    let [zero, one] = [0, 1].map(|n| R::from_integer(n.into()));
    let lows = [zero.clone(), zero.clone(), zero.clone()];
    let candidate = words([0x3ff0000000000000, 0, 0]);
    let tau = TractionTolerance::new(r(1, 2)).unwrap();
    let judge = |b: &R| compare_terminal(&enclosure(&lows, &lows, b), &candidate, &tau).unwrap();
    assert_eq!(judge(&one).judgment(), TerminalJudgment::ValidWide);
    assert_eq!(judge(&zero).judgment(), TerminalJudgment::LowerFailure);
}

fn small_rational() -> impl Strategy<Value = R> {
    (-4_000_i64..4_000, 1_u64..2_000).prop_map(|(n, d)| R::new(n.into(), d.into()))
}
fn nonnegative() -> impl Strategy<Value = R> {
    (0_i64..4_000, 1_u64..200_000).prop_map(|(n, d)| R::new(n.into(), d.into()))
}
fn positive() -> impl Strategy<Value = R> {
    (1_i64..4_000, 1_u64..200_000).prop_map(|(n, d)| R::new(n.into(), d.into()))
}
/// Words whose exact values fit an admitted box endpoint.
fn moderate_word() -> impl Strategy<Value = u64> {
    (-1.0e3_f64..1.0e3).prop_map(f64::to_bits)
}
/// Moderate words plus both zeros, subnormals and magnitudes near `f64::MAX`.
fn finite_word() -> impl Strategy<Value = u64> {
    let sign = any::<bool>().prop_map(|negative| u64::from(negative) << 63);
    prop_oneof![
        moderate_word(),
        Just(0),
        Just(1 << 63),
        (sign.clone(), 1_u64..(1 << 52)).prop_map(|(s, f)| s | f),
        (sign, 0_u64..(1 << 52)).prop_map(|(s, f)| s | (0x7fe << 52) | f),
    ]
}
fn enclosure(lows: &[R; 3], widths: &[R; 3], radius: &R) -> TruthEnclosure {
    let p = problem();
    let bounds: [[CertificateRational; 2]; 3] =
        std::array::from_fn(|j| [from_big(&lows[j]), from_big(&(&lows[j] + &widths[j]))]);
    TruthEnclosure::new(
        &p,
        &surface(&p, Axis3::Y),
        bounds,
        from_big(radius),
        SupplierEvidence::Conditional,
    )
    .unwrap()
}
fn words(values: [u64; 3]) -> CandidateWords {
    let p = problem();
    candidate(&p, &surface(&p, Axis3::Y), values)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn negation_symmetry(
        lows in [small_rational(), small_rational(), small_rational()],
        widths in [nonnegative(), nonnegative(), nonnegative()],
        radius in nonnegative(),
        tolerance in positive(),
        centre in [finite_word(), finite_word(), finite_word()],
    ) {
        let enclosure = enclosure(&lows, &widths, &radius);
        let words = words(centre);
        let tau = TractionTolerance::new(from_big(&tolerance)).unwrap();
        let positive = compare_terminal(&enclosure, &words, &tau).unwrap();
        let negative = compare_terminal(&enclosure.reversed(), &words.negated(), &tau).unwrap();
        prop_assert_eq!(decision(&positive), decision(&negative));
    }

    #[test]
    fn exclusivity_and_rule(
        lows in [small_rational(), small_rational(), small_rational()],
        widths in [nonnegative(), nonnegative(), nonnegative()],
        radius in nonnegative(),
        tolerance in positive(),
        centre in [finite_word(), finite_word(), finite_word()],
    ) {
        let enclosure = enclosure(&lows, &widths, &radius);
        let tau = TractionTolerance::new(from_big(&tolerance)).unwrap();
        let verdict = compare_terminal(&enclosure, &words(centre), &tau).unwrap();
        let (lo, hi) = (big(verdict.lower_squared()), big(verdict.upper_squared()));
        let allowance = &tolerance - &radius;
        let refusal = &tolerance + &radius;
        let success = allowance >= R::from_integer(0.into()) && hi <= &allowance * &allowance;
        let lower = lo > &refusal * &refusal;
        prop_assert!(lo <= hi);
        prop_assert!(!(success && lower));
        let expected = if success {
            TerminalJudgment::Success
        } else if lower {
            TerminalJudgment::LowerFailure
        } else {
            TerminalJudgment::ValidWide
        };
        prop_assert_eq!(verdict.judgment(), expected);
        // Independent distances from the decoded words.
        let mut near = R::from_integer(0.into());
        let mut far = R::from_integer(0.into());
        for j in 0..3 {
            let c = R::from_float(f64::from_bits(centre[j])).unwrap();
            let (l, u) = (lows[j].clone(), &lows[j] + &widths[j]);
            let zero = R::from_integer(0.into());
            let gap = (&l - &c).max(zero).max(&c - &u);
            let abs = |x: R| if x < R::from_integer(0.into()) { -x } else { x };
            let reach = abs(&c - &l).max(abs(&c - &u));
            near += &gap * &gap;
            far += &reach * &reach;
        }
        prop_assert_eq!(lo, near);
        prop_assert_eq!(hi, far);
    }

    #[test]
    fn monotonicity(
        lows in [small_rational(), small_rational(), small_rational()],
        widths in [nonnegative(), nonnegative(), nonnegative()],
        radius in nonnegative(),
        shrink in (0_u64..=64).prop_map(|k| R::new(k.into(), 64.into())),
        tolerance in positive(),
        centre in [finite_word(), finite_word(), finite_word()],
        inside in [moderate_word(), moderate_word(), moderate_word()],
        margins in [nonnegative(), nonnegative(), nonnegative(), nonnegative(), nonnegative(), nonnegative()],
    ) {
        let tau = TractionTolerance::new(from_big(&tolerance)).unwrap();
        let words = words(centre);
        let wide = compare_terminal(&enclosure(&lows, &widths, &radius), &words, &tau).unwrap();
        let smaller = &radius * &shrink;
        let tight = compare_terminal(&enclosure(&lows, &widths, &smaller), &words, &tau).unwrap();
        if wide.judgment() == TerminalJudgment::Success {
            prop_assert_eq!(tight.judgment(), TerminalJudgment::Success);
        }
        // Shrinking the ball lowers tau + B, so a proved lower failure stays proved.
        if wide.judgment() == TerminalJudgment::LowerFailure {
            prop_assert_eq!(tight.judgment(), TerminalJudgment::LowerFailure);
        }
        // A box containing the candidate, widened further, is never a lower failure.
        let words = self::words(inside);
        let c: [R; 3] = inside.map(|w| R::from_float(f64::from_bits(w)).unwrap());
        let inner_lows: [R; 3] = std::array::from_fn(|j| &c[j] - &margins[j]);
        let inner: [R; 3] = std::array::from_fn(|j| &margins[j] + &margins[j + 3]);
        let outer_lows: [R; 3] = std::array::from_fn(|j| &inner_lows[j] - &margins[j + 3]);
        let outer: [R; 3] = std::array::from_fn(|j| &inner[j] + &margins[j + 3] + &margins[j]);
        for (l, w) in [(&inner_lows, &inner), (&outer_lows, &outer)] {
            let verdict = compare_terminal(&enclosure(l, w, &radius), &words, &tau).unwrap();
            prop_assert_ne!(verdict.judgment(), TerminalJudgment::LowerFailure);
            prop_assert_eq!(big(verdict.lower_squared()), R::from_integer(0.into()));
        }
    }

    #[test]
    fn decimal_round_trip(negative in any::<bool>(), magnitude in any::<u64>(), places in 0_u32..30) {
        let scale = BigInt::from(10).pow(places);
        let digits = format!("{magnitude:0>width$}", width = places as usize + 1);
        let (whole, fraction) = digits.split_at(digits.len() - places as usize);
        let sign = if negative { "-" } else { "" };
        let text = if places == 0 { format!("{sign}{whole}") } else { format!("{sign}{whole}.{fraction}") };
        let mut expected = R::new(magnitude.into(), scale);
        if negative {
            expected = -expected;
        }
        prop_assert_eq!(big(&dec(&text)), expected.clone());
        prop_assert_eq!(dec(&text), from_big(&expected));
    }
}
