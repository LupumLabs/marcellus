//! The angular pressure multiplier on the N4 support, its bridge
//! rows and the discriminator ledger.
//!
//! The exact constants below exercise the bridge checks and the scenario ledger.
//! See `docs/periodic-terminal-pressure.adoc` for the pressure bounds.
use super::terminal_continuation::{
    ANALYTIC_RADIUS, B_GLOBAL, REFERENCE_NORM, REFERENCE_ORDER, chain, operands, rational, records,
    scaled,
};
use super::terminal_verdict::{
    AXES, POSITIVE_K, WORDS, big, candidate, dec, from_big, problem, problem_with, q, surface, t,
};
use navier::cartesian::{
    Axis3, BridgeMultipliers, CentreBound, CertificateRational, CertificateRefusal,
    CertifiedQuantity, ContinuationChain, DiscriminatorEntry, DiscriminatorSummary, Dominance,
    ExactDecimal, FieldClass, FrameworkLabel, LatticeGapCertificate, MeasuredCost,
    ObservationBridge, PeriodicPatch3, PressureMultiplierCertificate, SharpSurface3,
    SupplierEvidence, SupportLattice, TerminalJudgment, TerminalProblem3, TractionTolerance,
    TruthEnclosure, check_angular_pressure, check_lattice_gap, compare_terminal,
};
use num_bigint::BigInt;
use num_rational::BigRational as R;
use std::sync::OnceLock;
use std::time::Instant;

// Intake bridge rows, X, Y, Z, with `nu/(e rho) = 0.919698602928605804`.
#[rustfmt::skip]
const GAP: [&str; 3] = ["0.000610824306448245", "0.000407216204298830", "0.000244329722579298"];
#[rustfmt::skip]
const ANGULAR_TRUE: [&str; 3] = ["0.000559124632251922", "0.000372749754834615", "0.000223649852900769"];
#[rustfmt::skip]
const ANGULAR_CHECKER: [&str; 3] = ["0.000559124632474463", "0.000372749754982975", "0.000223649852989785"];
/// The `real_gap` comparison values for X, Y and Z.
#[rustfmt::skip]
const REAL_GAP: [&str; 3] = ["0.00041749656880686126", "0.0002783310458712409", "0.00016699862752274453"];
/// The `real_unweighted` comparison value for X.
const REAL_UNWEIGHTED_X: &str = "0.000433514162773";
/// `bridge_checks.json` `largest_rational_upper_as_decimal`.
const AUDIT_MAXIMUM: &str = "0.7964758525421255";
/// `exp(-19 pi/750)`, the intake's beta.
const AUDIT_BETA: &str = "0.923497659347796796";
const BOX: [u32; 3] = [4, 6, 10];

fn n4_box(axis: usize) -> [[CertificateRational; 2]; 3] {
    POSITIVE_K[axis].map(|[lo, hi]| [dec(lo), dec(hi)])
}

fn lattice(problem: &TerminalProblem3) -> SupportLattice {
    SupportLattice::new(problem, 4).unwrap()
}

/// The full enumeration, once per test binary, with its wall time.
fn certificate() -> &'static (PressureMultiplierCertificate, f64) {
    static CELL: OnceLock<(PressureMultiplierCertificate, f64)> = OnceLock::new();
    CELL.get_or_init(|| {
        let problem = problem();
        let start = Instant::now();
        let certificate = check_angular_pressure(
            &problem,
            &lattice(&problem),
            rational(ANALYTIC_RADIUS),
            BOX,
            8,
            rational("333/106"),
        )
        .unwrap();
        (certificate, start.elapsed().as_secs_f64())
    })
}

fn decimal(x: &R, digits: u32) -> String {
    let scaled = scaled(x, digits).to_string();
    let (whole, fraction) = scaled.split_at(scaled.len().saturating_sub(digits as usize));
    format!(
        "{}.{fraction:0>width$}",
        if whole.is_empty() { "0" } else { whole },
        width = digits as usize
    )
}

fn relative(ours: &R, theirs: &str) -> R {
    let theirs = theirs.parse::<R>().unwrap_or_else(|_| big(&dec(theirs)));
    (ours - &theirs) / theirs
}

fn bound(numerator: i64, exponent: u32) -> R {
    R::new(BigInt::from(numerator), BigInt::from(10).pow(exponent))
}

#[test]
fn angular_multiplier_on_the_n4_support() {
    let (certificate, seconds) = certificate();
    let lattice = lattice(&problem());
    assert_eq!(lattice.vectors().len(), 128);
    assert_eq!(lattice.determinant(), 7);
    assert_eq!(certificate.support(), lattice.id());
    assert_eq!(certificate.lattice_points(), 350);
    assert_eq!(certificate.pairs(), 44_702);
    assert_eq!(certificate.maximizer(), [[-2, 0, -3], [1, 0, 5]]);
    let gap = certificate.lattice_gap();
    assert_eq!(gap.window(), BOX);
    assert_eq!(gap.taylor_order(), 8);
    assert_eq!(certificate.multiplier(), rational("8/5"));
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);

    // The maximum bounds (gamma e^(-rho |kappa|))^2 and stays below (4/5)^2.
    let maximum = big(certificate.maximum());
    assert!(maximum < "16/25".parse::<R>().unwrap());
    let audit = big(&dec(AUDIT_MAXIMUM));
    let slack = &audit + bound(1, 11);
    assert!(maximum > &audit * &audit && maximum < &slack * &slack);
    let root = decimal(&maximum, 32).parse::<f64>().unwrap().sqrt();
    println!("maximum A/(Bq T^2) = {}", certificate.maximum());
    println!(
        "  = {} ~ ({root:.16})^2, audit {AUDIT_MAXIMUM}",
        decimal(&maximum, 20)
    );

    assert_eq!(gap.gap(), &rational("361/900"));
    assert_eq!(gap.gap_vector(), [1, 1, 1]);
    assert!(lattice.contains([1, 1, 1]).unwrap());
    // beta_upper uses pi > 333/106, so it lies about 2e-6 above exp(-19 pi/750).
    let beta = big(gap.gap_factor());
    let audit = big(&dec(AUDIT_BETA));
    assert!(beta > audit && beta < audit + bound(25, 7));
    println!("beta_upper = {} ~ {}", gap.gap_factor(), decimal(&beta, 21));
    println!("enumeration: {seconds:.3} s");
}

fn bridge(
    chain: &ContinuationChain,
    axis: usize,
    multipliers: BridgeMultipliers,
) -> Result<ObservationBridge, CertificateRefusal> {
    let problem = problem();
    ObservationBridge::new(
        &problem,
        &surface(&problem, AXES[axis]),
        chain,
        multipliers,
        rational(REFERENCE_NORM),
        rational("9196986030/10000000000"),
        ObservationBridge::pinned_euler_lower(),
    )
}

#[test]
fn bridge_rows_reproduce_the_intake() {
    let (certificate, _) = certificate();
    let chain = chain(records(&operands()).unwrap()).unwrap();
    let tolerance = TractionTolerance::new(rational("1/500")).unwrap();
    let angular = BridgeMultipliers::from_angular(certificate).unwrap();
    let gap = BridgeMultipliers::gap(certificate.lattice_gap()).unwrap();
    assert_eq!(angular.pressure(), &rational("8/5"));
    assert_eq!(angular.support(), Some(certificate.support()));
    assert_eq!(gap.quadratic(), angular.quadratic());
    for axis in 0..3 {
        let rows = [BridgeMultipliers::generic(), gap.clone(), angular.clone()]
            .map(|m| bridge(&chain, axis, m).unwrap());
        let [supplied, lattice_gap, shared] = rows.each_ref().map(|b| big(b.radius()));
        let errors = [
            relative(&supplied, B_GLOBAL[axis]),
            relative(&lattice_gap, GAP[axis]),
            relative(&shared, ANGULAR_CHECKER[axis]),
        ];
        // c_nu exceeds nu/(e rho) by 7.1e-11; beta_upper exceeds beta by 2e-6.
        let caps = [bound(1, 10), bound(2, 6), bound(1, 10)];
        for (error, cap) in errors.iter().zip(&caps) {
            assert!(*error > R::from_integer(0.into()) && error <= cap);
        }
        assert!(relative(&shared, ANGULAR_TRUE[axis]) > R::from_integer(0.into()));
        assert!(shared < lattice_gap && lattice_gap < supplied);
        for (name, (row, error)) in ["supplied", "gap", "angular"]
            .iter()
            .zip(rows.iter().zip(&errors))
        {
            println!(
                "{:?} {name}: B = {} ~ {}, relative {}e-12",
                AXES[axis],
                row.radius(),
                decimal(&big(row.radius()), 21),
                scaled(error, 12),
            );
        }

        let shared = &rows[2];
        assert_eq!(shared.evidence(), SupplierEvidence::Conditional);
        assert!(shared.meets(&tolerance));
        let enclosure = TruthEnclosure::from_bridge(shared, n4_box(axis)).unwrap();
        assert_eq!(enclosure.evidence(), SupplierEvidence::Conditional);
        let problem = problem();
        let words = candidate(&problem, &surface(&problem, AXES[axis]), WORDS[axis]);
        let verdict = compare_terminal(&enclosure, &words, &tolerance).unwrap();
        assert_eq!(verdict.judgment(), TerminalJudgment::Success);
    }

    // A multiplier certified on another problem's lattice, or on another
    // support order than the chain's, is refused.
    let mismatch = CertificateRefusal::SupportMismatch;
    let other = problem_with(q(1, 10), t(1, 7));
    let pi = || rational("333/106");
    let foreign = check_angular_pressure(
        &other,
        &lattice(&other),
        rational("1/5"),
        [1, 1, 3],
        8,
        pi(),
    );
    let foreign = BridgeMultipliers::from_angular(&foreign.unwrap()).unwrap();
    assert_eq!(bridge(&chain, 0, foreign).unwrap_err(), mismatch);
    let problem = problem();
    let rho = || rational(ANALYTIC_RADIUS);
    // The smaller box (3, 5, 9) still closes its tails and keeps this cheap.
    let at = |lattice: &SupportLattice, pi: &str| {
        check_angular_pressure(&problem, lattice, rho(), [3, 5, 9], 8, rational(pi))
    };
    let first = SupportLattice::new(&problem, 1).unwrap();
    let narrow = BridgeMultipliers::from_angular(&at(&first, "333/106").unwrap()).unwrap();
    assert_eq!(bridge(&chain, 0, narrow).unwrap_err(), mismatch);
    assert_eq!(chain.reference_order(), REFERENCE_ORDER);
    bridge(&chain, 0, angular.clone()).unwrap();

    // A weaker pi bound weakens every row: pi > 3 fails the angular check
    // and pi > 311/99 passes with a larger beta and a larger ball.
    let full = lattice(&problem);
    let refused = at(&full, "3").unwrap_err();
    assert!(matches!(refused, CertificateRefusal::PairExceeded { .. }));
    let gap3 = check_lattice_gap(&problem, &full, rho(), BOX, 8, rational("3")).unwrap();
    let weaker = at(&full, "311/99").unwrap();
    let beta = |c: &LatticeGapCertificate| big(c.gap_factor());
    let pinned = beta(certificate.lattice_gap());
    assert!(beta(&gap3) > beta(weaker.lattice_gap()) && beta(weaker.lattice_gap()) > pinned);
    let ball = |m| big(bridge(&chain, 0, m).unwrap().radius());
    let weaker = BridgeMultipliers::from_angular(&weaker).unwrap();
    assert!(ball(weaker) > ball(angular.clone()));
    assert!(ball(BridgeMultipliers::gap(&gap3).unwrap()) > ball(gap));
}

/// The fixture asserted `Complex`.
fn complex() -> TerminalProblem3 {
    let p = problem();
    TerminalProblem3::new(
        p.lengths(),
        p.viscosity(),
        p.time(),
        *p.modes(),
        *p.axis_pressure(),
        p.gauge(),
        p.forcing(),
        FieldClass::Complex,
    )
    .unwrap()
}

#[test]
fn field_class_is_part_of_the_identity() {
    let (real, complex) = (problem(), complex());
    assert_eq!(real.field_class(), FieldClass::Real);
    assert_eq!(complex.field_class(), FieldClass::Complex);
    assert_ne!(real.id(), complex.id());
    assert_ne!(real.id().as_bytes(), complex.id().as_bytes());
    assert_ne!(
        surface(&real, AXES[0]).id(),
        surface(&complex, AXES[0]).id()
    );
}

/// The real-field rows on the N4 chain are `real_gap` `(beta, beta^2/2)` and
/// `real_unweighted` `(1, 1/2)`, refused on a `Complex` problem.
#[test]
fn real_rows_shrink_the_n4_balls() {
    let (certificate, _) = certificate();
    let chain = chain(records(&operands()).unwrap()).unwrap();
    let problem = problem();
    let gap = certificate.lattice_gap();
    let real_gap = BridgeMultipliers::real_gap(gap, &problem).unwrap();
    let unweighted = BridgeMultipliers::real_unweighted(&problem).unwrap();
    let beta = big(gap.gap_factor());
    let half = || "1/2".parse::<R>().unwrap();
    assert_eq!(big(real_gap.pressure()), beta);
    assert_eq!(big(real_gap.quadratic()), &beta * &beta * half());
    assert_eq!(real_gap.support(), Some(certificate.support()));
    assert_eq!(
        (unweighted.pressure(), unweighted.quadratic()),
        (&rational("1"), &rational("1/2"))
    );
    assert!(unweighted.support().is_none());
    for m in [&real_gap, &unweighted] {
        assert_eq!(m.evidence(), SupplierEvidence::Conditional);
        assert_eq!(m.real_premise(), Some(problem.id()));
    }
    let angular = BridgeMultipliers::from_angular(certificate).unwrap();
    let gap_row = BridgeMultipliers::gap(gap).unwrap();
    let (c, v0) = (
        big(&rational("9196986030/10000000000")),
        big(&rational(REFERENCE_NORM)),
    );
    let tolerance = TractionTolerance::new(rational("1/500")).unwrap();
    for axis in 0..3 {
        let rows = [&real_gap, &unweighted, &angular, &gap_row]
            .map(|m| bridge(&chain, axis, m.clone()).unwrap());
        let [real, plain, shared, lattice_gap] = rows.each_ref().map(|b| big(b.radius()));
        // beta_upper exceeds exp(-19 pi/750) by 2.1e-6 and enters P linearly,
        // so the ball is 9.8e-7 above the row. With the true beta in place of
        // beta_upper it is within 1e-10 above, the c_nu offset.
        let r = big(chain.terminal_radius());
        let area = big(surface(&problem, AXES[axis]).area());
        // B = area (c_nu + beta V0 + beta^2 (1/2) r) r with beta = beta_upper, exactly.
        let upper = big(gap.gap_factor());
        let formula = &area * (&c + &upper * &v0 + &upper * &upper * half() * &r) * &r;
        assert_eq!(real, formula);
        let error = relative(&real, REAL_GAP[axis]);
        assert!(error > R::from_integer(0.into()) && error <= bound(1, 6));
        let true_beta = big(&dec(AUDIT_BETA));
        let rebuilt = &area * (&c + &true_beta * &v0 + &true_beta * &true_beta * half() * &r) * &r;
        let rebuilt_error = relative(&rebuilt, REAL_GAP[axis]);
        assert!(rebuilt_error > R::from_integer(0.into()) && rebuilt_error <= bound(1, 10));
        // B = area (c_nu + V0 + r/2) r, exactly; X is the report's row.
        assert_eq!(plain, area * (&c + &v0 + &r * half()) * &r);
        if axis == 0 {
            let error = relative(&plain, REAL_UNWEIGHTED_X);
            assert!(error > R::from_integer(0.into()) && error <= bound(1, 10));
        }
        assert!(real < plain && plain < shared && shared < lattice_gap);
        assert!(rows[0].meets(&tolerance));
        assert_eq!(rows[0].evidence(), SupplierEvidence::Conditional);
        let enclosure = TruthEnclosure::from_bridge(&rows[0], n4_box(axis)).unwrap();
        let words = candidate(&problem, &surface(&problem, AXES[axis]), WORDS[axis]);
        let verdict = compare_terminal(&enclosure, &words, &tolerance).unwrap();
        assert_eq!(verdict.judgment(), TerminalJudgment::Success);
        for (name, row) in ["real_gap", "real_unweighted"].iter().zip(&rows) {
            println!(
                "{:?} {name}: B ~ {}",
                AXES[axis],
                decimal(&big(row.radius()), 21)
            );
        }
        println!(
            "  real_gap relative {}e-12, with the true beta {}e-12",
            scaled(&error, 12),
            scaled(&rebuilt_error, 12)
        );
    }

    let complex = complex();
    let mismatch = CertificateRefusal::FieldClassMismatch;
    assert_eq!(
        BridgeMultipliers::real_unweighted(&complex).unwrap_err(),
        mismatch
    );
    assert_eq!(
        BridgeMultipliers::real_gap(gap, &complex).unwrap_err(),
        mismatch
    );
    // A real gap row on an order-1 support of the same problem cannot shrink
    // the N4 ball.
    let first = SupportLattice::new(&problem, 1).unwrap();
    let narrow = check_lattice_gap(
        &problem,
        &first,
        rational(ANALYTIC_RADIUS),
        BOX,
        8,
        rational("333/106"),
    )
    .unwrap();
    let narrow = BridgeMultipliers::real_gap(&narrow, &problem).unwrap();
    assert_eq!(
        bridge(&chain, 0, narrow).unwrap_err(),
        CertificateRefusal::SupportMismatch
    );
}

fn cost(seconds: &str) -> Option<MeasuredCost> {
    Some(MeasuredCost::new("terminal-packet", ExactDecimal::parse(seconds).unwrap(), 0).unwrap())
}

const AREAS: [&str; 3] = ["24/25", "16/25", "48/125"];
/// `results/returned_centres_N3_M20.json` `positive.X.components`.
const N3_WORDS: [u64; 3] = [0x3f9590d32edda8c6, 0x3f48d2b0d3bbbcfe, 0xbf989678b58695f0];

const C2_COST: &str = "45.432493980";
const C2_BALL: &str = "0.000669645306645824";

/// An incumbent truth-ball component from a ball normalized per unit area,
/// through an enclosure with the packet's N4 box and `Conditional` evidence.
fn row(surface: &SharpSurface3, order: u32, normalized: &str, s: &str) -> DiscriminatorEntry {
    let axis = surface.axis().index();
    let ball = from_big(&(big(&dec(normalized)) * AREAS[axis].parse::<R>().unwrap()));
    let evidence = SupplierEvidence::Conditional;
    let enclosure = TruthEnclosure::new(&problem(), surface, n4_box(axis), ball, evidence);
    let (framework, truth) = (FrameworkLabel::Incumbent, CertifiedQuantity::TruthBall);
    DiscriminatorEntry::from_enclosure(&enclosure.unwrap(), order, framework, truth, cost(s))
        .unwrap()
}

/// A words component from a centre bound on X.
fn centre(
    words: [u64; 3],
    ball: CertificateRational,
    f: FrameworkLabel,
    s: &str,
) -> DiscriminatorEntry {
    let problem = problem();
    let x = surface(&problem, AXES[0]);
    let bound = CentreBound::new(&problem, &x, words, ball, SupplierEvidence::Conditional).unwrap();
    let tolerance = TractionTolerance::new(rational("1/500")).unwrap();
    let judged = bound
        .judge(&candidate(&problem, &x, words), &tolerance)
        .unwrap();
    DiscriminatorEntry::from_centre_verdict(&judged, &x, f, cost(s)).unwrap()
}

/// The fixture surface moved to the plane 3/5.
fn shifted(problem: &TerminalProblem3, axis: Axis3) -> SharpSurface3 {
    let p = surface(problem, axis).patch();
    let patch = PeriodicPatch3::new(axis, p.orientation(), t(3, 5), p.starts(), p.spans());
    SharpSurface3::new(problem, patch).unwrap()
}

/// The summary of three components in axis order.
fn summary(entries: &[DiscriminatorEntry]) -> Result<DiscriminatorSummary, CertificateRefusal> {
    DiscriminatorSummary::new([&entries[0], &entries[1], &entries[2]])
}

#[test]
fn ledger_orders_the_reference_pareto_rows() {
    use CertificateRefusal::{AxisMismatch, QuantityMismatch, SummaryMismatch, SurfaceMismatch};
    use CertifiedQuantity::*;
    use Dominance::*;
    let problem = problem();
    let x_surface = surface(&problem, AXES[0]);
    let c1 = row(&x_surface, 3, "0.00676187438014045", "19.699169031");
    let c2 = row(&x_surface, 4, C2_BALL, C2_COST);
    // N3 via C2: the transfer ball bounds the N3 centre words directly.
    let n3_ball = from_big(&(big(&dec("0.00117347706492316")) * "24/25".parse::<R>().unwrap()));
    let transfer = FrameworkLabel::Transfer;
    let n3 = centre(N3_WORDS, n3_ball, transfer, "46.138488286").with_note("N3 via C2");
    assert_eq!(
        (n3.quantity(), n3.reference_order()),
        (Words(N3_WORDS), None)
    );
    let chain = chain(records(&operands()).unwrap()).unwrap();
    let angular = BridgeMultipliers::from_angular(&certificate().0).unwrap();
    // Vectors keep these wide values off the test thread's stack.
    let bridges = |m: &BridgeMultipliers| -> Vec<_> {
        (0..3)
            .map(|axis| bridge(&chain, axis, m.clone()).unwrap())
            .collect()
    };
    let (shared_bridges, supplied_bridges) =
        (bridges(&angular), bridges(&BridgeMultipliers::generic()));
    let shared = |axis: usize, seconds: Option<MeasuredCost>| {
        let framework = FrameworkLabel::SharedAngular;
        DiscriminatorEntry::from_bridge(&shared_bridges[axis], framework, TruthBall, seconds)
            .unwrap()
    };
    let evaluated = shared(0, None);
    for entry in [&c1, &c2, &n3, &evaluated] {
        assert_eq!(entry.evidence(), SupplierEvidence::Conditional);
    }
    assert_eq!(evaluated.reference_order(), Some(REFERENCE_ORDER));
    // C1 (N3 reference) and C2 (N4) are different references; C2 and N3 via
    // C2 certify different quantities.
    for (a, b) in [(&c2, &c1), (&c2, &n3), (&n3, &c2)] {
        assert_eq!(a.dominance(b).unwrap_err(), QuantityMismatch);
    }
    assert_eq!(c2.dominance(&c2).unwrap(), Equivalent);
    // A smaller ball without a measured cost claims nothing.
    assert!(big(evaluated.ball()) < big(c2.ball()));
    assert_eq!(evaluated.dominance(&c2).unwrap(), Incomparable);
    assert_eq!(evaluated.dominance(&evaluated).unwrap(), Incomparable);
    // At the incumbent's cost the angular ball would dominate it.
    assert_eq!(shared(0, cost(C2_COST)).dominance(&c2).unwrap(), Dominates);
    let elsewhere = MeasuredCost::new("other", ExactDecimal::parse("45").unwrap(), 0).ok();
    assert_eq!(shared(0, elsewhere).dominance(&c2).unwrap(), Incomparable);
    assert_eq!(
        shared(1, cost("1")).dominance(&c2).unwrap_err(),
        AxisMismatch
    );
    // Words certify only through a judged verdict.
    let forged = TruthEnclosure::from_bridge(&shared_bridges[0], n4_box(0)).unwrap();
    let forged = DiscriminatorEntry::from_enclosure(&forged, 4, transfer, Words(N3_WORDS), None);
    assert_eq!(forged.unwrap_err(), CertificateRefusal::QuantityKind);

    // D(c) over the three components: C2's maximum is its normalized ball.
    let c2_rows: Vec<_> = AXES
        .iter()
        .map(|a| row(&surface(&problem, *a), 4, C2_BALL, C2_COST))
        .collect();
    let c2_summary = summary(&c2_rows).unwrap();
    assert_eq!(c2_summary.normalized(), &dec(C2_BALL));
    assert_eq!(c2_summary.evidence(), SupplierEvidence::Conditional);
    let angular_rows: Vec<_> = (0..3).map(|axis| shared(axis, cost(C2_COST))).collect();
    let angular_summary = summary(&angular_rows).unwrap();
    assert_eq!(angular_summary.dominance(&c2_summary).unwrap(), Dominates);
    assert_eq!(c2_summary.dominance(&c2_summary).unwrap(), Equivalent);
    let [x, y, z] = [0, 1, 2].map(|a| c2_rows[a].clone());
    let mixed = [x.clone(), y.clone(), angular_rows[2].clone()];
    assert_eq!(summary(&mixed).unwrap_err(), SummaryMismatch);
    assert_eq!(summary(&[y, x, z]).unwrap_err(), AxisMismatch);
    // The same balls on the plane 3/5 are another D(c).
    let moved: Vec<_> = AXES
        .iter()
        .map(|a| row(&shifted(&problem, *a), 4, C2_BALL, C2_COST))
        .collect();
    assert_eq!(
        summary(&moved).unwrap().dominance(&c2_summary).unwrap_err(),
        SurfaceMismatch
    );

    // The packet's N4 words, judged under the supplied and the angular ball:
    // each ball is sqrt_upper(D_hi^2) + B, rounded outward.
    let tolerance = TractionTolerance::new(rational("1/500")).unwrap();
    let words_rows = |bridges: &[ObservationBridge]| -> Vec<_> {
        (0..3)
            .map(|axis| {
                let s = surface(&problem, AXES[axis]);
                let enclosure = TruthEnclosure::from_bridge(&bridges[axis], n4_box(axis)).unwrap();
                let words = candidate(&problem, &s, WORDS[axis]);
                let verdict = compare_terminal(&enclosure, &words, &tolerance).unwrap();
                let framework = FrameworkLabel::Incumbent;
                let entry =
                    DiscriminatorEntry::from_verdict(&verdict, &s, framework, cost(C2_COST));
                let entry = entry.unwrap();
                let above = big(entry.ball()) - big(verdict.radius());
                let (far, below) = (big(verdict.upper_squared()), &above - bound(1, 60));
                assert!(&above * &above >= far && &below * &below < far);
                assert_eq!(entry.quantity(), Words(WORDS[axis]));
                assert_eq!(entry.evidence(), SupplierEvidence::Conditional);
                entry
            })
            .collect()
    };
    let supplied_words = summary(&words_rows(&supplied_bridges)).unwrap();
    let mut shared_rows = words_rows(&shared_bridges);
    let shared_words = summary(&shared_rows).unwrap();
    assert_eq!(shared_words.quantities(), WORDS.map(Words));
    assert_eq!(shared_words.dominance(&supplied_words).unwrap(), Dominates);
    println!(
        "N4 words, normalized: supplied {} angular {}",
        decimal(&big(supplied_words.normalized()), 21),
        decimal(&big(shared_words.normalized()), 21)
    );
    // Kinds must agree across axes; quantities must agree axis by axis.
    let kinds = [
        shared_rows[0].clone(),
        shared_rows[1].clone(),
        angular_rows[2].clone(),
    ];
    assert_eq!(summary(&kinds).unwrap_err(), SummaryMismatch);
    let ball = from_big(&big(shared_rows[0].ball()));
    shared_rows[0] = centre(N3_WORDS, ball, FrameworkLabel::Incumbent, C2_COST);
    let other = summary(&shared_rows).unwrap();
    assert_eq!(
        other.dominance(&shared_words).unwrap_err(),
        QuantityMismatch
    );

    for machine in ["", "  "] {
        let refused = MeasuredCost::new(machine, ExactDecimal::parse("1").unwrap(), 0);
        assert_eq!(refused.unwrap_err(), CertificateRefusal::UndeclaredMachine);
    }
    let negative = MeasuredCost::new("m", ExactDecimal::parse("-1").unwrap(), 0);
    assert_eq!(negative.unwrap_err(), CertificateRefusal::NegativeOperand);
}
