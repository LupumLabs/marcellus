//! The moving tube of Theorem M′ and the handoff gates, checked against the support-32
//! rows and the data-ball profiles.
//!
//! The guard fixtures in `fixtures/` store the tracking, forcing and
//! data-ball sharp-conversion profiles as integers in units of `10^-7`.
//! The tests pin the fixture bytes and check the expected lower bounds on
//! the margins.
use super::fixtures::reference::{hex, sha256};
use super::terminal_verdict::{big, problem, problem_with, q as eq, t};
use navier::cartesian::{
    BERNSTEIN_SCHEMA, BernsteinBounds, BernsteinDefect, BernsteinReference, BernsteinReferenceData,
    CellValues, CertificateRational, CertificateRefusal, ControlScale, ConversionConstant,
    ConversionConstants, DataBall, Dyadic, ForcingShift, GuardProfile, HandoffTarget, InitialError,
    PhysicalSupport, SuppliedConversion, SupplierEvidence, TerminalProblem3, TubeCertificate,
    TubeDesign, TubeGate, TubeInputs, TubeParameters, TubeRegion, TubeReport, TubeSource,
    check_bernstein_defect,
};
use num_rational::BigRational as R;
use std::num::NonZeroU64;
use std::sync::OnceLock;
use std::time::Instant;

const TRACKING: &[u8] = include_bytes!("fixtures/tube_guards_tracking.txt");
const FORCING: &[u8] = include_bytes!("fixtures/tube_guards_forcing.txt");
const SHARP: &[u8] = include_bytes!("fixtures/tube_guards_data_sharp_conversion.txt");
const TRACKING_SHA256: &str = "f86a7c2eee63d8e67da03a2d4d9d872faf1466999183c269b4c9a54ab531dcdb";
const FORCING_SHA256: &str = "2067dbd9821fb598bd1d7d0eee59ec4f567446582b388c1c6397e71d4c842279";
const SHARP_SHA256: &str = "c9695411e325b29f21ef3e5c6661890ff4b519985e95d14d997fadaef7f31aac";

fn q(n: i128, d: u128) -> CertificateRational {
    CertificateRational::new(n, d).unwrap()
}

fn exact(value: &CertificateRational) -> R {
    big(value)
}

fn rational(n: i64, d: i64) -> R {
    R::new(n.into(), d.into())
}

fn dyadic(value: Dyadic) -> R {
    big(&value.to_rational().unwrap())
}

fn float(value: &R) -> f64 {
    let scale = R::from_integer(10_i64.pow(15).into());
    let scaled = (value * scale).round().to_integer();
    scaled.to_string().parse::<f64>().unwrap() * 1e-15
}

/// A pinned fixture's 800 guards, `R_c = m_c 10^-7`.
fn profile(bytes: &[u8], pin: &str) -> GuardProfile {
    assert_eq!(hex(&sha256(bytes)), pin);
    let text = std::str::from_utf8(bytes).unwrap();
    let values: Vec<_> = text
        .lines()
        .map(|line| q(line.parse().unwrap(), 10_000_000))
        .collect();
    assert_eq!(values.len(), 800);
    GuardProfile::new(values)
}

/// `C(68)`, `C(50)`, `C((50, 68])`, `C(100)` at `sigma = 1/50`, once.
fn constants() -> &'static ConversionConstants {
    static CONSTANTS: OnceLock<ConversionConstants> = OnceLock::new();
    CONSTANTS.get_or_init(|| {
        let start = Instant::now();
        let constants = ConversionConstants::new(&problem(), &q(1, 50), 68, 100).unwrap();
        println!("conversion constants: {:?}", start.elapsed());
        constants
    })
}

/// The adopted support-32 design at a uniform `eps` and guard `R`, with
/// `C(100) = 249`, zero data and zero forcing.
fn adopted(eps: CertificateRational, guards: GuardProfile) -> TubeDesign {
    TubeDesign {
        support: 32,
        cells: 800,
        width: q(1, 100),
        analytic_radius: q(1, 50),
        defects: CellValues::Uniform(eps),
        velocity: CellValues::Uniform(q(11, 10)),
        derivative: CellValues::Uniform(q(176, 5)),
        parameters: TubeParameters {
            rate: q(1, 4),
            base_cutoff: 68,
            child_cutoff: 100,
            guards,
            conversion: SuppliedConversion {
                base: q(82, 1),
                half: q(39, 1),
                band: q(72, 1),
                child: q(249, 1),
            },
            initial: InitialError::zero(),
            forcing: ForcingShift::zero(),
            ball: None,
            handoff: HandoffTarget {
                delta_z: q(3, 4000),
                eps_z: q(1, 4000),
                alpha: q(7, 20),
                s_z: q(11, 10),
                r_z: q(9, 10),
                e_res: CertificateRational::zero(),
                j: q(1, 2500),
                j_tail: CertificateRational::zero(),
                d_z: None,
            },
        },
    }
}

fn evaluate(design: &TubeDesign) -> TubeReport {
    let inputs = TubeInputs::from_design(&problem(), constants(), design).unwrap();
    let start = Instant::now();
    let report = inputs.evaluate().unwrap();
    println!("800 cells: {:?}", start.elapsed());
    report
}

fn certify(design: &TubeDesign) -> Result<TubeCertificate, CertificateRefusal> {
    evaluate(design).certify()
}

/// The least guard slack of a report.
fn least(report: &TubeReport) -> R {
    exact(report.cells()[report.tightest()].slack())
}

/// `|value - expected| <= tolerance`.
fn near(value: &R, expected: f64, tolerance: f64) -> bool {
    (float(value) - expected).abs() <= tolerance
}

#[test]
fn the_computed_conversion_constants_fit_the_design() {
    let c = constants();
    let rows = [
        (ConversionConstant::Base, 22744, 81.0153, 82),
        (ConversionConstant::Half, 9046, 38.0125, 39),
        (ConversionConstant::Band, 13698, 71.5439, 72),
        (ConversionConstant::Child, 72388, 248.0820, 249),
    ];
    for (which, count, value, design) in rows {
        let upper = exact(c.upper(which));
        println!(
            "{which:?}: {:.10}, {} signed",
            float(&upper),
            c.count(which)
        );
        assert_eq!(c.count(which), count);
        assert!(near(&upper, value, 1e-4));
        assert!(upper < rational(design, 1));
    }
    // The replay bracket is `(248081/1000, 124041/500)`.
    let child = exact(c.upper(ConversionConstant::Child));
    assert!(rational(248081, 1000) < child && child <= rational(124041, 500));
    assert_eq!(c.shells(), 14190);
}

/// The basic support-32 family supplies `eps`, the design's tube slack, the
/// approximate `Y_100(8)`, `d_z`, the exact G slack at that `d_z` and the
/// approximate entry slack.
#[test]
fn the_support_32_rows_reproduce() {
    let rows = [
        (
            1,
            21683,
            30300000,
            7.63e-4,
            (77, 100000),
            (749, 50000),
            3.2e-4,
        ),
        (
            2,
            139,
            101000,
            1.558e-3,
            (157, 100000),
            (709, 50000),
            2.8e-4,
        ),
        (5, 6117, 2020000, 4.14e-3, (21, 5000), (231, 20000), 1.8e-4),
        (10, 7093, 1515000, 9.10e-3, (23, 2500), (131, 20000), 4.1e-6),
        (20, 244, 63125, 2.16e-2, (109, 5000), (-121, 20000), -3.4e-4),
    ];
    for (units, slack_n, slack_d, tail, d_z, trap, entry) in rows {
        // `eps = units 10^-5`, `R = 700 eps`.
        let eps = q(units, 100_000);
        let guard = q(7 * units, 1000);
        let mut design = adopted(eps.clone(), GuardProfile::uniform(guard.clone(), 800));
        design.parameters.handoff.d_z = Some(q(d_z.0, d_z.1));
        let report = evaluate(&design);
        // The design's uniform slack `R - C(68) dbar - F(dbar)/lambda` at
        // `dbar = 4 eps` is a lower bound of every finite-form cell slack.
        let (e, r) = (exact(&eps), exact(&guard));
        let dbar = rational(4, 1) * e;
        let lambda = rational(606, 5);
        let uniform = &r
            - rational(82, 1) * &dbar
            - (rational(9020, 1) * &dbar + rational(68, 1) * &r * &r) / lambda;
        assert_eq!(uniform, rational(slack_n, slack_d as i64));
        let cell = least(&report);
        let h = report.handoff();
        let y = dyadic(h.child()[1]);
        println!(
            "eps {units}e-5: least cell slack {:.6e} at {} (design {:.6e}), Y_100(8) {:.6e}, G {:.6e}, entry {:.6e}",
            float(&cell),
            report.tightest(),
            float(&uniform),
            float(&y),
            float(&exact(h.trap_slack())),
            float(&exact(h.entry_slack()))
        );
        assert!(cell >= uniform);
        assert!(y <= rational(d_z.0 as i64, d_z.1 as i64));
        assert!((float(&y) / tail - 1.0).abs() < 5e-3);
        assert_eq!(exact(h.trap_slack()), rational(trap.0, trap.1));
        assert!((float(&exact(h.entry_slack())) / entry - 1.0).abs() < 0.05);
        let verdict = report.certify();
        if units < 20 {
            let certificate = verdict.unwrap();
            assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
            assert_eq!(
                *certificate.region(),
                TubeRegion::Point {
                    l2: CertificateRational::zero(),
                    forcing: CertificateRational::zero(),
                }
            );
        } else {
            // Refused at the entry first; the G slack is negative as well.
            assert_eq!(verdict.unwrap_err(), CertificateRefusal::TubeEntry);
        }
    }
}

/// The tracking profile at the main ball's corner
/// `(r_0, gamma) = (83/40000, 0)`, tails `1/4`, forcing tails `1/1000`.
fn tracking() -> TubeDesign {
    let mut design = adopted(q(1, 50000), profile(TRACKING, TRACKING_SHA256));
    let p = &mut design.parameters;
    p.initial = InitialError {
        l2: q(83, 40000),
        tails: [q(1, 4), q(1, 4)],
    };
    p.forcing = ForcingShift {
        l2: CertificateRational::zero(),
        tails: [q(1, 1000), q(1, 1000)],
    };
    design
}

#[test]
fn the_tracking_ball_is_accepted_at_the_entry_limit() {
    let design = tracking();
    let certificate = certify(&design).unwrap();
    let report = certificate.report();
    let h = report.handoff();
    let [low, high] = h.child().map(dyadic);
    println!(
        "Y_100(8) in [{:.12e}, {:.12e}], G {:.6e}, entry {:.6e}, cells {} {}",
        float(&low),
        float(&high),
        float(&exact(h.trap_slack())),
        float(&exact(h.entry_slack())),
        float(&exact(report.cells()[0].slack())),
        float(&exact(report.cells()[1].slack()))
    );
    // The bundle's interval `[0.0087840340, 0.0087840341]` holds ours.
    assert!(rational(87840340, 10_000_000_000) <= low);
    assert!(high <= rational(87840341, 10_000_000_000));
    // The bundle's lower bounds: G slack at `d_z = Y(8)`, entry, cells 0, 1.
    let bundle = [
        (
            exact(h.trap_slack()),
            rational(34819829918467, 5_000_000_000_000_000),
        ),
        (
            exact(h.entry_slack()),
            rational(61099429, 10_000_000_000_000_000),
        ),
        (
            exact(report.cells()[0].slack()),
            rational(67030859, 1_000_000_000_000_000),
        ),
        (
            exact(report.cells()[1].slack()),
            rational(40963901, 500_000_000_000_000),
        ),
    ];
    for (ours, theirs) in bundle {
        assert!(ours >= theirs && float(&(ours - theirs)) < 1e-15);
    }
    assert_eq!(report.tightest(), 0);
    let mut order: Vec<_> = (0..800)
        .map(|c| (exact(report.cells()[c].slack()), c))
        .collect();
    order.sort();
    assert_eq!([order[0].1, order[1].1], [0, 1]);
    assert_eq!(certificate.binding(), TubeGate::Entry);
    assert_eq!(*report.source(), TubeSource::Design);
    // At the recorded `d_z = 879/100000` the G slack is `3479/500000`;
    // `6.964 10^-3` is the slack at `d_z = Y(8)`.
    let mut recorded = design;
    recorded.parameters.handoff.d_z = Some(q(879, 100000));
    let certificate = certify(&recorded).unwrap();
    assert_eq!(exact(certificate.trap_slack()), rational(3479, 500000));
    assert!(near(&exact(certificate.trap_slack()), 6.958e-3, 1e-9));
}

#[test]
fn the_tracking_ball_states_the_joint_region() {
    // The ball `gamma <= 1/80000`, `r + (128/5) gamma <= 83/40000`.
    let mut design = tracking();
    design.parameters.forcing.l2 = q(1, 80000);
    design.parameters.ball = Some(DataBall { slope: q(128, 5) });
    let ball = certify(&design).unwrap();
    assert_eq!(
        *ball.region(),
        TubeRegion::Ball {
            radius: q(83, 40000),
            forcing_cap: q(1, 80000),
            slope: q(128, 5),
        }
    );
    assert_eq!(*ball.residual_slack(), CertificateRational::zero());
    assert_eq!(ball.binding(), TubeGate::Residual);
    // The envelopes run at the corner `(r_max, 0)`: those of the point.
    let point = certify(&tracking()).unwrap();
    assert_eq!(ball.report().cells(), point.report().cells());
    assert_eq!(ball.child_tail(), point.child_tail());
    assert_eq!(ball.entry_slack(), point.entry_slack());
    // Lowering the tightest guard by `10^-7` moves its slack by only
    // `(1 - 2 L_0 R_0/lambda) 10^-7 = 0.52 10^-7`, since `F_max/lambda` binds
    // there: accepted. By `2 10^-7` it is refused on that cell.
    let lowered = |units: i128| {
        let mut design = tracking();
        let mut guards = design.parameters.guards.values().to_vec();
        guards[0] = q(4267729 - units, 10_000_000);
        design.parameters.guards = GuardProfile::new(guards);
        certify(&design)
    };
    let slack = exact(lowered(1).unwrap().guard_slack(0).unwrap());
    assert!(near(&slack, 6.703e-8 - 0.5210e-7, 1e-10));
    assert_eq!(
        lowered(2).unwrap_err(),
        CertificateRefusal::TubeGuard { cell: 0 }
    );
}

#[test]
fn the_constant_guard_binds_on_the_first_cell() {
    let constant = |r0: CertificateRational, tail: CertificateRational| {
        let mut design = adopted(q(1, 50000), GuardProfile::uniform(q(7, 500), 800));
        design.parameters.initial = InitialError {
            l2: r0,
            tails: [tail.clone(), tail],
        };
        design
    };
    let certificate = certify(&constant(q(8879, 100_000_000), q(67, 10000))).unwrap();
    let report = certificate.report();
    println!(
        "constant: least {:.6e} at {}, G {:.6e}",
        float(&least(report)),
        report.tightest(),
        float(&exact(certificate.trap_slack()))
    );
    assert_eq!(report.tightest(), 0);
    let bundle = rational(3210891089, 2_500_000_000_000_000);
    assert!(least(report) >= bundle && float(&(least(report) - bundle)) < 1e-15);
    assert!(near(&exact(certificate.trap_slack()), 1.393e-2, 5e-6));
    assert_eq!(certificate.binding(), TubeGate::Guard { cell: 0 });
    let zero = CertificateRational::zero;
    assert!(certify(&constant(q(8879, 100_000_000), zero())).is_ok());
    // `105217/1184900000` is the root of the first cell's guard: equality and
    // one grid unit above are refused there.
    let refused = CertificateRefusal::TubeGuard { cell: 0 };
    assert_eq!(
        certify(&constant(q(105217, 1_184_900_000), zero())).unwrap_err(),
        refused
    );
    assert_eq!(
        certify(&constant(q(8880, 100_000_000), zero())).unwrap_err(),
        refused
    );
}

#[test]
fn the_forcing_radius_binds_at_the_residual_gate() {
    let forcing = |gamma: CertificateRational| {
        let mut design = adopted(q(1, 50000), profile(FORCING, FORCING_SHA256));
        design.parameters.forcing = ForcingShift {
            l2: gamma,
            tails: [q(1, 1000), q(1, 1000)],
        };
        design
    };
    let certificate = certify(&forcing(q(1, 80000))).unwrap();
    println!("forcing: G {:.6e}", float(&exact(certificate.trap_slack())));
    assert_eq!(*certificate.residual_slack(), CertificateRational::zero());
    assert_eq!(certificate.binding(), TubeGate::Residual);
    let bundle = rational(16496721244937, 1_250_000_000_000_000);
    let trap = exact(certificate.trap_slack());
    assert!(trap >= bundle && float(&(trap - bundle)) < 1e-15);
    assert!(near(&exact(certificate.trap_slack()), 1.320e-2, 5e-6));
    let above = q(1250 + 1, 100_000_000);
    assert_eq!(
        certify(&forcing(above)).unwrap_err(),
        CertificateRefusal::TubeResidual
    );
}

#[test]
fn the_sharp_conversion_admits_the_larger_radius() {
    let mut design = tracking();
    design.parameters.guards = profile(SHARP, SHARP_SHA256);
    design.parameters.initial.l2 = q(2279, 1_000_000);
    design.parameters.conversion.child = q(124041, 500);
    design.parameters.handoff.delta_z = q(155521, 200_000_000);
    design.parameters.handoff.d_z = Some(q(9587, 1_000_000));
    let certificate = certify(&design).unwrap();
    let h = certificate.report().handoff();
    let expected = rational(81, 400)
        - rational(124041, 500) * rational(155521, 200_000_000)
        - rational(9587, 1_000_000)
        - rational(1, 500_000);
    println!(
        "sharp: G {:.6e}, entry {:.6e}",
        float(&exact(h.trap_slack())),
        float(&exact(h.entry_slack()))
    );
    assert_eq!(exact(h.e_z()), rational(1, 500_000));
    assert_eq!(exact(h.trap_slack()), expected);
    assert!(near(&expected, 1.2e-6, 5e-8));
    let bundle = rational(13560813, 5_000_000_000_000_000);
    let entry = exact(h.entry_slack());
    assert!(entry >= bundle && float(&(entry - bundle)) < 1e-15);
    // The bundle's tightest cell, 1, at `4.59497501 10^-8`.
    assert_eq!(certificate.tightest(), 1);
    // With `C(100) = 249` the same radius fails the G gate.
    design.parameters.conversion.child = q(249, 1);
    assert_eq!(certify(&design).unwrap_err(), CertificateRefusal::TubeTrap);
}

#[test]
fn zero_radii_give_the_point_verdict() {
    let point = adopted(q(1, 50000), GuardProfile::uniform(q(7, 500), 800));
    let mut ball = point.clone();
    ball.parameters.ball = Some(DataBall { slope: q(128, 5) });
    let (point, ball) = (certify(&point).unwrap(), certify(&ball).unwrap());
    assert_eq!(point.report().cells(), ball.report().cells());
    assert_eq!(point.report().handoff(), ball.report().handoff());
    assert_eq!(point.binding(), ball.binding());
    assert_eq!(
        exact(point.trap_slack()),
        rational(709, 50000) + rational(157, 100000) - dyadic(point.child_tail()[1])
    );
}

/// The constant reference `v = U` on the ball `q <= 7`, two cells of
/// `1/10`, with its own computed bounds supplied.
fn constant_reference(problem: &TerminalProblem3) -> BernsteinReference {
    let support = PhysicalSupport::new(problem, 7).unwrap();
    // `v_j/2` on the datum rows in units of `2^-8/25`.
    let datum: [([i64; 3], [i64; 3]); 3] = [
        ([1, 1, 1], [320, -960, 800]),
        ([1, -1, 2], [160, 720, 400]),
        ([2, 1, -1], [128, -192, 320]),
    ];
    let rows = support.frequencies().len();
    let mut first = vec![[0_i64; 3]; rows];
    for (l, m) in datum {
        let row = support.frequencies().iter().position(|f| *f == l).unwrap();
        first[row] = m;
    }
    let bound = BernsteinBounds {
        velocity: q(1000, 1),
        derivative: q(1000, 1),
        base: q(1000, 1),
    };
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem: problem.id().as_bytes().to_vec(),
        support: 7,
        cells: 2,
        width: q(1, 10),
        horizon: q(1, 5),
        analytic_radius: q(1, 50),
        scale: ControlScale::new(-8, NonZeroU64::new(25).unwrap()).unwrap(),
        modes: support.frequencies().to_vec(),
        controls: first.repeat(13),
        bounds: vec![bound.clone(), bound],
        defects: vec![CertificateRational::zero(); 2],
        digest: [7; 32],
    };
    data.digest = data.record_digest().unwrap();
    let admitted = BernsteinReference::new(problem, data.clone()).unwrap();
    data.bounds = admitted.cell_bounds().unwrap();
    data.digest = data.record_digest().unwrap();
    BernsteinReference::new(problem, data).unwrap()
}

#[test]
fn the_certificates_bind_per_cell_bounds() {
    let problem = problem();
    let reference = constant_reference(&problem);
    let defect = BernsteinDefect::new(&reference).unwrap();
    let eps: Vec<_> = (0..2).map(|c| defect.cell_bound(c).unwrap()).collect();
    let certificate = check_bernstein_defect(&reference, &eps).unwrap();
    let mut parameters = adopted(q(1, 50000), GuardProfile::uniform(q(1, 2), 2)).parameters;
    let inputs =
        TubeInputs::from_certificates(&problem, constants(), &certificate, &parameters).unwrap();
    assert_eq!(inputs.cells(), 2);
    assert_eq!(inputs.support(), 7);
    assert_eq!(*inputs.width(), q(1, 10));
    // `2 N_v = 14 <= 68`: the defect's tails vanish.
    assert_eq!(
        *inputs.tails(),
        [CertificateRational::zero(), CertificateRational::zero()]
    );
    let cells = certificate
        .cells()
        .iter()
        .zip(certificate.reference().cells());
    for (cell, (defect, bounds)) in cells.enumerate() {
        let [e, s, h, r] = inputs.cell(cell).unwrap();
        assert_eq!(e, defect.accepted());
        assert_eq!(*s, bounds.accepted().velocity);
        assert_eq!(*h, bounds.accepted().derivative);
        assert_eq!(*r, q(1, 2));
    }
    assert_eq!(
        *inputs.source(),
        TubeSource::Certificates {
            support: certificate.reference().support().clone(),
            digest: *certificate.reference().digest(),
        }
    );
    // The constant curve's defect `||Pi B(U, U)||_2` is far above a tube's.
    let report = inputs.evaluate().unwrap();
    println!("constant reference: eps {:.4e}", float(&exact(&eps[0])));
    assert!(report.clone().certify().is_err());
    // A cutoff below `2 N_v` has no tail allowance.
    parameters.base_cutoff = 10;
    assert_eq!(
        TubeInputs::from_certificates(&problem, constants(), &certificate, &parameters),
        Err(CertificateRefusal::TubeDefectTail)
    );
    let other = problem_with(eq(1, 10), t(1, 7));
    assert_eq!(
        TubeInputs::from_certificates(&other, constants(), &certificate, &parameters),
        Err(CertificateRefusal::ProblemMismatch)
    );
}
