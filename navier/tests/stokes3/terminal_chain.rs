//! The synthetic terminal chain uses the terminal fixture torus with the
//! datum scaled by `1/1000`, so that `v = U` is nearly steady
//! (`||Pi B(U, U)||_2 = 7.46e-7`), the centre is `U` itself, and the
//! adopted scalar design (`a = 1/4`, `L_0 = 68`, `N = 100`,
//! `delta_z = 3/4000`, `R_z = 9/10`, `C = 82, 39, 72, 249`) passes on two
//! cells of `1/10`. The composition's job is identity and plumbing; the
//! arithmetic is the tube's.
//!
//! [`production_support32_chain`], ignored, runs the chain on the
//! regenerated support-32 record against the frozen-centre candidate.
use super::terminal_centre::premises;
use super::terminal_decay::{SUPPORT32_ANCHORS, produce_anchors, rewitness};
use super::terminal_energy::{candidate_rows, certify, cutoff, r, run};
use super::terminal_record_input::read_record;
use super::terminal_verdict::{big, problem};
use navier::cartesian::{
    AnchorNorm, AxisPressure3, BERNSTEIN_SCHEMA, BernsteinBounds, BernsteinDefect,
    BernsteinReference, BernsteinReferenceData, CentreBounds, CentreCertificate,
    CertificateRational, CertificateRefusal, ChainDesign, ControlScale, ConversionConstants,
    Dyadic, EndpointMismatch, EnergyCentre, ExactRational3, FieldClass, ForcingConvention,
    ForcingShift, GaugeRule, GuardProfile, HandoffDesign, HandoffTarget, InitialError,
    InitialSineMode3, PhysicalSupport, RationalTurn3, ReferenceDecay, ReferenceDecayCertificate,
    SteadyCentre, SuppliedConversion, SupplierEvidence, TerminalMode3, TerminalProblem3,
    TubeInputs, TubeParameters, TubeReport, TubeSource, check_bernstein_defect,
    check_terminal_chain,
};
use std::num::NonZeroU64;
use std::sync::OnceLock;
use std::time::Instant;

fn e(n: i128, d: i128) -> ExactRational3 {
    ExactRational3::new(n, d).unwrap()
}

fn t(n: u32, d: u32) -> RationalTurn3 {
    RationalTurn3::new(n, d).unwrap()
}

fn float(value: &CertificateRational) -> f64 {
    let x = big(value);
    let scale = num_rational::BigRational::from_integer(10_i64.pow(15).into());
    (x * scale)
        .round()
        .to_integer()
        .to_string()
        .parse::<f64>()
        .unwrap()
        * 1e-15
}

/// The terminal fixture problem with every datum velocity divided by `1000`.
fn faint() -> TerminalProblem3 {
    faint_in(FieldClass::Real)
}

/// [`faint`] asserted in `field`.
#[rustfmt::skip]
fn faint_in(field: FieldClass) -> TerminalProblem3 {
    let mode = |k, v, phi, p| TerminalMode3::new(InitialSineMode3::new(k, v, phi), p);
    TerminalProblem3::new(
        [e(2, 1), e(3, 1), e(5, 1)],
        e(1, 20),
        e(1, 5),
        [
            mode([1, 1, 1], [e(1, 10_000), e(-3, 10_000), e(1, 4000)], t(1, 7), e(1, 10)),
            mode([1, -1, 2], [e(1, 20_000), e(9, 40_000), e(1, 8000)], t(2, 9), e(-7, 100)),
            mode([2, 1, -1], [e(1, 25_000), e(-3, 50_000), e(1, 10_000)], t(3, 11), e(1, 25)),
        ],
        [
            AxisPressure3::new(e(2, 25), t(1, 13)),
            AxisPressure3::new(e(3, 50), t(2, 17)),
            AxisPressure3::new(e(-1, 20), t(3, 19)),
        ],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        field,
    )
    .unwrap()
}

/// `v = U` on `q <= radius`, two cells of `1/10`, in units of `2^-8/25000`;
/// `end` replaces the final control of the row `(1, 1, 1)`; `flip` negates
/// every vector of the interior control `1`, which leaves every norm bound
/// and the endpoint unchanged. The supplied bounds are the computed ones.
fn reference(
    problem: &TerminalProblem3,
    radius: u32,
    end: Option<[i64; 3]>,
    flip: bool,
) -> BernsteinReference {
    let support = PhysicalSupport::new(problem, radius).unwrap();
    let datum: [([i64; 3], [i64; 3]); 3] = [
        ([1, 1, 1], [320, -960, 800]),
        ([1, -1, 2], [160, 720, 400]),
        ([2, 1, -1], [128, -192, 320]),
    ];
    let rows = support.frequencies().len();
    let mut first = vec![[0_i64; 3]; rows];
    let row = |l| support.frequencies().iter().position(|f| *f == l).unwrap();
    for (l, m) in datum {
        first[row(l)] = m;
    }
    let mut controls = first.repeat(13);
    if let Some(m) = end {
        controls[12 * rows + row([1, 1, 1])] = m;
    }
    if flip {
        for m in &mut controls[rows..2 * rows] {
            *m = m.map(|x| -x);
        }
    }
    let bound = BernsteinBounds {
        velocity: r(1000, 1),
        derivative: r(1000, 1),
        base: r(1000, 1),
    };
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem: problem.id().as_bytes().to_vec(),
        support: radius,
        cells: 2,
        width: r(1, 10),
        horizon: r(1, 5),
        analytic_radius: r(1, 50),
        scale: ControlScale::new(-11, NonZeroU64::new(3125).unwrap()).unwrap(),
        modes: support.frequencies().to_vec(),
        controls,
        bounds: vec![bound.clone(), bound],
        defects: vec![CertificateRational::zero(); 2],
        digest: [radius as u8; 32],
    };
    data.digest = data.record_digest().unwrap();
    let admitted = BernsteinReference::new(problem, data.clone()).unwrap();
    data.bounds = admitted.cell_bounds().unwrap();
    data.digest = data.record_digest().unwrap();
    BernsteinReference::new(problem, data).unwrap()
}

/// Every cell's own computed defect bound, as the supplier's `eps`.
fn defect(reference: &BernsteinReference) -> Vec<CertificateRational> {
    let frame = BernsteinDefect::new(reference).unwrap();
    (0..reference.cells())
        .map(|c| frame.cell_bound(c).unwrap())
        .collect()
}

/// The reference's coercivity at `rate` from the test producer's anchors.
fn decay_at(
    reference: &BernsteinReference,
    rate: CertificateRational,
) -> ReferenceDecayCertificate {
    let problem = faint();
    let decay = ReferenceDecay::new(
        &problem,
        reference,
        cutoff(&problem, 12),
        rate,
        AnchorNorm::Centre,
    )
    .unwrap();
    let anchors: Vec<_> = produce_anchors(&decay)
        .unwrap()
        .into_iter()
        .map(|p| p.anchor)
        .collect();
    decay.certify(&anchors).unwrap()
}

fn decay(reference: &BernsteinReference) -> ReferenceDecayCertificate {
    decay_at(reference, r(1, 4))
}

fn constants() -> &'static ConversionConstants {
    static CONSTANTS: OnceLock<ConversionConstants> = OnceLock::new();
    CONSTANTS.get_or_init(|| ConversionConstants::new(&faint(), &r(1, 50), 68, 100).unwrap())
}

/// `U` of the faint problem as a centre, with the steady-centre premises and its
/// coercivity at cutoff 12, `alpha = 7/20`, `H* = 5`.
fn centre() -> &'static CentreCertificate {
    static CENTRE: OnceLock<CentreCertificate> = OnceLock::new();
    CENTRE.get_or_init(|| {
        let problem = faint();
        let energy = EnergyCentre::datum(&problem).unwrap();
        let coercivity = certify(&run(
            &problem,
            &energy,
            &cutoff(&problem, 12),
            &r(7, 20),
            &r(5, 1),
        ))
        .unwrap();
        let centre = SteadyCentre::new(&problem, energy, &r(1, 50)).unwrap();
        centre
            .certify(
                &CentreBounds {
                    residual: r(1, 4000),
                    mass: r(11, 10),
                    distance: r(2, 5),
                },
                &coercivity,
            )
            .unwrap()
    })
}

/// The adopted point design on two cells, guard `1/100`: the quasi-static
/// base tail `L_0 R^2/lambda` stays far below the trap's room.
fn design() -> ChainDesign {
    ChainDesign {
        rate: r(1, 4),
        base_cutoff: 68,
        child_cutoff: 100,
        guards: GuardProfile::uniform(r(1, 100), 2),
        conversion: SuppliedConversion {
            base: r(82, 1),
            half: r(39, 1),
            band: r(72, 1),
            child: r(249, 1),
        },
        initial: InitialError::zero(),
        forcing: ForcingShift::zero(),
        ball: None,
        handoff: HandoffDesign {
            delta_z: r(3, 4000),
            r_z: r(9, 10),
            d_z: None,
        },
    }
}

#[test]
fn the_chain_binds_every_component() {
    let problem = faint();
    let reference = reference(&problem, 7, None, false);
    let defect = defect(&reference);
    let decay = decay(&reference);
    let centre = centre();
    println!(
        "faint centre: residual {:.6e}, eps_c {:.6e}",
        float(centre.centre().residual_upper()),
        float(&defect[0])
    );
    let chain = check_terminal_chain(
        &problem,
        &reference,
        &defect,
        &decay,
        centre,
        constants(),
        &design(),
    )
    .unwrap();
    assert_eq!(chain.problem(), problem.id());
    assert_eq!(chain.support(), reference.support().id());
    assert_eq!(chain.digest(), reference.digest());
    assert_eq!(chain.horizon(), &r(1, 5));
    assert_eq!(chain.centre(), centre);
    assert_eq!(chain.endpoint().centre(), centre.id());
    assert_eq!(
        *chain.tube().report().source(),
        TubeSource::Certificates {
            support: reference.support().id().clone(),
            digest: *reference.digest(),
        }
    );
    let handoff = chain.handoff();
    assert_eq!(handoff.eps_z, r(1, 4000));
    assert_eq!(handoff.alpha, r(7, 20));
    assert_eq!(handoff.s_z, r(11, 10));
    assert_eq!(handoff.e_res, CertificateRational::zero());
    assert_eq!(handoff.j_tail, CertificateRational::zero());
    assert_eq!(&handoff.j, chain.endpoint().upper());
    assert!(float(&handoff.j) < 1e-30);
    // `alpha delta_z - eps_z = 21/80000 - 1/4000 = 1/80000`.
    assert_eq!(chain.residual_slack(), &r(1, 80_000));
    for slack in [
        chain.residual_slack(),
        chain.entry_slack(),
        chain.guard_slack(),
        chain.trap_slack(),
    ] {
        assert!(!slack.is_negative() && !slack.is_zero());
    }
    println!(
        "chain: entry {:.6e}, guard {:.6e}, trap {:.6e}, binding {:?}",
        float(chain.entry_slack()),
        float(chain.guard_slack()),
        float(chain.trap_slack()),
        chain.binding()
    );
    // The reference's decay at `a` is checked, one anchor for both cells.
    assert_eq!(chain.rate(), &r(1, 4));
    assert_eq!(chain.decay(), &decay);
    assert_eq!(chain.decay().anchors().len(), 1);
    println!(
        "faint decay: a_0 {:.3}, Delta {:.3e}",
        float(chain.decay().anchors()[0].level()),
        float(chain.decay().anchors()[0].transfer())
    );
    assert_eq!(chain.evidence(), SupplierEvidence::Conditional);
}

/// The end control of the first mode at `3/2` its value: `j = ||U_1||_2/2 =
/// 7.8e-4 > delta_z`, refused at the entry. The last cell's defect is then
/// `0.05`, so the guard is raised to `1` for the guards to hold first.
#[test]
fn a_bad_endpoint_is_refused_at_the_entry() {
    let problem = faint();
    let reference = reference(&problem, 7, Some([480, -1440, 1200]), false);
    let defect = defect(&reference);
    let j = navier::cartesian::EndpointMismatch::new(&reference, centre().centre()).unwrap();
    println!("bad endpoint: j {:.6e}", float(j.upper()));
    assert!(big(j.upper()) > big(&r(3, 4000)));
    let mut raised = design();
    raised.guards = GuardProfile::uniform(r(1, 1), 2);
    assert_eq!(
        check_terminal_chain(
            &problem,
            &reference,
            &defect,
            &decay(&reference),
            centre(),
            constants(),
            &raised
        ),
        Err(CertificateRefusal::TubeEntry)
    );
}

#[test]
fn identity_mismatches_are_refused() {
    let problem = faint();
    let good = reference(&problem, 7, None, false);
    let good_defect = defect(&good);
    let good_decay = decay(&good);
    let chain = |reference: &BernsteinReference,
                 defect: &[CertificateRational],
                 centre,
                 design: &ChainDesign| {
        let decay = decay(reference);
        check_terminal_chain(
            &problem,
            reference,
            defect,
            &decay,
            centre,
            constants(),
            design,
        )
    };
    // A decay certificate of another curve, or at another rate.
    let flipped = reference(&problem, 7, None, true);
    for other in [decay(&flipped), decay_at(&good, r(1, 5))] {
        assert_eq!(
            check_terminal_chain(
                &problem,
                &good,
                &good_defect,
                &other,
                centre(),
                constants(),
                &design()
            ),
            Err(CertificateRefusal::DecayMismatch)
        );
    }
    // Another curve with the same norm bounds and endpoint cannot borrow the
    // good curve's defect: the chain certifies it from its controls, and the
    // record digest now tells the two curves apart as well.
    assert_eq!(flipped.cell_bounds().unwrap(), good.cell_bounds().unwrap());
    assert_ne!(flipped.digest(), good.digest());
    assert_eq!(
        chain(&flipped, &good_defect, centre(), &design()),
        Err(CertificateRefusal::BernsteinDefectExceeded { cell: 0 })
    );
    // A centre at another sigma.
    let energy = EnergyCentre::datum(&problem).unwrap();
    let wide = SteadyCentre::new(&problem, energy, &r(1, 40))
        .unwrap()
        .certify(centre().bounds(), centre().coercivity())
        .unwrap();
    assert_eq!(
        chain(&good, &good_defect, &wide, &design()),
        Err(CertificateRefusal::AnalyticRadiusMismatch)
    );
    // `2 N_z = 14 > 13`.
    let mut low = design();
    low.child_cutoff = 13;
    assert_eq!(
        chain(&good, &good_defect, centre(), &low),
        Err(CertificateRefusal::CentreTail)
    );
    // `N_v = 15 > 14 = 2 N_z`.
    let broad = reference(&problem, 15, None, false);
    let broad_defect = defect(&broad);
    low.child_cutoff = 14;
    assert_eq!(
        chain(&broad, &broad_defect, centre(), &low),
        Err(CertificateRefusal::EndpointTail)
    );
    // Theorem G needs real data: the same problem asserted complex.
    assert_eq!(
        check_terminal_chain(
            &faint_in(FieldClass::Complex),
            &good,
            &good_defect,
            &good_decay,
            centre(),
            constants(),
            &design()
        ),
        Err(CertificateRefusal::FieldClassMismatch)
    );
    // Pair the scaled-datum certificates with the original fixture problem.
    let problem = super::terminal_verdict::problem();
    assert_eq!(
        check_terminal_chain(
            &problem,
            &good,
            &good_defect,
            &good_decay,
            centre(),
            constants(),
            &design()
        ),
        Err(CertificateRefusal::ProblemMismatch)
    );
}

/// The adopted point design on the 800 cells of the production record:
/// uniform guard `guard`, `delta_z`, `C(100) = child`, `d_z` computed.
fn production_design(
    guard: CertificateRational,
    delta_z: CertificateRational,
    child: CertificateRational,
) -> ChainDesign {
    ChainDesign {
        guards: GuardProfile::uniform(guard, 800),
        handoff: HandoffDesign {
            delta_z,
            ..design().handoff
        },
        conversion: SuppliedConversion {
            child,
            ..design().conversion
        },
        ..design()
    }
}

fn dyadic(value: Dyadic) -> f64 {
    float(&value.to_rational().unwrap())
}

/// Every slack of a tube report, accepted or not.
fn print_report(name: &str, report: &TubeReport) {
    let h = report.handoff();
    let tightest = report.tightest();
    println!(
        "{name}: D(8) {:.6e}, W(8) {:.6e}, Y_100(8) {:.6e}, d_z {:.6e}, x_z {:.6e}, E_z {:.6e}, threshold {:.6e}",
        dyadic(h.l2()[1]),
        dyadic(h.base()[1]),
        dyadic(h.child()[1]),
        float(h.d_z()),
        float(h.x_z()),
        float(h.e_z()),
        float(h.threshold()),
    );
    println!(
        "{name}: least guard slack {:.6e} at cell {tightest} (lambda {:.6e}), entry {:.6e}, G {:.6e}, residual {:.6e}, binding {:?}",
        float(report.cells()[tightest].slack()),
        float(report.cells()[tightest].lambda()),
        float(h.entry_slack()),
        float(h.trap_slack()),
        float(h.residual_slack()),
        report.binding(),
    );
}

/// The terminal chain on the production support-32 record, regenerated by
/// `produce_the_support_32_record`, against the frozen-centre candidate at
/// `sigma = 1/50`, three designs:
/// `cargo test --release --test stokes3 production_support32 -- --ignored --nocapture`.
/// The decay certificate at `a = 1/4` is checked once from the cached
/// [`SUPPORT32_ANCHORS`], witnessed afresh, and shared by the three chains.
/// The chains certify their defects serially, concurrently with each other
/// and with the stand-alone defect certificate the tube reports use.
#[test]
#[ignore = "release certification of the production chain, about 15 minutes"]
fn production_support32_chain() {
    let start = Instant::now();
    let path = super::terminal_bernstein::record_path();
    let bytes = read_record(&path).unwrap_or_else(|error| {
        panic!(
            "cannot read {}: {error}; run produce_the_support_32_record or set NAVIER_BERNSTEIN_RECORD",
            path.display()
        )
    });
    let clock = Instant::now();
    let data = BernsteinReferenceData::decode(&bytes).unwrap();
    let decoded = clock.elapsed();
    let problem = problem();
    let clock = Instant::now();
    let reference = BernsteinReference::new(&problem, data).unwrap();
    let admitted = clock.elapsed();
    println!(
        "{} bytes, digest {}, {} cells, N_v {}",
        bytes.len(),
        reference
            .digest()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>(),
        reference.cells(),
        reference.support().radius()
    );
    assert_eq!(reference.cells(), 800);
    assert_eq!(reference.support().radius(), 32);
    assert_eq!(reference.horizon(), &r(8, 1));
    let eps = reference.defects().to_vec();

    let clock = Instant::now();
    let decay = ReferenceDecay::new(
        &problem,
        &reference,
        cutoff(&problem, 12),
        r(1, 4),
        AnchorNorm::Centre,
    )
    .unwrap();
    let anchors = rewitness(&decay, &SUPPORT32_ANCHORS)
        .unwrap_or_else(|k| panic!("anchor {k} does not factor; refresh SUPPORT32_ANCHORS"));
    let witnessed = clock.elapsed();
    let clock = Instant::now();
    let decay = decay.certify(&anchors).unwrap();
    let decayed = clock.elapsed();
    println!(
        "decay: {} anchors, least floor {:.6}, witnesses {witnessed:?}, check {decayed:?}",
        decay.anchors().len(),
        float(decay.least_level())
    );
    assert_eq!(decay.anchors().len(), 9);
    assert!(big(decay.least_level()) >= big(&r(1, 4)));

    let clock = Instant::now();
    let energy = EnergyCentre::new(&problem, candidate_rows()).unwrap();
    let steady = SteadyCentre::new(&problem, energy, &r(1, 50)).unwrap();
    let coercivity = certify(&run(
        &problem,
        steady.energy(),
        &cutoff(&problem, 12),
        &r(7, 20),
        &r(5, 1),
    ))
    .unwrap();
    let centre = steady.certify(&premises(), &coercivity).unwrap();
    let centred = clock.elapsed();
    println!(
        "centre: ||r_z||_2 {:.9e}, A_rho(z) {:.9}, ||U - z||_2 {:.9}, H_0(z) {:.9}, E_res(100) {:?}",
        float(steady.residual_upper()),
        float(steady.mass_upper()),
        float(steady.distance_upper()),
        float(steady.h0_upper()),
        steady.residual_tail(100).map(|x| float(&x)),
    );
    let constants = ConversionConstants::new(&problem, &r(1, 50), 68, 100).unwrap();
    let endpoint = EndpointMismatch::new(&reference, centre.centre()).unwrap();
    println!(
        "endpoint: j {:.9e} (design 1/2500), j_tail(100) {:?}",
        float(endpoint.upper()),
        endpoint.tail(100).map(|x| float(&x))
    );

    let designs = [
        (
            "guard 7/500",
            production_design(r(7, 500), r(3, 4000), r(249, 1)),
        ),
        (
            "guard 7/1000",
            production_design(r(7, 1000), r(3, 4000), r(249, 1)),
        ),
        (
            "sharp",
            production_design(r(7, 500), r(155_521, 200_000_000), r(124_041, 500)),
        ),
    ];
    let clock = Instant::now();
    let (defect, chains) = std::thread::scope(|scope| {
        let defect = scope.spawn(|| {
            let clock = Instant::now();
            (check_bernstein_defect(&reference, &eps), clock.elapsed())
        });
        let chains: Vec<_> = designs
            .iter()
            .map(|(_, design)| {
                let (problem, reference, eps, decay, centre, constants) =
                    (&problem, &reference, &eps, &decay, &centre, &constants);
                scope.spawn(move || {
                    let clock = Instant::now();
                    let chain = check_terminal_chain(
                        problem, reference, eps, decay, centre, constants, design,
                    );
                    (chain, clock.elapsed())
                })
            })
            .collect();
        (
            defect.join().unwrap(),
            chains
                .into_iter()
                .map(|c| c.join().unwrap())
                .collect::<Vec<_>>(),
        )
    });
    let concurrent = clock.elapsed();
    let (defect, defected) = (defect.0.unwrap(), defect.1);
    let bounds: Vec<f64> = defect.cells().iter().map(|c| float(c.bound())).collect();
    let (cell, eps_up) =
        bounds.iter().copied().enumerate().fold(
            (0, 0.0),
            |best, (i, x)| if x > best.1 { (i, x) } else { best },
        );
    println!(
        "defect: max eps_up {eps_up:.6e} at cell {cell}, max eps_c {:.6e}",
        eps.iter().map(float).fold(0.0, f64::max)
    );

    let mut accepted = Vec::new();
    for ((name, design), (chain, chained)) in designs.iter().zip(chains) {
        let parameters = TubeParameters {
            rate: design.rate.clone(),
            base_cutoff: design.base_cutoff,
            child_cutoff: design.child_cutoff,
            guards: design.guards.clone(),
            conversion: design.conversion.clone(),
            initial: design.initial.clone(),
            forcing: design.forcing.clone(),
            ball: design.ball.clone(),
            handoff: HandoffTarget {
                delta_z: design.handoff.delta_z.clone(),
                eps_z: centre.residual().clone(),
                alpha: centre.level().clone(),
                s_z: centre.mass().clone(),
                r_z: design.handoff.r_z.clone(),
                e_res: steady.residual_tail(100).unwrap(),
                j: endpoint.upper().clone(),
                j_tail: endpoint.tail(100).unwrap(),
                d_z: None,
            },
        };
        let clock = Instant::now();
        let report = TubeInputs::from_certificates(&problem, &constants, &defect, &parameters)
            .and_then(|inputs| inputs.evaluate());
        let tubed = clock.elapsed();
        match &report {
            Ok(report) => print_report(name, report),
            Err(refusal) => println!("{name}: tube inputs refused: {refusal:?}"),
        }
        println!("{name}: tube {tubed:?}, chain {chained:?}");
        match chain {
            Ok(chain) => {
                assert_eq!(Ok(chain.tube().report()), report.as_ref());
                assert_eq!(chain.handoff().j, *endpoint.upper());
                assert_eq!(chain.digest(), reference.digest());
                println!(
                    "{name}: accepted, j_tail {}, d_z {:.6e}, guard {:.6e}, entry {:.6e}, G {:.6e}, residual {:.6e}, binding {:?}",
                    float(&chain.handoff().j_tail),
                    float(chain.tube().d_z()),
                    float(chain.guard_slack()),
                    float(chain.entry_slack()),
                    float(chain.trap_slack()),
                    float(chain.residual_slack()),
                    chain.binding(),
                );
                assert_eq!(chain.decay(), &decay);
                assert_eq!(chain.evidence(), SupplierEvidence::Conditional);
                accepted.push(*name);
            }
            Err(refusal) => println!("{name}: refused, {refusal:?}"),
        }
    }
    println!(
        "decode {decoded:?}, admission {admitted:?}, decay witnesses {witnessed:?} and check {decayed:?}, centre {centred:?}, defect {defected:?}, concurrent defect and chains {concurrent:?}, total {:?}",
        start.elapsed()
    );
    assert_eq!(accepted, designs.map(|(name, _)| name));
}
