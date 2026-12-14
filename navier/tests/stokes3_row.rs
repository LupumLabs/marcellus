//! Static sharp terminal row on the pinned N4 reference, with acceptance checked
//! against an independent binary64 diagnostic, the tail, refusals and the
//! vector consumer.
//!
//! The inputs are the terminal node of `stokes3/fixtures/curve_N4_M20.json`, the
//! problem and patches of `stokes3/terminal_verdict.rs` and the N4 chain of
//! `stokes3/terminal_continuation.rs`. Including those modules reruns their
//! own tests in this binary.
#[allow(dead_code)]
#[path = "stokes3/fixtures.rs"]
mod fixtures;
#[allow(dead_code)]
#[path = "stokes3/terminal_continuation.rs"]
mod terminal_continuation;
#[allow(dead_code)]
#[path = "stokes3/terminal_verdict.rs"]
mod terminal_verdict;

use fixtures::reference as fixture;
use navier::cartesian::{
    ABSOLUTE_PATCH_SIGNED_MODES, AbsolutePatchReference, Axis3, AxisPressure3, CertificateRational,
    CertificateRefusal, ContinuationChain, ContinuationRestart, ConvectionFactor, ExactRational3,
    FieldClass, ForcingConvention, GaugeRule, InitialSineMode3, REFERENCE_SCHEMA, ReferenceCurve,
    ReferenceData, ReferenceResidualCertificate, ReferencedChain, RowBridge, RowPlan,
    RowSupCertificate, SupplierEvidence, SupportLattice, TerminalJudgment, TerminalMode3,
    TerminalProblem3, TractionTolerance, TruthEnclosure, check_reference_residual,
    compare_terminal, reference_modes,
};
use num_rational::BigRational as R;
use std::f64::consts::PI;
use std::sync::OnceLock;
use std::time::Instant;
use terminal_continuation::{
    B_GLOBAL, CELLS, TERMINAL_RADIUS, UNIT_RADIUS, barriers, chain, operands, rational,
    real_kernel, records, synthesise_n4,
};
use terminal_verdict::{
    AXES, POSITIVE_K, WORDS, big, candidate, dec, problem, problem_with, q, surface, t,
};

/// The intake's sups at `K = 60`, `[patch][component]`, to three digits
/// except the X normal. Its Z tangential `0.350` is `0.3526` here and in
/// [`diagnostic`], on `(0, 0, 42)`.
const INTAKE: [[f64; 3]; 3] = [
    [0.225970, 0.876, 0.876],
    [0.584, 0.296, 0.584],
    [0.3526, 0.3526, 0.152],
];
/// The maximizers, up to sign.
const PEAKS: [[[i64; 3]; 3]; 3] = [
    [[1, -1, 2], [14, 0, 0], [14, 0, 0]],
    [[0, 21, 0], [1, 3, 0], [0, 21, 0]],
    [[0, 0, 42], [0, 0, 42], [0, 2, -1]],
];

fn admit(
    problem: &TerminalProblem3,
    data: &ReferenceData,
) -> Result<ReferenceCurve, CertificateRefusal> {
    ReferenceCurve::new(problem, &SupportLattice::new(problem, 4).unwrap(), data)
}

fn curve() -> &'static ReferenceCurve {
    static CURVE: OnceLock<ReferenceCurve> = OnceLock::new();
    CURVE.get_or_init(|| admit(&problem(), fixture::curve()).unwrap())
}

fn float(x: &CertificateRational) -> f64 {
    let x: R = big(x);
    x.numer().to_string().parse::<f64>().unwrap() / x.denom().to_string().parse::<f64>().unwrap()
}

fn turns(numerator: u32, denominator: u32) -> f64 {
    f64::from(numerator) / f64::from(denominator)
}

fn certify_on(
    curve: &ReferenceCurve,
    patch: Axis3,
    component: Axis3,
    cutoff: &str,
) -> Result<RowSupCertificate, CertificateRefusal> {
    let problem = problem();
    let plan = RowPlan::new(&problem, rational(cutoff))?;
    RowSupCertificate::certify(&problem, &surface(&problem, patch), curve, component, &plan)
}

fn certify(
    patch: Axis3,
    component: Axis3,
    cutoff: &str,
) -> Result<RowSupCertificate, CertificateRefusal> {
    certify_on(curve(), patch, component, cutoff)
}

/// All nine rows at `K = 60`, certified once, on the heap: a rational is
/// 2.5 KB, so arrays of certificates are kept off the test thread's stack.
fn rows() -> &'static [RowSupCertificate] {
    static ROWS: OnceLock<Vec<RowSupCertificate>> = OnceLock::new();
    ROWS.get_or_init(|| {
        let mut out = Vec::with_capacity(9);
        for patch in AXES {
            for component in AXES {
                let start = Instant::now();
                let row = certify(patch, component, "60").unwrap();
                println!(
                    "{patch:?} patch, {component:?}: Mbox {:.9} at {:?}, T {:.6}, M {:.9}, {} modes, {:?}",
                    float(row.finite()),
                    row.peak(),
                    float(row.tail()),
                    float(row.bound()),
                    row.modes(),
                    start.elapsed()
                );
                out.push(row);
            }
        }
        out
    })
}

/// The row of `component` on the patch of axis `patch`, at `K = 60`.
fn row(patch: usize, component: usize) -> &'static RowSupCertificate {
    &rows()[3 * patch + component]
}

fn heat_row(patch: Axis3, cutoff: &str) -> RowSupCertificate {
    let problem = problem();
    let plan = RowPlan::new(&problem, rational(cutoff)).unwrap();
    RowSupCertificate::certify_with_heat(&problem, &surface(&problem, patch), curve(), &plan)
        .unwrap()
}

fn heated_normals() -> &'static [RowSupCertificate] {
    static NORMALS: OnceLock<Vec<RowSupCertificate>> = OnceLock::new();
    NORMALS.get_or_init(|| AXES.into_iter().map(|axis| heat_row(axis, "60")).collect())
}

/// `chain` bound to the 20-cell residual certificate of `curve`.
fn residual(
    curve: &ReferenceCurve,
    check: impl FnOnce(
        &ReferenceCurve,
        &[(CertificateRational, CertificateRational)],
        &[CertificateRational],
    ) -> Result<ReferenceResidualCertificate, CertificateRefusal>,
) -> ReferenceResidualCertificate {
    let fields = |i: usize| -> Vec<CertificateRational> {
        CELLS
            .iter()
            .map(|row| rational(row.split(' ').nth(i).unwrap()))
            .collect()
    };
    let supplied: Vec<_> = fields(0).into_iter().zip(fields(1)).collect();
    check(curve, &supplied, &fields(2)).unwrap()
}

fn bind(chain: ContinuationChain, curve: &ReferenceCurve) -> ReferencedChain {
    chain
        .bind_reference(residual(curve, check_reference_residual))
        .unwrap()
}

/// The N4 chain bound to the curve's 20-cell residual certificate.
fn referenced() -> &'static ReferencedChain {
    static CHAIN: OnceLock<ReferencedChain> = OnceLock::new();
    CHAIN.get_or_init(|| bind(chain(records(&operands()).unwrap()).unwrap(), curve()))
}

/// The same synthesized chain with and without the optional defect ledger.
fn heat_fixture() -> &'static (ReferencedChain, ReferencedChain) {
    static CHAINS: OnceLock<(ReferencedChain, ReferencedChain)> = OnceLock::new();
    CHAINS.get_or_init(|| {
        let plain = referenced().residual();
        let with_modes = residual(
            curve(),
            ReferenceResidualCertificate::check_with_mode_defects,
        );
        assert_eq!(with_modes.reference(), plain.reference());
        assert_eq!(with_modes.cells(), plain.cells());
        let factor = ConvectionFactor::from_certificate(real_kernel());
        let unheated = synthesise_n4(plain, &factor, 8, barriers()).unwrap();
        let heated = unheated.chain().clone().bind_reference(with_modes).unwrap();
        assert_eq!(unheated.chain(), heated.chain());
        assert_eq!(heated.chain().records().len(), 160);
        (unheated, heated)
    })
}

/// The same physical data as `problem()` with the `Complex` field
/// class and its distinct problem identity.
fn complex() -> TerminalProblem3 {
    let mode = |k, v, phi, p| TerminalMode3::new(InitialSineMode3::new(k, v, phi), p);
    TerminalProblem3::new(
        [q(2, 1), q(3, 1), q(5, 1)],
        q(1, 20),
        q(1, 5),
        [
            mode([1, 1, 1], [q(1, 10), q(-3, 10), q(1, 4)], t(1, 7), q(1, 10)),
            mode(
                [1, -1, 2],
                [q(1, 20), q(9, 40), q(1, 8)],
                t(2, 9),
                q(-7, 100),
            ),
            mode(
                [2, 1, -1],
                [q(1, 25), q(-3, 50), q(1, 10)],
                t(3, 11),
                q(1, 25),
            ),
        ],
        [
            AxisPressure3::new(q(2, 25), t(1, 13)),
            AxisPressure3::new(q(3, 50), t(2, 17)),
            AxisPressure3::new(q(-1, 20), t(3, 19)),
        ],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Complex,
    )
    .unwrap()
}

/// Independent binary64 sup of `area ||Pi_l row_l|| e^(-rho |kappa_l|)` over
/// the lattice modes `4 l_1 + l_2 + 2 l_3 = 0 mod 7` of the box, in physical
/// wave vectors `ell = l/L`, with the platform's `sin`, `cos` and `exp`.
fn diagnostic(patch: Axis3, component: Axis3, half: [u32; 3]) -> (f64, [i64; 3]) {
    let problem = problem();
    let data = fixture::curve();
    let lengths = problem
        .lengths()
        .map(|x| x.numerator() as f64 / x.denominator() as f64);
    let (nu, rho) = (0.05, 0.02);
    let matrix: [[i64; 3]; 3] = std::array::from_fn(|a| {
        std::array::from_fn(|j| i64::from(problem.modes()[j].sine().frequency()[a]))
    });
    let phases: [f64; 3] = std::array::from_fn(|j| {
        let phase = problem.modes()[j].sine().phase();
        turns(phase.numerator(), phase.denominator())
    });
    let geometry = surface(&problem, patch).patch();
    let a = patch.index();
    let tangents = [(a + 1) % 3, (a + 2) % 3];
    let spans = geometry
        .spans()
        .map(|s| turns(s.numerator(), s.denominator()));
    let middles: [f64; 2] = std::array::from_fn(|t| {
        let start = geometry.starts()[t];
        turns(start.numerator(), start.denominator()) + spans[t] / 2.0
    });
    let plane = turns(geometry.plane().numerator(), geometry.plane().denominator());
    let area = lengths[tangents[0]] * spans[0] * lengths[tangents[1]] * spans[1];
    let reach = 120_i64;
    let sinc = |t: usize| -> Vec<f64> {
        (-reach..=reach)
            .map(|n| {
                if n == 0 {
                    1.0
                } else {
                    let x = PI * n as f64 * spans[t];
                    x.sin() / x
                }
            })
            .collect()
    };
    let tables = [sinc(0), sinc(1)];
    let s = |l: [i64; 3]| {
        tables[0][(l[tangents[0]] + reach) as usize] * tables[1][(l[tangents[1]] + reach) as usize]
    };
    let ell = |l: [i64; 3]| -> [f64; 3] { std::array::from_fn(|k| l[k] as f64 / lengths[k]) };
    let mut support = Vec::new();
    for (m, b) in data.modes.iter().zip(data.nodes.last().unwrap()) {
        let l: [i64; 3] =
            std::array::from_fn(|r| (0..3).map(|j| matrix[r][j] * i64::from(m[j])).sum());
        let theta = (0..3).map(|j| f64::from(m[j]) * phases[j]).sum::<f64>()
            + l[a] as f64 * plane
            + l[tangents[0]] as f64 * middles[0]
            + l[tangents[1]] as f64 * middles[1];
        let theta = 2.0 * PI * theta.rem_euclid(1.0);
        let b = b.clone().map(|x| float(&x));
        let re = b.map(|x| x * theta.sin());
        let im = b.map(|x| -x * theta.cos());
        support.push((l, re, im));
        support.push((l.map(|x| -x), re, im.map(|x| -x)));
    }
    let i = component.index();
    let n = half.map(i64::from);
    let (mut best, mut peak) = (0.0_f64, [0; 3]);
    for l0 in -n[0]..=n[0] {
        for l1 in -n[1]..=n[1] {
            for l2 in -n[2]..=n[2] {
                let l = [l0, l1, l2];
                if l == [0; 3] || (4 * l0 + l1 + 2 * l2).rem_euclid(7) != 0 {
                    continue;
                }
                let e = ell(l);
                let mut u = [0.0; 3];
                u[i] += e[a];
                u[a] += e[i];
                let scale = nu * 2.0 * PI * s(l);
                let mut x = [[0.0, 0.0]; 3];
                for k in 0..3 {
                    x[k][1] = scale * u[k];
                }
                if i == a {
                    for (m, re, im) in &support {
                        let p = [l0 + m[0], l1 + m[1], l2 + m[2]];
                        if p == [0; 3] {
                            continue;
                        }
                        let f = ell(p);
                        let norm = f.iter().map(|y| y * y).sum::<f64>();
                        let dot = |v: &[f64; 3]| (0..3).map(|k| f[k] * v[k]).sum::<f64>();
                        let (cr, ci) = (2.0 * s(p) * dot(re) / norm, 2.0 * s(p) * dot(im) / norm);
                        for k in 0..3 {
                            x[k][0] += cr * f[k];
                            x[k][1] += ci * f[k];
                        }
                    }
                }
                let norm = e.iter().map(|y| y * y).sum::<f64>();
                let mut square = 0.0;
                for (part, _) in x[0].iter().enumerate() {
                    let dot = (0..3).map(|k| e[k] * x[k][part]).sum::<f64>();
                    for k in 0..3 {
                        let y = x[k][part] - dot * e[k] / norm;
                        square += y * y;
                    }
                }
                let bound = area * square.sqrt() * (-rho * 2.0 * PI * norm.sqrt()).exp();
                if bound > best {
                    (best, peak) = (bound, l);
                }
            }
        }
    }
    (best, peak)
}

/// `Mbox` encloses the diagnostic from above and within `10^-6` of it on
/// every patch and component; the normal tail does not bind at `K = 60`.
#[test]
fn rows_meet_the_binary64_diagnostic() {
    for (p, patch) in AXES.into_iter().enumerate() {
        for (c, component) in AXES.into_iter().enumerate() {
            let row = row(p, c);
            let (value, peak) = diagnostic(patch, component, row.half_widths());
            let certified = float(row.finite());
            let excess = certified / value - 1.0;
            println!(
                "{patch:?} patch, {component:?}: diagnostic {value:.12} at {peak:?}, excess {excess:.2e}"
            );
            assert!(excess > -1e-12 && excess < 1e-6, "{patch:?}/{component:?}");
            assert!(
                (certified - INTAKE[p][c]).abs() < 5e-4,
                "{patch:?}/{component:?}"
            );
            let expected = PEAKS[p][c];
            assert!(
                row.peak() == expected || row.peak() == expected.map(|x| -x),
                "{patch:?}/{component:?}: {:?}",
                row.peak()
            );
            assert!(peak == expected || peak == expected.map(|x| -x));
            assert_eq!(row.normal(), p == c);
            assert_eq!(row.half_widths(), [19, 28, 47]);
            assert_eq!(row.modes(), 30168);
            assert_eq!(
                row.bound(),
                row.finite(),
                "the tail binds on {patch:?}/{component:?}"
            );
            assert_eq!(row.analytic_radius(), &rational("1/50"));
            assert_eq!(row.cutoff(), &rational("60"));
        }
    }
    let x = row(0, 0);
    assert!((float(x.finite()) - 0.225970).abs() < 5e-7);
    assert!((float(x.reference_radius()) - 26.96).abs() < 0.01);
    assert!((float(x.reference_moment()) - 4.105).abs() < 0.001);
    assert!((float(x.tail()) - 0.1587).abs() < 0.0005);
    // `nu area K e^(-rho K)` at `K = 60`: `0.048 * 60 * e^(-1.2)`.
    let tangent = 0.048 * 60.0 * (-1.2_f64).exp();
    assert!((float(row(0, 1).tail()) / tangent - 1.0).abs() < 1e-12);
}

/// At `K = 50` the normal tail `0.232` exceeds the box sup, which is the
/// same as at `K = 60`: the peak lies in both boxes.
#[test]
fn the_normal_tail_binds_at_fifty() {
    let row = certify(Axis3::X, Axis3::X, "50").unwrap();
    assert_eq!(row.half_widths(), [15, 23, 39]);
    assert_eq!(row.finite(), self::row(0, 0).finite());
    assert!((float(row.tail()) - 0.2320).abs() < 0.0005);
    assert!(float(row.tail()) > float(row.finite()));
    assert_eq!(row.bound(), row.tail());
}

#[test]
fn certification_refusals() {
    let problem = problem();
    let reach = row(0, 0).reference_radius().clone();
    let plan = RowPlan::new(&problem, reach.clone()).unwrap();
    let at = |patch, component, plan: &RowPlan| {
        RowSupCertificate::certify(
            &problem,
            &surface(&problem, patch),
            curve(),
            component,
            plan,
        )
    };
    // `K <= Mv` on the normal, at and below the boundary; the tangents do
    // not use `Mv`.
    assert_eq!(
        at(Axis3::X, Axis3::X, &plan).unwrap_err(),
        CertificateRefusal::CutoffBelowReference
    );
    assert_eq!(
        certify(Axis3::Y, Axis3::Y, "26").unwrap_err(),
        CertificateRefusal::CutoffBelowReference
    );
    certify(Axis3::X, Axis3::X, "27").unwrap();
    // `K < 1/rho = 50` on a tangent; the normal at 49 is admitted.
    assert_eq!(
        certify(Axis3::X, Axis3::Y, "49").unwrap_err(),
        CertificateRefusal::CutoffBelowDecay
    );
    assert_eq!(
        certify(Axis3::Z, Axis3::Y, "4999/100").unwrap_err(),
        CertificateRefusal::CutoffBelowDecay
    );
    certify(Axis3::X, Axis3::Z, "50").unwrap();
    // Work: `127 191 319` box points times 129 on the normal.
    assert_eq!(
        certify(Axis3::X, Axis3::X, "200").unwrap_err(),
        CertificateRefusal::RowWork
    );
    // Another problem: same frequencies, viscosity 1/21.
    let other = problem_with(q(1, 21), t(1, 7));
    let other_plan = RowPlan::new(&other, rational("60")).unwrap();
    let ours = RowPlan::new(&problem, rational("60")).unwrap();
    assert_eq!(
        RowSupCertificate::certify(
            &other,
            &surface(&other, Axis3::X),
            curve(),
            Axis3::X,
            &other_plan
        )
        .unwrap_err(),
        CertificateRefusal::ReferenceMismatch
    );
    assert_eq!(
        RowSupCertificate::certify(
            &problem,
            &surface(&problem, Axis3::X),
            curve(),
            Axis3::X,
            &other_plan
        )
        .unwrap_err(),
        CertificateRefusal::ProblemMismatch
    );
    assert_eq!(
        RowSupCertificate::certify(
            &problem,
            &surface(&other, Axis3::X),
            curve(),
            Axis3::X,
            &ours
        )
        .unwrap_err(),
        CertificateRefusal::ProblemMismatch
    );
}

/// The three component balls at the N4 terminal radius and the joint tangent
/// bound give a smaller Euclidean radius for judging the N4 words.
#[test]
fn row_bridges_use_the_joint_tangent_bound_and_judge_the_words() {
    use num_bigint::BigInt;

    let problem = problem();
    let chain = referenced();
    let r = rational(TERMINAL_RADIUS);
    let tolerance = TractionTolerance::new(rational("1/500")).unwrap();
    for (p, patch) in AXES.into_iter().enumerate() {
        let surface = surface(&problem, patch);
        let bridge =
            RowBridge::new(&problem, &surface, chain, [row(p, 0), row(p, 1), row(p, 2)]).unwrap();
        assert_eq!(bridge.terminal_radius(), &r);
        assert_eq!(bridge.analytic_radius(), &rational("1/50"));
        assert_eq!(bridge.evidence(), SupplierEvidence::Conditional);
        let area = big(surface.area());
        let mut separate_tangents = R::from_integer(0.into());
        for (c, b) in bridge.components().iter().enumerate() {
            let mut expected = big(row(p, c).bound()) * big(&r);
            if c == p {
                expected += &area * big(&r) * big(&r) / R::from_integer(2.into());
            } else {
                separate_tangents += &expected * &expected;
            }
            assert_eq!(big(b), expected);
        }
        let viscosity = problem.viscosity();
        let nu = R::new(viscosity.numerator().into(), viscosity.denominator().into());
        let euler = big(&navier::cartesian::ObservationBridge::pinned_euler_lower());
        let joint = area * nu * big(&r) / (euler * big(bridge.analytic_radius()));
        let joint_square = &joint * &joint;
        assert!(joint_square < separate_tangents);
        let normal = big(&bridge.components()[p]);
        let square = &normal * &normal + joint_square;
        let separate_square = &normal * &normal + separate_tangents;
        let radius = big(bridge.admitted_radius());
        let previous = &radius - R::new(1.into(), BigInt::from(1) << 160);
        assert!(&radius * &radius >= square);
        assert!(&previous * &previous < square);
        let ratio_limit = "19/25".parse::<R>().unwrap();
        assert!(&radius * &radius < &ratio_limit * &ratio_limit * separate_square);
        let global = B_GLOBAL[p].parse::<R>().unwrap();
        let ratio = float(bridge.admitted_radius()) / float(&rational(B_GLOBAL[p]));
        println!(
            "{patch:?}: b = {:.6e} {:.6e} {:.6e}, radius {:.6e}, B_global {:.6e}, ratio {ratio:.4}",
            float(&bridge.components()[0]),
            float(&bridge.components()[1]),
            float(&bridge.components()[2]),
            float(bridge.admitted_radius()),
            float(&rational(B_GLOBAL[p])),
        );
        assert!(
            radius < "2/5".parse::<R>().unwrap() * global,
            "{patch:?}: {ratio}"
        );

        let enclosure =
            TruthEnclosure::from_rows(&bridge, POSITIVE_K[p].map(|[lo, hi]| [dec(lo), dec(hi)]))
                .unwrap();
        assert_eq!(enclosure.radius(), bridge.admitted_radius());
        assert_eq!(enclosure.evidence(), SupplierEvidence::Conditional);
        let words = candidate(&problem, &surface, WORDS[p]);
        let verdict = compare_terminal(&enclosure, &words, &tolerance).unwrap();
        assert_eq!(verdict.judgment(), TerminalJudgment::Success);
        assert_eq!(verdict.radius(), bridge.admitted_radius());
    }
}

#[test]
fn exact_patch_reference_supplies_the_n4_row_bridge() {
    let positive_modes = fixture::curve()
        .nodes
        .last()
        .unwrap()
        .iter()
        .filter(|row| row.iter().any(|coefficient| !coefficient.is_zero()))
        .count();
    assert_eq!(2 * positive_modes, ABSOLUTE_PATCH_SIGNED_MODES);
    let problem = problem();
    let reference = AbsolutePatchReference::new(&problem, curve()).unwrap();
    let mut first_bridge = None;
    for (index, axis) in AXES.into_iter().enumerate() {
        let surface = surface(&problem, axis);
        let bridge = RowBridge::new(
            &problem,
            &surface,
            referenced(),
            [row(index, 0), row(index, 1), row(index, 2)],
        )
        .unwrap();
        let finite = reference
            .enclose(&surface, &rational("1/1000000000"))
            .unwrap();
        assert!(finite.within_requested_width());
        for ([lower, upper], [expected_lo, expected_hi]) in
            finite.bounds().iter().zip(POSITIVE_K[index])
        {
            assert!(big(lower) <= big(&dec(expected_lo)));
            assert!(big(upper) >= big(&dec(expected_hi)));
        }
        let truth = finite.attach_rows(&bridge).unwrap();
        assert_eq!(truth.radius(), bridge.admitted_radius());
        assert_eq!(truth.evidence(), bridge.evidence());
        assert_eq!(truth.bounds(), finite.bounds());
        let words = candidate(&problem, &surface, WORDS[index]);
        let tolerance = TractionTolerance::new(rational("1/500")).unwrap();
        assert_eq!(
            compare_terminal(&truth, &words, &tolerance)
                .unwrap()
                .judgment(),
            TerminalJudgment::Success
        );
        if let Some(first) = &first_bridge {
            assert_eq!(
                finite.attach_rows(first).unwrap_err(),
                CertificateRefusal::SurfaceMismatch
            );
        } else {
            first_bridge = Some(bridge);
        }
    }

    let mut data = fixture::curve().clone();
    let perturbation = R::new(1.into(), num_bigint::BigInt::from(1) << 180_usize);
    for value in &mut data.nodes.last_mut().unwrap()[0] {
        *value =
            terminal_verdict::from_big(&(big(value) * (R::from_integer(1.into()) + &perturbation)));
    }
    let changed_curve = admit(&problem, &data).unwrap();
    let changed = AbsolutePatchReference::new(&problem, &changed_curve).unwrap();
    let bridge = first_bridge.unwrap();
    assert_eq!(&data.digest, bridge.digest());
    let finite = changed
        .enclose(bridge.surface(), &rational("1/1000000000"))
        .unwrap();
    assert_eq!(
        finite.attach_rows(&bridge).unwrap_err(),
        CertificateRefusal::ReferenceMismatch
    );
}

#[test]
fn row_bridge_refusals() {
    let problem = problem();
    let chain = referenced();
    let x_surface = surface(&problem, Axis3::X);
    let (x, y, z, yy) = (row(0, 0), row(0, 1), row(0, 2), row(1, 1));
    assert_eq!(
        RowBridge::new(&problem, &x_surface, chain, [x, z, y]).unwrap_err(),
        CertificateRefusal::RowComponent
    );
    assert_eq!(
        RowBridge::new(&problem, &x_surface, chain, [x, yy, z]).unwrap_err(),
        CertificateRefusal::SurfaceMismatch
    );
    let other = problem_with(q(1, 21), t(1, 7));
    assert_eq!(
        RowBridge::new(&other, &surface(&other, Axis3::X), chain, [x, y, z]).unwrap_err(),
        CertificateRefusal::ProblemMismatch
    );
    // A curve with another digest, and one at another `rho`, bound to the
    // N4 chain: the first row is refused. `K = 40` keeps the box small.
    let mut digest = fixture::curve().clone();
    digest.digest[0] ^= 1;
    let mut radius = fixture::curve().clone();
    radius.analytic_radius = rational("1/40");
    for data in [digest, radius] {
        let curve = admit(&problem, &data).unwrap();
        let first = certify_on(&curve, Axis3::X, Axis3::X, "40").unwrap();
        assert_eq!(
            RowBridge::new(&problem, &x_surface, chain, [&first, y, z]).unwrap_err(),
            CertificateRefusal::ReferenceMismatch
        );
    }
}

/// Carry the real-field radius gain to the sharp X-patch bounds using the same
/// rows, residual and barrier schedule for both convection factors.
#[test]
fn the_real_factor_synthesis_tightens_x_patch_traction() {
    const REAL_RADIUS: &str = "392399929605727761057898083929920064550073277522431107321/1606938044258990275541962092341162602522202993782792835301376";
    let problem = problem();
    let surface = surface(&problem, Axis3::X);
    let rows = [row(0, 0), row(0, 1), row(0, 2)];
    let residual = referenced().residual();
    let barriers = barriers();
    let unit = synthesise_n4(residual, &ConvectionFactor::unit(), 8, barriers.clone()).unwrap();
    let factor = ConvectionFactor::from_certificate(real_kernel());
    let start = Instant::now();
    let real = synthesise_n4(residual, &factor, 8, barriers).unwrap();
    println!("C = 237/250 synthesis, 160 substeps: {:?}", start.elapsed());
    assert_eq!(unit.chain().terminal_radius().to_string(), UNIT_RADIUS);
    assert_eq!(real.chain().terminal_radius().to_string(), REAL_RADIUS);
    assert_eq!(real.chain().evidence(), SupplierEvidence::Conditional);
    assert_eq!(real.evidence(), SupplierEvidence::Conditional);
    assert!(
        real.chain()
            .terminal_meets(&rational("2442/10000000"))
            .unwrap()
    );
    assert!(
        !real
            .chain()
            .terminal_meets(&rational("2441/10000000"))
            .unwrap()
    );

    let unit = RowBridge::new(&problem, &surface, &unit, rows).unwrap();
    let real = RowBridge::new(&problem, &surface, &real, rows).unwrap();
    assert_eq!(unit.evidence(), SupplierEvidence::Conditional);
    assert_eq!(real.evidence(), SupplierEvidence::Conditional);
    let radius_ratio = big(real.terminal_radius()) / big(unit.terminal_radius());
    let lower = "9617/10000".parse::<R>().unwrap();
    let upper = "9618/10000".parse::<R>().unwrap();
    for (axis, (unit, real)) in AXES
        .into_iter()
        .zip(unit.components().iter().zip(real.components()))
    {
        let ratio = big(real) / big(unit);
        assert!(lower < ratio && ratio < upper, "{axis:?}: {ratio}");
        if axis == Axis3::X {
            assert!(ratio < radius_ratio);
        } else {
            assert_eq!(ratio, radius_ratio);
        }
        println!(
            "X patch, {axis:?}: {:.9e} -> {:.9e}",
            float(unit),
            float(real)
        );
    }
    let ball_ratio = big(real.admitted_radius()) / big(unit.admitted_radius());
    assert!(lower < ball_ratio && ball_ratio < upper);
    println!(
        "X patch Euclidean radius: {:.9e} -> {:.9e}",
        float(unit.admitted_radius()),
        float(real.admitted_radius())
    );
}

#[test]
fn normal_heat_falls_back_for_a_positive_initial_allowance() {
    let problem = problem();
    let surface = surface(&problem, Axis3::X);
    let (plain, heated) = heat_fixture();
    let mut steps = operands();
    // The pinned first handoff has enough slack for this positive allowance.
    steps[0].incoming = rational("1/100000000000000000000000000");
    let continuation = chain(records(&steps).unwrap()).unwrap();
    assert!(
        big(&continuation.records()[0].operands().incoming)
            > big(&heated.reference().initial_error())
    );
    let without_ledger = continuation
        .clone()
        .bind_reference(plain.residual().clone())
        .unwrap();
    let with_ledger = continuation
        .bind_reference(heated.residual().clone())
        .unwrap();
    let normal = &heated_normals()[0];
    assert_ne!(normal, row(0, 0));
    let rows = [normal, row(0, 1), row(0, 2)];
    let base = RowBridge::new(&problem, &surface, &without_ledger, rows).unwrap();
    let opted_in = RowBridge::new(&problem, &surface, &with_ledger, rows).unwrap();
    assert_eq!(opted_in.admitted_radius(), base.admitted_radius());
}

#[test]
fn heat_damped_rows_lower_all_n4_radii_without_changing_component_bounds() {
    let problem = problem();
    let (unheated, heated) = heat_fixture();
    let x = surface(&problem, Axis3::X);
    let other = problem_with(q(1, 21), t(1, 7));
    assert_eq!(
        RowBridge::new(&other, &x, heated, [row(0, 0), row(0, 1), row(0, 2)]).unwrap_err(),
        CertificateRefusal::ProblemMismatch
    );
    assert_eq!(
        RowBridge::new(
            &problem,
            &x.reversed(),
            heated,
            [row(0, 0), row(0, 1), row(0, 2)]
        )
        .unwrap_err(),
        CertificateRefusal::SurfaceMismatch
    );
    assert_eq!(
        RowBridge::new(&problem, &x, heated, [row(0, 1), row(0, 0), row(0, 2)]).unwrap_err(),
        CertificateRefusal::RowComponent
    );
    let mut data = fixture::curve().clone();
    data.digest[0] ^= 1;
    let other_curve = admit(&problem, &data).unwrap();
    let other_row = certify_on(&other_curve, Axis3::X, Axis3::X, "40").unwrap();
    assert_eq!(
        RowBridge::new(&problem, &x, heated, [&other_row, row(0, 1), row(0, 2)]).unwrap_err(),
        CertificateRefusal::ReferenceMismatch
    );

    for (p, axis) in AXES.into_iter().enumerate() {
        let surface = surface(&problem, axis);
        let rows = [row(p, 0), row(p, 1), row(p, 2)];
        let base = RowBridge::new(&problem, &surface, unheated, rows).unwrap();
        let tangential_heat = RowBridge::new(&problem, &surface, heated, rows).unwrap();
        let normal = &heated_normals()[p];
        assert_ne!(normal, rows[p]);
        assert_eq!(normal.finite(), rows[p].finite());
        assert_eq!(normal.tail(), rows[p].tail());
        assert_eq!(normal.bound(), rows[p].bound());
        assert_eq!(normal.peak(), rows[p].peak());
        assert_eq!(normal.modes(), rows[p].modes());
        let mut heat_rows = rows;
        heat_rows[p] = normal;
        assert_eq!(
            RowBridge::new(&problem, &surface, unheated, heat_rows).unwrap(),
            base
        );
        let heat = RowBridge::new(&problem, &surface, heated, heat_rows).unwrap();
        assert_eq!(heat.components(), base.components());
        assert_eq!(heat.terminal_radius(), base.terminal_radius());
        assert_eq!(heat.evidence(), SupplierEvidence::Conditional);
        let ratio = big(heat.admitted_radius()) / big(base.admitted_radius());
        let (old_lower, new_lower) = [(7173, 6984), (7676, 6891), (7665, 7124)][p];
        let at = |n: i32| R::new(n.into(), 10_000.into());
        let tangential_ratio = big(tangential_heat.admitted_radius()) / big(base.admitted_radius());
        assert!(at(old_lower) < tangential_ratio && tangential_ratio < at(old_lower + 1));
        assert!(at(new_lower) < ratio && ratio < at(new_lower + 1));
        assert!(ratio < tangential_ratio * R::new(98.into(), 100.into()));
        println!(
            "{axis:?}: heat radius {:.12e}, base radius {:.12e}",
            float(heat.admitted_radius()),
            float(base.admitted_radius()),
        );
    }
}

#[test]
fn normal_heat_falls_back_for_an_incomplete_defect_box() {
    let problem = problem();
    let x = surface(&problem, Axis3::X);
    let (unheated, heated) = heat_fixture();
    // The output catalogue contains (0, 0, 8), whose image has X frequency
    // 16. At K = 50 the X half-width is 15.
    let normal = certify(Axis3::X, Axis3::X, "50").unwrap();
    assert_eq!(normal.half_widths()[0], 15);
    let opted_in = heat_row(Axis3::X, "50");
    assert_eq!(opted_in, normal);
    let narrow = [&normal, row(0, 1), row(0, 2)];
    let base = RowBridge::new(&problem, &x, unheated, narrow).unwrap();
    let heat = RowBridge::new(&problem, &x, heated, [&opted_in, narrow[1], narrow[2]]).unwrap();
    assert_eq!(heat, RowBridge::new(&problem, &x, heated, narrow).unwrap());
    assert_eq!(heat.components(), base.components());
    assert_eq!(heat.terminal_radius(), base.terminal_radius());
    assert_eq!(heat.evidence(), SupplierEvidence::Conditional);
    assert!(big(heat.admitted_radius()) < big(base.admitted_radius()));

    // The tangential heat bound is the same at either cutoff. With the
    // complete box the change exceeds the change in static normal squares.
    let full = RowBridge::new(
        &problem,
        &x,
        heated,
        [&heated_normals()[0], row(0, 1), row(0, 2)],
    )
    .unwrap();
    let excess_squared = |bridge: &RowBridge| {
        big(bridge.admitted_radius()).pow(2) - big(&bridge.components()[0]).pow(2)
    };
    assert!(excess_squared(&full) < excess_squared(&heat));
}

#[test]
fn mixed_heat_tightens_the_same_n4_chain_and_checks_its_history() {
    let problem = problem();
    let patch = surface(&problem, Axis3::X);
    let (plain, heated) = heat_fixture();
    let plan = RowPlan::new(&problem, rational("60")).unwrap();
    let y = certify(Axis3::X, Axis3::Y, "60").unwrap();
    let z = certify(Axis3::X, Axis3::Z, "60").unwrap();
    let curve = curve();
    let started = Instant::now();
    let scalar_row = RowSupCertificate::certify_with_heat(&problem, &patch, curve, &plan).unwrap();
    let scalar_prepare = started.elapsed();
    let started = Instant::now();
    let mixed = RowSupCertificate::certify_with_mixed_heat(&problem, &patch, curve, &plan).unwrap();
    let mixed_prepare = started.elapsed();
    assert_ne!(scalar_row, mixed);
    assert_eq!(mixed.finite(), scalar_row.finite());
    assert_eq!(mixed.bound(), scalar_row.bound());
    assert_eq!(mixed.tail(), scalar_row.tail());
    assert_eq!(mixed.modes(), scalar_row.modes());
    let started = Instant::now();
    let base = RowBridge::new(&problem, &patch, heated, [&scalar_row, &y, &z]).unwrap();
    let scalar_bridge = started.elapsed();
    let started = Instant::now();
    let tighter = RowBridge::new(&problem, &patch, heated, [&mixed, &y, &z]).unwrap();
    let mixed_bridge = started.elapsed();
    assert_eq!(tighter.components(), base.components());
    assert_eq!(tighter.terminal_radius(), base.terminal_radius());
    assert_eq!(tighter.evidence(), SupplierEvidence::Conditional);
    let ratio = big(tighter.admitted_radius()) / big(base.admitted_radius());
    assert!(ratio < R::new(99.into(), 100.into()));
    println!(
        "mixed joint {:.15e}, scalar joint {:.15e}, ratio {:.12}",
        float(tighter.admitted_radius()),
        float(base.admitted_radius()),
        float(tighter.admitted_radius()) / float(base.admitted_radius())
    );
    println!(
        "row preparation scalar {scalar_prepare:?}, mixed {mixed_prepare:?}; cached bridge scalar {scalar_bridge:?}, mixed {mixed_bridge:?}"
    );
    assert_eq!(
        RowBridge::new(&problem, &patch, plain, [&mixed, &y, &z]),
        RowBridge::new(&problem, &patch, plain, [&scalar_row, &y, &z])
    );
    assert_eq!(mixed.clone(), mixed);

    // Identical caller digest and terminal data with a genuinely changed
    // interior. Frozen-only scalar rows can be shared across those traces.
    let mut data = fixture::curve().clone();
    let value = &mut data.nodes[1][0];
    for component in value {
        *component = terminal_verdict::from_big(&(big(component) / R::from_integer(2.into())));
    }
    let crossed = admit(&problem, &data).unwrap();
    let crossed_mixed =
        RowSupCertificate::certify_with_mixed_heat(&problem, &patch, &crossed, &plan).unwrap();
    assert_eq!(crossed_mixed.digest(), scalar_row.digest());
    assert_eq!(crossed_mixed.finite(), scalar_row.finite());
    assert_eq!(crossed_mixed.tail(), scalar_row.tail());
    assert_ne!(mixed, crossed_mixed);
    assert_eq!(
        RowBridge::new(&problem, &patch, heated, [&crossed_mixed, &y, &z]).unwrap_err(),
        CertificateRefusal::ReferenceMismatch
    );
}

#[test]
fn mixed_heat_preserves_the_ordinary_certificate_at_an_ineligible_cutoff() {
    let problem = problem();
    let patch = surface(&problem, Axis3::X);
    let plan = RowPlan::new(&problem, rational("50")).unwrap();
    let scalar = RowSupCertificate::certify_with_heat(&problem, &patch, curve(), &plan).unwrap();
    let mixed =
        RowSupCertificate::certify_with_mixed_heat(&problem, &patch, curve(), &plan).unwrap();
    assert_eq!(mixed, scalar);
}

/// Terminal coefficients near `2^43` m/s (`2^48` times the fixture's) are
/// admitted by the curve but
/// beyond the kernel's `2^8` cap: refused before any product, on the normal
/// only. Unguarded, `b sin` alone would leave `i128` here. The tangential
/// rows do not read `v` and are unchanged.
#[test]
fn a_huge_terminal_coefficient_is_refused() {
    let problem = problem();
    let mut data = fixture::curve().clone();
    let scale = rational("281474976710656");
    for x in data.nodes.last_mut().unwrap()[0].iter_mut() {
        *x = terminal_verdict::from_big(&(big(x) * big(&scale)));
    }
    let curve = admit(&problem, &data).unwrap();
    assert_eq!(
        certify_on(&curve, Axis3::X, Axis3::X, "60").unwrap_err(),
        CertificateRefusal::Capacity
    );
    let tangent = certify_on(&curve, Axis3::X, Axis3::Y, "60").unwrap();
    assert_eq!(tangent.finite(), row(0, 1).finite());
    assert_eq!(tangent.bound(), row(0, 1).bound());
}

#[test]
fn row_bridge_checks_terminal_coefficients_even_when_digests_match() {
    let problem = problem();
    let surface = surface(&problem, Axis3::X);
    let chain = referenced();
    let mut data = fixture::curve().clone();
    let equivalent = admit(&problem, &data).unwrap();
    let normal = certify_on(&equivalent, Axis3::X, Axis3::X, "40").unwrap();
    RowBridge::new(&problem, &surface, chain, [&normal, row(0, 1), row(0, 2)]).unwrap();

    // Scaling the whole vector preserves solenoidality and leaves the initial node intact.
    for x in &mut data.nodes.last_mut().unwrap()[0] {
        *x = terminal_verdict::from_big(&(big(x) / R::from_integer(2.into())));
    }
    let changed = admit(&problem, &data).unwrap();
    let different = certify_on(&changed, Axis3::X, Axis3::X, "40").unwrap();
    assert_eq!(different.digest(), normal.digest());
    assert_eq!(different.support(), normal.support());
    assert_eq!(different.analytic_radius(), normal.analytic_radius());
    assert!(big(different.reference_moment()) < big(normal.reference_moment()));
    assert!(big(different.bound()) < big(normal.bound()));
    assert_eq!(
        RowBridge::new(
            &problem,
            &surface,
            chain,
            [&different, row(0, 1), row(0, 2)]
        )
        .unwrap_err(),
        CertificateRefusal::ReferenceMismatch
    );
}

/// A problem with unit modes along X and Z and `(0, far, 0)` on `lengths`,
/// and its one-cell order-1 curve at rest at `rho = 1/64`.
fn custom(lengths: [ExactRational3; 3], far: i32) -> (TerminalProblem3, ReferenceCurve) {
    let mode = |k, v| TerminalMode3::new(InitialSineMode3::new(k, v, t(0, 1)), q(0, 1));
    let zero = AxisPressure3::new(q(0, 1), t(0, 1));
    let (tenth, none) = (q(1, 10), q(0, 1));
    let problem = TerminalProblem3::new(
        lengths,
        q(1, 20),
        q(1, 5),
        [
            mode([1, 0, 0], [none, tenth, none]),
            mode([0, far, 0], [tenth, none, none]),
            mode([0, 0, 1], [tenth, none, none]),
        ],
        [zero, zero, zero],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    // `b_m(0) = v_j/2` on the unit mode `e_j`.
    let half = |x: ExactRational3| {
        CertificateRational::new(x.numerator(), 2 * x.denominator() as u128).unwrap()
    };
    let modes = reference_modes(1).unwrap();
    let node: Vec<[CertificateRational; 3]> = modes
        .iter()
        .map(|m| {
            let j = m.iter().position(|x| *x == 1).unwrap();
            problem.modes()[j].sine().velocity().map(half)
        })
        .collect();
    let zeros = vec![std::array::from_fn(|_| rational("0")); modes.len()];
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.to_string(),
        order: 1,
        cells: 1,
        time_degree: 3,
        time: rational("1/5"),
        viscosity: rational("1/20"),
        analytic_radius: rational("1/64"),
        modes,
        nodes: vec![node.clone(), node],
        slopes: vec![zeros.clone(), zeros],
        digest: [0; 32],
    };
    let lattice = SupportLattice::new(&problem, 1).unwrap();
    let curve = ReferenceCurve::new(&problem, &lattice, &data).unwrap();
    (problem, curve)
}

/// A support mode at `l = (0, 2^15, 0)` on unit lengths: the normal is
/// refused on its cutoff, and the tangent reads no support, so no table
/// spans the support's reach. The `(0, 2^30, 0)` of the review is not an
/// admissible curve here (its forcing bound `e^(rho r)` leaves the rational
/// registers unless `rho < 10^-6`, and then `K >= 1/rho` is `RowWork`); the
/// kernel's `shape` refuses it directly (unit test).
#[test]
fn a_far_support_mode_is_never_tabulated() {
    let (problem, curve) = custom([q(1, 1), q(1, 1), q(1, 1)], 1 << 15);
    let plan = RowPlan::new(&problem, rational("64")).unwrap();
    assert_eq!(plan.half_widths(), [10, 10, 10]);
    let surface = surface(&problem, Axis3::X);
    assert_eq!(
        RowSupCertificate::certify(&problem, &surface, &curve, Axis3::X, &plan).unwrap_err(),
        CertificateRefusal::CutoffBelowReference
    );
    let tangent = RowSupCertificate::certify(&problem, &surface, &curve, Axis3::Y, &plan).unwrap();
    assert!(float(tangent.reference_radius()) > 2.0e5);
    // `l_2 = 0 mod 2^15` leaves the plane `l_2 = 0` of the box.
    assert_eq!(tangent.modes(), 21 * 21 - 1);
}

/// A tangential box of `13 1201^2 < 2^28` points whose sinc products,
/// `1201^2 > 2^20`, are refused before any table is built.
#[test]
fn a_wide_tangent_table_is_refused_before_allocation() {
    let (problem, curve) = custom([q(1, 100), q(1, 1), q(1, 1)], 1);
    let plan = RowPlan::new(&problem, rational("3771")).unwrap();
    assert_eq!(plan.half_widths(), [6, 600, 600]);
    let surface = surface(&problem, Axis3::X);
    assert_eq!(
        RowSupCertificate::certify(&problem, &surface, &curve, Axis3::Y, &plan).unwrap_err(),
        CertificateRefusal::Capacity
    );
}

/// The `1/2` of the normal ball is `Pressure.pressure_diag_le`, with no
/// reality premise: the problem asserted `Complex` gives the same rows and
/// the same balls.
#[test]
fn field_class_does_not_enter_the_row_balls() {
    let real = problem();
    let complex = complex();
    assert_ne!(real.id(), complex.id());
    let curve = admit(&complex, fixture::curve()).unwrap();
    let plan = RowPlan::new(&complex, rational("60")).unwrap();
    let surface = surface(&complex, Axis3::X);
    let rows: Vec<RowSupCertificate> = AXES
        .iter()
        .map(|c| RowSupCertificate::certify(&complex, &surface, &curve, *c, &plan).unwrap())
        .collect();
    for (c, certificate) in rows.iter().enumerate() {
        assert_eq!(certificate.bound(), row(0, c).bound());
    }
    // The restart of `terminal_continuation.rs`, private at HEAD.
    let restart = ContinuationRestart {
        ceiling: rational("507892909438736707600605521122431/536870912000000000000000000000000"),
        forcing: rational("453/250"),
        ball: rational("2"),
        step: rational("1/500"),
        heat_integral: rational("1/5"),
        euler_lower: rational("2"),
    };
    let times = (0..=160).map(|i| rational(&format!("{i}/800"))).collect();
    let records = records(&operands()).unwrap();
    let chain =
        ContinuationChain::new(&complex, rational("1/50"), 4, times, records, restart).unwrap();
    let with_modes = chain
        .clone()
        .bind_reference(residual(
            &curve,
            ReferenceResidualCertificate::check_with_mode_defects,
        ))
        .unwrap();
    let chain = bind(chain, &curve);
    let rows = [&rows[0], &rows[1], &rows[2]];
    let ours = RowBridge::new(&complex, &surface, &chain, rows).unwrap();
    assert_eq!(
        RowBridge::new(&complex, &surface, &with_modes, rows).unwrap(),
        ours
    );
    let theirs = RowBridge::new(
        &real,
        &self::surface(&real, Axis3::X),
        referenced(),
        [row(0, 0), row(0, 1), row(0, 2)],
    )
    .unwrap();
    assert_eq!(ours.components(), theirs.components());
    assert_eq!(ours.admitted_radius(), theirs.admitted_radius());
}
