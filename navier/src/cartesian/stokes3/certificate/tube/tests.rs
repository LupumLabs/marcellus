use super::super::dyadic::Dyadic;
use super::super::tests::{other_problem, problem, r};
use super::super::verdict::SupplierEvidence;
use super::envelope::{CellForcing, CellRates, EnvelopeState, step};
use super::exponential::Exponential;
use super::*;
use proptest::prelude::*;
use std::sync::OnceLock;

type Q = CertificateRational;

fn float(value: &Q) -> f64 {
    let text = value.to_string();
    match text.split_once('/') {
        Some((n, d)) => n.parse::<f64>().unwrap() / d.parse::<f64>().unwrap(),
        None => text.parse().unwrap(),
    }
}

fn dyadic(value: Dyadic) -> f64 {
    float(&value.to_rational().unwrap())
}

/// `C(68)`, `C(50)`, `C((50, 68])`, `C(100)` at `sigma = 1/50`, once.
fn constants() -> &'static ConversionConstants {
    static CONSTANTS: OnceLock<ConversionConstants> = OnceLock::new();
    CONSTANTS.get_or_init(|| {
        let start = std::time::Instant::now();
        let constants = ConversionConstants::new(&problem(), &r(1, 50), 68, 100).unwrap();
        println!("conversion constants: {:?}", start.elapsed());
        constants
    })
}

#[test]
fn the_conversion_constants_match_the_module_sums() {
    let c = constants();
    let expected = [
        (ConversionConstant::Base, 22744, 81.01529904444767, r(82, 1)),
        (ConversionConstant::Half, 9046, 38.01254827902529, r(39, 1)),
        (
            ConversionConstant::Band,
            22744 - 9046,
            71.54386663157126,
            r(72, 1),
        ),
        (
            ConversionConstant::Child,
            72388,
            248.08199990507956,
            r(124041, 500),
        ),
    ];
    for (which, count, value, design) in expected {
        let upper = c.upper(which);
        println!(
            "{which:?}: {upper} = {:.10}, {} signed",
            float(upper),
            c.count(which)
        );
        assert_eq!(c.count(which), count, "{which:?}");
        assert!((float(upper) - value).abs() < 1e-9, "{which:?}");
        assert!(
            upper.compare(&design).unwrap() == Ordering::Less,
            "{which:?}"
        );
    }
    assert!(float(c.upper(ConversionConstant::Child)) > 248.081);
    assert_eq!(c.shells(), 14190);
}

#[test]
fn conversion_refusals() {
    let p = problem();
    assert_eq!(
        ConversionConstants::new(&p, &Q::zero(), 68, 100),
        Err(CertificateRefusal::NonPositiveAnalyticRadius)
    );
    assert_eq!(
        ConversionConstants::new(&p, &r(1, 50), 0, 100),
        Err(CertificateRefusal::TubeCascade)
    );
    // `q <= 400` needs a box of about 6 10^7 points.
    assert_eq!(
        ConversionConstants::new(&p, &r(1, 50), 68, 400),
        Err(CertificateRefusal::Capacity)
    );
}

#[test]
fn the_exponentials_enclose_and_agree_with_exp_upper() {
    let exponential = Exponential::new().unwrap();
    for (n, d) in [
        (0, 1),
        (1, 400),
        (1, 4),
        (1, 1),
        (101, 100),
        (2, 1),
        (5, 1),
        (40, 1),
    ] {
        let x = Enclosure::from_rational(&r(n, d)).unwrap();
        let grow = exponential.grow(x).unwrap();
        let decay = exponential.decay(x).unwrap();
        let exact = (n as f64 / d as f64).exp();
        assert!(dyadic(grow.lower()) <= exact * (1.0 + 1e-15));
        assert!(dyadic(grow.upper()) >= exact * (1.0 - 1e-15));
        assert!(dyadic(decay.lower()) <= (1.0 + 1e-15) / exact);
        assert!(dyadic(decay.upper()) >= (1.0 - 1e-15) / exact);
        let width = |e: Enclosure| dyadic(e.upper()) / dyadic(e.lower()) - 1.0;
        assert!(width(grow) < 1e-30 && width(decay) < 1e-30, "{n}/{d}");
        // `e^x e^-x = 1` lies in the product.
        let one = grow.multiply(decay).unwrap();
        assert!(one.lower() <= Enclosure::integer(1).unwrap().lower());
        assert!(one.upper() >= Enclosure::integer(1).unwrap().upper());
        if let Ok(upper) = x.upper().exp_upper() {
            // Both are uppers of the same Taylor bound: exactly,
            // `|ours - exp_upper| 2^100 <= exp_upper`.
            let (ours, theirs) = (
                grow.upper().to_rational().unwrap(),
                upper.to_rational().unwrap(),
            );
            let gap = ours.subtract(&theirs).unwrap().absolute();
            let lift = Q::from_dyadic(false, 1, 100).unwrap();
            assert!(
                at_most(&gap.multiply(&lift).unwrap(), &theirs).unwrap(),
                "{n}/{d}"
            );
            assert!(at_most(&grow.lower().to_rational().unwrap(), &theirs).unwrap());
        }
    }
    assert_eq!(
        exponential.grow(Enclosure::integer(-1).unwrap()),
        Err(CertificateRefusal::NegativeOperand)
    );
}

/// The adopted rates: `a = 1/4`, `lambda = 606/5`, `mu = 500`, `h = 1/100`.
fn adopted_rates(exponential: &Exponential) -> CellRates {
    CellRates::new(exponential, &r(1, 4), &r(606, 5), &r(500, 1), &r(1, 100)).unwrap()
}

/// The coefficients of a cell at `eps`, `R`, with the adopted design.
fn forcing(eps: f64, guard: f64) -> ([f64; 8], CellForcing) {
    let (s, h, l0, n, c0, ch, cs) = (1.1, 35.2, 68.0, 100.0, 82.0, 39.0, 72.0);
    let floats = [
        eps,
        (s * l0 + h) * c0,
        l0 * guard * guard,
        s * n + h + n * guard,
        n * ch / 2.0,
        n * guard * cs,
        n * ch * cs / 2.0,
        0.0,
    ];
    let e = |x: f64| Enclosure::from_rational(&Q::from_binary64(x.to_bits()).unwrap()).unwrap();
    let forcing = CellForcing {
        defect: e(floats[0]),
        coupling: e(floats[1]),
        source: e(floats[2]),
        child_level: e(floats[3]),
        child_drift: e(floats[4]),
        child_l2: e(floats[5]),
        child_square: e(floats[6]),
        child_tail: e(floats[7]),
    };
    (floats, forcing)
}

/// A first-order explicit lower scheme for the cooperative system: with
/// `m = 1 - mu dt <= e^(-mu dt)` and the forcing frozen at `m x_n`, below its
/// value on the step, `x_(n+1) = m x_n + dt (1 - mu dt/2) F(m x_n)`.
fn euler_lower(c: &[f64; 8], start: [f64; 3], width: f64, steps: usize) -> [f64; 3] {
    let (a, lambda, mu) = (0.25, 121.2, 500.0);
    let dt = width / steps as f64;
    let [mut d, mut w, mut y] = start;
    for _ in 0..steps {
        let (md, mw, my) = (
            d * (1.0 - a * dt),
            w * (1.0 - lambda * dt),
            y * (1.0 - mu * dt),
        );
        let fd = c[0];
        let fw = c[1] * md + c[2];
        let fy = (c[3] + c[4] * md) * mw + c[5] * md + c[6] * md * md + c[7];
        d = md + dt * (1.0 - a * dt / 2.0) * fd;
        w = mw + dt * (1.0 - lambda * dt / 2.0) * fw;
        y = my + dt * (1.0 - mu * dt / 2.0) * fy;
    }
    [d, w, y]
}

fn state(values: [f64; 3]) -> EnvelopeState {
    let e = |x: f64| Enclosure::from_rational(&Q::from_binary64(x.to_bits()).unwrap()).unwrap();
    EnvelopeState {
        l2: e(values[0]),
        base: e(values[1]),
        child: e(values[2]),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// The closed-form node values dominate a fine lower Euler run and stay
    /// within its first-order error.
    #[test]
    fn the_closed_forms_dominate_a_lower_euler_scheme(
        eps in 0.0_f64..2e-4,
        guard in 1e-3_f64..0.5,
        d in 0.0_f64..3e-3,
        w in 0.0_f64..0.3,
        y in 0.0_f64..0.3,
    ) {
        let exponential = Exponential::new().unwrap();
        let rates = adopted_rates(&exponential);
        let (floats, cell) = forcing(eps, guard);
        let inverse = Enclosure::integer(4).unwrap();
        let conversion = Enclosure::integer(82).unwrap();
        let out = step(&rates, inverse, conversion, &cell, state([d, w, y]), 0).unwrap().next;
        let lower = euler_lower(&floats, [d, w, y], 0.01, 20_000);
        for (value, euler) in [(out.l2, lower[0]), (out.base, lower[1]), (out.child, lower[2])] {
            let (lo, hi) = (dyadic(value.lower()), dyadic(value.upper()));
            prop_assert!(hi >= euler * (1.0 - 1e-12) - 1e-300);
            prop_assert!(lo <= euler * (1.0 + 2e-3) + 1e-12);
        }
    }

    /// Every node value is monotone in the incoming `D` and in `R`.
    #[test]
    fn the_node_values_are_monotone_in_d_and_r(
        eps in 0.0_f64..2e-4,
        guard in 1e-3_f64..0.5,
        d in 0.0_f64..3e-3,
        w in 0.0_f64..0.3,
        bump in 1e-9_f64..1e-3,
    ) {
        let exponential = Exponential::new().unwrap();
        let rates = adopted_rates(&exponential);
        let inverse = Enclosure::integer(4).unwrap();
        let conversion = Enclosure::integer(82).unwrap();
        let run = |eps: f64, guard: f64, d: f64| {
            let (_, cell) = forcing(eps, guard);
            step(&rates, inverse, conversion, &cell, state([d, w, w]), 0).unwrap()
        };
        let base = run(eps, guard, d);
        for other in [run(eps, guard, d + bump), run(eps, guard + bump, d)] {
            let pairs = [
                (base.next.l2, other.next.l2),
                (base.next.base, other.next.base),
                (base.next.child, other.next.child),
            ];
            for (small, large) in pairs {
                prop_assert!(small.lower() <= large.upper());
            }
            prop_assert!(base.guard_load <= other.guard_load);
        }
    }
}

/// A small design on the fixture: ten cells of the adopted shape.
fn parameters(cells: usize) -> TubeParameters {
    TubeParameters {
        rate: r(1, 4),
        base_cutoff: 68,
        child_cutoff: 100,
        guards: GuardProfile::uniform(r(7, 500), cells),
        conversion: SuppliedConversion {
            base: r(82, 1),
            half: r(39, 1),
            band: r(72, 1),
            child: r(249, 1),
        },
        initial: InitialError::zero(),
        forcing: ForcingShift::zero(),
        ball: None,
        handoff: HandoffTarget {
            delta_z: r(3, 4000),
            eps_z: r(1, 4000),
            alpha: r(7, 20),
            s_z: r(11, 10),
            r_z: r(9, 10),
            e_res: Q::zero(),
            j: r(1, 2500),
            j_tail: Q::zero(),
            d_z: None,
        },
    }
}

fn design(cells: u32) -> TubeDesign {
    TubeDesign {
        support: 32,
        cells,
        width: r(1, 100),
        analytic_radius: r(1, 50),
        defects: CellValues::Uniform(r(1, 50000)),
        velocity: CellValues::Uniform(r(11, 10)),
        derivative: CellValues::Uniform(r(176, 5)),
        parameters: parameters(cells as usize),
    }
}

fn refusal(design: &TubeDesign) -> CertificateRefusal {
    match TubeInputs::from_design(&problem(), constants(), design) {
        Ok(inputs) => check_tube(&inputs).unwrap_err(),
        Err(refusal) => refusal,
    }
}

/// The refusal of the ten-cell design after `edit`.
fn refused(edit: impl FnOnce(&mut TubeDesign)) -> CertificateRefusal {
    let mut design = design(10);
    edit(&mut design);
    refusal(&design)
}

#[test]
fn a_short_adopted_tube_is_accepted() {
    let inputs = TubeInputs::from_design(&problem(), constants(), &design(10)).unwrap();
    let certificate = check_tube(&inputs).unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    let cells = certificate.report().cells();
    assert_eq!(cells.len(), 10);
    assert_eq!(*cells[0].lambda(), r(606, 5));
    // `D(0) = 0`, and `D` rises toward `4 eps` continuously across nodes.
    assert_eq!(cells[0].l2()[0], Dyadic::ZERO);
    for pair in cells.windows(2) {
        assert!(pair[0].l2()[1] <= pair[1].l2()[1]);
        assert_eq!(pair[0].l2()[1], pair[1].l2()[0]);
    }
}

#[test]
fn malformed_designs_are_refused_in_order() {
    use CertificateRefusal as R;
    assert_eq!(refused(|d| d.cells = 0), R::TubeShape);
    assert_eq!(
        refused(|d| d.defects = CellValues::PerCell(vec![r(1, 50000); 9])),
        R::TubeShape
    );
    assert_eq!(
        refused(|d| d.parameters.guards = GuardProfile::uniform(r(7, 500), 11)),
        R::TubeShape
    );
    assert_eq!(refused(|d| d.width = Q::zero()), R::NonPositiveWidth);
    assert_eq!(refused(|d| d.parameters.rate = Q::zero()), R::TubeDecay);
    assert_eq!(
        refused(|d| d.parameters.initial.tails[1] = r(-1, 10)),
        R::NegativeOperand
    );
    assert_eq!(
        refused(|d| d.parameters.handoff.alpha = Q::zero()),
        R::TubeTarget
    );
    // `N - N_v = 60 < 68`.
    assert_eq!(refused(|d| d.support = 40), R::TubeCascade);
    assert_eq!(
        refused(|d| d.analytic_radius = r(1, 40)),
        R::AnalyticRadiusMismatch
    );
    assert_eq!(
        refused(|d| d.parameters.conversion.band = r(7154, 100)),
        R::TubeConversion {
            which: ConversionConstant::Band
        }
    );
    let mut short = design(10);
    // `(e^(1/40) - 1)/(1/4) = 0.1012...` at ten cells.
    short.parameters.ball = Some(DataBall { slope: r(1, 1) });
    assert!(TubeInputs::from_design(&problem(), constants(), &short).is_ok());
    let mut long = design(800);
    // `4 (e^2 - 1) = 25.556...`.
    long.parameters.ball = Some(DataBall {
        slope: r(2555, 100),
    });
    assert_eq!(refusal(&long), R::TubeBall);
    assert_eq!(
        TubeInputs::from_design(&other_problem(), constants(), &design(10)),
        Err(R::ProblemMismatch)
    );
}

#[test]
fn the_rate_and_cutoff_conditions_refuse_before_integration() {
    // `H = 1924/10` on cell 3: `lambda = 1156/5 - 374/5 - 962/5 < 0`.
    let derivative = |d: &mut TubeDesign| {
        d.derivative = CellValues::PerCell(
            (0..10)
                .map(|c| if c == 3 { r(1924, 10) } else { r(176, 5) })
                .collect(),
        );
    };
    assert_eq!(
        refused(derivative),
        CertificateRefusal::TubeRate { cell: 3 }
    );
    // `(S + R)/(2 nu) = 10 (S + R) = 71 > 68` on cell 5.
    let guard = |d: &mut TubeDesign| {
        let mut guards = vec![r(7, 500); 10];
        guards[5] = r(6, 1);
        d.parameters.guards = GuardProfile::new(guards);
    };
    assert_eq!(refused(guard), CertificateRefusal::TubeCutoff { cell: 5 });
}

#[test]
fn the_gates_refuse_in_order() {
    use CertificateRefusal as R;
    let above = r(1, 80000).add(&r(1, 10_000_000)).unwrap();
    assert_eq!(
        refused(|d| d.parameters.forcing.l2 = above),
        R::TubeResidual
    );
    assert_eq!(
        refused(|d| d.parameters.guards = GuardProfile::uniform(r(1, 100_000), 10)),
        R::TubeGuard { cell: 0 }
    );
    assert_eq!(
        refused(|d| d.parameters.handoff.j = r(3, 4000)),
        R::TubeEntry
    );
    assert_eq!(
        refused(|d| d.parameters.handoff.d_z = Some(Q::zero())),
        R::TubeTail
    );
    assert_eq!(refused(|d| d.parameters.handoff.s_z = r(2, 1)), R::TubeTrap);
}
