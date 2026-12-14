use super::super::tests::{big, complex_problem, other_problem, problem, r};
use super::*;
use crate::cartesian::stokes3::certificate::OPERAND_BITS;
use num_bigint::BigInt;
use num_rational::BigRational;

/// The report's operands (l.358, l.362, l.456): box `(1, 2, 4)`, degree 12,
/// `333/106 < pi < 355/113`, 128 intervals, `rho_lo = 1999/100000`.
fn operands() -> ConvectionKernelOperands {
    ConvectionKernelOperands {
        window: [1, 2, 4],
        taylor_order: 12,
        pi_lower: r(333, 106),
        pi_upper: r(355, 113),
        tail_intervals: 128,
        radius_lower: r(1999, 100_000),
    }
}

fn check_at(
    problem: &TerminalProblem3,
    target: CertificateRational,
    edit: impl FnOnce(&mut ConvectionKernelOperands),
) -> Result<ConvectionKernelCertificate, CertificateRefusal> {
    let lattice = SupportLattice::new(problem, 4).unwrap();
    let mut operands = operands();
    edit(&mut operands);
    check_convection_kernel(problem, &lattice, r(1, 50), target, operands)
}

fn refusal(edit: impl FnOnce(&mut ConvectionKernelOperands)) -> CertificateRefusal {
    check_at(&problem(), r(19, 20), edit).unwrap_err()
}

fn pow2(bits: u32) -> BigInt {
    BigInt::from(1) << bits
}

/// `floor` or `ceil` of `sqrt(x) 2^64`, over `2^64`.
fn root(x: &BigRational, up: bool) -> BigRational {
    let scaled = x * BigRational::from_integer(pow2(128));
    let n = if up { scaled.ceil() } else { scaled.floor() }.to_integer();
    let mut s = n.sqrt();
    if up && &s * &s < n {
        s += 1;
    }
    BigRational::new(s, pow2(64))
}

fn taylor_lower(order: u32, x: &BigRational) -> BigRational {
    let (mut sum, mut term) = (
        BigRational::from_integer(0.into()),
        BigRational::from_integer(1.into()),
    );
    for m in 0..order {
        sum += &term;
        term = term * x / BigInt::from(m + 1);
    }
    sum
}

/// `ceil(2^128 / T_12(x))/2^128` at `x = floor_64(2 (333/106) rho f)`.
fn damping(rho: &BigRational, f: &BigRational) -> BigRational {
    let pi = BigRational::new(333.into(), 106.into());
    let x = BigRational::from_integer(2.into()) * pi * rho * f;
    let x = BigRational::new(
        (x * BigRational::from_integer(pow2(64)))
            .floor()
            .to_integer(),
        pow2(64),
    );
    let scaled = BigRational::from_integer(pow2(128)) / taylor_lower(12, &x);
    BigRational::new(scaled.ceil().to_integer(), pow2(128))
}

/// The checker's squared upper of one pair, from the definitions.
fn reference_upper(p: [i64; 3], q: [i64; 3], rho: &BigRational, real: bool) -> BigRational {
    let w = |l: [i64; 3]| -> Vec<BigRational> {
        l.iter()
            .zip([2, 3, 5])
            .map(|(c, len)| BigRational::new((*c).into(), len.into()))
            .collect()
    };
    let dot = |a: &[BigRational], b: &[BigRational]| -> BigRational {
        a.iter().zip(b).map(|(x, y)| x * y).sum()
    };
    let (wp, wq) = (w(p), w(q));
    let cross: Vec<_> = (0..3)
        .map(|i| &wp[(i + 1) % 3] * &wq[(i + 2) % 3] - &wp[(i + 2) % 3] * &wq[(i + 1) % 3])
        .collect();
    let sine = dot(&cross, &cross) / (dot(&wp, &wp) * dot(&wq, &wq));
    let lengths = root(&dot(&wp, &wp), false) + root(&dot(&wq, &wq), false);
    let mut sum = BigRational::from_integer(0.into());
    for sign in if real { vec![1, -1] } else { vec![1] } {
        let out: Vec<_> = wp
            .iter()
            .zip(&wq)
            .map(|(a, b)| a + b * BigInt::from(sign))
            .collect();
        let f = (&lengths - root(&dot(&out, &out), true)).max(BigRational::from_integer(0.into()));
        sum += damping(rho, &f);
    }
    let value = sine * &sum * &sum;
    if real { value / BigInt::from(4) } else { value }
}

/// `C_C = sqrt(60525/61009) e^(-pi (3 - sqrt 5)/50)` and the `C_R` of l.370.
fn sharp(real: bool) -> f64 {
    use std::f64::consts::PI;
    if real {
        let (a, b) = (19.0 * PI / 15.0, PI * 661_f64.sqrt() / 15.0);
        let plus = (-(a + b - 2.0 * PI * 10_f64.sqrt() / 3.0) / 50.0).exp();
        let minus = (-(a + b - 2.0 * PI * 261_f64.sqrt() / 15.0) / 50.0).exp();
        (238_500.0_f64 / 238_621.0).sqrt() * (plus + minus) / 2.0
    } else {
        (60_525.0_f64 / 61_009.0).sqrt() * (-PI * (3.0 - 5_f64.sqrt()) / 50.0).exp()
    }
}

fn float(value: &CertificateRational) -> f64 {
    let v = big(value);
    let scale = BigRational::from_integer(BigInt::from(10).pow(18));
    let scaled = (v * scale).floor().to_integer();
    scaled.to_string().parse::<f64>().unwrap() / 1e18
}

/// Both classes on the fixture: the report's maximizers, enclosures that
/// bracket the sharp constants, and the exact checker arithmetic.
#[test]
fn fixture_kernels_bracket_the_sharp_constants() {
    let rho = BigRational::new(1.into(), 50.into());
    for (problem, real, target, maximizer) in [
        (
            complex_problem(),
            false,
            r(19, 20),
            [[-1, -1, -1], [0, 1, -4]],
        ),
        (problem(), true, r(237, 250), [[-1, -1, -1], [-1, 2, 1]]),
    ] {
        let certificate = check_at(&problem, target.clone(), |_| {}).unwrap();
        assert_eq!(certificate.lattice_points(), 18);
        assert_eq!(certificate.pairs(), 324);
        assert_eq!(certificate.lattice_gap().gap(), &r(361, 900));
        assert_eq!(certificate.target(), &target);
        assert_eq!(certificate.analytic_radius(), &r(1, 50));
        assert_eq!(certificate.radius_lower(), &r(1999, 100_000));
        assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
        let lattice = SupportLattice::new(&problem, 4).unwrap();
        assert_eq!(certificate.support(), lattice.id());
        let at = certificate.at_radius();
        assert_eq!(at.maximizer(), maximizer);
        let [p, q] = maximizer;
        assert_eq!(big(at.finite_upper()), reference_upper(p, q, &rho, real));
        let c = sharp(real);
        let (lower, upper) = (float(at.finite_lower()), float(at.finite_upper()));
        println!(
            "real {real}: chi^2 in [{lower}, {upper}], sqrt [{}, {}], sharp {c}, tail {} at {}",
            lower.sqrt(),
            upper.sqrt(),
            float(at.tail_upper()).sqrt(),
            at.tail_interval()
        );
        assert!(lower < c * c && c * c < upper);
        assert!(upper - lower < 4e-6);
        // The buffer radius only enlarges the kernel.
        let buffer = certificate.at_buffer();
        assert!(buffer.finite_upper().compare(at.finite_upper()).unwrap() == Ordering::Greater);
        assert!(buffer.tail_upper().compare(at.tail_upper()).unwrap() == Ordering::Greater);
    }
}

#[test]
fn targets_follow_the_field_class() {
    use CertificateRefusal::KernelPairExceeded;
    for problem in [problem(), complex_problem()] {
        check_at(&problem, r(19, 20), |_| {}).unwrap();
        assert!(matches!(
            check_at(&problem, r(9, 10), |_| {}).unwrap_err(),
            KernelPairExceeded { .. }
        ));
    }
    let real = check_at(&problem(), r(237, 250), |_| {}).unwrap();
    assert_eq!(real.field_class(), FieldClass::Real);
    // `C_C > 237/250`: the complex kernel refuses the real target.
    assert!(matches!(
        check_at(&complex_problem(), r(237, 250), |_| {}).unwrap_err(),
        KernelPairExceeded { .. }
    ));
}

#[test]
fn each_operand_refuses() {
    use CertificateRefusal::*;
    let p = problem();
    let foreign = SupportLattice::new(&other_problem(), 4).unwrap();
    let at = |rho, target| check_convection_kernel(&p, &foreign, rho, target, operands());
    assert_eq!(at(r(1, 50), r(19, 20)).unwrap_err(), ProblemMismatch);
    let lattice = SupportLattice::new(&p, 4).unwrap();
    let at = |rho, target| check_convection_kernel(&p, &lattice, rho, target, operands());
    let wide = CertificateRational::new(1, u128::MAX)
        .unwrap()
        .square()
        .unwrap()
        .square()
        .unwrap();
    assert!(!wide.fits(OPERAND_BITS));
    assert_eq!(at(r(1, 50), wide).unwrap_err(), OperandWidth);
    assert_eq!(
        at(r(0, 1), r(19, 20)).unwrap_err(),
        NonPositiveAnalyticRadius
    );
    for target in [r(0, 1), r(-1, 2), r(11, 10)] {
        assert_eq!(at(r(1, 50), target).unwrap_err(), ConvectionTarget);
    }
    for buffer in [r(0, 1), r(1, 50), r(1, 40)] {
        assert_eq!(refusal(|o| o.radius_lower = buffer), RadiusBuffer);
    }
    assert_eq!(refusal(|o| o.pi_upper = r(3, 1)), PiUpperBound);
    assert_eq!(refusal(|o| o.pi_upper = r(354, 113)), PiUpperBound);
    for m in [0, CONVECTION_TAIL_INTERVALS + 1] {
        assert_eq!(refusal(|o| o.tail_intervals = m), ConvectionTailIntervals);
    }
    assert_eq!(refusal(|o| o.window = [64, 64, 64]), ConvectionWork);
    // The embedded gap check, on the same box.
    assert_eq!(refusal(|o| o.pi_lower = r(22, 7)), PiBound);
    assert_eq!(refusal(|o| o.window = [0, 2, 4]), PressureBox);
    assert_eq!(refusal(|o| o.taylor_order = 0), PressureTaylorOrder);
    assert_eq!(refusal(|o| o.taylor_order = 17), PressureTaylorOrder);
    // `((1 + 1)/5)^2 = 4/25 < 361/900`: the complement may hide the gap.
    assert_eq!(refusal(|o| o.window = [1, 1, 1]), LatticeGap);
    // Two intervals: on `[0, 1]` the bound is one at `t = 1`, which the
    // real average also takes on `[-1, 0]` through its `-t` channel.
    assert_eq!(
        refusal(|o| o.tail_intervals = 2),
        KernelTailExceeded { interval: 0 }
    );
    assert_eq!(
        check_at(&complex_problem(), r(19, 20), |o| o.tail_intervals = 2).unwrap_err(),
        KernelTailExceeded { interval: 1 }
    );
    // There the squared upper is exactly `1 = C^2`, and equality passes.
    check_at(&problem(), r(1, 1), |o| o.tail_intervals = 2).unwrap();
    assert_eq!(
        KernelTailExceeded { interval: 1 }.to_string(),
        "tail interval 1 exceeds the convection target"
    );
}

/// The lower enclosure reads the Taylor upper, which `taylor_within` admits.
#[test]
fn taylor_upper_is_the_checked_upper() {
    for (n, d) in [(0, 1), (1, 20), (1, 2), (1, 1)] {
        let x = r(n, d);
        for order in [1, 12, 16] {
            let upper = taylor_upper(&x, order).unwrap();
            assert!(x.taylor_within(order, &upper).unwrap());
            let below = upper.subtract(&r(1, 1 << 100)).unwrap();
            assert!(!x.taylor_within(order, &below).unwrap());
        }
    }
}

/// `sin^2 e^2 <= C^2` is decided on exact rationals: the tail interval
/// `[0, 1]` at `m = 2` has upper exactly `1 = C^2` and passes (above), and
/// the finite decision flips between the squares bracketing the maximum.
#[test]
fn squared_comparison_brackets_the_maximum() {
    let rho = BigRational::new(1.into(), 50.into());
    let [p, q] = [[-1, -1, -1], [0, 1, -4]];
    let upper = reference_upper(p, q, &rho, false);
    let certificate = check_at(&complex_problem(), r(1, 1), |_| {}).unwrap();
    assert_eq!(big(certificate.at_radius().finite_upper()), upper);
    let [lo, hi] = [r(9493, 10_000), r(9494, 10_000)];
    assert!(big(&lo.square().unwrap()) < upper && upper < big(&hi.square().unwrap()));
    assert_eq!(
        check_at(&complex_problem(), lo, |_| {}).unwrap_err(),
        CertificateRefusal::KernelPairExceeded { p, q }
    );
    // The buffer upper is larger still, but below `hi^2`.
    check_at(&complex_problem(), hi, |_| {}).unwrap();
}

fn summary(certificate: &ConvectionKernelCertificate) -> String {
    let mut out = String::new();
    for e in [certificate.at_radius(), certificate.at_buffer()] {
        out += &format!(
            "{} {:?} {} {} {} {}\n",
            e.radius(),
            e.maximizer(),
            e.finite_lower(),
            e.finite_upper(),
            e.tail_interval(),
            e.tail_upper()
        );
    }
    out
}

/// `radius maximizer finite_lower finite_upper tail_interval tail_upper` per
/// radius, real `237/250` then complex `19/20`, from the eager checker that
/// held every pair before the streaming pass.
const EAGER: [&str; 4] = [
    "1/50 [[-1, -1, -1], [-1, 2, 1]] 55594337575781807737109672544929433813465908992499930081150804432982913485803459640517639960746877941670561419872222910082828479614761239793144200425373696000/61888991211568159174640012791903997753327242334152400380212526449185878402970543159753273649402291553687896740475296863695686868875890950254598407977045207981 24820237878573261228279996839922465912048161093847675828561421571152679955034766625/27630424125897627868167932013758117259855137010899817031659408153552238907811168256 63 414110101807168719577002819625118370979368334725634820746980492294546934876801/463168356949264781694283940034751631413079938662562256157830336031652518559744",
    "1999/100000 [[-1, -1, -1], [-1, 2, 1]] 138978425074165893225399845298476886663306484298328380392491598387814014018744032727729617628460093379186898734243430302222677011461872823540701208520949760/154705961383884602713675366124760159373183041073345611267453700210364929066335831322351444310879460789642565573484316917003701776040796984494372611377746621 1551347667482929213928569574299494501577405055737111635437573743870018230192719625/1726901507868601741760495750859882328740946063181238564478713009597014931738198016 63 103533321004709452765040497265410017092439704424138236087492621624344897383529/115792089237316195423570985008687907853269984665640564039457584007913129639936",
    "1/50 [[-1, -1, -1], [0, 1, -4]] 778701800120951414223514874183426180313240646876432793165352252453215796828569600/864016272959802239576150948587922639843405537827143930289183311530208364033389601 37673542230150657668179220993168892722781175344678710064755175735636928035970725/41800944214671146547909125588136334735030464464296243618244187826856639800016896 68 6661405632611156019626695095213639933937242418829430357455371782832437278797455/7410693711188236507108543040556026102609279018600996098525285376506440296955904",
    "1999/100000 [[-1, -1, -1], [0, 1, -4]] 7008316201088562728011633867650835622819165821887895138488170272078942171457126400/7775773216252932280645843700803795899281710764367535875969135109099024935128602161 6367134239226609522926598602850312846044267102535797776531003080540003642315582525/7064359572279423766596642224395040570220148494466065171483267742738772126202855424 68 26646990546967306535090472487508894566058466093669353448475854665456880837496095/29642774844752946028434172162224104410437116074403984394101141506025761187823616",
];

#[test]
fn streaming_reproduces_the_eager_enclosures() {
    let real = check_at(&problem(), r(237, 250), |_| {}).unwrap();
    let complex = check_at(&complex_problem(), r(19, 20), |_| {}).unwrap();
    let text = summary(&real) + &summary(&complex);
    assert_eq!(text.lines().collect::<Vec<_>>(), EAGER);
}

/// `K = I`, `L = (1, 1, 1)`: every integer point is in `Lambda`, the densest
/// lattice for a box.
#[rustfmt::skip]
fn dense_problem(field: FieldClass) -> TerminalProblem3 {
    use crate::cartesian::stokes3::certificate::{ForcingConvention, GaugeRule, TerminalMode3};
    use crate::cartesian::{AxisPressure3, ExactRational3, InitialSineMode3, RationalTurn3};
    let q = |n| ExactRational3::new(n, 1).unwrap();
    let zero = RationalTurn3::new(0, 1).unwrap();
    let mode = |k, v| TerminalMode3::new(InitialSineMode3::new(k, v, zero), q(0));
    let modes = [mode([1, 0, 0], [q(0), q(1), q(0)]), mode([0, 1, 0], [q(0), q(0), q(1)]),
        mode([0, 0, 1], [q(1), q(0), q(0)])];
    let pressure = [(); 3].map(|()| AxisPressure3::new(q(0), zero));
    TerminalProblem3::new([q(1), q(1), q(1)], q(1), q(1), modes, pressure, GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference, field).unwrap()
}

fn dense(
    field: FieldClass,
    window: [u32; 3],
) -> Result<ConvectionKernelCertificate, CertificateRefusal> {
    let problem = dense_problem(field);
    let lattice = SupportLattice::new(&problem, 1).unwrap();
    let operands = ConvectionKernelOperands {
        window,
        ..operands()
    };
    check_convection_kernel(&problem, &lattice, r(1, 50), r(1, 1), operands)
}

/// `(5 5 11)^2 = 75625 > 2^16` and the former million-pair boundary
/// `(3 11 31)^2` are refused; a small dense box runs in full on the complex
/// kernel: 44 points, 1936 pairs, seconds in debug.
#[test]
fn dense_work_boundary() {
    for window in [[2, 2, 5], [1, 5, 15]] {
        let refused = dense(FieldClass::Real, window).unwrap_err();
        assert_eq!(refused, CertificateRefusal::ConvectionWork);
    }
    let small = dense(FieldClass::Complex, [1, 1, 2]).unwrap();
    assert_eq!((small.lattice_points(), small.pairs()), (44, 1936));
}

/// `(5 5 9)^2 = 50625 <= 2^16`, just below the cap, runs in full: 224
/// points, 50176 pairs on the complex kernel, about six minutes in debug
/// (the real kernel took about 14). Run with
/// `cargo test --lib --all-features dense_work_boundary_runs -- --ignored`.
#[test]
#[ignore = "about six minutes in debug; run with --ignored"]
fn dense_work_boundary_runs() {
    let below = dense(FieldClass::Complex, [2, 2, 4]).unwrap();
    assert_eq!((below.lattice_points(), below.pairs()), (224, 50_176));
}
