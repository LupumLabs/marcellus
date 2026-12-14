//! Stationary-reference continuation chain: existence through `[0, 1/5]`
//! against `v = U`, independent of the N4 reference.
//!
//! Constants of the coarse stationary enclosure include `V = 173/200 > A_rho(U)`,
//! `D = 3991/1000 > H_rho(U)`, `eps = 463/1000 > ||B(U, U)||_rho`,
//! `b = 2/5`, `alpha = 12 > 95937/8000 = D + (V + b)^2/(4 nu)`, and the
//! restart `K0 = 253/200`, `G = 481/500`, `delta = 1/500`, `J = 43/250`,
//! `M = 2` under the pinned `e_lo`. Pins are in
//! docs/periodic-terminal-continuation.adoc.
use super::terminal_continuation::{ANALYTIC_RADIUS, rational, scaled};
use super::terminal_verdict::{big, from_big, problem};
use navier::cartesian::{
    CertificateRational, CertificateRefusal, ContinuationChain, ContinuationRecord,
    ContinuationRestart, ContinuationSubstep, ConvectionFactor, ExactRational3, ObservationBridge,
    REFERENCE_SCHEMA, ReferenceCurve, ReferenceData, SupplierEvidence, SupportLattice,
    check_continuation_substep, check_reference_residual, reference_modes,
};
use num_bigint::BigInt;
use num_rational::BigRational as R;

const VELOCITY: &str = "173/200";
const DERIVATIVE: &str = "3991/1000";
const RESIDUAL: &str = "463/1000";
const BARRIER: &str = "2/5";
const RATE: &str = "12";
/// `D + (V + b)^2/(4 nu)` exactly, the least admissible rate.
const POLYNOMIAL_RATE: &str = "95937/8000";
const WIDTH: &str = "1/15";
const SUBSTEPS: usize = 3;
const TAYLOR_ORDER: u32 = 16;
/// `E` and every `r_next` are rounded up to `2^-GRID_BITS`.
const GRID_BITS: u32 = 64;
/// The analytic upper bound `Rbar(1/5) = (463/12000)(e^(12/5) - 1)` exceeds this.
const SUPERSOLUTION_LOWER: &str = "386727555353088463/1000000000000000000";
/// The stationary reference: support order 1, the unit modes.
const REFERENCE_ORDER: u32 = 1;

fn nu() -> CertificateRational {
    rational("1/20")
}

/// `ceil(x 2^GRID_BITS)/2^GRID_BITS`.
fn round_up(x: &R) -> R {
    let grid = R::from_integer(BigInt::from(2).pow(GRID_BITS));
    (x * &grid).ceil() / grid
}

/// `T_n(x) = sum_(m < n) x^m/m! + x^n (n + 1)/(n! n)`.
fn taylor_upper(order: u32, x: &R) -> R {
    let mut sum = R::from_integer(0.into());
    let mut term = R::from_integer(1.into());
    for m in 0..order {
        sum += &term;
        term = term * x / BigInt::from(m + 1);
    }
    sum + term * BigInt::from(order + 1) / BigInt::from(order)
}

/// `E = T_n(h alpha)` rounded up, then `r_next = (alpha E r0 + eps (E - 1))/alpha`
/// rounded up, from `r0 = 0`.
fn operands_with(width: &str, rate: &str, substeps: usize) -> Vec<ContinuationSubstep> {
    let (h, alpha, eps) = (
        big(&rational(width)),
        big(&rational(rate)),
        big(&rational(RESIDUAL)),
    );
    let e = round_up(&taylor_upper(TAYLOR_ORDER, &(&h * &alpha)));
    let one = R::from_integer(1.into());
    let mut incoming = R::from_integer(0.into());
    let mut out = Vec::with_capacity(substeps);
    for _ in 0..substeps {
        let outgoing = round_up(&(&e * &incoming + &eps * (&e - &one) / &alpha));
        out.push(ContinuationSubstep {
            width: rational(width),
            velocity: rational(VELOCITY),
            derivative: rational(DERIVATIVE),
            residual: rational(RESIDUAL),
            incoming: from_big(&incoming),
            barrier: rational(BARRIER),
            outgoing: from_big(&outgoing),
            rate: rational(rate),
            exponential: from_big(&e),
            taylor_order: TAYLOR_ORDER,
            convection: ConvectionFactor::unit(),
        });
        incoming = outgoing;
    }
    out
}

fn operands() -> Vec<ContinuationSubstep> {
    operands_with(WIDTH, RATE, SUBSTEPS)
}

fn records(operands: &[ContinuationSubstep]) -> Vec<ContinuationRecord> {
    operands
        .iter()
        .map(|o| check_continuation_substep(&nu(), o).unwrap())
        .collect()
}

fn restart(heat_integral: &str, euler_lower: CertificateRational) -> ContinuationRestart {
    ContinuationRestart {
        ceiling: rational("253/200"),
        forcing: rational("481/500"),
        ball: rational("2"),
        step: rational("1/500"),
        heat_integral: rational(heat_integral),
        euler_lower,
    }
}

fn pinned() -> ContinuationRestart {
    restart("43/250", ObservationBridge::pinned_euler_lower())
}

fn chain_with(restart: ContinuationRestart) -> Result<ContinuationChain, CertificateRefusal> {
    let times = (0..=SUBSTEPS)
        .map(|i| rational(&format!("{i}/15")))
        .collect();
    ContinuationChain::new(
        &problem(),
        rational(ANALYTIC_RADIUS),
        REFERENCE_ORDER,
        times,
        records(&operands()),
        restart,
    )
}

/// `v = U` on `cells` Hermite cells: `b_(e_j) = v_j/2` at every node, slopes zero.
fn frozen(cells: u32) -> ReferenceData {
    let problem = problem();
    let modes = reference_modes(REFERENCE_ORDER).unwrap();
    let half = |x: ExactRational3| {
        CertificateRational::new(x.numerator(), 2 * x.denominator() as u128).unwrap()
    };
    let row: Vec<[CertificateRational; 3]> = modes
        .iter()
        .map(|m| {
            let j = m.iter().position(|x| *x == 1).unwrap();
            problem.modes()[j].sine().velocity().map(half)
        })
        .collect();
    let zero = vec![std::array::from_fn(|_| CertificateRational::zero()); modes.len()];
    ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: REFERENCE_ORDER,
        cells,
        time_degree: 3,
        time: rational("1/5"),
        viscosity: nu(),
        analytic_radius: rational(ANALYTIC_RADIUS),
        modes,
        nodes: vec![row; cells as usize + 1],
        slopes: vec![zero; cells as usize + 1],
        digest: [0; 32],
    }
}

fn admit(data: &ReferenceData) -> ReferenceCurve {
    let problem = problem();
    let support = SupportLattice::new(&problem, data.order).unwrap();
    ReferenceCurve::new(&problem, &support, data).unwrap()
}

#[test]
fn stationary_chain_closes_below_the_barrier() {
    let (v, d, b) = (
        big(&rational(VELOCITY)),
        big(&rational(DERIVATIVE)),
        big(&rational(BARRIER)),
    );
    // `1/(4 nu) = 5`.
    let polynomial = &d + (&v + &b) * (&v + &b) * R::from_integer(5.into());
    assert_eq!(polynomial, big(&rational(POLYNOMIAL_RATE)));
    assert!(polynomial < big(&rational(RATE)));
    // `V + b = K0`: the ceiling is met with equality.
    assert_eq!(&v + &b, big(&rational("253/200")));

    let operands = operands();
    let records = records(&operands);
    let e = big(&operands[0].exponential);
    // `e^(4/5) < 2.2255409285`, and `E` is within one grid unit of `T_16`.
    assert!(e > "22255409284/10000000000".parse::<R>().unwrap());
    assert!(e < "22255409285/10000000000".parse::<R>().unwrap());
    println!("E = {} ~ {}e-15", operands[0].exponential, scaled(&e, 15));
    for (i, (record, operand)) in records.iter().zip(&operands).enumerate() {
        assert_eq!(record.taylor_order(), TAYLOR_ORDER);
        assert_eq!(record.excursion_scale(), &operand.rate);
        let r = big(&operand.outgoing);
        println!(
            "r_{} = {} ~ {}e-18",
            i + 1,
            operand.outgoing,
            scaled(&r, 18)
        );
    }
    let chain = chain_with(pinned()).unwrap();
    assert_eq!(chain.evidence(), SupplierEvidence::Conditional);
    assert_eq!(chain.reference_order(), REFERENCE_ORDER);
    assert_eq!(chain.records().len(), SUBSTEPS);
    // `r_3 >= (eps/alpha)(E^3 - 1) >= Rbar(1/5)`, and the barrier holds.
    assert!(chain.terminal_meets(&rational(BARRIER)).unwrap());
    assert!(
        !chain
            .terminal_meets(&rational(SUPERSOLUTION_LOWER))
            .unwrap()
    );
    // Restart: `K0 + delta G + J M^2 = 1.954924 <= 2`, `2 M J = 0.688 < 1`.
    let (k0, g, delta, j, m) = (
        big(&rational("253/200")),
        big(&rational("481/500")),
        big(&rational("1/500")),
        big(&rational("43/250")),
        big(&rational("2")),
    );
    let image = &k0 + &delta * &g + &j * &m * &m;
    assert_eq!(image, "488731/250000".parse::<R>().unwrap());
    assert_eq!(
        R::from_integer(2.into()) * &m * &j,
        "86/125".parse().unwrap()
    );
}

/// Every cell of the frozen curve meets `(V, D)`, its `G_up` meets `481/500`,
/// and the chain binds: three cells of width `1/15` coincide with the substeps.
#[test]
fn stationary_chain_binds_the_frozen_reference() {
    let curve = admit(&frozen(3));
    assert_eq!(curve.width(), &rational(WIDTH));
    assert!(curve.initial_error().is_zero());
    let supplied = vec![(rational(VELOCITY), rational(DERIVATIVE)); 3];
    let eps = vec![rational(RESIDUAL); 3];
    let certificate = check_reference_residual(&curve, &supplied, &eps).unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    for cell in certificate.reference().cells() {
        assert!(big(cell.bounds().velocity()) > "8646/10000".parse().unwrap());
        assert!(big(cell.bounds().derivative()) > "3990/1000".parse().unwrap());
    }
    // `v = U` leaves only `B(U, U)`: `eps_up = 0.46252780525350967 < 463/1000`.
    for cell in certificate.cells() {
        let total = big(cell.bounds().total());
        assert!(total > "4625/10000".parse().unwrap());
        assert!(total < "4626/10000".parse().unwrap());
    }
    assert!(
        certificate
            .reference()
            .forcing_within(&rational("481/500"))
            .unwrap()
    );
    let bound = chain_with(pinned())
        .unwrap()
        .bind_reference(certificate)
        .unwrap();
    assert_eq!(bound.evidence(), SupplierEvidence::Conditional);
    assert_eq!(bound.reference().cells().len(), SUBSTEPS);
    // Two cells of width `1/10` are straddled by the second substep.
    let halves = check_reference_residual(&admit(&frozen(2)), &supplied[..2], &eps[..2]).unwrap();
    assert_eq!(
        chain_with(pinned()).unwrap().bind_reference(halves),
        Err(CertificateRefusal::ReferenceMismatch)
    );
}

/// `2 delta <= J^2 nu e_lo` needs `e_lo >= 2.70416...`: the pin passes, `8/3`
/// does not. At `J = 1/5`, `J M^2 - M + K0 + delta G` has negative
/// discriminant, so no `M` is admissible.
#[test]
fn the_restart_needs_the_pinned_euler_bound() {
    assert_eq!(
        chain_with(restart("43/250", rational("8/3"))).unwrap_err(),
        CertificateRefusal::HeatIntegral
    );
    let need =
        "2/500".parse::<R>().unwrap() / ("43/250".parse::<R>().unwrap().pow(2) / BigInt::from(20));
    assert!(need > "27041/10000".parse().unwrap() && need < "27042/10000".parse().unwrap());
    assert_eq!(
        chain_with(restart("1/5", ObservationBridge::pinned_euler_lower())).unwrap_err(),
        CertificateRefusal::SelfMapExceeded
    );
    let free = "253/200".parse::<R>().unwrap()
        + "1/500".parse::<R>().unwrap() * "481/500".parse::<R>().unwrap();
    let discriminant = R::from_integer(1.into()) - "4/5".parse::<R>().unwrap() * free;
    assert!(discriminant < R::from_integer(0.into()));
}

/// One substep of `1/5` has `h alpha = 12/5 > 1`; a rate below `95937/8000`
/// fails the polynomial check, while that exact rate passes it.
#[test]
fn one_substep_or_a_low_rate_is_refused() {
    let single = operands_with("1/5", RATE, 1);
    assert_eq!(
        check_continuation_substep(&nu(), &single[0]),
        Err(CertificateRefusal::ExponentOutOfRange)
    );
    let low = ContinuationSubstep {
        rate: rational("11991/1000"),
        ..operands()[0].clone()
    };
    assert_eq!(
        check_continuation_substep(&nu(), &low),
        Err(CertificateRefusal::RateBelowPolynomial)
    );
    let exact = operands_with(WIDTH, POLYNOMIAL_RATE, SUBSTEPS);
    for operand in &exact {
        check_continuation_substep(&nu(), operand).unwrap();
    }
}
