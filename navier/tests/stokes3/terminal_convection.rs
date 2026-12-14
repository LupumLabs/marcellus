//! The convection kernel bound on the N4 support and its factor in
//! the N4 continuation record.
//!
//! `terminal_continuation::kernel` supplies the box, Taylor order, pi bracket,
//! tail interval count and `radius_lower`. See `docs/periodic-terminal-continuation.adoc`.
use super::terminal_continuation::{chain, kernel, operands, rational, real_kernel, records};
use super::terminal_verdict::{big, from_big, problem};
use navier::cartesian::{
    CertificateRational, CertificateRefusal, ContinuationSubstep, ConvectionFactor, FieldClass,
    SupplierEvidence, TerminalProblem3, check_continuation_substep,
};
use num_bigint::BigInt;
use num_rational::BigRational as R;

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

fn root(value: &CertificateRational) -> f64 {
    let text = big(value).to_string();
    let (n, d) = text.split_once('/').unwrap_or((&text, "1"));
    (n.parse::<f64>().unwrap() / d.parse::<f64>().unwrap()).sqrt()
}

#[test]
fn kernel_targets_follow_the_field_class() {
    use CertificateRefusal::KernelPairExceeded;
    let certificate = real_kernel();
    assert_eq!(certificate.field_class(), FieldClass::Real);
    assert_eq!(certificate.lattice_points(), 18);
    assert_eq!(certificate.pairs(), 324);
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    let at = certificate.at_radius();
    assert_eq!(at.maximizer(), [[-1, -1, -1], [-1, 2, 1]]);
    let signed = kernel(&complex(), "19/20").unwrap();
    assert_eq!(signed.at_radius().maximizer(), [[-1, -1, -1], [0, 1, -4]]);
    // `sqrt` of the squared enclosures to ten digits, at `rho` and `rho_lo`,
    // as quoted in docs/periodic-terminal-continuation.adoc.
    #[rustfmt::skip]
    let pins = [
        (certificate, [["0.9477822654", "0.9477836097", "0.9455586496"],
                       ["0.9478075600", "0.9478089038", "0.9455851158"]], 63),
        (&signed, [["0.9493462261", "0.9493474370", "0.9480986059"],
                   ["0.9493690103", "0.9493702207", "0.9481229438"]], 68),
    ];
    for (c, rows, interval) in pins {
        for (e, row) in [c.at_radius(), c.at_buffer()].into_iter().zip(rows) {
            let shown = [e.finite_lower(), e.finite_upper(), e.tail_upper()]
                .map(|v| format!("{:.10}", root(v)));
            assert_eq!(shown, row);
            assert_eq!(e.tail_interval(), interval);
        }
        assert_eq!(c.at_buffer().maximizer(), c.at_radius().maximizer());
    }
    assert_eq!(
        at.finite_upper(),
        &rational(
            "24820237878573261228279996839922465912048161093847675828561421571152679955034766625/\
             27630424125897627868167932013758117259855137010899817031659408153552238907811168256"
        )
    );
    kernel(&problem(), "19/20").unwrap();
    // `C_C ~ 0.9493462 > 237/250`; `9/10` is below both finite maxima.
    for (problem, target) in [
        (complex(), "237/250"),
        (complex(), "9/10"),
        (problem(), "9/10"),
    ] {
        assert!(matches!(
            kernel(&problem, target).unwrap_err(),
            KernelPairExceeded { .. }
        ));
    }
}

/// The 160 N4 substeps pass with `C = 237/250` and their own `alpha`: the
/// rate check only weakens.
#[test]
fn n4_records_pass_at_the_real_convection_factor() {
    let factor = ConvectionFactor::from_certificate(real_kernel());
    assert_eq!(factor.value(), &rational("237/250"));
    let bound: Vec<_> = operands()
        .into_iter()
        .map(|o| ContinuationSubstep {
            convection: factor.clone(),
            ..o
        })
        .collect();
    let bound = records(&bound).unwrap();
    assert_eq!(bound.len(), 160);
    let chain = chain(bound).unwrap();
    let unit = super::terminal_continuation::chain(records(&operands()).unwrap()).unwrap();
    assert_eq!(chain.terminal_radius(), unit.terminal_radius());
    assert_eq!(chain.evidence(), SupplierEvidence::Conditional);
}

/// `T_23(x) = sum_(m < 23) x^m/m! + x^23 24/(23! 23)`, rounded up to `2^-200`.
fn exponential(x: &R) -> CertificateRational {
    let (mut sum, mut term) = (R::from_integer(0.into()), R::from_integer(1.into()));
    for m in 0..23 {
        sum += &term;
        term = term * x / BigInt::from(m + 1);
    }
    let upper = sum + term * BigInt::from(24) / BigInt::from(23);
    let scale = R::from_integer(BigInt::from(1) << 200);
    from_big(&((upper * &scale).ceil() / scale))
}

/// Every N4 substep at `alpha = C D + (C (V + b))^2/(4 nu)`, `C = 237/250`,
/// with `E` recomputed as the Taylor upper, passes at that `C` and is
/// `RateBelowPolynomial` at `C = 1`.
#[test]
fn the_convection_rate_boundary_separates_the_factors() {
    let factor = ConvectionFactor::from_certificate(real_kernel());
    let c = big(factor.value());
    let nu = rational("1/20");
    let four_nu = big(&nu) * BigInt::from(4);
    for operand in operands() {
        let (v, d, b) = (
            big(&operand.velocity),
            big(&operand.derivative),
            big(&operand.barrier),
        );
        let reach = &c * (&v + &b);
        let alpha = &c * &d + &reach * &reach / &four_nu;
        assert!(alpha < big(&operand.rate));
        let lowered = ContinuationSubstep {
            rate: from_big(&alpha),
            exponential: exponential(&(&alpha * big(&operand.width))),
            convection: factor.clone(),
            ..operand
        };
        check_continuation_substep(&nu, &lowered).unwrap();
        let unit = ContinuationSubstep {
            convection: ConvectionFactor::unit(),
            ..lowered
        };
        assert_eq!(
            check_continuation_substep(&nu, &unit).unwrap_err(),
            CertificateRefusal::RateBelowPolynomial
        );
    }
}
