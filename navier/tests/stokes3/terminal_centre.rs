//! The steady centre of Theorem G, including the frozen-centre candidate's five checks, the
//! datum as a centre, and the endpoint of the N4-derived Bernstein reference
//! against the candidate.
//!
//! The expected values come from binary64 calculations. The checker's
//! uppers are exact dyadics and are asserted below the premises, never the
//! other way round.
use super::terminal_bernstein::n4_data;
use super::terminal_energy::{Run, candidate_rows, certify, cutoff, datum, r, run};
use super::terminal_verdict::{big, problem};
use navier::cartesian::{
    BernsteinReference, CentreBounds, CentreCertificate, CertificateRational, CertificateRefusal,
    CoercivityCertificate, EndpointMismatch, EnergyCentre, SteadyCentre, SupplierEvidence,
};
use num_rational::BigRational;
use std::sync::OnceLock;
use std::time::Instant;

fn float(value: &CertificateRational) -> f64 {
    let x = big(value);
    let scale = BigRational::from_integer(10_i64.pow(15).into());
    (x * scale)
        .round()
        .to_integer()
        .to_string()
        .parse::<f64>()
        .unwrap()
        * 1e-15
}

fn sigma() -> CertificateRational {
    r(1, 50)
}

/// The premises `eps_z <= 1/4000`, `A_rho(z) <= 11/10`,
/// `||U - z||_2 <= 2/5`.
pub fn premises() -> CentreBounds {
    CentreBounds {
        residual: r(1, 4000),
        mass: r(11, 10),
        distance: r(2, 5),
    }
}

/// The candidate as a steady centre at `sigma = 1/50`, built once.
pub fn candidate() -> &'static SteadyCentre {
    static CENTRE: OnceLock<SteadyCentre> = OnceLock::new();
    CENTRE.get_or_init(|| {
        let problem = problem();
        let energy = EnergyCentre::new(&problem, candidate_rows()).unwrap();
        let start = Instant::now();
        let centre = SteadyCentre::new(&problem, energy, &sigma()).unwrap();
        println!("candidate centre: {:?}", start.elapsed());
        centre
    })
}

/// The candidate's coercivity at cutoff 12, `alpha = 7/20`, `H* = 5`.
fn candidate_coercivity() -> &'static CoercivityCertificate {
    static CERTIFICATE: OnceLock<CoercivityCertificate> = OnceLock::new();
    CERTIFICATE.get_or_init(|| {
        let problem = problem();
        let centre = candidate().energy();
        let run: Run = run(&problem, centre, &cutoff(&problem, 12), &r(7, 20), &r(5, 1));
        certify(&run).unwrap()
    })
}

/// The five steady-centre checks. The binary64 values are `||r_z||_2 = 1.9404e-4`,
/// `A_rho(z) = 1.09239`, `||U - z||_2 = 0.39239`, `H_0(z) = 4.91749`, and
/// the residual at `q <= 48`, so `E_res(100) = 0`.
#[test]
fn the_candidate_meets_the_centre_premises() {
    let centre = candidate();
    let uppers = [
        (
            "||r_z||_2",
            centre.residual_upper(),
            r(1, 4000),
            1.940_377e-4,
        ),
        ("A_rho(z)", centre.mass_upper(), r(11, 10), 1.092_390_2),
        ("||U - z||_2", centre.distance_upper(), r(2, 5), 0.392_393_3),
        ("H_0(z)", centre.h0_upper(), r(5, 1), 4.917_490_1),
    ];
    for (name, upper, premise, measured) in &uppers {
        let value = float(upper);
        println!(
            "{name}: upper {value:.12e}, premise {:.6e}, margin {:.6e}",
            float(premise),
            float(premise) - value
        );
        assert!(big(upper) < big(premise), "{name}");
        assert!(
            ((value - measured) / measured).abs() < 1e-6,
            "{name}: {value}"
        );
    }
    assert_eq!(centre.support_radius(), 24);
    assert_eq!(centre.residual_support(), 48);
    assert_eq!(centre.residual_tail(100), Some(CertificateRational::zero()));
    assert_eq!(centre.residual_tail(47), None);
    println!(
        "{} signed outputs, {} ordered pairs",
        centre.signed_outputs(),
        centre.pairs()
    );
    let certificate: CentreCertificate =
        centre.certify(&premises(), candidate_coercivity()).unwrap();
    assert_eq!(certificate.id(), centre.id());
    assert_eq!(certificate.problem(), problem().id());
    assert_eq!(certificate.level(), &r(7, 20));
    assert_eq!(certificate.h_star(), &r(5, 1));
    assert_eq!(certificate.residual(), &r(1, 4000));
    assert_eq!(certificate.mass(), &r(11, 10));
    assert_eq!(certificate.distance(), &r(2, 5));
    for margin in certificate.margins().unwrap() {
        assert!(!margin.is_negative() && !margin.is_zero());
    }
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
}

/// Each bound just below its upper is refused, in check order; a coercivity
/// certificate of another centre is refused before any bound.
#[test]
fn the_candidate_refuses_tight_premises() {
    let centre = candidate();
    let coercivity = candidate_coercivity();
    let refused = [
        (
            CentreBounds {
                residual: r(194, 1_000_000),
                ..premises()
            },
            CertificateRefusal::CentreResidual,
        ),
        (
            CentreBounds {
                mass: r(1092, 1000),
                ..premises()
            },
            CertificateRefusal::CentreMass,
        ),
        (
            CentreBounds {
                distance: r(3923, 10000),
                ..premises()
            },
            CertificateRefusal::CentreDistance,
        ),
        (
            CentreBounds {
                residual: r(-1, 4000),
                ..premises()
            },
            CertificateRefusal::NegativeOperand,
        ),
    ];
    for (bounds, refusal) in refused {
        assert_eq!(centre.certify(&bounds, coercivity), Err(refusal));
    }
    let datum = certify(datum()).unwrap();
    assert_eq!(
        centre.certify(&premises(), &datum),
        Err(CertificateRefusal::CentreCoercivityMismatch)
    );
}

/// `U` as a centre: `nu A U = g`, so `r_U = Pi B(U, U)`, `0.74613` in
/// binary64, far above a tube's `eps_z`; `U` lives at `q <= 7`, so
/// `E_res(100) = 0`.
#[test]
fn the_datum_as_a_centre() {
    let problem = problem();
    let centre =
        SteadyCentre::new(&problem, EnergyCentre::datum(&problem).unwrap(), &sigma()).unwrap();
    let residual = float(centre.residual_upper());
    println!("||Pi B(U, U)||_2 upper {residual:.12}");
    assert!((residual - 0.746_132_490_633).abs() < 1e-11);
    assert_eq!(centre.residual_support(), 14);
    assert_eq!(centre.residual_tail(100), Some(CertificateRational::zero()));
    let coercivity = certify(datum()).unwrap();
    assert_eq!(
        centre.certify(&premises(), &coercivity),
        Err(CertificateRefusal::CentreResidual)
    );
    let loose = CentreBounds {
        residual: r(3, 4),
        ..premises()
    };
    let certificate = centre.certify(&loose, &coercivity).unwrap();
    assert_eq!(certificate.coercivity(), &coercivity);
    assert_eq!(
        certificate.residual_tail(100),
        Some(CertificateRational::zero())
    );
}

/// The N4-derived reference ends at `b = T = 1/5`, far from the candidate;
/// the exact upper dominates a binary64 sum of the same differences.
#[test]
fn the_n4_endpoint_against_the_candidate() {
    let problem = problem();
    let data = n4_data();
    let reference = BernsteinReference::new(&problem, data.clone()).unwrap();
    let centre = candidate();
    let endpoint = EndpointMismatch::new(&reference, centre).unwrap();
    // Binary64: `v(b)` from the last control, `b_z = s v/2` per row.
    let rows = data.modes.len();
    let unit = 2f64.powi(data.scale.exponent()) / data.scale.denominator().get() as f64;
    let end = &data.controls[data.controls.len() - rows..];
    let mut coefficients: Vec<([i64; 3], [f64; 3])> = data
        .modes
        .iter()
        .zip(end)
        .map(|(l, m)| (*l, m.map(|x| x as f64 * unit)))
        .collect();
    for row in candidate_rows() {
        let (mut l, mut s) = (row.frequency, 1.0);
        if l.iter().find(|c| **c != 0).is_some_and(|c| *c < 0) {
            l = l.map(|c| -c);
            s = -1.0;
        }
        let v = row
            .velocity
            .map(|v| s * v.numerator() as f64 / v.denominator() as f64 / 2.0);
        match coefficients.iter_mut().find(|(k, _)| *k == l) {
            Some((_, c)) => c.iter_mut().zip(v).for_each(|(c, v)| *c -= v),
            None => coefficients.push((l, v.map(|v| -v))),
        }
    }
    let sum: f64 = coefficients
        .iter()
        .flat_map(|(_, c)| c.iter().map(|x| x * x))
        .sum();
    let j = (60.0 * sum).sqrt();
    let upper = float(endpoint.upper());
    println!("N4 endpoint: j upper {upper:.12e}, binary64 {j:.12e}");
    assert!(upper >= j * (1.0 - 1e-12) && upper <= j * (1.0 + 1e-12));
    assert_eq!(endpoint.reach(), 27);
    assert_eq!(endpoint.tail(100), Some(CertificateRational::zero()));
    assert_eq!(endpoint.tail(26), None);
    assert_eq!(endpoint.centre(), centre.id());
    assert_eq!(endpoint.digest(), &data.digest);
    assert_eq!(endpoint.horizon(), &r(1, 5));
}
