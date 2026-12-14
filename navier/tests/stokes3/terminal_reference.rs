//! Admission of the N4 reference curve, its per-cell `V`, `D`, `eps` and `G`
//! uppers, and the binding to the N4 continuation chain.
//!
//! Data: the pinned `fixtures/curve_N4_M20.json` and
//! `fixtures/exact_problem_and_surfaces.json`, together with the per-cell
//! bounds `V_i`, `D_i`, and `eps_i` in [`CELLS`].
use super::fixtures::reference::{self as fixture, Json};
use super::terminal_continuation::{
    ANALYTIC_RADIUS, CELLS, chain, operands, rational, records, scaled,
};
use super::terminal_verdict::{big, problem};
use navier::cartesian::{
    CertificateRational, CertificateRefusal, ExactRational3, RationalTurn3, ReferenceBound,
    ReferenceCertificate, ReferenceContinuity, ReferenceCurve, ReferenceData,
    ReferenceResidualBounds, ReferenceResidualCertificate, SupplierEvidence, SupportLattice,
    check_reference_cells, check_reference_residual,
};
use num_rational::BigRational as R;
use std::sync::OnceLock;
use std::time::Instant;

/// The reference forcing norm `||g||_rho`, to 20 digits.
const FORCING: &str = "96149892132614993622/100000000000000000000";

fn admit(data: &ReferenceData) -> Result<ReferenceCurve, CertificateRefusal> {
    let problem = problem();
    ReferenceCurve::new(&problem, &SupportLattice::new(&problem, 4).unwrap(), data)
}

fn supplied() -> Vec<(CertificateRational, CertificateRational)> {
    CELLS
        .iter()
        .map(|row| {
            let mut fields = row.split(' ').map(rational);
            (fields.next().unwrap(), fields.next().unwrap())
        })
        .collect()
}

/// The supplied `eps_i`, the third field of [`CELLS`].
fn supplied_eps() -> Vec<CertificateRational> {
    CELLS
        .iter()
        .map(|row| rational(row.split(' ').nth(2).unwrap()))
        .collect()
}

/// The full 20-cell residual check, run once per test binary.
pub(super) fn residual() -> &'static ReferenceResidualCertificate {
    static RESIDUAL: OnceLock<ReferenceResidualCertificate> = OnceLock::new();
    RESIDUAL.get_or_init(|| {
        let curve = admit(fixture::curve()).unwrap();
        let start = Instant::now();
        let certificate = check_reference_residual(&curve, &supplied(), &supplied_eps()).unwrap();
        println!("N4 residual check, 20 cells: {:?}", start.elapsed());
        certificate
    })
}

/// Prints and returns `eps_up/eps_i` of one cell.
fn ratio(cell: usize, bounds: &ReferenceResidualBounds, eps: &CertificateRational) -> f64 {
    let ratio = float(&(big(bounds.total()) / big(eps)));
    println!(
        "cell {cell:2}: eps_up/eps_i = 1 - {:.3e} retained = {:.6e} omitted = {:.6e}",
        1.0 - ratio,
        float(&big(bounds.retained())),
        float(&big(bounds.omitted())),
    );
    ratio
}

fn certificate() -> ReferenceCertificate {
    check_reference_cells(&admit(fixture::curve()).unwrap(), &supplied()).unwrap()
}

fn float(x: &R) -> f64 {
    x.numer().to_string().parse::<f64>().unwrap() / x.denom().to_string().parse::<f64>().unwrap()
}

#[test]
fn fixtures_match_their_pins() {
    assert!(fixture::pinned(fixture::CURVE, fixture::CURVE_SHA256).is_ok());
    assert!(fixture::pinned(fixture::PROBLEM, fixture::PROBLEM_SHA256).is_ok());
    let mut altered = fixture::PROBLEM.to_vec();
    altered[1] ^= 1;
    assert!(fixture::pinned(&altered, fixture::PROBLEM_SHA256).is_err());
    assert_eq!(
        fixture::hex(&fixture::sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let curve = fixture::curve();
    assert_eq!(curve.digest, fixture::digest(fixture::CURVE_SOURCE_SHA256));
    assert_eq!(fixture::PROBLEM_SOURCE_SHA256.len(), 64);
}

#[test]
fn problem_record_is_the_terminal_problem() {
    let json = fixture::problem();
    let record = json.get("problem");
    let problem = problem();
    let exact = |x: ExactRational3| {
        CertificateRational::new(x.numerator(), x.denominator() as u128).unwrap()
    };
    for (j, mode) in problem.modes().iter().enumerate() {
        let k: Vec<i64> = record.get("K").items()[j]
            .items()
            .iter()
            .map(Json::integer)
            .collect();
        assert_eq!(k, mode.sine().frequency().map(i64::from));
        let v = &record.get("V").items()[j];
        for (a, x) in mode.sine().velocity().into_iter().enumerate() {
            assert_eq!(v.items()[a].rational(), exact(x));
        }
    }
    let turn = |x: RationalTurn3| {
        CertificateRational::new(i128::from(x.numerator()), u128::from(x.denominator())).unwrap()
    };
    for (j, mode) in problem.modes().iter().enumerate() {
        assert_eq!(
            record.get("phi").items()[j].rational(),
            turn(mode.sine().phase())
        );
        assert_eq!(
            record.get("p").items()[j].rational(),
            exact(mode.pressure())
        );
    }
    for (a, axis) in problem.axis_pressure().iter().enumerate() {
        assert_eq!(
            record.get("A").items()[a].rational(),
            exact(axis.amplitude())
        );
        assert_eq!(record.get("psi").items()[a].rational(), turn(axis.phase()));
    }
    for (a, length) in problem.lengths().into_iter().enumerate() {
        assert_eq!(record.get("L").items()[a].rational(), exact(length));
    }
    assert_eq!(record.get("nu").rational(), exact(problem.viscosity()));
    assert_eq!(record.get("T").rational(), exact(problem.time()));
    assert_eq!(record.get("rho").rational(), rational(ANALYTIC_RADIUS));
    assert_eq!(fixture::curve().analytic_radius, rational(ANALYTIC_RADIUS));
}

#[test]
fn n4_cells_meet_the_supplied_bounds() {
    let curve = admit(fixture::curve()).unwrap();
    assert_eq!((curve.cells(), curve.modes().len()), (20, 64));
    assert!(curve.initial_error().is_zero());
    let certificate = check_reference_cells(&curve, &supplied()).unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(
        certificate.continuity(),
        ReferenceContinuity::SharedHermiteNodes
    );
    assert_eq!(certificate.analytic_radius(), &rational(ANALYTIC_RADIUS));
    assert!(certificate.initial_error().is_zero());
    let (mut worst_v, mut worst_d) = (0.0_f64, 0.0_f64);
    for (cell, entry) in certificate.cells().iter().enumerate() {
        let v = float(&(big(entry.bounds().velocity()) / big(entry.velocity())));
        let d = float(&(big(entry.bounds().derivative()) / big(entry.derivative())));
        println!("cell {cell:2}: V_up/V_i = {v:.17} D_up/D_i = {d:.17}");
        (worst_v, worst_d) = (worst_v.max(v), worst_d.max(d));
    }
    println!("max V_up/V_i = {worst_v:.17}, max D_up/D_i = {worst_d:.17}");
    // The supplied values are outward binary64 sums; ours are 120-bit.
    assert!(worst_v > 1.0 - 1e-12 && worst_d > 1.0 - 1e-12);
    let g = big(certificate.forcing_bound());
    let reference: R = FORCING.parse().unwrap();
    println!("G_up = {g}, floor(G_up 10^24) = {}", scaled(&g, 24));
    assert!(certificate.forcing_within(&rational("453/250")).unwrap());
    assert!(certificate.forcing_within(&rational("481/500")).unwrap());
    let ulp: R = "1/100000000000000000000".parse().unwrap();
    assert!(g > &reference - ulp);
    assert!(g < &reference * "1000000000001/1000000000000".parse::<R>().unwrap());
}

#[test]
fn the_n4_chain_binds_to_the_reference() {
    let bound = chain(records(&operands()).unwrap())
        .unwrap()
        .bind_reference(residual().clone())
        .unwrap();
    assert_eq!(bound.evidence(), SupplierEvidence::Conditional);
    assert_eq!(bound.reference().cells().len(), 20);
    assert_eq!(bound.residual().cells().len(), 20);
    assert_eq!(bound.chain().records().len(), 160);
    assert_eq!(bound.reference(), &certificate());
}

#[test]
fn a_perturbed_node_or_a_swapped_order_is_refused() {
    let mut data = fixture::curve().clone();
    // Mode 0 is `m = e_3` with `l = (2, 1, -1)`: the first component enters `kappa · z`.
    let shift: CertificateRational = rational("1/1180591620717411303424");
    let moved = big(&data.nodes[5][0][0]) + big(&shift);
    data.nodes[5][0][0] = rational(&moved.to_string());
    assert_eq!(
        admit(&data),
        Err(CertificateRefusal::NotSolenoidal { node: 5, mode: 0 })
    );
    let mut data = fixture::curve().clone();
    data.modes.swap(3, 4);
    assert_eq!(admit(&data), Err(CertificateRefusal::ReferenceShape));
    let mut data = fixture::curve().clone();
    data.nodes[0][9][1] = rational("1/7");
    // `m = (1, 0, 1)` has `l = (3, 2, 0)`.
    assert_eq!(
        admit(&data),
        Err(CertificateRefusal::NotSolenoidal { node: 0, mode: 9 })
    );
}

#[test]
fn the_fixture_reader_refuses_malformed_json() {
    for text in [
        "",
        "{",
        "[1, 2",
        "{\"a\": }",
        "{\"a\" 1}",
        "{\"a\": 1,}",
        "[1 2]",
        "{} x",
        "\"open",
        "\"\\u0041\"",
        "tru",
        "{1: 2}",
    ] {
        assert!(Json::parse(text).is_err(), "{text:?}");
    }
    let value = Json::parse(" {\"a\": [\"1/2\", 3, true, null]} ").unwrap();
    assert_eq!(value.get("a").items()[0].rational(), rational("1/2"));
}

#[test]
fn n4_residual_meets_the_supplied_eps_on_every_cell() {
    let certificate = residual();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    let (mut best, mut worst) = (1.0_f64, 0.0_f64);
    for (cell, entry) in certificate.cells().iter().enumerate() {
        let ratio = ratio(cell, entry.bounds(), entry.residual());
        (best, worst) = (best.min(ratio), worst.max(ratio));
    }
    println!(
        "eps_up/eps_i in [1 - {:.3e}, 1 - {:.3e}]",
        1.0 - best,
        1.0 - worst
    );
    // The supplied values are outward 53-bit sums; ours are 120-bit and agree
    // to about 1e-10, so the conventions match the bundle's.
    assert!(worst < 1.0 && best > 1.0 - 1e-9);
}

#[test]
fn a_halved_eps_is_refused_at_its_cell() {
    let mut eps = supplied_eps();
    eps[1] = rational(&(big(&eps[1]) / R::from_integer(2.into())).to_string());
    let which = ReferenceBound::Residual;
    assert_eq!(
        check_reference_residual(&admit(fixture::curve()).unwrap(), &supplied(), &eps),
        Err(CertificateRefusal::ReferenceBoundExceeded { cell: 1, which })
    );
}
