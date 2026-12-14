//! Energy coercivity at a frozen centre for the datum `U` and the
//! candidate `z`, both at cutoff 12 and level 7/20.
//!
//! Witnesses come from the untrusted binary64 producer of [`witness`]; the
//! checker recomputes everything. The candidate is the pinned
//! `fixtures/candidate_N24_rational_sines.json`, which stores the CSV header and
//! fields, read as data.
#[path = "terminal_energy/witness.rs"]
pub mod witness;

use super::fixtures::reference::{Json, hex, pinned, sha256};
use super::terminal_verdict::{big, problem};
use navier::cartesian::{
    CentreRow, CertificateRational, CertificateRefusal, CoercivityCertificate, Dyadic,
    EnergyCentre, EnergyCentreDefect, EnergyCutoff, EnergyMatrices, ExactRational3, ParitySector,
    RationalTurn3, SchurWitness, SupplierEvidence, TerminalProblem3, check_energy_coercivity,
};
use num_rational::BigRational;
use std::sync::OnceLock;
use std::time::Instant;
use witness::{least_eigenvalue, produce_schur_witness};

pub const CANDIDATE: &[u8] = include_bytes!("fixtures/candidate_N24_rational_sines.json");
/// SHA-256 of the tracked `fixtures/candidate_N24_rational_sines.json`.
pub const CANDIDATE_SHA256: &str =
    "6e93957144f556ae2486467a4bb624576dd898e2d95e7d1554eba131d98d53d7";
/// SHA-256 of `candidate_N24_rational_sines.csv`, rebuilt exactly
/// from the tracked header and fields.
pub const CANDIDATE_SOURCE_SHA256: &str =
    "8eff62b9117489ebed90a32b882193782e44b4effbbb0057c69108dbfe3fe659";

pub fn r(n: i128, d: u128) -> CertificateRational {
    CertificateRational::new(n, d).unwrap()
}

pub fn cutoff(problem: &TerminalProblem3, level: i128) -> EnergyCutoff {
    EnergyCutoff::new(problem, &r(level, 1)).unwrap()
}

/// Matrices and producer witnesses of both sectors, with the cushions used.
pub struct Run {
    pub matrices: EnergyMatrices,
    pub witnesses: Option<[(SchurWitness, f64); 2]>,
}

pub fn run(
    problem: &TerminalProblem3,
    centre: &EnergyCentre,
    cutoff: &EnergyCutoff,
    level: &CertificateRational,
    h_star: &CertificateRational,
) -> Run {
    let start = Instant::now();
    let matrices = EnergyMatrices::assemble(problem, centre, cutoff, level, h_star).unwrap();
    println!("assembly: {:?}", start.elapsed());
    let [cosine, sine] =
        ParitySector::ALL.map(|sector| produce_schur_witness(&matrices, cutoff, sector));
    let witnesses = cosine.zip(sine).map(|(c, s)| [c, s]);
    Run {
        matrices,
        witnesses,
    }
}

pub fn certify(run: &Run) -> Result<CoercivityCertificate, CertificateRefusal> {
    let [(cosine, _), (sine, _)] = run.witnesses.as_ref().unwrap();
    let start = Instant::now();
    let result = run.matrices.certify(cosine, sine);
    println!("witness check: {:?}", start.elapsed());
    result
}

/// `U` at cutoff 12, `alpha = 7/20`, `H* = 5`, assembled once. The producer
/// is binary64 without fused operations, so the witnesses are bit-identical
/// on every IEEE 754 platform.
pub fn datum() -> &'static Run {
    static RUN: OnceLock<Run> = OnceLock::new();
    RUN.get_or_init(|| {
        let problem = problem();
        let centre = EnergyCentre::datum(&problem).unwrap();
        run(
            &problem,
            &centre,
            &cutoff(&problem, 12),
            &r(7, 20),
            &r(5, 1),
        )
    })
}

#[test]
fn datum_is_coercive_at_seven_twentieths() {
    let problem = problem();
    let centre = EnergyCentre::datum(&problem).unwrap();
    let cutoff = cutoff(&problem, 12);
    assert_eq!(cutoff.pairs().len(), 61);
    assert_eq!(cutoff.signed_count(), 122);
    assert_eq!(cutoff.real_dimension(), 244);
    assert_eq!(cutoff.sector_dimension(), 122);
    assert_eq!((cutoff.low_bound(), cutoff.high_bound()), (3282, 3282));
    let run = datum();
    assert_eq!(run.matrices.dimension(), 122);
    assert_eq!(run.matrices.high_pairs(), 77);
    assert_eq!(run.matrices.high_columns(), 308);
    for sector in ParitySector::ALL {
        println!(
            "{sector:?}: least eigenvalue {:.9}",
            least_eigenvalue(&run.matrices, &cutoff, sector)
        );
    }
    let cushions = run.witnesses.as_ref().unwrap().each_ref().map(|w| w.1);
    println!("cushions {cushions:?}");
    let certificate = certify(run).unwrap();
    assert_eq!(certificate.problem(), problem.id());
    assert_eq!(certificate.centre(), centre.id());
    assert_eq!(certificate.cutoff(), &r(12, 1));
    assert_eq!(certificate.level(), &r(7, 20));
    assert_eq!(certificate.h_star(), &r(5, 1));
    assert_eq!(certificate.tail(), &r(47, 10));
    assert_eq!(certificate.sector_dimension(), 122);
    assert_eq!(certificate.high_columns(), 308);
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
}

/// `H_0(U) = sum_j q_j |v_j| = 3.6245134764...`, below the report's `4.96`
/// path value: the tight `H* = 363/100` is accepted, `H* = 18/5` refused.
#[test]
fn datum_norm_is_enclosed() {
    let problem = problem();
    let centre = EnergyCentre::datum(&problem).unwrap();
    let h0 = big(centre.h0_upper());
    println!("H_0(U) upper {h0} = {:.12}", float(&h0));
    assert!(h0 > big(&r(3_624_513, 1_000_000)) && h0 < big(&r(3_624_514, 1_000_000)));
    let cutoff = cutoff(&problem, 12);
    let tight = run(&problem, &centre, &cutoff, &r(7, 20), &r(363, 100));
    let certificate = certify(&tight).unwrap();
    assert_eq!(certificate.tail(), &r(1077, 200));
    assert_eq!(
        EnergyMatrices::assemble(&problem, &centre, &cutoff, &r(7, 20), &r(18, 5)),
        Err(CertificateRefusal::EnergyCentreNorm)
    );
}

#[test]
fn level_above_the_low_block_is_refused() {
    let problem = problem();
    let centre = EnergyCentre::datum(&problem).unwrap();
    let cutoff = cutoff(&problem, 12);
    let high = run(&problem, &centre, &cutoff, &r(37, 100), &r(5, 1));
    // The low block minimum is about 0.3609 < 0.37: no cushion factors.
    assert!(high.witnesses.is_none());
    for sector in ParitySector::ALL {
        assert!(least_eigenvalue(&high.matrices, &cutoff, sector) < 0.0);
    }
    let [(cosine, _), (sine, _)] = datum().witnesses.as_ref().unwrap();
    assert!(matches!(
        high.matrices.certify(cosine, sine),
        Err(CertificateRefusal::EnergyWitnessResidual {
            sector: ParitySector::Cosine,
            ..
        })
    ));
}

/// `C` with `delta` added at `(i, j)`.
fn perturbed(
    witness: &SchurWitness,
    i: usize,
    j: usize,
    delta: &CertificateRational,
) -> SchurWitness {
    let mut lower = witness.lower().to_vec();
    let index = i * (i + 1) / 2 + j;
    let value = big(&lower[index].to_rational().unwrap()) + big(delta);
    // Both are dyadic, so the reduced denominator is `2^-exponent`.
    let exponent = -(value.denom().bits() as i32 - 1);
    lower[index] =
        Dyadic::from_parts(value.numer().to_string().parse().unwrap(), exponent).unwrap();
    SchurWitness::new(witness.dimension(), lower)
}

/// `1/8` on an entry of a `b1` row breaks
/// dominance; in a `b2` row (Gram `|n|^2 |b1|^2`) the cushion `|b2|^2/128`
/// absorbs it and the checker accepts a witness that is still valid.
#[test]
fn perturbed_witness_is_refused() {
    let run = datum();
    let [(cosine, _), (sine, _)] = run.witnesses.as_ref().unwrap();
    let eighth = r(1, 8);
    for (i, j) in [(0, 0), (2, 0), (2, 1)] {
        assert_eq!(
            run.matrices
                .certify(cosine, &perturbed(sine, i, j, &eighth)),
            Err(CertificateRefusal::EnergyWitnessResidual {
                sector: ParitySector::Sine,
                row: i
            }),
            "({i}, {j})"
        );
    }
    assert_eq!(
        run.matrices
            .certify(&perturbed(cosine, 0, 0, &eighth), sine),
        Err(CertificateRefusal::EnergyWitnessResidual {
            sector: ParitySector::Cosine,
            row: 0
        })
    );
    for (i, j) in [(1, 0), (121, 121)] {
        assert!(
            run.matrices
                .certify(cosine, &perturbed(sine, i, j, &eighth))
                .is_ok()
        );
    }
}

#[test]
fn malformed_witness_and_short_tail_are_refused() {
    let problem = problem();
    let centre = EnergyCentre::datum(&problem).unwrap();
    let run = datum();
    let [(cosine, _), (sine, _)] = run.witnesses.as_ref().unwrap();
    let short = SchurWitness::new(121, cosine.lower()[..121 * 122 / 2].to_vec());
    assert_eq!(
        run.matrices.certify(&short, sine),
        Err(CertificateRefusal::EnergyWitnessShape {
            sector: ParitySector::Cosine
        })
    );
    let lying = SchurWitness::new(122, sine.lower()[1..].to_vec());
    assert_eq!(
        run.matrices.certify(cosine, &lying),
        Err(CertificateRefusal::EnergyWitnessShape {
            sector: ParitySector::Sine
        })
    );
    // nu L_e^2 - H*/2 = 1/5 - 5/2 at L_e = 2.
    let two = cutoff(&problem, 2);
    assert_eq!(
        check_energy_coercivity(&problem, &centre, &two, &r(7, 20), &r(5, 1), cosine, sine),
        Err(CertificateRefusal::EnergyTail)
    );
    assert_eq!(
        EnergyMatrices::assemble(&problem, &centre, &cutoff(&problem, 12), &r(0, 1), &r(5, 1)),
        Err(CertificateRefusal::EnergyLevel)
    );
    let other = super::terminal_verdict::problem_with(
        ExactRational3::new(1, 10).unwrap(),
        RationalTurn3::new(1, 7).unwrap(),
    );
    assert_eq!(
        EnergyMatrices::assemble(&other, &centre, &cutoff(&problem, 12), &r(7, 20), &r(5, 1)),
        Err(CertificateRefusal::ProblemMismatch)
    );
    assert_eq!(
        EnergyCutoff::new(&problem, &r(25, 1)),
        Err(CertificateRefusal::EnergyCutoff)
    );
}

fn float(x: &BigRational) -> f64 {
    x.numer().to_string().parse::<f64>().unwrap() / x.denom().to_string().parse::<f64>().unwrap()
}

fn split(text: &str) -> (i128, i128) {
    let (n, d) = text.split_once('/').unwrap_or((text, "1"));
    (n.parse().unwrap(), d.parse().unwrap())
}

/// The pinned candidate as its CSV header and fields.
fn candidate() -> (String, Vec<Vec<String>>) {
    let json = Json::parse(pinned(CANDIDATE, CANDIDATE_SHA256).unwrap()).unwrap();
    let rows = json.get("rows").items().iter();
    let fields = rows.map(|row| row.items().iter().map(|f| f.text().to_owned()).collect());
    (json.get("header").text().to_owned(), fields.collect())
}

/// The candidate rows `l, v, phase`, in file order.
pub fn candidate_rows() -> Vec<CentreRow> {
    let (header, rows) = candidate();
    assert_eq!(
        header,
        "l1,l2,l3,v1_m_per_s,v2_m_per_s,v3_m_per_s,phase_turns"
    );
    rows.iter()
        .map(|fields| {
            assert_eq!(fields.len(), 7);
            let velocity = std::array::from_fn(|a| {
                let (n, d) = split(&fields[3 + a]);
                ExactRational3::new(n, d).unwrap()
            });
            let (n, d) = split(&fields[6]);
            CentreRow {
                frequency: std::array::from_fn(|a| fields[a].parse().unwrap()),
                velocity,
                phase: RationalTurn3::new(u32::try_from(n).unwrap(), u32::try_from(d).unwrap())
                    .unwrap(),
            }
        })
        .collect()
}

/// The tracked JSON is the CSV's header and fields: joining them with commas
/// and CRLF rebuilds the pinned CSV bytes exactly.
#[test]
fn candidate_matches_its_pins() {
    let mut altered = CANDIDATE.to_vec();
    altered[100] ^= 1;
    assert!(pinned(&altered, CANDIDATE_SHA256).is_err());
    let (header, rows) = candidate();
    let mut csv = format!("{header}\r\n");
    for row in &rows {
        csv.push_str(&row.join(","));
        csv.push_str("\r\n");
    }
    assert_eq!(hex(&sha256(csv.as_bytes())), CANDIDATE_SOURCE_SHA256);
}

/// The binary64 estimate of the Schur minimum at this level is 0.01512.
#[test]
fn candidate_is_coercive_at_seven_twentieths() {
    let problem = problem();
    let rows = candidate_rows();
    assert_eq!(rows.len(), 499);
    let start = Instant::now();
    let centre = EnergyCentre::new(&problem, rows).unwrap();
    println!("admission: {:?}", start.elapsed());
    let h0 = big(centre.h0_upper());
    println!("H_0(z) upper {:.12}", float(&h0));
    assert!(h0 > big(&r(4_917_490, 1_000_000)) && h0 < big(&r(4_917_491, 1_000_000)));
    let cutoff = cutoff(&problem, 12);
    let run = run(&problem, &centre, &cutoff, &r(7, 20), &r(5, 1));
    assert_eq!(run.matrices.high_pairs(), 1440);
    for sector in ParitySector::ALL {
        println!(
            "{sector:?}: least eigenvalue {:.9}",
            least_eigenvalue(&run.matrices, &cutoff, sector)
        );
    }
    let cushions = run.witnesses.as_ref().unwrap().each_ref().map(|w| w.1);
    println!("cushions {cushions:?}");
    let certificate = certify(&run).unwrap();
    assert_eq!(certificate.centre(), centre.id());
    assert_eq!(certificate.tail(), &r(47, 10));
    assert_eq!(certificate.high_columns(), 5760);
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
}

#[test]
fn candidate_rows_off_the_sine_frame_are_refused() {
    let problem = problem();
    let mut rows = candidate_rows();
    let phase = rows[7].phase;
    rows[7].phase = RationalTurn3::new(phase.numerator() + 1, phase.denominator()).unwrap();
    assert_eq!(
        EnergyCentre::new(&problem, rows),
        Err(CertificateRefusal::EnergyCentre {
            row: 7,
            defect: EnergyCentreDefect::Phase
        })
    );
    let mut rows = candidate_rows();
    rows.push(rows[0]);
    assert_eq!(
        EnergyCentre::new(&problem, rows),
        Err(CertificateRefusal::EnergyCentre {
            row: 499,
            defect: EnergyCentreDefect::Duplicate
        })
    );
}
