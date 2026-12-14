//! Energy coercivity along a Bernstein reference, from anchors.
//!
//! The anchors and their Schur witnesses come from the untrusted producer
//! below, on the binary64 witnesses of `terminal_energy/witness.rs`, which chooses each level from a binary64 eigenvalue estimate and
//! extends each anchor's cells greedily; the checker recomputes every
//! centre, `H*`, transfer bound and Schur matrix.
use super::terminal_bernstein::n4_data;
use super::terminal_energy::witness::{least_eigenvalue, produce_schur_witness};
use super::terminal_energy::{datum, r};
use super::terminal_record_input::read_record;
use super::terminal_verdict::{big, problem, problem_with, q, t};
use navier::cartesian::{
    AnchorNorm, BernsteinReference, BernsteinReferenceData, CertificateRational,
    CertificateRefusal, DECAY_ANCHORS, DecayAnchor, EnergyCentre, EnergyCutoff, ParitySector,
    ReferenceDecay, ReferenceDecayCertificate, SchurWitness, SupplierEvidence,
};
use num_rational::BigRational;
use std::time::{Duration, Instant};

#[path = "terminal_decay/export.rs"]
mod export;

/// The grid of supplied levels, `1/1000`.
const GRID: i128 = 1000;
/// Subtracted from the binary64 estimate before rounding to the grid.
const MARGIN: f64 = 1.0 / 64.0;
/// Level decrements tried before an anchor is given up.
const RETRIES: i128 = 8;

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

/// One produced anchor with the producer's diagnostics.
pub struct Produced {
    pub anchor: DecayAnchor,
    /// The binary64 least eigenvalue at the rate, both sectors' minimum.
    pub estimate: f64,
    /// The producer's wall time: two assemblies and the factorisations.
    pub elapsed: Duration,
}

/// The witnessed level at `boundary`: the estimate `a + lambda` less
/// [`MARGIN`], floored to the grid, lowered one grid step at a time until
/// both sectors factor. `None` when no tried level at least `a` factors.
fn witnessed(
    decay: &ReferenceDecay,
    boundary: usize,
) -> Option<(CertificateRational, SchurWitness, SchurWitness, f64)> {
    let rate = float(decay.rate());
    let probe = decay.matrices(boundary, decay.rate()).unwrap();
    let estimate = ParitySector::ALL
        .map(|sector| least_eigenvalue(&probe, decay.cutoff(), sector))
        .into_iter()
        .fold(f64::INFINITY, f64::min);
    let target = ((rate + estimate - MARGIN) * GRID as f64).floor() as i128;
    let floor = (rate * GRID as f64).ceil() as i128;
    for numerator in (floor.max(target - RETRIES + 1)..=target).rev() {
        let level = r(numerator, GRID as u128);
        let matrices = decay.matrices(boundary, &level).unwrap();
        let witnesses = ParitySector::ALL
            .map(|sector| produce_schur_witness(&matrices, decay.cutoff(), sector));
        if let [Some((cosine, _)), Some((sine, _))] = witnesses {
            return Some((level, cosine, sine, estimate));
        }
    }
    None
}

/// `Delta` of `boundary` over `cells`, exactly.
fn transfer(decay: &ReferenceDecay, boundary: usize, cells: std::ops::Range<usize>) -> BigRational {
    big(&decay.transfer(boundary, cells).unwrap())
}

/// Anchors from boundary `0`, where `v = U`. Each next anchor serves the
/// first uncovered cell `s` from behind: its boundary `j` is the furthest
/// whose transfer back to `s` fits the previous anchor's room less
/// [`MARGIN`], stepped back while its own level does not cover `s..j`; its
/// cells then extend forward while `a_k - Delta/2 >= a`. `Err(cell)` names
/// a cell that no anchor covers.
pub fn produce_anchors(decay: &ReferenceDecay) -> Result<Vec<Produced>, usize> {
    let cells = decay.reference().cells();
    let rate = big(decay.rate());
    let two = BigRational::from_integer(2.into());
    let margin = BigRational::new(1.into(), 64.into());
    let mut out: Vec<Produced> = Vec::new();
    let mut start = 0;
    while start < cells {
        let clock = Instant::now();
        let mut boundary = start;
        if let Some(previous) = out.last() {
            let room = (big(&previous.anchor.level) - &rate - &margin) * &two;
            while boundary < cells && transfer(decay, boundary + 1, start..boundary + 1) <= room {
                boundary += 1;
            }
        }
        let (level, cosine, sine, estimate, back) = loop {
            let Some((level, cosine, sine, estimate)) = witnessed(decay, boundary) else {
                return Err(start);
            };
            let room = (big(&level) - &rate) * &two;
            let back = if boundary > start {
                transfer(decay, boundary, start..boundary)
            } else {
                BigRational::from_integer(0.into())
            };
            if back <= room {
                break (level, cosine, sine, estimate, back);
            }
            if boundary == start {
                return Err(start);
            }
            boundary -= 1;
        };
        let room = (big(&level) - &rate) * &two;
        let mut largest = back;
        let mut end = boundary.max(start);
        while end < cells {
            let next = largest.clone().max(transfer(decay, boundary, end..end + 1));
            if next > room {
                break;
            }
            largest = next;
            end += 1;
        }
        if end == start {
            return Err(start);
        }
        out.push(Produced {
            anchor: DecayAnchor {
                boundary,
                level,
                cells: start..end,
                cosine,
                sine,
            },
            estimate,
            elapsed: clock.elapsed(),
        });
        start = end;
    }
    Ok(out)
}

/// The anchors [`produce_anchors`] finds on the support-32 production record
/// at `a = 1/4`, `L_e = 12`, `AnchorNorm::Centre`: boundary, level in
/// `1/1000` and cells. Cached because the producer's backward search is
/// quadratic (157 s); [`the_production_reference_is_coercive_at_one_quarter`]
/// recomputes and compares them.
pub const SUPPORT32_ANCHORS: [(usize, i128, std::ops::Range<usize>); 9] = [
    (0, 345, 0..7),
    (13, 341, 7..20),
    (26, 338, 20..34),
    (41, 337, 34..51),
    (61, 338, 51..77),
    (94, 340, 77..120),
    (146, 344, 120..189),
    (243, 348, 189..584),
    (800, 349, 584..800),
];

/// The anchors of `cached` with their witnesses produced afresh at the
/// cached level. `Err(anchor)` names one whose sectors do not both factor.
pub fn rewitness(
    decay: &ReferenceDecay,
    cached: &[(usize, i128, std::ops::Range<usize>)],
) -> Result<Vec<DecayAnchor>, usize> {
    cached
        .iter()
        .enumerate()
        .map(|(k, (boundary, numerator, cells))| {
            let level = r(*numerator, GRID as u128);
            let matrices = decay.matrices(*boundary, &level).map_err(|_| k)?;
            match ParitySector::ALL
                .map(|sector| produce_schur_witness(&matrices, decay.cutoff(), sector))
            {
                [Some((cosine, _)), Some((sine, _))] => Ok(DecayAnchor {
                    boundary: *boundary,
                    level,
                    cells: cells.clone(),
                    cosine,
                    sine,
                }),
                _ => Err(k),
            }
        })
        .collect()
}

/// Prints and returns the certificate of the produced anchors.
fn certify(decay: &ReferenceDecay, produced: &[Produced]) -> (ReferenceDecayCertificate, Duration) {
    let anchors: Vec<_> = produced.iter().map(|p| p.anchor.clone()).collect();
    let clock = Instant::now();
    let certificate = decay.certify(&anchors).unwrap();
    let checked = clock.elapsed();
    for (anchor, p) in certificate.anchors().iter().zip(produced) {
        println!(
            "anchor at boundary {:3}: cells {:?}, a_k {:.3} (estimate {:.6}), H* {:.6}, Delta {:.6}, floor {:.6}, producer {:?}",
            anchor.boundary(),
            anchor.cells(),
            float(anchor.level()),
            float(decay.rate()) + p.estimate,
            float(anchor.h_star()),
            float(anchor.transfer()),
            float(anchor.floor()),
            p.elapsed
        );
    }
    (certificate, checked)
}

fn n4() -> BernsteinReference {
    BernsteinReference::new(&problem(), n4_data().clone()).unwrap()
}

#[test]
fn decay_anchor_count_precedes_shape_checks() {
    let problem = problem();
    let reference = n4();
    let cutoff = EnergyCutoff::new(&problem, &r(12, 1)).unwrap();
    let decay =
        ReferenceDecay::new(&problem, &reference, cutoff, r(1, 4), AnchorNorm::Centre).unwrap();
    let anchor = DecayAnchor {
        boundary: 0,
        level: r(1, 4),
        cells: 0..1,
        cosine: SchurWitness::new(0, Vec::new()),
        sine: SchurWitness::new(0, Vec::new()),
    };
    let mut anchors = vec![anchor; DECAY_ANCHORS + 1];
    anchors[DECAY_ANCHORS].cells = 0..0;
    assert_eq!(decay.certify(&[]), Err(CertificateRefusal::DecayShape));
    assert_eq!(decay.certify(&anchors), Err(CertificateRefusal::Capacity));
    assert_eq!(
        decay.certify(&anchors[..DECAY_ANCHORS]),
        Err(CertificateRefusal::DecayCoverage { cell: 0 })
    );
    assert_eq!(
        decay.certify(&anchors[DECAY_ANCHORS..]),
        Err(CertificateRefusal::DecayShape)
    );
}

/// The datum's witnesses at `7/20`, `H* = 5` hold for the anchor centre at
/// boundary `0` of the N4 reference: its rows `(l, 2 c_l)` in the translated
/// frame are `U`.
#[test]
fn the_anchor_at_zero_carries_the_datum_witnesses() {
    let problem = problem();
    let reference = n4();
    let cutoff = EnergyCutoff::new(&problem, &r(12, 1)).unwrap();
    let decay = ReferenceDecay::new(
        &problem,
        &reference,
        cutoff,
        r(1, 4),
        AnchorNorm::Fixed(Box::new(r(5, 1))),
    )
    .unwrap();
    let [(cosine, _), (sine, _)] = datum().witnesses.as_ref().unwrap();
    let matrices = decay.matrices(0, &r(7, 20)).unwrap();
    assert_eq!(matrices.dimension(), datum().matrices.dimension());
    assert_eq!(matrices.high_pairs(), datum().matrices.high_pairs());
    let certificate = matrices.certify(cosine, sine).unwrap();
    assert_eq!(certificate.level(), &r(7, 20));
    assert_eq!(decay.centre(0).unwrap().rows().len(), 3);
}

/// The phases `m . phi` reduce before they narrow: with the first phase
/// `1/(2^31 - 1)` the lcm of the denominators leaves `u32`, while every
/// datum row's own phase fits.
#[test]
fn translated_phases_reduce_before_narrowing() {
    let problem = problem_with(q(1, 20), t(1, 2_147_483_647));
    let datum = EnergyCentre::datum(&problem).unwrap();
    let rows = datum.rows().iter().map(|row| (row.frequency, row.velocity));
    let translated = EnergyCentre::translated(&problem, rows).unwrap();
    assert_eq!(translated, datum);
}

/// The N4-derived reference (`N_v = 27`, 20 cells of `1/100` to `b = 1/5`)
/// at `a = 1/4`.
#[test]
fn the_n4_reference_is_coercive_at_one_quarter() {
    let problem = problem();
    let reference = n4();
    let cutoff = EnergyCutoff::new(&problem, &r(12, 1)).unwrap();
    let decay =
        ReferenceDecay::new(&problem, &reference, cutoff, r(1, 4), AnchorNorm::Centre).unwrap();
    let produced = produce_anchors(&decay).unwrap();
    let (certificate, checked) = certify(&decay, &produced);
    println!(
        "N4: {} anchors, least level {:.6}, check {checked:?}",
        certificate.anchors().len(),
        float(certificate.least_level())
    );
    assert!(certificate.anchors().len() <= 2);
    assert_eq!(certificate.anchors()[0].boundary(), 0);
    assert_eq!(certificate.problem(), problem.id());
    assert_eq!(certificate.digest(), reference.digest());
    assert_eq!(certificate.support(), reference.support().id());
    assert_eq!(certificate.horizon(), &r(1, 5));
    assert_eq!(certificate.cutoff(), &r(12, 1));
    assert_eq!(certificate.rate(), &r(1, 4));
    assert!(big(certificate.least_level()) >= big(&r(1, 4)));
    for cell in 0..reference.cells() {
        assert!(big(certificate.level(cell).unwrap()) >= big(&r(1, 4)));
    }
    assert_eq!(certificate.level(reference.cells()), None);
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
}

/// The production record's path: `NAVIER_BERNSTEIN_RECORD`, or
/// `target/bernstein/support32.bin` in the repository.
fn record_path() -> std::path::PathBuf {
    std::env::var_os("NAVIER_BERNSTEIN_RECORD").map_or_else(
        || std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/bernstein/support32.bin"),
        Into::into,
    )
}

/// The support-32 production record (800 cells of `1/100`) at `a = 1/4`:
/// `cargo test --release --test stokes3 the_production_reference_is -- --ignored --nocapture`.
#[test]
#[ignore = "release decay certificate of the support-32 record, minutes"]
fn the_production_reference_is_coercive_at_one_quarter() {
    let path = record_path();
    let bytes = read_record(&path).unwrap_or_else(|error| {
        panic!(
            "cannot read {}: {error}; produce it first or set NAVIER_BERNSTEIN_RECORD",
            path.display()
        )
    });
    let problem = problem();
    let reference =
        BernsteinReference::new(&problem, BernsteinReferenceData::decode(&bytes).unwrap()).unwrap();
    let cutoff = EnergyCutoff::new(&problem, &r(12, 1)).unwrap();
    let decay =
        ReferenceDecay::new(&problem, &reference, cutoff, r(1, 4), AnchorNorm::Centre).unwrap();
    let clock = Instant::now();
    let produced = produce_anchors(&decay);
    let producing = clock.elapsed();
    let produced = match produced {
        Ok(produced) => produced,
        Err(cell) => panic!("no anchor at boundary {cell} covers cell {cell}"),
    };
    let (certificate, checked) = certify(&decay, &produced);
    let anchors = certificate.anchors();
    let largest = anchors
        .iter()
        .map(|a| float(a.transfer()))
        .fold(0.0, f64::max);
    let lowest = anchors
        .iter()
        .map(|a| float(a.level()))
        .fold(f64::INFINITY, f64::min);
    println!(
        "support 32: {} anchors over {} cells, least anchor level {lowest:.3}, least floor {:.6}, largest Delta {largest:.6}",
        anchors.len(),
        reference.cells(),
        float(certificate.least_level())
    );
    println!(
        "producer {producing:?} ({:?} per anchor), checker {checked:?} ({:?} per anchor)",
        producing / anchors.len() as u32,
        checked / anchors.len() as u32
    );
    let middle = &anchors[anchors.len() / 2];
    let matrices = decay.matrices(middle.boundary(), middle.level()).unwrap();
    println!(
        "anchor at boundary {}: {} centre rows, sector dimension {}, {} high columns",
        middle.boundary(),
        decay.centre(middle.boundary()).unwrap().rows().len(),
        matrices.dimension(),
        matrices.high_columns()
    );
    assert_eq!(anchors.last().unwrap().cells().end, reference.cells());
    assert!(big(certificate.least_level()) >= big(&r(1, 4)));
    let found: Vec<_> = produced
        .iter()
        .map(|p| {
            (
                p.anchor.boundary,
                p.anchor.level.clone(),
                p.anchor.cells.clone(),
            )
        })
        .collect();
    let cached: Vec<_> = SUPPORT32_ANCHORS
        .iter()
        .map(|(boundary, level, cells)| (*boundary, r(*level, GRID as u128), cells.clone()))
        .collect();
    assert_eq!(found, cached, "refresh SUPPORT32_ANCHORS");
}

/// The committed manifest of the smoke record's anchor export.
const SMOKE_MANIFEST: &str = "tests/stokes3/fixtures/decay_anchors_support12_C20.json";

fn repository(path: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(path)
}

/// The decay export of the committed smoke record (`N_v = 12`, 20 cells of
/// `1/100`) at `a = 1/4`, `L_e = 12`, `AnchorNorm::Centre`, from the
/// anchors [`produce_anchors`] finds.
fn smoke_export() -> export::Export {
    let bytes = include_bytes!("fixtures/bernstein_support12_C20.bin");
    let problem = problem();
    let reference =
        BernsteinReference::new(&problem, BernsteinReferenceData::decode(bytes).unwrap()).unwrap();
    let cutoff = EnergyCutoff::new(&problem, &r(12, 1)).unwrap();
    let decay =
        ReferenceDecay::new(&problem, &reference, cutoff, r(1, 4), AnchorNorm::Centre).unwrap();
    let anchors: Vec<_> = produce_anchors(&decay)
        .unwrap()
        .into_iter()
        .map(|p| p.anchor)
        .collect();
    let certificate = decay.certify(&anchors).unwrap();
    export::export(bytes, &problem, &decay, &anchors, &certificate)
}

/// Rewrites the committed smoke manifest and writes its records to
/// `target/decay/support12`:
/// `cargo test --test stokes3 produce_the_smoke_anchor_export -- --ignored`.
#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
#[ignore = "rewrites the committed smoke anchor manifest"]
fn produce_the_smoke_anchor_export() {
    let export = smoke_export();
    export::publish::write(&repository("target/decay/support12"), &export);
    std::fs::write(repository(SMOKE_MANIFEST), export.manifest()).unwrap();
}

/// The smoke export regenerates the committed manifest byte for byte; the
/// manifest pins every record by SHA-256, the anchor centres by their bytes
/// in the record, and the levels, `H*`, transfers and floors exactly.
#[test]
fn the_smoke_anchor_export_matches_the_fixture() {
    let export = smoke_export();
    let path = repository(SMOKE_MANIFEST);
    let saved = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("{} is unreadable: {e}", path.display()));
    let manifest = export.manifest();
    assert_eq!(saved, manifest, "committed smoke manifest bytes");
    assert!(manifest.contains("\"schema\": \"navier.stokes3.decay-anchors.v1\""));
    for (file, region) in export.records() {
        assert!(file.starts_with("anchor-") && file.ends_with(".lean"));
        assert!(region.lines().all(|line| line.chars().count() <= 90));
        assert!(export::block(region).starts_with("def anchor"));
    }
}

/// The production decay anchors for the Lean replay, from the cached
/// [`SUPPORT32_ANCHORS`] witnessed afresh, written to `NAVIER_DECAY_EXPORT`
/// or `target/decay`:
/// `cargo test --release --test stokes3 export_the_production_decay -- --ignored --nocapture`.
#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
#[ignore = "release export of the support-32 decay anchors, minutes"]
fn export_the_production_decay_anchors() {
    let start = Instant::now();
    let path = record_path();
    let bytes =
        read_record(&path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
    let problem = problem();
    let reference =
        BernsteinReference::new(&problem, BernsteinReferenceData::decode(&bytes).unwrap()).unwrap();
    assert_eq!(reference.cells(), 800);
    let cutoff = EnergyCutoff::new(&problem, &r(12, 1)).unwrap();
    let decay =
        ReferenceDecay::new(&problem, &reference, cutoff, r(1, 4), AnchorNorm::Centre).unwrap();
    let admitted = start.elapsed();
    let clock = Instant::now();
    let anchors = rewitness(&decay, &SUPPORT32_ANCHORS)
        .unwrap_or_else(|k| panic!("anchor {k} does not factor; refresh SUPPORT32_ANCHORS"));
    let witnessed = clock.elapsed();
    let clock = Instant::now();
    let certificate = decay.certify(&anchors).unwrap();
    let checked = clock.elapsed();
    assert_eq!(certificate.anchors().len(), 9);
    let clock = Instant::now();
    let export = export::export(&bytes, &problem, &decay, &anchors, &certificate);
    let exported = clock.elapsed();
    let directory = std::env::var_os("NAVIER_DECAY_EXPORT")
        .map_or_else(|| repository("target/decay"), Into::into);
    let generation = export::publish::write(&directory, &export);
    for ((file, region), anchor) in export.records().iter().zip(certificate.anchors()) {
        println!(
            "{}: cells {:?}, a_k {}, H* {:.6}, Delta {:.6}, floor {:.6}, {} bytes, sha256 {}",
            generation.join(file).display(),
            anchor.cells(),
            anchor.level(),
            float(anchor.h_star()),
            float(anchor.transfer()),
            float(anchor.floor()),
            region.len(),
            super::fixtures::reference::hex(&super::fixtures::reference::sha256(region.as_bytes()))
        );
    }
    println!(
        "admission {admitted:?}, witnesses {witnessed:?}, check {checked:?}, export {exported:?}, total {:?}; written to {}",
        start.elapsed(),
        directory.display()
    );
}
