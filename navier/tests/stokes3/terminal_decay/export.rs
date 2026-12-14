//! The Lean export of the decay anchors uses [`lean_coercivity_region`]
//! and one manifest binding each region to its anchor centre in the
//! Bernstein record, its level, `H*`, transfer and floor. Shared boundaries
//! use a cell range suffix in the filename and Lean prefix.
//!
//! Centre identity. The anchor at boundary `j` is the global control `6 j`
//! of the record: control `0` of cell `j` for `j < C`, control `6` of cell
//! `C - 1` for `j = C`. Its `R x [i64; 3]` bytes sit at
//! `len - 32 - (6 C + 1 - 6 j) R 24` of the record file; the centre rows are
//! the nonzero `(l, 2 m_l 2^e/d)`. [`export`] asserts both.
use super::super::fixtures::reference::{hex, sha256};
use super::super::terminal_verdict::big;
use navier::cartesian::{
    AnchorControl, AnchorNorm, BERNSTEIN_DEGREE, BernsteinReference, CertificateRational,
    DecayAnchor, ReferenceDecay, ReferenceDecayCertificate, TerminalProblem3,
    lean_coercivity_region,
};
use num_rational::BigRational;
use std::collections::HashMap;
use std::fmt::Write;

#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[path = "export/publish.rs"]
pub(super) mod publish;

/// The manifest's schema.
pub const SCHEMA: &str = "navier.stokes3.decay-anchors.v1";
/// Bytes of one packed control triple in the record.
const CONTROL_BYTES: usize = 24;
/// Bytes of the record's trailer.
const DIGEST_BYTES: usize = 32;

/// A JSON value, printed with two-space indentation and keys in order.
enum Json {
    Str(String),
    RecordFile(String),
    Num(String),
    Arr(Vec<Json>),
    Obj(Vec<(&'static str, Json)>),
}

fn s(text: impl Into<String>) -> Json {
    Json::Str(text.into())
}
fn n(value: impl ToString) -> Json {
    Json::Num(value.to_string())
}
fn q(value: &CertificateRational) -> Json {
    Json::Str(value.to_string())
}

impl Json {
    fn print(&self, out: &mut String, indent: usize, record_prefix: &str) {
        let pad = |k: usize| " ".repeat(k);
        match self {
            Json::Str(text) => {
                out.push('"');
                for c in text.chars() {
                    match c {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        _ => out.push(c),
                    }
                }
                out.push('"');
            }
            Json::RecordFile(file) => {
                Json::Str(format!("{record_prefix}{file}")).print(out, indent, record_prefix);
            }
            Json::Num(text) => out.push_str(text),
            Json::Arr(items) if items.iter().all(|i| matches!(i, Json::Num(_))) => {
                let items: Vec<&str> = items
                    .iter()
                    .map(|i| match i {
                        Json::Num(t) => t.as_str(),
                        _ => "",
                    })
                    .collect();
                let _ = write!(out, "[{}]", items.join(", "));
            }
            Json::Arr(items) => {
                out.push_str("[\n");
                for (k, item) in items.iter().enumerate() {
                    out.push_str(&pad(indent + 2));
                    item.print(out, indent + 2, record_prefix);
                    out.push_str(if k + 1 == items.len() { "\n" } else { ",\n" });
                }
                let _ = write!(out, "{}]", pad(indent));
            }
            Json::Obj(fields) => {
                out.push_str("{\n");
                for (k, (key, value)) in fields.iter().enumerate() {
                    let _ = write!(out, "{}\"{key}\": ", pad(indent + 2));
                    value.print(out, indent + 2, record_prefix);
                    out.push_str(if k + 1 == fields.len() { "\n" } else { ",\n" });
                }
                let _ = write!(out, "{}}}", pad(indent));
            }
        }
    }
}

/// A manifest and the exact Lean region bytes that it describes.
pub struct Export {
    manifest: Json,
    records: Vec<(String, String)>,
}

impl Export {
    /// The canonical manifest with flat filenames, used by the retained fixture.
    pub fn manifest(&self) -> String {
        self.render_manifest("")
    }

    pub fn records(&self) -> &[(String, String)] {
        &self.records
    }

    fn render_manifest(&self, record_prefix: &str) -> String {
        let mut output = String::new();
        self.manifest.print(&mut output, 0, record_prefix);
        output.push('\n');
        output
    }
}

/// The block between the region's markers, markers excluded: what the
/// `sed` recipe of `CentreRecord.lean` hashes.
pub fn block(region: &str) -> &str {
    let start = region.find('\n').map_or(0, |i| i + 1);
    let end = region.rfind("-- END").unwrap_or(region.len());
    &region[start..end]
}

/// The control bytes of the anchor at `boundary` in `bytes` and their
/// offset, after checking them against the admitted controls.
fn centre_bytes<'b>(
    bytes: &'b [u8],
    reference: &BernsteinReference,
    control: AnchorControl,
    boundary: usize,
) -> (usize, &'b [u8]) {
    let rows = reference.support().frequencies().len();
    let cells = reference.cells();
    assert_eq!(
        BERNSTEIN_DEGREE * control.cell + control.control,
        BERNSTEIN_DEGREE * boundary
    );
    assert!(control.control == 0 || (control.control == BERNSTEIN_DEGREE && boundary == cells));
    let width = rows * CONTROL_BYTES;
    let offset = bytes.len() - DIGEST_BYTES - (BERNSTEIN_DEGREE * (cells - boundary) + 1) * width;
    let slice = &bytes[offset..offset + width];
    let controls = &reference.cell_controls(control.cell).unwrap()
        [control.control * rows..(control.control + 1) * rows];
    let packed: Vec<u8> = controls
        .iter()
        .flat_map(|m| m.iter().flat_map(|x| x.to_le_bytes()))
        .collect();
    assert_eq!(slice, packed, "anchor {boundary}: record bytes");
    (offset, slice)
}

/// The anchor centre is the nonzero rows `(l, 2 m_l 2^e/d)` of the control.
fn assert_centre_rows(decay: &ReferenceDecay, control: AnchorControl, boundary: usize) {
    let reference = decay.reference();
    let rows = reference.support().frequencies().len();
    let scale = reference.scale();
    let unit = {
        let two_e = BigRational::from_integer(2.into()).pow(scale.exponent());
        two_e * BigRational::new(2.into(), scale.denominator().get().into())
    };
    let controls = &reference.cell_controls(control.cell).unwrap()
        [control.control * rows..(control.control + 1) * rows];
    let mut expected: Vec<([i64; 3], [BigRational; 3])> = reference
        .support()
        .frequencies()
        .iter()
        .zip(controls)
        .filter(|(_, m)| **m != [0; 3])
        .map(|(l, m)| (*l, m.map(|x| BigRational::from_integer(x.into()) * &unit)))
        .collect();
    let centre = decay.centre(boundary).unwrap();
    let mut found: Vec<([i64; 3], [BigRational; 3])> = centre
        .rows()
        .iter()
        .map(|row| {
            let v = row
                .velocity
                .map(|x| BigRational::new(x.numerator().into(), x.denominator().into()));
            (row.frequency, v)
        })
        .collect();
    expected.sort_by_key(|row| row.0);
    found.sort_by_key(|row| row.0);
    assert_eq!(found, expected, "anchor {boundary}: centre rows");
}

fn norm(norm: &AnchorNorm) -> String {
    match norm {
        AnchorNorm::Centre => {
            "Centre: H*_a is the centre's outward H_0 upper rounded up to 2^-32".to_owned()
        }
        AnchorNorm::Fixed(h) => format!("Fixed({h}): one H* for every anchor"),
    }
}

/// The export of a certified decay. `bytes` is the Bernstein record file,
/// `anchors` the anchors `certificate` was sealed from, in order. Panics on
/// any mismatch between the record, the decay and the certificate.
pub fn export(
    bytes: &[u8],
    problem: &TerminalProblem3,
    decay: &ReferenceDecay,
    anchors: &[DecayAnchor],
    certificate: &ReferenceDecayCertificate,
) -> Export {
    let reference = decay.reference();
    let trailer: [u8; 32] = bytes[bytes.len() - DIGEST_BYTES..].try_into().unwrap();
    assert_eq!(&trailer, reference.digest());
    assert_eq!(certificate.digest(), reference.digest());
    assert_eq!(problem.id(), certificate.problem());
    assert_eq!(certificate.anchors().len(), anchors.len());
    let mut boundary_counts = HashMap::<_, usize>::new();
    for certified in certificate.anchors() {
        *boundary_counts.entry(certified.boundary()).or_default() += 1;
    }
    let scale = reference.scale();
    let rows = reference.support().frequencies().len();
    let width = reference.width();
    let mut records = Vec::new();
    let mut entries = Vec::new();
    for (anchor, certified) in anchors.iter().zip(certificate.anchors()) {
        let j = certified.boundary();
        let cells = certified.cells();
        assert_eq!(j, anchor.boundary);
        assert_eq!(cells, anchor.cells);
        assert_eq!(certified.level(), &anchor.level);
        let control = decay.anchor_control(j).unwrap();
        let (offset, slice) = centre_bytes(bytes, reference, control, j);
        assert_centre_rows(decay, control, j);
        let centre = decay.centre(j).unwrap();
        let h_star = decay.h_star(&centre).unwrap();
        assert_eq!(&h_star, certified.h_star());
        let transfer = decay.transfer(j, cells.clone()).unwrap();
        assert_eq!(&transfer, certified.transfer());
        let two = BigRational::from_integer(2.into());
        assert_eq!(
            big(certified.floor()),
            big(certified.level()) - big(certified.transfer()) / &two
        );
        // The admitted ranges tile the reference in order and have distinct starts.
        let (file, prefix) = if boundary_counts[&j] > 1 {
            let (start, end) = (cells.start, cells.end);
            (
                format!("anchor-{j}-{start}-{end}.lean"),
                format!("anchor{j}_{start}_{end}"),
            )
        } else {
            (format!("anchor-{j}.lean"), format!("anchor{j}"))
        };
        let region = lean_coercivity_region(
            &prefix,
            problem,
            &centre,
            decay.cutoff(),
            &anchor.level,
            &h_star,
            [&anchor.cosine, &anchor.sine],
        )
        .unwrap();
        let coercivity = certified.coercivity();
        let t = |cell: usize| big(width) * BigRational::from_integer(cell.into());
        entries.push(Json::Obj(vec![
            ("boundary", n(j)),
            ("prefix", s(prefix)),
            ("cells", Json::Arr(vec![n(cells.start), n(cells.end)])),
            (
                "times",
                Json::Arr(vec![
                    s(t(cells.start).to_string()),
                    s(t(cells.end).to_string()),
                ]),
            ),
            ("anchor_time", s(t(j).to_string())),
            (
                "centre",
                Json::Obj(vec![
                    ("global_control", n(BERNSTEIN_DEGREE * j)),
                    ("cell", n(control.cell)),
                    ("control", n(control.control)),
                    ("record_offset", n(offset)),
                    ("record_bytes", n(slice.len())),
                    ("controls_sha256", s(hex(&sha256(slice)))),
                    ("rows", n(centre.rows().len())),
                ]),
            ),
            ("level", q(certified.level())),
            ("h_star", q(certified.h_star())),
            ("tail", q(coercivity.tail())),
            ("transfer", q(certified.transfer())),
            ("floor", q(certified.floor())),
            ("sector_dimension", n(coercivity.sector_dimension())),
            ("high_columns", n(coercivity.high_columns())),
            (
                "record",
                Json::Obj(vec![
                    ("file", Json::RecordFile(file.clone())),
                    ("bytes", n(region.len())),
                    ("lines", n(region.lines().count())),
                    ("sha256", s(hex(&sha256(region.as_bytes())))),
                    ("block_sha256", s(hex(&sha256(block(&region).as_bytes())))),
                ]),
            ),
        ]));
        records.push((file, region));
    }
    let prefix_description = if boundary_counts.len() < anchors.len() {
        "prefix given in each anchor entry"
    } else {
        "prefix anchor<j>"
    };
    let manifest = Json::Obj(vec![
        ("schema", s(SCHEMA)),
        (
            "what",
            s(format!(
                "Per anchor of a ReferenceDecayCertificate, the Lean SparseData record of its \
               coercivity certificate (lean_coercivity_region, {prefix_description}) and the \
               transfer bound that carries its level over its cells.",
            )),
        ),
        (
            "bernstein",
            Json::Obj(vec![
                ("record_digest", s(hex(reference.digest()))),
                ("file_sha256", s(hex(&sha256(bytes)))),
                ("file_bytes", n(bytes.len())),
                ("support_radius", n(reference.support().radius())),
                ("rows", n(rows)),
                ("cells", n(reference.cells())),
                ("width", q(width)),
                ("horizon", q(reference.horizon())),
                (
                    "scale",
                    Json::Obj(vec![
                        ("exponent", n(scale.exponent())),
                        ("denominator", n(scale.denominator())),
                    ]),
                ),
            ]),
        ),
        (
            "decay",
            Json::Obj(vec![
                ("digest", s(hex(certificate.digest()))),
                ("horizon", q(certificate.horizon())),
                ("cutoff", q(certificate.cutoff())),
                ("rate", q(certificate.rate())),
                ("norm", s(norm(decay.norm()))),
                ("least_floor", q(certificate.least_level())),
                ("anchors", n(anchors.len())),
            ]),
        ),
        (
            "translation",
            Json::Obj(vec![
                (
                    "conclusion",
                    s(
                        "for t in [times[0], times[1]] and every real solenoidal mean-zero module \
                       w in H^1: Q_(v(t))(w) >= (level - transfer/2) ||w||_2^2 = floor ||w||_2^2",
                    ),
                ),
                (
                    "anchor",
                    s(
                        "Q_(v(anchor_time))(w) >= level ||w||_2^2: the record, at the centre rows \
                       (l, 2 m_l 2^e/d) of the nonzero controls m_l of global control 6 boundary",
                    ),
                ),
                (
                    "perturbation",
                    s(
                        "|Q_v(w) - Q_z(w)| <= (H_0(v - z)/2) ||w||_2^2, H_0(u) = sum_l q_l |u_l|_2 \
                       over the sine rows u_l sin(kappa_l x), q_l = (pi/D) |n_l|",
                    ),
                ),
                (
                    "transfer",
                    s(
                        "transfer >= 2 (2^e/d) max_(c in cells, i in 0..=6) sum_l q_l \
                       |m_(l, 6 c + i) - m_(l, 6 boundary)|_2 >= sup_(t in times) \
                       H_0(v(t) - v(anchor_time)), by convexity of the Bernstein basis; \
                       computed outward with q_l <= (pi_hi/D) sqrt_up(|n_l|^2)",
                    ),
                ),
                (
                    "h_star",
                    s(
                        "H*_a >= H_0(v(anchor_time)) enters only the anchor record: tail = \
                       nu L_e^2 - H*_a/2 > level and the Lean gate pi_hi/D sum s u <= H*_a; \
                       not the transfer",
                    ),
                ),
                ("checked", s("level >= rate and floor >= rate, exactly")),
            ]),
        ),
        ("anchors", Json::Arr(entries)),
    ]);
    Export { manifest, records }
}
