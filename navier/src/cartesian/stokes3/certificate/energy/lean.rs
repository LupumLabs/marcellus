//! The Lean record of a coercivity certificate, replayed by
//! `proofs/Navier/Stokes3Analytic/SchurSparse.lean`.
//!
//! [`lean_coercivity_region`] writes the `SparseData` of a passing
//! certificate under a prefix `<p>`, in this order, in a module without
//! Mathlib (`DatumRecord.lean`, `CentreRecord.lean`), every definition
//! computable (the kernel evaluates them, and so does the compiled checker
//! `schurcheck`) and followed by one empty line:
//!
//! ```text
//! def <p>Rows<k> : List (Z3 × Q3)           -- (l, v), sorted by l, 32 per chunk
//! def <p>Rows : List (Z3 × Q3)              -- the balanced ++ tree of the chunks
//! def <p>Roots<k>, <p>Roots                 -- upper roots of |n(l)|^2 and |v|^2, row order
//! def <p>Reps<k>, <p>Reps                   -- the low pairs, in coordinate order
//! def <p>Cosine<k> : List (Int × List Int)  -- witness rows (E_i, c_i), 32 per chunk
//! def <p>Cosine : List (Int × List Int)     -- the balanced ++ tree of the chunks
//! def <p>Sine<k>, <p>Sine                   -- the same for the sine sector
//! def <p>Data : SparseData where ...        -- D, c, nu, alpha, H*, d, L_e, F_hi, F_lo, box, lists
//! ```
//!
//! Integers are decimal, rationals `n` or `n / d` reduced, triples
//! `(a, b, c)`, list items separated by `, `. Lists open with `[` at the end
//! of the definition line; items are indented by two spaces and filled
//! greedily to 90 characters, a continuation of one item by four. Every list
//! is cut into chunks of [`LEAN_CHUNK_ROWS`] items joined by a balanced `++`
//! tree (a list of at most one chunk is its chunk, an empty one `[]`), since
//! long literals exhaust the elaborator. A witness row `i` is
//! `(E_i, [c_i0, ..., c_ii])` with `C_ik = c_ik 2^E_i` exactly: `E_i` is the
//! least exponent of the odd mantissas of the row's nonzero dyadics, `0` for
//! a zero row. A tree of `k` names splits after `k / 2`, inner `++`
//! parenthesised, the top one not; the tree definitions break after `:=`.
//!
//! The rows carry no phases: in the translated frame of [`EnergyCentre`] every
//! row is `v sin(kappa x)`, and the identification with the phased datum is
//! translation invariance of the form, not part of the record. They are
//! sorted lexicographically by `l`, the order in which the Lean replay merges
//! the four translates `±r ± l` of every low pair `r` without sorting; the
//! field is the same in any order. No column, incidence or matrix is emitted:
//! the replay derives the high columns, the row incidences of every entry and
//! the cross factor from the rows. The roots are `sqrt_upper` at the least of
//! [`LEAN_ROOT_BITS`], twice, four and eight times it at which the Lean gate
//! `pi_hi / D sum s u <= H*` holds; a zero dimensional sector is `[]`.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::Dyadic;
use super::super::pressure::pinned_pi_upper;
use super::super::problem::TerminalProblem3;
use super::basis::{EnergyCutoff, WaveScale, dot};
use super::schur::{SchurWitness, triangle};
use super::{CentreRow, EnergyCentre, check_energy_coercivity};
use std::cmp::Ordering;
use std::fmt::Write;

/// Items per chunk definition.
const LEAN_CHUNK_ROWS: usize = 32;
/// Line width of the record.
const LEAN_WIDTH: usize = 90;
/// Least binary precision of the emitted upper roots.
pub const LEAN_ROOT_BITS: u32 = 20;

/// Refuses a prefix outside `[A-Za-z][A-Za-z0-9_]*` (`LeanIdentifier`).
fn identifier(p: &str) -> Result<(), CertificateRefusal> {
    let mut chars = p.chars();
    let head = chars.next().is_some_and(|c| c.is_ascii_alphabetic());
    if head && chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        Ok(())
    } else {
        Err(CertificateRefusal::LeanIdentifier)
    }
}

/// The Lean rational `n` or `n / d`.
fn rational(value: &CertificateRational) -> String {
    value.to_string().replace('/', " / ")
}

fn triple(t: [i64; 3]) -> String {
    format!("({}, {}, {})", t[0], t[1], t[2])
}

/// `head` and `items` filled greedily into lines of [`LEAN_WIDTH`]: the
/// first line at `indent` spaces, continuations at `indent + 2`; an item
/// longer than a line is broken at its spaces, its continuations at
/// `indent + 4`, and a word longer than a line stands alone. `close` follows
/// the last item.
fn fill(out: &mut String, head: &str, items: &[String], indent: usize, close: &str) {
    let mut line = format!("{}{head}", " ".repeat(indent));
    let mut empty = true;
    for (n, item) in items.iter().enumerate() {
        let tail = if n + 1 == items.len() { close } else { "," };
        let piece = format!("{item}{tail}");
        let extra = usize::from(!empty);
        if !empty && line.chars().count() + extra + piece.chars().count() > LEAN_WIDTH {
            out.push_str(&line);
            out.push('\n');
            line = " ".repeat(indent + 2);
            empty = true;
        }
        if line.chars().count() + piece.chars().count() > LEAN_WIDTH {
            for word in piece.split(' ') {
                if !empty && line.chars().count() + 1 + word.chars().count() > LEAN_WIDTH {
                    out.push_str(&line);
                    out.push('\n');
                    line = " ".repeat(indent + 4);
                    empty = true;
                }
                if !empty {
                    line.push(' ');
                }
                line.push_str(word);
                empty = false;
            }
            continue;
        }
        if !empty {
            line.push(' ');
        }
        line.push_str(&piece);
        empty = false;
    }
    out.push_str(&line);
    out.push('\n');
}

/// `def <name> : <ty> := [` and the filled items, closed by `]`.
fn list(out: &mut String, name: &str, ty: &str, items: &[String]) {
    let _ = writeln!(out, "def {name} : {ty} := [");
    if items.is_empty() {
        out.pop();
        out.push_str("]\n\n");
        return;
    }
    fill(out, "", items, 2, "]");
    out.push('\n');
}

/// `<name><k>` chunks of [`LEAN_CHUNK_ROWS`] items and their tree `<name>`.
fn chunked(out: &mut String, name: &str, ty: &str, items: &[String]) {
    let mut names = Vec::new();
    for (k, chunk) in items.chunks(LEAN_CHUNK_ROWS).enumerate() {
        let part = format!("{name}{k}");
        list(out, &part, ty, chunk);
        names.push(part);
    }
    let _ = writeln!(out, "def {name} : {ty} :=");
    wrap(out, &tree(&names, true));
    out.push('\n');
}

/// `text` broken at spaces into lines of at most [`LEAN_WIDTH`]: the first at
/// two spaces, continuations at four.
fn wrap(out: &mut String, text: &str) {
    let mut line = "  ".to_owned();
    let mut empty = true;
    for word in text.split(' ') {
        if !empty && line.chars().count() + 1 + word.chars().count() > LEAN_WIDTH {
            out.push_str(&line);
            out.push('\n');
            line = "    ".to_owned();
            empty = true;
        }
        if !empty {
            line.push(' ');
        }
        line.push_str(word);
        empty = false;
    }
    out.push_str(&line);
    out.push('\n');
}

/// The balanced `++` tree of `names`; `[]` for none.
fn tree(names: &[String], top: bool) -> String {
    if names.is_empty() {
        return "[]".to_owned();
    }
    if names.len() == 1 {
        return names[0].clone();
    }
    let mid = names.len() / 2;
    let inner = format!(
        "{} ++ {}",
        tree(&names[..mid], false),
        tree(&names[mid..], false)
    );
    if top { inner } else { format!("({inner})") }
}

/// `(E, [c_0, ..., c_i])` of witness row `i`, exact, then `close`.
fn witness_row(lower: &[Dyadic], i: usize, close: &str) -> Result<String, CertificateRefusal> {
    let entries = &lower[triangle(i, 0)..=triangle(i, i)];
    // Odd mantissas: `m 2^e` with `m` odd, or zero.
    let odd: Vec<(i128, i32)> = entries
        .iter()
        .map(|x| {
            let m = x.mantissa();
            if m == 0 {
                (0, 0)
            } else {
                let shift = m.trailing_zeros();
                (m >> shift, x.exponent() + shift as i32)
            }
        })
        .collect();
    let row = odd
        .iter()
        .filter(|(m, _)| *m != 0)
        .map(|(_, e)| *e)
        .min()
        .unwrap_or(0);
    let mut items = Vec::with_capacity(odd.len());
    for (m, e) in odd {
        let value = if m == 0 {
            CertificateRational::zero()
        } else {
            let shift = e - row;
            CertificateRational::from_dyadic(m < 0, m.unsigned_abs(), shift)?
        };
        items.push(value.to_string());
    }
    let mut out = String::new();
    fill(
        &mut out,
        &format!("({row}, ["),
        &items,
        2,
        &format!("]){close}"),
    );
    Ok(out)
}

/// The witness chunks `<p><Sector><k>` and their tree `<p><Sector>`.
fn witness(
    out: &mut String,
    p: &str,
    sector: &str,
    w: &SchurWitness,
) -> Result<(), CertificateRefusal> {
    let n = w.dimension();
    let mut names = Vec::new();
    for (k, start) in (0..n).step_by(LEAN_CHUNK_ROWS).enumerate() {
        let name = format!("{p}{sector}{k}");
        let _ = writeln!(out, "def {name} : List (Int × List Int) := [");
        let end = (start + LEAN_CHUNK_ROWS).min(n);
        for i in start..end {
            let close = if i + 1 == end { "]" } else { "," };
            out.push_str(&witness_row(w.lower(), i, close)?);
        }
        out.push('\n');
        names.push(name);
    }
    let _ = writeln!(out, "def {p}{sector} : List (Int × List Int) :=");
    wrap(out, &tree(&names, true));
    out.push('\n');
    Ok(())
}

/// The upper roots `(s, u)` of `|n(l)|^2` and `|v|^2` per row, in the order
/// given, at the least of [`LEAN_ROOT_BITS`], twice, four and eight times it
/// for which the Lean gate `pi_hi / D sum s u <= H*` holds; `EnergyCentreNorm`
/// when none does.
fn roots(
    rows: &[&CentreRow],
    scale: &WaveScale,
    denominator: i64,
    h_star: &CertificateRational,
) -> Result<Vec<String>, CertificateRefusal> {
    let mut squares = Vec::with_capacity(rows.len());
    for row in rows {
        let n = scale.wave(row.frequency)?;
        let mut speed = CertificateRational::zero();
        for x in row.velocity {
            speed = speed.add(&CertificateRational::exact(x).square()?)?;
        }
        squares.push((CertificateRational::integer(dot(n, n)?), speed));
    }
    let bound = h_star.multiply(&CertificateRational::integer(denominator))?;
    for bits in [1, 2, 4, 8].map(|k| k * LEAN_ROOT_BITS) {
        let mut sum = CertificateRational::zero();
        let mut items = Vec::with_capacity(squares.len());
        for (wave, speed) in &squares {
            let (s, u) = (wave.sqrt_upper(bits)?, speed.sqrt_upper(bits)?);
            sum = sum.add(&s.multiply(&u)?)?;
            items.push(format!("({}, {})", rational(&s), rational(&u)));
        }
        if pinned_pi_upper().multiply(&sum)?.compare(&bound)? != Ordering::Greater {
            return Ok(items);
        }
    }
    Err(CertificateRefusal::EnergyCentreNorm)
}

/// The geometry `SchurReplay.lean` fixes: periods `(2, 3, 5)` and the lattice
/// spanned by `(1, 1, 1)`, `(1, -1, 2)`, `(2, 1, -1)`; otherwise `LeanFixture`.
fn fixture(problem: &TerminalProblem3) -> Result<(), CertificateRefusal> {
    let lengths =
        problem.lengths().iter().zip([2, 3, 5]).all(|(length, n)| {
            CertificateRational::exact(*length) == CertificateRational::integer(n)
        });
    let frequencies = problem
        .modes()
        .iter()
        .zip([[1, 1, 1], [1, -1, 2], [2, 1, -1]])
        .all(|(mode, k)| mode.sine().frequency() == k);
    if lengths && frequencies {
        Ok(())
    } else {
        Err(CertificateRefusal::LeanFixture)
    }
}

/// `floor(sqrt(value))`.
fn isqrt(value: i64) -> i64 {
    let mut root = 0_i64;
    let mut bit = 1_i64 << 31;
    while bit != 0 {
        let candidate = root | bit;
        if candidate.checked_mul(candidate).is_some_and(|s| s <= value) {
            root = candidate;
        }
        bit >>= 1;
    }
    root
}

/// The Lean record region of the certificate of `centre` at `cutoff`,
/// `level` and `h_star` with the cosine and sine witnesses, under the
/// prefix `<p>`: `-- BEGIN <P> ENERGY RECORD`, the definitions of the module
/// grammar, `-- END <P> ENERGY RECORD`. Refuses a prefix outside
/// `[A-Za-z][A-Za-z0-9_]*` (`LeanIdentifier`), a problem off the fixture
/// torus or lattice (`LeanFixture`), then whatever
/// [`check_energy_coercivity`] refuses, so only a passing certificate is
/// written, then `EnergyCentreNorm` when no tried root precision meets the
/// Lean `H_0` gate; overflow is `Capacity`.
pub fn lean_coercivity_region(
    p: &str,
    problem: &TerminalProblem3,
    centre: &EnergyCentre,
    cutoff: &EnergyCutoff,
    level: &CertificateRational,
    h_star: &CertificateRational,
    [cosine, sine]: [&SchurWitness; 2],
) -> Result<String, CertificateRefusal> {
    identifier(p)?;
    fixture(problem)?;
    let certificate =
        check_energy_coercivity(problem, centre, cutoff, level, h_star, cosine, sine)?;
    let scale = cutoff.scale();
    let mut out = String::new();
    let mut sorted: Vec<&CentreRow> = centre.rows().iter().collect();
    sorted.sort_by_key(|row| row.frequency);
    let rows: Vec<String> = sorted
        .iter()
        .map(|row| {
            let v = row
                .velocity
                .map(|x| rational(&CertificateRational::exact(x)));
            format!(
                "({}, ({}, {}, {}))",
                triple(row.frequency),
                v[0],
                v[1],
                v[2]
            )
        })
        .collect();
    chunked(&mut out, &format!("{p}Rows"), "List (Z3 × Q3)", &rows);
    let roots = roots(
        &sorted,
        scale,
        cutoff.wave_denominator(),
        certificate.h_star(),
    )?;
    chunked(&mut out, &format!("{p}Roots"), "List (Rat × Rat)", &roots);
    let reps: Vec<String> = cutoff
        .pairs()
        .iter()
        .map(|b| triple(b.frequency()))
        .collect();
    chunked(&mut out, &format!("{p}Reps"), "List Z3", &reps);
    witness(&mut out, p, "Cosine", cosine)?;
    witness(&mut out, p, "Sine", sine)?;
    let factors = scale.factors();
    let radius = isqrt(cutoff.high_bound());
    let boxed = factors.map(|c| radius / c);
    let fields = [
        ("D", cutoff.wave_denominator().to_string()),
        ("c", triple(factors)),
        (
            "ν",
            rational(&CertificateRational::exact(problem.viscosity())),
        ),
        ("α", rational(certificate.level())),
        ("Hs", rational(certificate.h_star())),
        ("d", rational(certificate.tail())),
        ("N", rational(certificate.cutoff())),
        ("Fhi", cutoff.low_bound().to_string()),
        ("Flo", cutoff.high_bound().to_string()),
        ("box", triple(boxed)),
        ("rows", format!("{p}Rows")),
        ("roots", format!("{p}Roots")),
        ("reps", format!("{p}Reps")),
        ("cosine", format!("{p}Cosine")),
        ("sine", format!("{p}Sine")),
    ];
    let _ = writeln!(out, "def {p}Data : SparseData where");
    for (field, value) in fields {
        let _ = writeln!(out, "  {field} := {value}");
    }
    let title = p.to_uppercase();
    Ok(format!(
        "-- BEGIN {title} ENERGY RECORD\n{out}-- END {title} ENERGY RECORD\n"
    ))
}

#[cfg(test)]
mod tests {
    use super::super::super::tests::{doubled_problem, problem};
    use super::super::CentreRow;
    use super::*;
    use crate::cartesian::{ExactRational3, RationalTurn3};

    fn q(n: i128, d: u128) -> CertificateRational {
        CertificateRational::new(n, d).unwrap()
    }

    /// A centre without rows at cutoff 1 has no low pair: empty sectors.
    #[test]
    fn empty_sectors_are_empty_lists() {
        let problem = problem();
        let centre = EnergyCentre::new(&problem, vec![]).unwrap();
        let cutoff = EnergyCutoff::new(&problem, &q(1, 1)).unwrap();
        assert_eq!(cutoff.sector_dimension(), 0);
        let empty = SchurWitness::new(0, vec![]);
        let region = lean_coercivity_region(
            "empty",
            &problem,
            &centre,
            &cutoff,
            &q(1, 100),
            &q(0, 1),
            [&empty, &empty],
        )
        .unwrap();
        assert!(region.contains("def emptyCosine : List (Int × List Int) :=\n  []\n"));
        assert!(region.contains("def emptyReps : List Z3 :=\n  []\n"));
        assert!(region.contains("def emptyData : SparseData where\n"));
    }

    /// The replay fixes the fixture geometry; doubled periods are refused.
    #[test]
    fn other_tori_are_refused() {
        let problem = doubled_problem();
        let centre = EnergyCentre::new(&problem, vec![]).unwrap();
        let cutoff = EnergyCutoff::new(&problem, &q(1, 1)).unwrap();
        let empty = SchurWitness::new(cutoff.sector_dimension(), vec![]);
        let region = lean_coercivity_region(
            "doubled",
            &problem,
            &centre,
            &cutoff,
            &q(1, 100),
            &q(0, 1),
            [&empty, &empty],
        );
        assert_eq!(region, Err(CertificateRefusal::LeanFixture));
    }

    /// `H*` a hair above `H_0` needs roots finer than 20 bits.
    #[test]
    fn tight_norm_raises_the_root_precision() {
        let problem = problem();
        let row = CentreRow {
            frequency: [1, 1, 1],
            velocity: [(1, 1000), (-3, 1000), (1, 400)]
                .map(|(n, d)| ExactRational3::new(n, d).unwrap()),
            phase: RationalTurn3::new(1, 7).unwrap(),
        };
        let centre = EnergyCentre::new(&problem, vec![row]).unwrap();
        let cutoff = EnergyCutoff::new(&problem, &q(4, 1)).unwrap();
        let zero = SchurWitness::new(2, vec![Dyadic::ZERO; 3]);
        let region = |h_star: &CertificateRational| {
            lean_coercivity_region(
                "tight",
                &problem,
                &centre,
                &cutoff,
                &q(1, 100),
                h_star,
                [&zero, &zero],
            )
        };
        let tight = region(&q(16_041_275_486, 1_000_000_000_000)).unwrap();
        let loose = region(&q(1, 10)).unwrap();
        let roots = |r: &str| {
            r.lines()
                .find(|l| l.starts_with("  (19"))
                .unwrap()
                .to_owned()
        };
        assert_ne!(roots(&tight), roots(&loose));
        assert!(roots(&loose).starts_with("  (19, "));
    }

    fn items(n: usize, width: usize) -> Vec<String> {
        (0..n).map(|k| format!("{k:0width$}")).collect()
    }

    #[test]
    fn fill_keeps_lines_within_the_width() {
        let mut out = String::new();
        fill(&mut out, "", &items(40, 7), 2, "]");
        for line in out.lines() {
            assert!(line.chars().count() <= LEAN_WIDTH, "{line}");
        }
        assert!(out.ends_with("0000039]\n"));
        let mut long = String::new();
        fill(&mut long, "", &items(2, 120), 2, "]");
        assert_eq!(long.lines().count(), 2);
        let words: Vec<String> = vec![["123456789"; 12].join(" ")];
        let mut broken = String::new();
        fill(&mut broken, "", &words, 2, "]");
        assert_eq!(broken.lines().count(), 2);
        assert!(
            broken
                .lines()
                .all(|line| line.chars().count() <= LEAN_WIDTH)
        );
        assert!(broken.lines().nth(1).unwrap().starts_with("      1"));
    }

    #[test]
    fn chunks_hold_at_most_32_items() {
        let mut out = String::new();
        chunked(&mut out, "x", "List Nat", &items(65, 1));
        assert!(out.contains("def x2 : List Nat := [\n  64]\n"));
        assert!(out.contains("def x : List Nat :=\n  x0 ++ (x1 ++ x2)\n"));
        let names: Vec<String> = (0..16).map(|k| format!("centreRoots{k}")).collect();
        let mut long = String::new();
        wrap(&mut long, &tree(&names, true));
        assert!(long.lines().count() > 1);
        assert!(long.lines().all(|line| line.chars().count() <= LEAN_WIDTH));
        let mut one = String::new();
        chunked(&mut one, "y", "List Nat", &items(3, 1));
        assert!(one.ends_with("def y : List Nat :=\n  y0\n\n"));
    }

    #[test]
    fn trees_are_balanced() {
        let names: Vec<String> = (0..5).map(|k| format!("c{k}")).collect();
        assert_eq!(tree(&names, true), "(c0 ++ c1) ++ (c2 ++ (c3 ++ c4))");
        assert_eq!(tree(&names[..1], true), "c0");
        assert_eq!(tree(&[], true), "[]");
    }

    #[test]
    fn prefixes_are_identifiers() {
        assert_eq!(identifier("datum"), Ok(()));
        assert_eq!(identifier("1x"), Err(CertificateRefusal::LeanIdentifier));
        assert_eq!(identifier(""), Err(CertificateRefusal::LeanIdentifier));
    }
}
