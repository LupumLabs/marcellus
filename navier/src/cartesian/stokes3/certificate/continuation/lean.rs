//! The Lean record of a [`ContinuationChain`], replayed by
//! `proofs/Navier/Stokes3Analytic/Replay.lean`.
//!
//! For a prefix `<p>`, [`ContinuationChain::lean_record`] writes one `Row`
//!
//! ```text
//! ⟨h_n, h_d, V_n, V_d, D_n, D_d, eps_n, eps_d, r0_n, r0_d, b_n, b_d, r1_n, r1_d,
//!  alpha_n, alpha_d, E_n, E_d, C_n, C_d, n⟩
//! ```
//!
//! per record in order, on one line: the retained width, velocity,
//! derivative, residual, incoming, barrier, outgoing, rate, exponential and
//! convection factor (`1, 1` for the unit factor) as reduced decimal
//! numerator and positive denominator, then the Taylor order, fields
//! separated by `, `. Rows come in chunks of [`LEAN_CHUNK_ROWS`]:
//! `noncomputable def <p>c<k> : List Row := [`, the rows indented by two
//! spaces and joined by `,` and a newline, `]` right after the last `⟩`, one
//! empty line after each definition. Last comes
//! `noncomputable def <p>Record : List Row := ` and the balanced tree of the
//! chunk names: a list of `k` names splits after `k / 2`, every inner `++` is
//! parenthesised, the top one is not. This is the block between the markers
//! of `N4Record.lean`, markers excluded.
//!
//! Lean's `verifyRow` reads each pair as `n/d` in `ℚ` and replays
//! [`check_continuation_substep`](super::check_continuation_substep) on these
//! numerals by integer cross-multiplication; `chunkOk` and `junction` replay
//! the handoffs. The partition times, the problem binding, the convection
//! bindings and the restart checks of [`ContinuationChain::new`] stay outside
//! the record; [`ContinuationChain::lean_statements`] adds only the ceiling
//! `V_i + b_i <= K0`, the length, the duration and the terminal radius.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::{ContinuationChain, at_most};
use std::fmt::Write;

/// Rows per chunk definition.
const LEAN_CHUNK_ROWS: usize = 32;

/// Reduced decimal numerator and denominator of a nonnegative value.
fn pair(value: &CertificateRational) -> (String, String) {
    debug_assert!(!value.is_negative(), "Lean rows hold naturals");
    let text = value.to_string();
    let magnitude = text.trim_start_matches('-');
    match magnitude.split_once('/') {
        Some((numerator, denominator)) => (numerator.to_owned(), denominator.to_owned()),
        None => (magnitude.to_owned(), "1".to_owned()),
    }
}

/// The Lean pair literal `(n, d)`.
fn tuple(value: &CertificateRational) -> String {
    let (numerator, denominator) = pair(value);
    format!("({numerator}, {denominator})")
}

/// The real literal `n / d`, or `n` for an integer.
fn real(value: &CertificateRational) -> String {
    match pair(value) {
        (numerator, denominator) if denominator == "1" => numerator,
        (numerator, denominator) => format!("{numerator} / {denominator}"),
    }
}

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

/// The balanced split of chunks `lo..hi`.
enum Tree {
    Leaf(usize),
    Node(Box<Tree>, Box<Tree>),
}

impl Tree {
    /// Precondition: `lo < hi`.
    fn new(lo: usize, hi: usize) -> Self {
        if hi - lo == 1 {
            return Self::Leaf(lo);
        }
        let mid = lo + (hi - lo) / 2;
        Self::Node(Box::new(Self::new(lo, mid)), Box::new(Self::new(mid, hi)))
    }

    fn span(&self) -> (usize, usize) {
        match self {
            Self::Leaf(k) => (*k, *k),
            Self::Node(left, right) => (left.span().0, right.span().1),
        }
    }

    /// `l ++ r`, parenthesised unless `top`.
    fn list(&self, p: &str, top: bool) -> String {
        match self {
            Self::Leaf(k) => format!("{p}c{k}"),
            Self::Node(left, right) => {
                let inner = format!("{} ++ {}", left.list(p, false), right.list(p, false));
                if top { inner } else { format!("({inner})") }
            }
        }
    }

    /// `p_junction` for the top node; otherwise its leaf children's indices,
    /// `_`-separated past ten chunks, or `<first>to<last>` without one.
    fn junction(&self, p: &str, top: bool, wide: bool) -> String {
        let Self::Node(left, right) = self else {
            return String::new();
        };
        if top {
            return format!("{p}_junction");
        }
        let leaves: Vec<String> = [left, right]
            .iter()
            .filter_map(|child| match child.as_ref() {
                Self::Leaf(k) => Some(k.to_string()),
                Self::Node(..) => None,
            })
            .collect();
        let label = if leaves.is_empty() {
            let (first, last) = self.span();
            format!("{first}to{last}")
        } else {
            leaves.join(if wide { "_" } else { "" })
        };
        format!("{p}_junction{label}")
    }

    /// Post-order junction theorems; the top one breaks after `by`.
    fn junctions(&self, p: &str, top: bool, wide: bool, out: &mut String) {
        let Self::Node(left, right) = self else {
            return;
        };
        left.junctions(p, false, wide, out);
        right.junctions(p, false, wide, out);
        let name = self.junction(p, top, wide);
        let statement = format!(
            "theorem {name} : junction {} {} = true := by",
            left.list(p, false),
            right.list(p, false)
        );
        let tail = if top { "\n  " } else { " " };
        let _ = writeln!(out, "{statement}{tail}decide +kernel");
    }

    /// `(chunkOk_append l r j)` with leaves `p c<k>_ok`.
    fn chunk_proof(&self, p: &str, wide: bool) -> String {
        match self {
            Self::Leaf(k) => format!("{p}c{k}_ok"),
            Self::Node(left, right) => format!(
                "(chunkOk_append {} {} {})",
                left.chunk_proof(p, wide),
                right.chunk_proof(p, wide),
                self.junction(p, false, wide)
            ),
        }
    }

    /// `(all_append_true l r)` with leaves `p c<k>_<suffix>`.
    fn all_proof(&self, p: &str, suffix: &str) -> String {
        match self {
            Self::Leaf(k) => format!("{p}c{k}_{suffix}"),
            Self::Node(left, right) => format!(
                "(all_append_true {} {})",
                left.all_proof(p, suffix),
                right.all_proof(p, suffix)
            ),
        }
    }
}

/// The block for preformatted rows; at least one row.
fn record_text(p: &str, rows: &[String]) -> String {
    let mut out = String::new();
    let chunks = rows.chunks(LEAN_CHUNK_ROWS);
    let count = chunks.len();
    for (k, chunk) in chunks.enumerate() {
        let body: Vec<String> = chunk.iter().map(|row| format!("  {row}")).collect();
        let _ = write!(
            out,
            "noncomputable def {p}c{k} : List Row := [\n{}]\n\n",
            body.join(",\n")
        );
    }
    let tree = Tree::new(0, count);
    let _ = writeln!(
        out,
        "noncomputable def {p}Record : List Row := {}",
        tree.list(p, true)
    );
    out
}

/// The companion statements for `count` chunks of `length` rows.
struct Statements<'a> {
    p: &'a str,
    title: String,
    count: usize,
    length: usize,
    nu: String,
    nu_real: String,
    ceiling: String,
    ceiling_real: String,
    unit: bool,
    duration: &'a CertificateRational,
    terminal: &'a CertificateRational,
}

impl Statements<'_> {
    fn text(&self) -> String {
        let Self {
            p, title, count, ..
        } = self;
        let tree = Tree::new(0, *count);
        let wide = *count > 10;
        let mut out = String::new();
        let chunks = || 0..*count;
        for k in chunks() {
            let _ = writeln!(
                out,
                "theorem {p}c{k}_ok : chunkOk {} {p}c{k} = true := by decide +kernel",
                self.nu
            );
        }
        out.push('\n');
        if *count > 1 {
            tree.junctions(p, true, wide, &mut out);
            out.push('\n');
        }
        let verified = match &tree {
            Tree::Leaf(_) => tree.chunk_proof(p, wide),
            Tree::Node(left, right) => format!(
                "(chunkOk_append {}\n      {}\n      {})",
                left.chunk_proof(p, wide),
                right.chunk_proof(p, wide),
                tree.junction(p, true, wide)
            ),
        };
        let _ = write!(
            out,
            "/-- The {title} record passes the chain check. -/\n\
             theorem {p}_verified : verifyChain {} {p}Record = true :=\n  \
             verifyChain_intro (by decide +kernel) (by decide +kernel)\n    {verified}\n\n",
            self.nu
        );
        let _ = writeln!(
            out,
            "theorem {p}_length : {p}Record.length = {} := by decide +kernel\n",
            self.length
        );
        for k in chunks() {
            let _ = writeln!(
                out,
                "theorem {p}c{k}_ceiling : {p}c{k}.all (Row.ceilingOk {}) = true := by \
                 decide +kernel",
                self.ceiling
            );
        }
        let ceiling = match &tree {
            Tree::Leaf(_) => tree.all_proof(p, "ceiling"),
            Tree::Node(left, right) => format!(
                "(all_append_true {}\n      {})",
                left.all_proof(p, "ceiling"),
                right.all_proof(p, "ceiling")
            ),
        };
        let _ = write!(
            out,
            "\n/-- The {title} ceiling `V_i + b_i ≤ {}`. -/\n\
             theorem {p}_ceiling : verifyCeiling {} {p}Record = true :=\n  \
             verifyCeiling_intro rfl\n    {ceiling}\n\n",
            self.ceiling_real, self.ceiling
        );
        if self.unit {
            for k in chunks() {
                let _ = writeln!(
                    out,
                    "theorem {p}c{k}_unit : {p}c{k}.all Row.unitC = true := by decide +kernel"
                );
            }
            let unit = match &tree {
                Tree::Leaf(_) => tree.all_proof(p, "unit"),
                Tree::Node(left, right) => format!(
                    "all_append_true {}\n    {}",
                    left.all_proof(p, "unit"),
                    right.all_proof(p, "unit")
                ),
            };
            let _ = write!(
                out,
                "\ntheorem {p}_unit : {p}Record.all Row.unitC = true :=\n  {unit}\n\n"
            );
        }
        let _ = writeln!(
            out,
            "theorem {p}_viscosity : qval {} = {} := by norm_num [qval]\n",
            self.nu, self.nu_real
        );
        let (_, denominator) = pair(self.duration);
        // A reduced positive denominator renders without leading zeros, so
        // `d - 1` is the decimal predecessor.
        let predecessor = denominator
            .parse::<u128>()
            .map_or_else(|_| format!("({denominator} - 1)"), |d| (d - 1).to_string());
        let _ = write!(
            out,
            "theorem {p}_duration : qval (duration {p}Record) = {} := by\n  \
             have pos : 0 < (duration {p}Record).2 := Nat.le_of_ble_eq_true (by decide +kernel)\n  \
             rw [qeq_sound (b := {}) pos (Nat.succ_pos {predecessor}) (by decide +kernel)]\n  \
             norm_num [qval]\n\n",
            real(self.duration),
            tuple(self.duration)
        );
        let _ = write!(
            out,
            "/-- The terminal radius is the last outgoing radius. -/\n\
             theorem {p}_terminal : ((terminal {p}Record : ℚ) : ℝ) =\n    {} := by\n  \
             have last : {p}Record.getLast?.map Row.r1 =\n      some {} := by decide +kernel\n  \
             unfold terminal\n  rw [last]\n  norm_num [qval]\n",
            real(self.terminal),
            tuple(self.terminal)
        );
        out
    }
}

impl ContinuationChain {
    /// The Lean record block of this chain under the prefix `<p>`: chunks
    /// `<p>c<k>`, then `<p>Record`, in the module grammar; the text that
    /// `N4Record.lean` pins by SHA256 between its markers for `n4`.
    /// Refuses a prefix outside `[A-Za-z][A-Za-z0-9_]*` (`LeanIdentifier`).
    pub fn lean_record(&self, p: &str) -> Result<String, CertificateRefusal> {
        identifier(p)?;
        let rows: Vec<String> = self
            .records
            .iter()
            .map(|record| {
                let o = &record.operands;
                let mut fields = Vec::with_capacity(21);
                for value in [
                    &o.width,
                    &o.velocity,
                    &o.derivative,
                    &o.residual,
                    &o.incoming,
                    &o.barrier,
                    &o.outgoing,
                    &o.rate,
                    &o.exponential,
                    o.convection.value(),
                ] {
                    let (numerator, denominator) = pair(value);
                    fields.push(numerator);
                    fields.push(denominator);
                }
                fields.push(o.taylor_order.to_string());
                format!("⟨{}⟩", fields.join(", "))
            })
            .collect();
        Ok(record_text(p, &rows))
    }

    /// The statements that follow the record in `N4Record.lean` and depend
    /// only on the chain and the ceiling `K0`: `<p>c<k>_ok`, the junctions,
    /// `<p>_verified`, `<p>_length`, `<p>c<k>_ceiling` and `<p>_ceiling` at
    /// `K0`, `<p>c<k>_unit` and `<p>_unit` when every `C` is one,
    /// `<p>_viscosity`, `<p>_duration` and `<p>_terminal`. Docstrings name
    /// the chain by `<p>` in upper case. Refuses the prefix as
    /// [`lean_record`](Self::lean_record) does, a negative `K0`
    /// (`NegativeOperand`) and the first `V_i + b_i > K0`
    /// (`CeilingExceeded`), so no false `<p>_ceiling` is written.
    pub fn lean_statements(
        &self,
        p: &str,
        ceiling: &CertificateRational,
    ) -> Result<String, CertificateRefusal> {
        identifier(p)?;
        if ceiling.is_negative() {
            return Err(CertificateRefusal::NegativeOperand);
        }
        for (substep, record) in self.records.iter().enumerate() {
            let reach = record.operands.velocity.add(&record.operands.barrier)?;
            if !at_most(&reach, ceiling)? {
                return Err(CertificateRefusal::CeilingExceeded { substep });
            }
        }
        let one = CertificateRational::integer(1);
        let nu = self.records[0].viscosity();
        let duration = &self.times[self.records.len()];
        Ok(Statements {
            p,
            title: p.to_uppercase(),
            count: self.records.len().div_ceil(LEAN_CHUNK_ROWS),
            length: self.records.len(),
            nu: tuple(nu),
            nu_real: real(nu),
            ceiling: tuple(ceiling),
            ceiling_real: real(ceiling),
            unit: self
                .records
                .iter()
                .all(|record| *record.operands.convection.value() == one),
            duration,
            terminal: self.terminal_radius(),
        }
        .text())
    }

    /// The generated region of a record file: `-- BEGIN <P> RECORD`, the
    /// [`lean_record`](Self::lean_record) block, `-- END <P> RECORD`, an empty
    /// line and the [`lean_statements`](Self::lean_statements). In
    /// `N4Record.lean` the imports, module docstring, namespace and `open`
    /// before it, and `n4_contract`, `end` and the axiom audit after it, are
    /// hand-written.
    pub fn lean_region(
        &self,
        p: &str,
        ceiling: &CertificateRational,
    ) -> Result<String, CertificateRefusal> {
        let title = p.to_uppercase();
        Ok(format!(
            "-- BEGIN {title} RECORD\n{}-- END {title} RECORD\n\n{}",
            self.lean_record(p)?,
            self.lean_statements(p, ceiling)?
        ))
    }
}

#[cfg(test)]
mod tests;
