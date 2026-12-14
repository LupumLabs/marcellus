//! Replay over plain integer tables, mirroring `Max.LedgerStepReplay.check`.
//!
//! Each function corresponds to the hand-written Lean definition of the same
//! name in lower camel case; Lean states some loops as separate definitions.
//! The `ledger-step` target of `proofs/extract-rust.sh` extracts `check` and
//! everything it calls, and `Max.LedgerStepCapture.check_spec` ties the
//! extraction to the model when every denominator and the weight numerator are
//! nonzero. Shape checks run before any indexing, so every index below is in
//! range.

#![allow(clippy::question_mark)] // Keep branches explicit for extraction.

use super::word::Word;
use super::{Error, MAX_DIMENSION, Table};

/// A step with each denominator and the weight numerator positive.
#[derive(Clone, Copy)]
pub(super) struct Tables<'a> {
    pub(super) dimension: usize,
    pub(super) gram: &'a [i128],
    pub(super) gram_denominator: u64,
    pub(super) residual: &'a [i128],
    pub(super) residual_denominator: u64,
    pub(super) read: &'a [i128],
    pub(super) read_denominator: u64,
    pub(super) weight_numerator: u64,
    pub(super) weight_denominator: u64,
    pub(super) coefficient_numerator: u64,
    pub(super) coefficient_denominator: u64,
    pub(super) lower: &'a [i128],
    pub(super) lower_denominator: u64,
    pub(super) pivots: &'a [i128],
    pub(super) pivot_denominator: u64,
}

// Multipliers clearing the denominators of `E = W - L diag(d) Lᵀ`. With
// `K = c_d d_d a_d h_d² a_n g_d`, `K W = spread D - read h hᵀ - gram G`, and
// `factor` clears `L diag(d) Lᵀ`.
#[derive(Clone, Copy)]
struct Scales {
    spread: Word,
    read: Word,
    gram: Word,
    factor: Word,
    clear: Word,
}

pub(super) fn check(tables: Tables<'_>) -> Result<(), Error> {
    if let Err(error) = check_dimension(tables.dimension) {
        return Err(error);
    }
    if let Err(error) = check_shapes(tables) {
        return Err(error);
    }
    if let Err(error) = check_symmetric(Table::Gram, tables.gram, tables.dimension) {
        return Err(error);
    }
    if let Err(error) = check_symmetric(Table::Residual, tables.residual, tables.dimension) {
        return Err(error);
    }
    if let Err(error) = check_unit_lower(tables.lower, tables.lower_denominator, tables.dimension) {
        return Err(error);
    }
    if let Err(error) = check_pivots(tables.pivots, tables.dimension) {
        return Err(error);
    }
    let Some(scales) = scales(tables) else {
        return Err(Error::Overflow);
    };
    check_rows(tables, scales)
}

fn check_dimension(dimension: usize) -> Result<(), Error> {
    if dimension == 0 {
        return Err(Error::EmptyDimension);
    }
    if dimension > MAX_DIMENSION {
        return Err(Error::DimensionLimit {
            limit: MAX_DIMENSION,
            actual: dimension,
        });
    }
    Ok(())
}

fn check_length(table: Table, actual: usize, expected: usize) -> Result<(), Error> {
    if actual == expected {
        Ok(())
    } else {
        Err(Error::Shape {
            table,
            expected,
            actual,
        })
    }
}

fn check_shapes(tables: Tables<'_>) -> Result<(), Error> {
    let n = tables.dimension;
    if let Err(error) = check_length(Table::Gram, tables.gram.len(), n * n) {
        return Err(error);
    }
    if let Err(error) = check_length(Table::Residual, tables.residual.len(), n * n) {
        return Err(error);
    }
    if let Err(error) = check_length(Table::Read, tables.read.len(), n) {
        return Err(error);
    }
    if let Err(error) = check_length(Table::Lower, tables.lower.len(), n * n) {
        return Err(error);
    }
    check_length(Table::Pivots, tables.pivots.len(), n)
}

// The first column after `row` where the table differs from its transpose.
fn asymmetric_column(entries: &[i128], n: usize, row: usize) -> Option<usize> {
    let mut column = row + 1;
    loop {
        if column >= n {
            break None;
        }
        if entries[row * n + column] != entries[column * n + row] {
            break Some(column);
        }
        column += 1;
    }
}

fn check_symmetric(table: Table, entries: &[i128], n: usize) -> Result<(), Error> {
    let mut row = 0;
    loop {
        if row >= n {
            break Ok(());
        }
        if let Some(column) = asymmetric_column(entries, n, row) {
            break Err(Error::Asymmetric { table, row, column });
        }
        row += 1;
    }
}

// The first column from the diagonal on where `row` leaves the unit pattern.
fn upper_defect(lower: &[i128], unit: i128, n: usize, row: usize) -> Option<usize> {
    let mut column = row;
    loop {
        if column >= n {
            break None;
        }
        let expected = if column == row { unit } else { 0 };
        if lower[row * n + column] != expected {
            break Some(column);
        }
        column += 1;
    }
}

fn check_unit_lower(lower: &[i128], denominator: u64, n: usize) -> Result<(), Error> {
    let unit = denominator as i128;
    let mut row = 0;
    loop {
        if row >= n {
            break Ok(());
        }
        if let Some(column) = upper_defect(lower, unit, n, row) {
            break Err(Error::NotUnitLower { row, column });
        }
        row += 1;
    }
}

fn check_pivots(pivots: &[i128], n: usize) -> Result<(), Error> {
    let mut index = 0;
    loop {
        if index >= n {
            break Ok(());
        }
        if pivots[index] < 0 {
            break Err(Error::NegativePivot { index });
        }
        index += 1;
    }
}

fn product(factors: &[u64]) -> Option<Word> {
    let mut product = Word::from_u64(1);
    let mut i = 0;
    loop {
        if i >= factors.len() {
            break Some(product);
        }
        let Some(next) = product.mul(Word::from_u64(factors[i])) else {
            break None;
        };
        product = next;
        i += 1;
    }
}

fn scales(t: Tables<'_>) -> Option<Scales> {
    let (a_n, a_d) = (t.weight_numerator, t.weight_denominator);
    let (c_n, c_d) = (t.coefficient_numerator, t.coefficient_denominator);
    let (g_d, d_d, h_d) = (
        t.gram_denominator,
        t.residual_denominator,
        t.read_denominator,
    );
    let Some(spread) = product(&[2, c_n, a_d, h_d, h_d, a_n, g_d]) else {
        return None;
    };
    let Some(read) = product(&[a_n, a_n, c_d, d_d, g_d]) else {
        return None;
    };
    let Some(gram) = product(&[a_d, a_d, c_d, d_d, h_d, h_d]) else {
        return None;
    };
    let Some(factor) = product(&[
        t.lower_denominator,
        t.lower_denominator,
        t.pivot_denominator,
    ]) else {
        return None;
    };
    let Some(clear) = product(&[c_d, d_d, a_d, h_d, h_d, a_n, g_d]) else {
        return None;
    };
    Some(Scales {
        spread,
        read,
        gram,
        factor,
        clear,
    })
}

// The numerator of `(L diag(d) Lᵀ)[row][column]` over `l_d² p_d`.
fn factor_entry(t: Tables<'_>, row: usize, column: usize) -> Option<Word> {
    let n = t.dimension;
    let mut sum = Word::ZERO;
    let mut k = 0;
    loop {
        if k >= n {
            break Some(sum);
        }
        let left = Word::from_i128(t.lower[row * n + k]);
        let Some(term) = left.mul(Word::from_i128(t.pivots[k])) else {
            break None;
        };
        let Some(term) = term.mul(Word::from_i128(t.lower[column * n + k])) else {
            break None;
        };
        let Some(next) = sum.add(term) else {
            break None;
        };
        sum = next;
        k += 1;
    }
}

// The numerator of `E[row][column]` over `K l_d² p_d`.
fn residual_entry(t: Tables<'_>, s: Scales, row: usize, column: usize) -> Option<Word> {
    let entry = row * t.dimension + column;
    let Some(spread) = s.spread.mul(Word::from_i128(t.residual[entry])) else {
        return None;
    };
    let Some(read) = s.read.mul(Word::from_i128(t.read[row])) else {
        return None;
    };
    let Some(read) = read.mul(Word::from_i128(t.read[column])) else {
        return None;
    };
    let Some(gram) = s.gram.mul(Word::from_i128(t.gram[entry])) else {
        return None;
    };
    let Some(form) = spread.sub(read) else {
        return None;
    };
    let Some(form) = form.sub(gram) else {
        return None;
    };
    let Some(form) = s.factor.mul(form) else {
        return None;
    };
    let Some(square) = factor_entry(t, row, column) else {
        return None;
    };
    let Some(square) = s.clear.mul(square) else {
        return None;
    };
    form.sub(square)
}

fn residual_row(t: Tables<'_>, s: Scales, row: usize) -> Option<[Word; MAX_DIMENSION]> {
    let mut entries = [Word::ZERO; MAX_DIMENSION];
    let mut column = 0;
    loop {
        if column >= t.dimension {
            break Some(entries);
        }
        let Some(entry) = residual_entry(t, s, row, column) else {
            break None;
        };
        entries[column] = entry;
        column += 1;
    }
}

// Whether `entries[row]` covers the absolute values of the other entries. The
// slack stays in `[0, 2^512)` until it turns negative, so the subtraction
// cannot overflow; the refusal branch only mirrors the checked word.
fn dominant(entries: [Word; MAX_DIMENSION], n: usize, row: usize) -> Option<bool> {
    let mut slack = entries[row];
    if slack.is_negative() {
        return Some(false);
    }
    let mut column = 0;
    loop {
        if column >= n {
            break Some(true);
        }
        if column != row {
            let Some(next) = slack.sub(entries[column].abs()) else {
                break None;
            };
            if next.is_negative() {
                break Some(false);
            }
            slack = next;
        }
        column += 1;
    }
}

fn check_rows(t: Tables<'_>, s: Scales) -> Result<(), Error> {
    let mut row = 0;
    loop {
        if row >= t.dimension {
            break Ok(());
        }
        let Some(entries) = residual_row(t, s, row) else {
            break Err(Error::Overflow);
        };
        match dominant(entries, t.dimension, row) {
            Some(true) => {}
            Some(false) => break Err(Error::NotDominant { row }),
            None => break Err(Error::Overflow),
        }
        row += 1;
    }
}
