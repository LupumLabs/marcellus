//! Reductions on stored face and ghost samples, before applying the
//! spacing, viscosity or wall speed. Only the squared sum has one sign.

use super::{ExactSum, Weight, kulisch, rounding};
use crate::staggered::wide::Wide;

fn rounded(sum: &ExactSum) -> Wide {
    if let Some(value) = sum.nonfinite {
        return Wide::from(value);
    }
    let mut scratch = [0; kulisch::EXACT_WORDS];
    let mag = kulisch::magnitude(&sum.words, sum.window, &mut scratch);
    let (bits, power) = rounding::extended(mag.words, mag.base, mag.negative);
    Wide::new(f64::from_bits(bits), power)
}

/// A wall row can cancel after a partial sum has overflowed.
pub(in crate::staggered) fn total(from: &[f64], to: &[f64]) -> Wide {
    let mut sum = ExactSum::ZERO;
    for (&u, &v) in from.iter().zip(to) {
        sum.add_terms([v, -u]);
    }
    rounded(&sum)
}

#[inline]
pub(in crate::staggered) fn squares(from: &[f64], to: &[f64]) -> Wide {
    let row: f64 = from.iter().zip(to).map(|(u, v)| (v - u) * (v - u)).sum();
    if rounding::ordinary_square_row(row.to_bits()) {
        Wide::from(row)
    } else if row == 0.0 && from == to {
        Wide::ZERO
    } else {
        expanded(from, to, row)
    }
}

/// A jump itself can overflow. Expand its square in the accumulator
/// so neither a subtraction nor a rounded product loses range.
#[cold]
fn expanded(from: &[f64], to: &[f64], row: f64) -> Wide {
    let mut sum = ExactSum::ZERO;
    for (&u, &v) in from.iter().zip(to) {
        if !u.is_finite() || !v.is_finite() {
            return Wide::from(row);
        }
        sum.add_pair(u, u, Weight::Full);
        sum.add_pair(v, v, Weight::Full);
        for _ in 0..2 {
            sum.add_pair(-u, v, Weight::Full);
        }
    }
    rounded(&sum)
}
