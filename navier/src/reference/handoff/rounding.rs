//! Uniform reconstruction with one nearest-even rounding and exact signed receipts.

use super::{AdmissionError, Component, Words, admit};
use crate::binary64::Nonnegative;
use crate::reference::{NonZeroRegister, Register, product, release::audit};
use std::cmp::Ordering;

const MAX_FINITE: u64 = 0x7fef_ffff_ffff_ffff;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ReconstructionError {
    #[error("uniform lift group {group} is outside the admitted field")]
    Group { group: usize },
    #[error("uniform lift cell {cell} is outside the admitted field")]
    Cell { cell: usize },
    #[error("uniform lift cell {cell} does not belong to group {group}")]
    Owner { cell: usize, group: usize },
    #[error(transparent)]
    Admission(#[from] AdmissionError),
    #[error("uniform lift ratio at cell {cell} violates the admitted capacity")]
    Rounding { cell: usize },
}

/// The signed numerator of `encoded - ideal`; the owning cell supplies its divisor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Roundoff {
    Exact,
    Increase(NonZeroRegister<66>),
    Decrease(NonZeroRegister<66>),
}

impl Roundoff {
    fn into_magnitude(self) -> Register<66> {
        match self {
            Self::Exact => Register { limbs: [0; 66] },
            Self::Increase(value) | Self::Decrease(value) => value.0,
        }
    }
}

/// A uniform group with its exact capacity computed once from admitted inputs.
#[derive(Debug)]
pub struct UniformGroup<'a> {
    pub(super) words: Words<'a>,
    pub(super) group: usize,
    pub(super) denominator: NonZeroRegister<33>,
}

/// One cell of the uniform lift, bound to the immutable admitted input words.
///
/// Its signed error is `roundoff / (denominator * 2^1074)` in amount units.
/// An individual receipt establishes neither complete-field coverage nor an
/// application error tolerance, and grants no state-installation authority.
#[derive(Debug)]
pub struct RoundedCell<'a> {
    words: Words<'a>,
    cell: usize,
    group: usize,
    word: u64,
    denominator: NonZeroRegister<33>,
    roundoff: Roundoff,
}

impl<'a> RoundedCell<'a> {
    pub fn words(&self) -> &Words<'a> {
        &self.words
    }

    pub fn cell(&self) -> usize {
        self.cell
    }

    pub fn group(&self) -> usize {
        self.group
    }

    pub fn to_bits(&self) -> u64 {
        self.word
    }

    pub fn denominator(&self) -> &NonZeroRegister<33> {
        &self.denominator
    }

    pub fn roundoff(&self) -> &Roundoff {
        &self.roundoff
    }
}

fn scaled(denominator: &NonZeroRegister<33>, word: u64) -> Option<Register<66>> {
    match Nonnegative::from_bits(word) {
        Ok(value) => Some(audit::product(denominator.register(), value)),
        Err(_) => None,
    }
}

#[allow(clippy::question_mark)] // Pinned Aeneas requires explicit Option branches.
fn floor(numerator: &Register<66>, denominator: &NonZeroRegister<33>, ceiling: u64) -> Option<u64> {
    let mut lower = 0;
    let mut upper = ceiling;
    let mut remaining = 63_u8;
    while lower < upper && remaining != 0 {
        let middle = lower + (upper - lower) / 2 + 1;
        let candidate = match scaled(denominator, middle) {
            Some(value) => value,
            None => return None,
        };
        if matches!(candidate.compare(numerator), Ordering::Greater) {
            upper = middle - 1;
        } else {
            lower = middle;
        }
        remaining -= 1;
    }
    if lower == upper { Some(lower) } else { None }
}

#[allow(clippy::question_mark)] // Pinned Aeneas requires explicit Option branches.
fn round(
    numerator: &Register<66>,
    denominator: &NonZeroRegister<33>,
    ceiling: u64,
) -> Option<(u64, Roundoff)> {
    if ceiling > MAX_FINITE {
        return None;
    }
    if numerator.is_zero() {
        return Some((0, Roundoff::Exact));
    }
    let limit = match scaled(denominator, ceiling) {
        Some(value) => value,
        None => return None,
    };
    if matches!(numerator.compare(&limit), Ordering::Greater) {
        return None;
    }
    let lower = match floor(numerator, denominator, ceiling) {
        Some(value) => value,
        None => return None,
    };
    let below = match scaled(denominator, lower) {
        Some(value) => value,
        None => return None,
    };
    let mut deficit = numerator.clone();
    deficit.subtract(&below);
    if deficit.is_zero() {
        return Some((lower, Roundoff::Exact));
    }
    if lower == ceiling {
        return None;
    }
    let upper = lower + 1;
    let mut surplus = match scaled(denominator, upper) {
        Some(value) => value,
        None => return None,
    };
    surplus.subtract(numerator);
    let choose_lower = match deficit.compare(&surplus) {
        Ordering::Less => true,
        Ordering::Equal => lower & 1 == 0,
        Ordering::Greater => false,
    };
    if choose_lower {
        Some((lower, Roundoff::Decrease(NonZeroRegister(deficit))))
    } else {
        Some((upper, Roundoff::Increase(NonZeroRegister(surplus))))
    }
}

impl<'a> UniformGroup<'a> {
    pub fn words(&self) -> &Words<'a> {
        &self.words
    }

    pub fn group(&self) -> usize {
        self.group
    }

    pub fn denominator(&self) -> &NonZeroRegister<33> {
        &self.denominator
    }

    /// Rounds the exact uniform target once, with midpoint ties to even.
    ///
    /// Performs at most 63 bisections over finite binary64 words. All comparisons
    /// and the receipt use fixed-size integer registers. No allocation, mutation
    /// of inputs or cancellation point occurs.
    /// Callers can schedule or cancel between independent cell reconstructions.
    pub fn round_cell(&self, cell: usize) -> Result<RoundedCell<'a>, ReconstructionError> {
        if cell >= self.words.capacities.len() {
            return Err(ReconstructionError::Cell { cell });
        }
        let group = self.group;
        if self.words.owners[cell] != group {
            return Err(ReconstructionError::Owner { cell, group });
        }
        let amount = admit(self.words.amounts[group], Component::Amount { group })?;
        let fine = admit(self.words.capacities[cell], Component::Capacity { cell })?;
        let numerator = product::product(amount, fine);
        let (word, roundoff) =
            match round(&numerator, &self.denominator, self.words.capacities[cell]) {
                Some(value) => value,
                None => return Err(ReconstructionError::Rounding { cell }),
            };
        Ok(RoundedCell {
            words: self.words,
            cell,
            group,
            word,
            denominator: self.denominator.clone(),
            roundoff,
        })
    }
}

pub(super) fn encode_cell(
    words: Words<'_>,
    group: usize,
    denominator: &NonZeroRegister<33>,
    cell: usize,
) -> Result<(u64, Register<66>), ReconstructionError> {
    let prepared = UniformGroup {
        words,
        group,
        denominator: denominator.clone(),
    };
    let rounded = prepared.round_cell(cell)?;
    Ok((rounded.word, rounded.roundoff.into_magnitude()))
}
