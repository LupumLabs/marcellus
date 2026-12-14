//! Complete uniform fields and conservative L1 encoding admission.

use super::{Liftable, MAX_FINE, ReconstructionError, UniformGroup, Words};
use crate::{
    binary64::{InvalidWord, Nonnegative},
    reference::{NonZeroRegister, Register},
};
use std::cmp::Ordering;

/// One credit reserves a complete reconstruction attempt over the admitted field.
#[derive(Debug, PartialEq, Eq)]
pub struct ReconstructionBudget {
    remaining: usize,
}

impl ReconstructionBudget {
    pub const fn new(remaining: usize) -> Self {
        Self { remaining }
    }

    pub fn remaining(&self) -> usize {
        self.remaining
    }

    pub(super) fn charge(&mut self) -> Result<(), CollectionError> {
        if self.remaining == 0 {
            return Err(CollectionError::Exhausted);
        }
        self.remaining -= 1;
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CollectionError {
    #[error("uniform reconstruction credit exhausted")]
    Exhausted,
    #[error(transparent)]
    Reconstruction(#[from] ReconstructionError),
    #[error("uniform reconstruction error accumulator exceeded its capacity")]
    Capacity,
}

/// An upper bound on amount L1 encoding error, in units of `2^-1074`.
#[derive(Debug)]
pub struct EncodingBound {
    pub(super) numerator: Register<66>,
}

impl EncodingBound {
    pub fn numerator(&self) -> &Register<66> {
        &self.numerator
    }
}

/// Every fine cell is present once, in source order, with its original input borrows.
///
/// The bound covers encoding only. It does not bound discarded preparation
/// information, admit physical geometry or authorize simulation installation.
#[derive(Debug)]
pub struct UniformField<'a> {
    pub(super) words: Words<'a>,
    pub(super) amounts: [u64; MAX_FINE],
    pub(super) bound: EncodingBound,
}

impl<'a> UniformField<'a> {
    pub fn words(&self) -> &Words<'a> {
        &self.words
    }

    pub fn amounts(&self) -> &[u64] {
        &self.amounts[..self.words.capacities.len()]
    }

    pub fn encoding_bound(&self) -> &EncodingBound {
        &self.bound
    }

    /// Consumes the complete field; refusal publishes no checked replacement.
    pub fn check(self, limit: EncodingLimit) -> Result<CheckedUniformField<'a>, EncodingRefusal> {
        let threshold = extend(&super::register(limit.decoded));
        if matches!(self.bound.numerator.compare(&threshold), Ordering::Greater) {
            return Err(EncodingRefusal::Inconclusive);
        }
        Ok(CheckedUniformField { field: self, limit })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum EncodingLimitError {
    #[error("encoding limit must be finite")]
    Nonfinite,
    #[error("encoding limit must be nonnegative")]
    Negative,
}

/// An absolute amount L1 allowance, retaining the caller's finite binary64 word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EncodingLimit {
    bits: u64,
    decoded: Nonnegative,
}

impl EncodingLimit {
    pub fn from_bits(bits: u64) -> Result<Self, EncodingLimitError> {
        match Nonnegative::from_bits(bits) {
            Ok(decoded) => Ok(Self { bits, decoded }),
            Err(InvalidWord::Nonfinite) => Err(EncodingLimitError::Nonfinite),
            Err(InvalidWord::Negative) => Err(EncodingLimitError::Negative),
        }
    }

    pub fn to_bits(self) -> u64 {
        self.bits
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum EncodingRefusal {
    #[error("the encoding upper bound exceeds the supplied limit; actual error is undecided")]
    Inconclusive,
}

/// A complete field whose encoding upper bound is at most its retained limit.
///
/// Physical modeling, preparation uncertainty and installation remain separate.
#[derive(Debug)]
pub struct CheckedUniformField<'a> {
    field: UniformField<'a>,
    limit: EncodingLimit,
}

impl<'a> CheckedUniformField<'a> {
    pub fn field(&self) -> &UniformField<'a> {
        &self.field
    }

    pub fn limit(&self) -> EncodingLimit {
        self.limit
    }
}

fn extend(value: &Register<33>) -> Register<66> {
    let mut extended = Register { limbs: [0; 66] };
    let mut limb = 0;
    while limb < 33 {
        extended.limbs[limb] = value.limbs[limb];
        limb += 1;
    }
    extended
}

fn ceiling(numerator: &Register<66>, denominator: &NonZeroRegister<33>) -> Register<66> {
    let denominator = NonZeroRegister(extend(denominator.register()));
    let (mut quotient, remainder) = numerator.div_rem(&denominator).into_parts();
    if !remainder.is_zero() {
        let mut one = Register { limbs: [0; 66] };
        one.limbs[0] = 1;
        // A positive remainder implies quotient + 1 <= numerator.
        quotient.overflowing_add(&one);
    }
    quotient
}

fn round_group(
    prepared: UniformGroup<'_>,
    amounts: &mut [u64; MAX_FINE],
) -> Result<Register<66>, CollectionError> {
    let UniformGroup {
        words,
        group,
        denominator,
    } = prepared;
    let mut numerator = Register { limbs: [0; 66] };
    let mut cell = 0;
    while cell < words.capacities.len() {
        if words.owners[cell] == group {
            let (word, magnitude) = super::rounding::encode_cell(words, group, &denominator, cell)?;
            if numerator.overflowing_add(&magnitude) {
                return Err(CollectionError::Capacity);
            }
            amounts[cell] = word;
        }
        cell += 1;
    }
    Ok(ceiling(&numerator, &denominator))
}

fn collect_group(
    words: Words<'_>,
    group: usize,
    amounts: &mut [u64; MAX_FINE],
) -> Result<Register<66>, CollectionError> {
    let prepared = Liftable { words }.uniform_group(group)?;
    round_group(prepared, amounts)
}

pub(super) fn collect(
    words: Words<'_>,
    amounts: &mut [u64; MAX_FINE],
) -> Result<EncodingBound, CollectionError> {
    let mut total = Register { limbs: [0; 66] };
    let mut group = 0;
    while group < words.amounts.len() {
        let bound = collect_group(words, group, amounts)?;
        if total.overflowing_add(&bound) {
            return Err(CollectionError::Capacity);
        }
        group += 1;
    }
    Ok(EncodingBound { numerator: total })
}
