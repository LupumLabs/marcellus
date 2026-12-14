//! Fixed 46-term signed sums of four finite binary64 factors.
//!
//! The exact result uses units of `2^-4296`. Arithmetic on supplied words grants
//! no operator, prepared-owner, residual-bound or installation authority.

use super::Register;
use crate::binary64::{Finite, Nonnegative};
use std::cmp::Ordering;

/// One integer coefficient multiplying four original stored words.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Term {
    pub(crate) coefficient: i16,
    pub(crate) factors: [u64; 4],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub(crate) enum Error {
    /// Both indices are zero-based, in the supplied term and factor order.
    #[error("nonfinite quartic factor at term {term}, factor {factor}")]
    Nonfinite { term: usize, factor: usize },
    #[error("exact quartic row exceeded its admitted capacity")]
    Capacity,
}

/// The exact signed sum is `(-1)^negative * numerator / 2^4296`.
///
/// Only successful evaluation constructs a row. Original terms remain borrowed,
/// and exact zero has a false sign. This type grants no source authority.
#[derive(Debug)]
pub(crate) struct Row<'a> {
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "Retained for the source-derived row meaning.")
    )]
    terms: &'a [Term; 46],
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "Retained for the source-derived signed row meaning."
        )
    )]
    negative: bool,
    numerator: Register<132>,
}

impl<'a> Row<'a> {
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "Used by the independent oracle and source contracts."
        )
    )]
    pub(crate) fn terms(&self) -> &'a [Term; 46] {
        self.terms
    }

    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "Used by the independent oracle and source contracts."
        )
    )]
    pub(crate) fn negative(&self) -> bool {
        self.negative
    }

    pub(crate) fn numerator(&self) -> &Register<132> {
        &self.numerator
    }
}

#[derive(Clone, Copy)]
struct Decoded {
    factors: [Finite; 4],
    coefficient: u64,
    negative: bool,
}

impl Decoded {
    const ZERO: Self = Self {
        factors: [Finite::ZERO; 4],
        coefficient: 0,
        negative: false,
    };
}

struct Admitted {
    terms: [Decoded; 46],
}

fn finite(word: u64, term: usize, factor: usize) -> Result<Finite, Error> {
    match Finite::from_bits(word) {
        Some(value) => Ok(value),
        None => Err(Error::Nonfinite { term, factor }),
    }
}

fn decode(term: Term, index: usize) -> Result<Decoded, Error> {
    // Even zero coefficients admit every factor before any arithmetic starts.
    let first = finite(term.factors[0], index, 0)?;
    let second = finite(term.factors[1], index, 1)?;
    let third = finite(term.factors[2], index, 2)?;
    let fourth = finite(term.factors[3], index, 3)?;
    // Widen before negation: i16::MIN has magnitude 32768.
    let coefficient = i32::from(term.coefficient);
    let negative = coefficient < 0;
    let coefficient = if negative {
        (-coefficient) as u64
    } else {
        coefficient as u64
    };
    Ok(Decoded {
        factors: [first, second, third, fourth],
        coefficient,
        negative,
    })
}

fn admit(terms: &[Term; 46]) -> Result<Admitted, Error> {
    let mut decoded = [Decoded::ZERO; 46];
    let mut term = 0;
    while term < 46 {
        decoded[term] = decode(terms[term], term)?;
        term += 1;
    }
    Ok(Admitted { terms: decoded })
}

fn product(
    first: Nonnegative,
    second: Nonnegative,
    third: Nonnegative,
    fourth: Nonnegative,
    coefficient: u64,
) -> Register<132> {
    let (first, first_shift) = first.parts();
    let (second, second_shift) = second.parts();
    let (third, third_shift) = third.parts();
    let (fourth, fourth_shift) = fourth.parts();
    let (low, high) = Register::from_limbs([first]).mul_word(second);
    let pair = Register::from_limbs([low.limbs[0], high]);
    let (low, high) = pair.mul_word(third);
    let triple = Register::from_limbs([low.limbs[0], low.limbs[1], high]);
    let (low, high) = triple.mul_word(fourth);
    let quartic = Register::from_limbs([low.limbs[0], low.limbs[1], low.limbs[2], high]);
    let (low, high) = quartic.mul_word(coefficient);
    let full = Register::from_limbs([low.limbs[0], low.limbs[1], low.limbs[2], low.limbs[3], high]);
    let shift = first_shift + second_shift + third_shift + fourth_shift;
    let mut result = Register { limbs: [0; 132] };
    let mut index = 0;
    while index < 132 {
        result.limbs[index] = full.shifted_limb(shift, index);
        index += 1;
    }
    result
}

fn add(target: &mut Register<132>, value: &Register<132>) -> Result<(), Error> {
    if target.overflowing_add(value) {
        Err(Error::Capacity)
    } else {
        Ok(())
    }
}

struct SignedSum {
    positive: Register<132>,
    negative: Register<132>,
}

impl SignedSum {
    fn term(&mut self, term: Decoded) -> Result<(), Error> {
        let magnitude = product(
            term.factors[0].magnitude(),
            term.factors[1].magnitude(),
            term.factors[2].magnitude(),
            term.factors[3].magnitude(),
            term.coefficient,
        );
        let negative = ((term.factors[0].is_negative() != term.factors[1].is_negative())
            != term.factors[2].is_negative())
            != term.factors[3].is_negative();
        if negative != term.negative {
            add(&mut self.negative, &magnitude)
        } else {
            add(&mut self.positive, &magnitude)
        }
    }

    fn finish(mut self) -> (bool, Register<132>) {
        match self.positive.compare(&self.negative) {
            Ordering::Less => {
                self.negative.subtract(&self.positive);
                (true, self.negative)
            }
            Ordering::Equal => (false, Register::ZERO),
            Ordering::Greater => {
                self.positive.subtract(&self.negative);
                (false, self.positive)
            }
        }
    }
}

impl Admitted {
    fn sum(&self) -> Result<(bool, Register<132>), Error> {
        let mut sum = SignedSum {
            positive: Register { limbs: [0; 132] },
            negative: Register { limbs: [0; 132] },
        };
        let mut term = 0;
        while term < 46 {
            sum.term(self.terms[term])?;
            term += 1;
        }
        Ok(sum.finish())
    }
}

/// Evaluates all 46 slots, including zero padding, without allocation.
///
/// All 184 factors are decoded before arithmetic. A finite magnitude is below
/// `2^2098`; four factors with any i16 coefficient have magnitude below
/// `2^8407`. Either sign's 46-term total is below `2^8413`, within 8448 bits.
/// Every small multiplication carry is retained before the output shift.
pub(crate) fn evaluate(terms: &[Term; 46]) -> Result<Row<'_>, Error> {
    let (negative, numerator) = admit(terms)?.sum()?;
    Ok(Row {
        terms,
        negative,
        numerator,
    })
}

#[cfg(test)]
mod tests;
