//! Exact finite-word timestamp differences shared by the concrete steppers.
use crate::reference::{
    NonZeroRegister, Register,
    encoding::{BinaryFormat, BinaryLattice, EncodingError, Sign},
    triple::{self, Term},
};

#[derive(Debug, thiserror::Error)]
pub(super) enum ClockError {
    #[error("unrepresentable timestamp discrepancy")]
    Arithmetic,
    #[error(transparent)]
    Exact(#[from] triple::Error),
}

pub(super) struct Discrepancy {
    terms: [Term; 3],
    divisor: u64,
    negative: bool,
    pub(super) nonzero: bool,
    pub(super) reading: f64,
}

const ONE_BINARY64: u64 = 0x3ff0_0000_0000_0000;

fn divisor_word(divisor: u64) -> u64 {
    (divisor as f64).to_bits()
}

fn negative_limit(limit: f64) -> bool {
    limit < 0.0
}

fn term(value: f64, factor_word: u64, subtract: bool) -> Term {
    Term {
        factors: [value.to_bits(), factor_word, ONE_BINARY64],
        subtract,
    }
}

fn orient_term(mut term: Term, negative: bool) -> Term {
    term.subtract ^= negative;
    term
}

fn read(negative: bool, numerator: &Register<99>, divisor: u64) -> Result<f64, ClockError> {
    // Triple units are 2^-3222. A binary64 lattice at scale s has
    // spacing 2^(s-1074), so divide by divisor*2^(2148+s).
    let highest = numerator
        .highest_bit()
        .map_or(0, |p| 64 * p.limb() + p.bit() as usize);
    let upper = highest.saturating_sub(2200).min(2045);
    for adjustment in 0..=2 {
        let scale = upper.saturating_sub(adjustment);
        let shift = 2148 + scale;
        let mut words = [0_u64; 99];
        let limb = shift / 64;
        let bit = shift % 64;
        words[limb] = divisor << bit;
        if bit != 0 {
            words[limb + 1] = divisor >> (64 - bit);
        }
        let denominator =
            NonZeroRegister::new(Register::from_limbs(words)).expect("positive divisor");
        let lattice = BinaryLattice::new(BinaryFormat::Binary64, scale as u16)
            .map_err(|_| ClockError::Arithmetic)?;
        let sign = if negative {
            Sign::Negative
        } else {
            Sign::Positive
        };
        match lattice.round(sign, numerator, &denominator) {
            Ok(word) => {
                let value = f64::from_bits(word.to_bits());
                return if value.is_finite() {
                    Ok(value)
                } else {
                    Err(ClockError::Arithmetic)
                };
            }
            Err(EncodingError::Unnormalized) => {}
            Err(_) => return Err(ClockError::Arithmetic),
        }
    }
    Err(ClockError::Arithmetic)
}

/// Exact (timestamp-source-dt/divisor); only the concrete divisors 1 and 3.
pub(super) fn difference(
    timestamp: f64,
    source: f64,
    dt: f64,
    divisor: u64,
) -> Result<Discrepancy, ClockError> {
    if !timestamp.is_finite()
        || !source.is_finite()
        || !dt.is_finite()
        || (divisor != 1 && divisor != 3)
    {
        return Err(ClockError::Arithmetic);
    }
    let terms = [
        term(timestamp, divisor_word(divisor), false),
        term(source, divisor_word(divisor), true),
        term(dt, ONE_BINARY64, true),
    ];
    let row = triple::evaluate(&terms)?;
    let negative = row.negative();
    Ok(Discrepancy {
        terms,
        divisor,
        negative,
        nonzero: !row.numerator().is_zero(),
        reading: read(negative, row.numerator(), divisor)?,
    })
}

impl Discrepancy {
    /// Compare against the exact finite limit, including the exact divisor product.
    pub(super) fn exceeds(&self, limit: f64) -> Result<bool, ClockError> {
        if !limit.is_finite() || negative_limit(limit) {
            return Err(ClockError::Arithmetic);
        }
        let terms = [
            orient_term(self.terms[0], self.negative),
            orient_term(self.terms[1], self.negative),
            orient_term(self.terms[2], self.negative),
            term(limit, divisor_word(self.divisor), true),
        ];
        let row = triple::evaluate(&terms)?;
        Ok(!row.negative() && !row.numerator().is_zero())
    }
}
