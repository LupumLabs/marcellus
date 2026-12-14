//! Finite, nonnegative stored durations, independent of a native clock.

use crate::binary64::{InvalidWord, Nonnegative};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DurationError {
    Nonfinite,
    Negative,
}

/// Retains the admitted word; both signed zeros denote zero elapsed time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Duration {
    bits: u64,
    decoded: Nonnegative,
}

impl Duration {
    pub fn from_bits(bits: u64) -> Result<Self, DurationError> {
        match Nonnegative::from_bits(bits) {
            Ok(decoded) => Ok(Self { bits, decoded }),
            Err(InvalidWord::Nonfinite) => Err(DurationError::Nonfinite),
            Err(InvalidWord::Negative) => Err(DurationError::Negative),
        }
    }

    pub(crate) fn magnitude(self) -> Nonnegative {
        self.decoded
    }

    pub(crate) fn parts(self) -> (u64, usize) {
        self.decoded.parts()
    }

    pub fn to_bits(self) -> u64 {
        self.bits
    }
}
