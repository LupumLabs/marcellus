//! Exact release coordinates on the binary64 lattice.

use super::{NonZeroRegister, Register};
use std::cmp::Ordering;

pub mod audit;

/// A periodic grid whose scaled circumference is positive and below 2^2098.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Geometry {
    cells: usize,
    length: NonZeroRegister<33>,
}

/// An exact cell index and remainder; it grants no installation authority.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Coordinate {
    left: u8,
    remainder: Register<33>,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CoordinateError {
    #[error("release coordinates require 3..=64 cells, received {actual}")]
    Dimension { actual: usize },
    #[error("scaled circumference must be below 2^2098")]
    LengthRange,
    #[error("scaled position must be below the circumference")]
    Position,
}

impl Geometry {
    /// Length and positions use the same lattice scale, 2^-1074 metres.
    pub fn new(cells: usize, length: NonZeroRegister<33>) -> Result<Self, CoordinateError> {
        match cells {
            3..=64 => {}
            _ => return Err(CoordinateError::Dimension { actual: cells }),
        }
        if length.register().limbs()[32] >= 1_u64 << 50 {
            return Err(CoordinateError::LengthRange);
        }
        Ok(Self { cells, length })
    }

    /// Executes six quotient rounds after admission, with no allocation.
    pub fn locate(&self, position: &Register<33>) -> Result<Coordinate, CoordinateError> {
        if !matches!(position.compare(self.length.register()), Ordering::Less) {
            return Err(CoordinateError::Position);
        }
        // Admission bounds the coordinate product and every shifted divisor to 33 limbs.
        let (mut remainder, _) = position.mul_word(self.cells as u64);
        let mut left = 0_u8;
        let mut bit = 6_u32;
        while bit != 0 {
            bit -= 1;
            let (step, _) = self.length.register().mul_word(1_u64 << bit);
            if !matches!(remainder.compare(&step), Ordering::Less) {
                remainder.subtract(&step);
                left += 1 << bit;
            }
        }
        Ok(Coordinate { left, remainder })
    }
}

impl Coordinate {
    pub fn left(&self) -> usize {
        usize::from(self.left)
    }

    pub fn remainder(&self) -> &Register<33> {
        &self.remainder
    }
}
