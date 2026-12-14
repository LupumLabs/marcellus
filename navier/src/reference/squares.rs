//! Counted exact squares of successfully evaluated triple rows.

use super::{Register, square::square99, triple::Row};

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum Error {
    #[error("exact square accumulation exhausted its row limit")]
    RowLimit,
    #[error("exact square accumulation exceeded its admitted capacity")]
    Capacity,
}

/// An exact squared-row prefix, in units of `2^-6444`.
///
/// Only evaluated rows supply the narrower capacity bound. Counts include
/// zero and repeated rows; no row history or installation authority is retained.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowSquares {
    numerator: Register<198>,
    count: u64,
    limit: u64,
}

impl RowSquares {
    pub fn new(limit: u64) -> Self {
        Self {
            numerator: Register::ZERO,
            count: 0,
            limit,
        }
    }

    pub fn count(&self) -> u64 {
        self.count
    }

    pub fn limit(&self) -> u64 {
        self.limit
    }

    pub fn numerator(&self) -> &Register<198> {
        &self.numerator
    }

    /// Appends one squared row; ordinary refusal preserves the complete prefix.
    ///
    /// The row limit precedes arithmetic. An evaluated magnitude is below
    /// `2^6299`; fewer than `2^64` such squares fit 198 limbs. Capacity is a
    /// defensive refusal, unreachable from a successfully constructed prefix.
    /// No allocation or cancellation point occurs within this bounded operation.
    pub fn push(&mut self, row: &Row<'_>) -> Result<(), Error> {
        if self.count >= self.limit {
            return Err(Error::RowLimit);
        }
        let square = square99(row.numerator());
        let mut next = self.numerator.clone();
        if next.overflowing_add(&square) {
            return Err(Error::Capacity);
        }
        let count = self.count + 1;
        self.numerator = next;
        self.count = count;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reference::triple::{Term, evaluate};

    #[test]
    fn defensive_capacity_refusal_retains_the_complete_prefix() {
        let terms = [Term {
            factors: [1.0_f64.to_bits(); 3],
            subtract: false,
        }];
        let row = evaluate(&terms).unwrap();
        let mut sum = RowSquares {
            numerator: Register::from_limbs([u64::MAX; 198]),
            count: 0,
            limit: 1,
        };
        let before = sum.clone();
        assert_eq!(sum.push(&row), Err(Error::Capacity));
        assert_eq!(sum, before);
    }

    #[test]
    fn row_limit_preempts_defensive_capacity_refusal() {
        let terms = [Term {
            factors: [1.0_f64.to_bits(); 3],
            subtract: false,
        }];
        let row = evaluate(&terms).unwrap();
        let mut sum = RowSquares {
            numerator: Register::from_limbs([u64::MAX; 198]),
            count: 1,
            limit: 1,
        };
        let before = sum.clone();
        assert_eq!(sum.push(&row), Err(Error::RowLimit));
        assert_eq!(sum, before);
    }

    #[test]
    fn last_u64_count_is_admitted_once_without_wrapping() {
        let row = evaluate(&[]).unwrap();
        let mut sum = RowSquares {
            numerator: Register::ZERO,
            count: u64::MAX - 1,
            limit: u64::MAX,
        };
        assert_eq!(sum.push(&row), Ok(()));
        assert_eq!(sum.count(), u64::MAX);
        assert!(sum.numerator().is_zero());
        let before = sum.clone();
        assert_eq!(sum.push(&row), Err(Error::RowLimit));
        assert_eq!(sum, before);
    }
}
