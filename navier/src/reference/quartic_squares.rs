//! Counted exact squares of successfully evaluated fixed quartic rows.

use super::{Register, quartic::Row, quartic_square::square132};

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub(crate) enum Error {
    #[error("exact quartic-square accumulation exhausted its row limit")]
    RowLimit,
    #[error("exact quartic-square accumulation exceeded its admitted capacity")]
    Capacity,
}

/// An exact squared-row prefix on the `2^-8592` lattice.
///
/// Counts include zero and repeated rows. This arithmetic helper records neither
/// canonical face coverage nor a prepared owner; those belong to its adapter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RowSquares {
    numerator: Register<264>,
    count: u64,
    limit: u64,
}

impl RowSquares {
    pub(crate) fn new(limit: u64) -> Self {
        Self {
            numerator: Register::ZERO,
            count: 0,
            limit,
        }
    }

    pub(crate) fn count(&self) -> u64 {
        self.count
    }

    pub(crate) fn limit(&self) -> u64 {
        self.limit
    }

    pub(crate) fn numerator(&self) -> &Register<264> {
        &self.numerator
    }

    /// Appends exactly one evaluated square; refusal retains the entire prefix.
    ///
    /// The count gate precedes arithmetic. A successful row is below `2^8413`,
    /// so fewer than `2^64` squares total below `2^16890`, within 16896 bits.
    /// Capacity refusal is defensive and unreachable from successful prefixes.
    /// A started push has no allocation or cancellation point.
    pub(crate) fn push(&mut self, row: &Row<'_>) -> Result<(), Error> {
        if self.count >= self.limit {
            return Err(Error::RowLimit);
        }
        let square = square132(row.numerator());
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
mod tests;
