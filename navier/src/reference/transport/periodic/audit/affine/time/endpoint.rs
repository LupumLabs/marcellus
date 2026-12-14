mod limit;
pub use limit::{EndpointAssessment, EndpointConclusion, EndpointLimit, EndpointLimitError};

use super::{AffineBound, Audit, place};
use crate::{
    binary64::{Finite, Nonnegative},
    reference::{
        Register,
        duration::Duration,
        signed::{Capacity, SignedSum, add},
    },
};

/// One credit reserves an attempted endpoint audit of at most 64 cells.
#[derive(Debug, PartialEq, Eq)]
pub struct EndpointBudget {
    remaining: usize,
}

impl EndpointBudget {
    pub const fn new(remaining: usize) -> Self {
        Self { remaining }
    }

    pub fn remaining(&self) -> usize {
        self.remaining
    }

    pub(super) fn charge(&mut self) -> Result<EndpointAttempt, EndpointError> {
        if self.remaining == 0 {
            return Err(EndpointError::Exhausted);
        }
        self.remaining -= 1;
        Ok(EndpointAttempt { _private: () })
    }
}

pub(super) struct EndpointAttempt {
    _private: (),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EndpointField {
    Source,
    Derivative,
    Candidate,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum EndpointError {
    #[error("endpoint audit credit exhausted")]
    Exhausted,
    #[error("endpoint candidate has {actual} cells, expected {expected}")]
    Shape { expected: usize, actual: usize },
    #[error("nonfinite endpoint {field:?} word at cell {cell}")]
    Nonfinite { field: EndpointField, cell: usize },
    #[error("endpoint arithmetic exceeded its admitted capacity")]
    Capacity,
}

impl From<Capacity> for EndpointError {
    fn from(_: Capacity) -> Self {
        Self::Capacity
    }
}

/// Binds a candidate to its source audit, duration, and exact L1 error bound.
///
/// The combined numerator has units `2^-4297`. Physical-model errors and
/// native clock binding remain separate. No acceptance authority is granted.
#[derive(Debug)]
pub struct EndpointBound<'a, 'c> {
    audit: &'a Audit,
    duration: Duration,
    candidate: &'c [u64],
    jump: Register<66>,
    numerator: Register<132>,
}

impl<'a, 'c> EndpointBound<'a, 'c> {
    /// Compares exactly, without rounding the bound or choosing a tolerance policy.
    ///
    /// Initializes one fixed register, writes two limbs, and compares at most
    /// 132 limbs. It does not reserve another endpoint audit or allocate.
    pub fn assess(self, limit: EndpointLimit) -> EndpointAssessment<'a, 'c> {
        limit::assess(self, limit)
    }

    pub fn audit(&self) -> &Audit {
        self.audit
    }

    pub fn duration(&self) -> Duration {
        self.duration
    }

    pub fn candidate(&self) -> &[u64] {
        self.candidate
    }

    /// Exact distance from `x + h*d`, in units of `2^-2148`.
    pub fn jump_numerator(&self) -> &Register<66> {
        &self.jump
    }

    pub fn numerator(&self) -> &Register<132> {
        &self.numerator
    }
}

fn finite(word: u64, field: EndpointField, cell: usize) -> Result<Finite, EndpointError> {
    match Finite::from_bits(word) {
        Some(value) => Ok(value),
        None => Err(EndpointError::Nonfinite { field, cell }),
    }
}

fn cell_jump(
    source: Finite,
    derivative: Finite,
    candidate: Finite,
    duration: Nonnegative,
) -> Result<Register<66>, EndpointError> {
    let mut sum = SignedSum {
        positive: Register { limbs: [0; 66] },
        negative: Register { limbs: [0; 66] },
    };
    sum.product(Nonnegative::ONE, candidate, false)?;
    sum.product(Nonnegative::ONE, source, true)?;
    sum.product(duration, derivative, true)?;
    Ok(sum.magnitude())
}

fn jump(bound: &AffineBound<'_>, candidate: &[u64]) -> Result<Register<66>, EndpointError> {
    let words = bound.audit.words();
    if candidate.len() != words.source.len() {
        return Err(EndpointError::Shape {
            expected: words.source.len(),
            actual: candidate.len(),
        });
    }
    jump_cells(
        words.source,
        words.derivative,
        candidate,
        bound.duration.magnitude(),
    )
}

fn jump_cells(
    source: &[u64],
    derivative: &[u64],
    candidate: &[u64],
    duration: Nonnegative,
) -> Result<Register<66>, EndpointError> {
    let mut numerator = Register { limbs: [0; 66] };
    let mut cell = 0;
    while cell < candidate.len() {
        let source = finite(source[cell], EndpointField::Source, cell)?;
        let derivative = finite(derivative[cell], EndpointField::Derivative, cell)?;
        let candidate = finite(candidate[cell], EndpointField::Candidate, cell)?;
        let residual = cell_jump(source, derivative, candidate, duration)?;
        add(&mut numerator, &residual)?;
        cell += 1;
    }
    Ok(numerator)
}

impl EndpointAttempt {
    pub(super) fn evaluate<'a, 'c>(
        self,
        bound: &AffineBound<'a>,
        candidate: &'c [u64],
    ) -> Result<EndpointBound<'a, 'c>, EndpointError> {
        let jump = jump(bound, candidate)?;
        let aligned = place(&jump, 2149);
        let mut numerator = bound.numerator.clone();
        if numerator.overflowing_add(&aligned) {
            return Err(EndpointError::Capacity);
        }
        Ok(EndpointBound {
            audit: bound.audit,
            duration: bound.duration,
            candidate,
            jump,
            numerator,
        })
    }
}
