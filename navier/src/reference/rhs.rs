//! Complete RHS discrepancy for the exact ring defined by stored rate words.

use super::{
    Register,
    signed::{Capacity, SignedSum, add},
};
use crate::binary64::{Finite, InvalidWord, Nonnegative};

/// Untrusted binary64 words in periodic cell order. Fields may be signed.
#[derive(Debug, Clone, Copy)]
pub struct Words<'a> {
    pub source: &'a [u64],
    pub derivative: &'a [u64],
    pub right_rate: u64,
    pub left_rate: u64,
}

/// One credit reserves a complete attempted RHS audit of at most 64 cells.
#[derive(Debug, PartialEq, Eq)]
pub struct AuditBudget {
    remaining: usize,
}

impl AuditBudget {
    pub const fn new(remaining: usize) -> Self {
        Self { remaining }
    }

    pub fn remaining(&self) -> usize {
        self.remaining
    }

    pub(crate) fn charge(&mut self) -> Result<AuditAttempt, AuditError> {
        if self.remaining == 0 {
            return Err(AuditError::Exhausted);
        }
        self.remaining -= 1;
        Ok(AuditAttempt { _private: () })
    }
}

/// Dropping a reserved attempt does not refund work.
pub(crate) struct AuditAttempt {
    _private: (),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Component {
    RightRate,
    LeftRate,
    Source { cell: usize },
    Derivative { cell: usize },
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum AuditError {
    #[error("RHS audit credit exhausted")]
    Exhausted,
    #[error("RHS audit requires 3..=64 cells, received {actual}")]
    Dimension { actual: usize },
    #[error("RHS field lengths differ: source {source_cells}, derivative {derivative_cells}")]
    Shape {
        source_cells: usize,
        derivative_cells: usize,
    },
    #[error("nonfinite RHS word at {component:?}")]
    Nonfinite { component: Component },
    #[error("negative RHS rate at {component:?}")]
    Negative { component: Component },
    #[error("RHS arithmetic exceeded its admitted capacity")]
    Capacity,
}

/// Exact L1 discrepancy is `numerator / 2^2148`.
///
/// Compares the supplied derivative with the exact operator of the supplied
/// rates. No constructor, native-call, tolerance or installation claim follows
/// from an arbitrary word bundle.
#[derive(Debug)]
pub struct Residual<'a> {
    words: Words<'a>,
    numerator: Register<66>,
}

impl<'a> Residual<'a> {
    pub fn words(&self) -> &Words<'a> {
        &self.words
    }

    pub fn numerator(&self) -> &Register<66> {
        &self.numerator
    }
}

fn rate(word: u64, component: Component) -> Result<Nonnegative, AuditError> {
    match Nonnegative::from_bits(word) {
        Ok(value) => Ok(value),
        Err(InvalidWord::Nonfinite) => Err(AuditError::Nonfinite { component }),
        Err(InvalidWord::Negative) => Err(AuditError::Negative { component }),
    }
}

fn finite(word: u64, component: Component) -> Result<Finite, AuditError> {
    match Finite::from_bits(word) {
        Some(value) => Ok(value),
        None => Err(AuditError::Nonfinite { component }),
    }
}

impl From<Capacity> for AuditError {
    fn from(_: Capacity) -> Self {
        Self::Capacity
    }
}

struct Admitted {
    cells: usize,
    right: Nonnegative,
    left: Nonnegative,
    source: [Finite; 64],
    derivative: [Finite; 64],
}

#[allow(clippy::manual_range_contains)] // Keep admission inside checked scalar lowering.
fn admit(words: Words<'_>) -> Result<Admitted, AuditError> {
    let cells = words.source.len();
    if cells < 3 || cells > 64 {
        return Err(AuditError::Dimension { actual: cells });
    }
    let derivative_cells = words.derivative.len();
    if derivative_cells != cells {
        return Err(AuditError::Shape {
            source_cells: cells,
            derivative_cells,
        });
    }
    let right = rate(words.right_rate, Component::RightRate)?;
    let left = rate(words.left_rate, Component::LeftRate)?;
    let (source, derivative) = fields(words)?;
    Ok(Admitted {
        cells,
        right,
        left,
        source,
        derivative,
    })
}

fn fields(words: Words<'_>) -> Result<([Finite; 64], [Finite; 64]), AuditError> {
    let cells = words.source.len();
    let mut source = [Finite::ZERO; 64];
    let mut derivative = [Finite::ZERO; 64];
    let mut cell = 0;
    while cell < cells {
        source[cell] = finite(words.source[cell], Component::Source { cell })?;
        derivative[cell] = finite(words.derivative[cell], Component::Derivative { cell })?;
        cell += 1;
    }
    Ok((source, derivative))
}

impl Admitted {
    fn residual(&self) -> Result<Register<66>, AuditError> {
        let cells = self.cells;
        let mut numerator = Register { limbs: [0; 66] };
        let mut cell = 0;
        while cell < cells {
            let residual = self.cell_residual(cell)?;
            add(&mut numerator, &residual)?;
            cell += 1;
        }
        Ok(numerator)
    }

    fn cell_residual(&self, cell: usize) -> Result<Register<66>, AuditError> {
        let previous = if cell == 0 { self.cells - 1 } else { cell - 1 };
        let next = (cell + 1) % self.cells;
        let mut sum = SignedSum {
            positive: Register { limbs: [0; 66] },
            negative: Register { limbs: [0; 66] },
        };
        sum.product(self.right, self.source[previous], false)?;
        sum.product(self.left, self.source[next], false)?;
        sum.product(self.right, self.source[cell], true)?;
        sum.product(self.left, self.source[cell], true)?;
        // Multiplication by one aligns derivative words with the product lattice.
        sum.product(Nonnegative::ONE, self.derivative[cell], true)?;
        Ok(sum.magnitude())
    }
}

fn compute(words: Words<'_>) -> Result<Register<66>, AuditError> {
    admit(words)?.residual()
}

impl AuditAttempt {
    pub(crate) fn evaluate(self, words: Words<'_>) -> Result<Residual<'_>, AuditError> {
        let numerator = compute(words)?;
        Ok(Residual { words, numerator })
    }
}

/// Charges before admission; all subsequent refusals retain the debit.
///
/// No allocation, callback or cancellation point occurs inside the audit.
pub fn evaluate<'a>(
    words: Words<'a>,
    budget: &mut AuditBudget,
) -> Result<Residual<'a>, AuditError> {
    budget.charge()?.evaluate(words)
}
