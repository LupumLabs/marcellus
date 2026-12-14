//! Complete-field release discrepancy over immutable stored words.

use super::{CoordinateError, Geometry};
use crate::binary64::{InvalidWord, Nonnegative};
use crate::reference::{NonZeroRegister, Register};
use std::cmp::Ordering;

/// Untrusted inputs, all on the binary64 lattice. Field order is significant.
#[derive(Debug, Clone, Copy)]
pub struct Words<'a> {
    pub source: &'a [u64],
    pub candidate: &'a [u64],
    pub length: u64,
    pub position: u64,
    pub stock: u64,
}

/// One credit reserves one complete audit of at most 64 cells, including admission.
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

/// Spent work credit; evaluating or dropping the attempt cannot refund it.
pub(crate) struct AuditAttempt {
    _private: (),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Component {
    Length,
    Position,
    Stock,
    Source { cell: usize },
    Candidate { cell: usize },
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum AuditError {
    #[error("release audit credit exhausted")]
    Exhausted,
    #[error("release audit requires 3..=64 cells, received {actual}")]
    Dimension { actual: usize },
    #[error("release field lengths differ: source {source_cells}, candidate {candidate_cells}")]
    Shape {
        source_cells: usize,
        candidate_cells: usize,
    },
    #[error("nonfinite release word at {component:?}")]
    Nonfinite { component: Component },
    #[error("negative release word at {component:?}")]
    Negative { component: Component },
    #[error("release {component:?} must be positive")]
    Zero { component: Component },
    #[error(transparent)]
    Coordinate(#[from] CoordinateError),
    #[error("release arithmetic exceeded its admitted capacity")]
    Capacity,
}

/// Exact distance is `numerator / (2^1074 * scaled_length)`.
///
/// Retains the audited inputs. This result grants no installation authority and
/// does not identify a native preparation or establish a translation theorem.
#[derive(Debug)]
pub struct Residual<'a> {
    words: Words<'a>,
    scaled_length: Register<33>,
    numerator: Register<66>,
}

impl<'a> Residual<'a> {
    pub fn words(&self) -> &Words<'a> {
        &self.words
    }

    pub fn numerator(&self) -> &Register<66> {
        &self.numerator
    }

    pub fn scaled_length(&self) -> &Register<33> {
        &self.scaled_length
    }
}

enum Difference {
    Increase(Register<33>),
    Decrease(Register<33>),
}

impl Difference {
    fn magnitude(&self) -> &Register<33> {
        match self {
            Self::Increase(value) | Self::Decrease(value) => value,
        }
    }
}

struct Workspace {
    off_support: Register<33>,
    left: Difference,
    right: Difference,
}

fn admit(word: u64, component: Component) -> Result<Nonnegative, AuditError> {
    match Nonnegative::from_bits(word) {
        Ok(value) => Ok(value),
        Err(InvalidWord::Nonfinite) => Err(AuditError::Nonfinite { component }),
        Err(InvalidWord::Negative) => Err(AuditError::Negative { component }),
    }
}

fn positive(word: u64, component: Component) -> Result<Nonnegative, AuditError> {
    let value = admit(word, component)?;
    if value.parts().0 == 0 {
        return Err(AuditError::Zero { component });
    }
    Ok(value)
}

pub(in crate::reference) fn register(word: Nonnegative) -> Register<33> {
    let (significand, shift) = word.parts();
    let source = Register::from_limbs([significand]);
    shifted(&source, shift)
}

fn shifted<const INPUT: usize, const OUTPUT: usize>(
    source: &Register<INPUT>,
    shift: usize,
) -> Register<OUTPUT> {
    let mut result = Register { limbs: [0; OUTPUT] };
    let mut index = 0;
    while index < OUTPUT {
        result.limbs[index] = source.shifted_limb(shift, index);
        index += 1;
    }
    result
}

fn difference(source: Nonnegative, candidate: Nonnegative) -> Difference {
    let mut source = register(source);
    let mut candidate = register(candidate);
    if matches!(candidate.compare(&source), Ordering::Less) {
        source.subtract(&candidate);
        Difference::Decrease(source)
    } else {
        candidate.subtract(&source);
        Difference::Increase(candidate)
    }
}

fn add<const N: usize>(target: &mut Register<N>, value: &Register<N>) -> Result<(), AuditError> {
    if target.overflowing_add(value) {
        Err(AuditError::Capacity)
    } else {
        Ok(())
    }
}

fn extend_product(low: &Register<33>, high: u64) -> Register<34> {
    let mut full = Register { limbs: [0; 34] };
    let mut index = 0;
    while index < 33 {
        full.limbs[index] = low.limbs[index];
        index += 1;
    }
    full.limbs[33] = high;
    full
}

pub(in crate::reference) fn product(value: &Register<33>, factor: Nonnegative) -> Register<66> {
    let (significand, shift) = factor.parts();
    let (low, high) = value.mul_word(significand);
    let full = extend_product(&low, high);
    // Even a full 33-limb input times an admitted word needs fewer than 4224 bits.
    shifted(&full, shift)
}

fn support_error(
    difference: Difference,
    weight: &Register<33>,
    length: Nonnegative,
    stock: Nonnegative,
) -> Result<Register<66>, AuditError> {
    let mut actual = product(difference.magnitude(), length);
    let mut ideal = product(weight, stock);
    match difference {
        Difference::Decrease(_) => {
            add(&mut actual, &ideal)?;
            Ok(actual)
        }
        Difference::Increase(_) => {
            if matches!(actual.compare(&ideal), Ordering::Less) {
                ideal.subtract(&actual);
                Ok(ideal)
            } else {
                actual.subtract(&ideal);
                Ok(actual)
            }
        }
    }
}

fn collect(
    source: &[u64],
    candidate: &[u64],
    left: usize,
    right: usize,
) -> Result<Workspace, AuditError> {
    let mut workspace = Workspace {
        off_support: Register { limbs: [0; 33] },
        left: Difference::Increase(Register { limbs: [0; 33] }),
        right: Difference::Increase(Register { limbs: [0; 33] }),
    };
    let mut cell = 0;
    while cell < source.len() {
        let before = admit(source[cell], Component::Source { cell })?;
        let after = admit(candidate[cell], Component::Candidate { cell })?;
        let delta = difference(before, after);
        if cell == left {
            workspace.left = delta;
        } else if cell == right {
            workspace.right = delta;
        } else {
            add(&mut workspace.off_support, delta.magnitude())?;
        }
        cell += 1;
    }
    Ok(workspace)
}

impl AuditAttempt {
    pub(crate) fn evaluate(self, words: Words<'_>) -> Result<Residual<'_>, AuditError> {
        let (scaled_length, numerator) = compute(words)?;
        Ok(Residual {
            words,
            scaled_length,
            numerator,
        })
    }
}

/// Reserves work before validation; every subsequent refusal spends that credit.
///
/// Runs synchronously with fixed-width scratch and no allocation or cancellation
/// points. Input borrows remain immutable, and no partial result escapes.
pub fn evaluate<'a>(
    words: Words<'a>,
    budget: &mut AuditBudget,
) -> Result<Residual<'a>, AuditError> {
    budget.charge()?.evaluate(words)
}

fn compute(words: Words<'_>) -> Result<(Register<33>, Register<66>), AuditError> {
    let cells = words.source.len();
    match cells {
        3..=64 => {}
        _ => return Err(AuditError::Dimension { actual: cells }),
    }
    if words.candidate.len() != cells {
        return Err(AuditError::Shape {
            source_cells: cells,
            candidate_cells: words.candidate.len(),
        });
    }
    let length = positive(words.length, Component::Length)?;
    let scaled_length = register(length);
    let divisor = match NonZeroRegister::new(scaled_length.clone()) {
        Some(divisor) => divisor,
        None => {
            return Err(AuditError::Zero {
                component: Component::Length,
            });
        }
    };
    let geometry = Geometry::new(cells, divisor)?;
    let position = register(admit(words.position, Component::Position)?);
    let coordinate = geometry.locate(&position)?;
    let stock = positive(words.stock, Component::Stock)?;
    let left = coordinate.left();
    let right = (left + 1) % cells;
    let workspace = collect(words.source, words.candidate, left, right)?;
    let mut numerator = product(&workspace.off_support, length);
    let mut left_weight = scaled_length.clone();
    left_weight.subtract(coordinate.remainder());
    let left_error = support_error(workspace.left, &left_weight, length, stock)?;
    add(&mut numerator, &left_error)?;
    let right_error = support_error(workspace.right, coordinate.remainder(), length, stock)?;
    add(&mut numerator, &right_error)?;
    Ok((scaled_length, numerator))
}
