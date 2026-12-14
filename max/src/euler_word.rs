//! Bounded exact replay of rational backward Euler traces.
//!
//! Each step supplies its generator and endpoint. Replay checks the adjacent
//! state equation in chronological order with exact integer arithmetic.
//! Positive semidefiniteness and an exact-flow read cap are separate claims
//! about the submitted generators, read, and initial state.
//! The `euler-word` extraction target captures the verifier and its evidence
//! accessors for the Lean cap transfer.

#![allow(
    clippy::question_mark,
    reason = "Keep refusal branches explicit for extraction."
)]

use std::fmt;

/// The largest supported state dimension.
pub const MAX_DIMENSION: usize = 32;

/// The maximum number of submitted steps.
pub const MAX_STEPS: usize = 64;

/// A submitted vector with a common denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State<'a> {
    /// The coordinates in state order.
    pub numerators: &'a [i64],
    /// The positive denominator checked by replay.
    pub denominator: u32,
}

/// A submitted loss generator with a common denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Generator<'a> {
    /// All entries of the square matrix in row-major order.
    numerators: &'a [i64],
    /// The positive denominator checked by replay.
    denominator: u32,
}

/// A submitted nonnegative step duration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Duration {
    /// The nonnegative numerator.
    pub numerator: u32,
    /// The positive denominator checked by replay.
    pub denominator: u32,
}

/// A generator and the claimed endpoint of one backward Euler step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Step<'a> {
    generator: Generator<'a>,
    duration: Duration,
    next: State<'a>,
}

/// Rational denominators and duration for a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepHeader {
    /// The positive denominator of the row-major generator.
    pub generator_denominator: u32,
    /// The nonnegative duration.
    pub duration: Duration,
    /// The positive denominator of the endpoint.
    pub next_denominator: u32,
}

/// A submitted trace in chronological order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Word<'a> {
    /// The state before the first step. Its length determines the dimension.
    pub initial: State<'a>,
    /// The denominator and duration records in step order.
    pub steps: &'a [StepHeader],
    /// Concatenated row-major matrices, each with dimension squared entries.
    pub generators: &'a [i64],
    /// Concatenated endpoint vectors, each with dimension entries.
    pub endpoints: &'a [i64],
}

/// Evidence that the exact borrowed trace passed replay.
#[derive(Clone, Copy, Debug)]
pub struct Admitted<'a> {
    word: Word<'a>,
    terminal: State<'a>,
}

impl<'a> Admitted<'a> {
    /// The exact input checked by replay, including its generators.
    pub const fn word(&self) -> Word<'a> {
        self.word
    }

    /// The checked endpoint. An empty word ends at its initial state.
    pub const fn terminal(&self) -> State<'a> {
        self.terminal
    }
}

/// A refusal to admit a submitted trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The submitted dimension is outside `1..=MAX_DIMENSION`.
    Dimension,
    /// The trace exceeds the step limit.
    TooManySteps,
    /// The initial state denominator is zero.
    InitialDenominator,
    /// The endpoint buffer does not contain one full vector per step.
    EndpointShape,
    /// The generator buffer does not contain one full square matrix per step.
    GeneratorShape,
    /// The endpoint denominator is zero at this zero-based step.
    StateDenominator(usize),
    /// The generator denominator is zero at this zero-based step.
    GeneratorDenominator(usize),
    /// The duration denominator is zero at this zero-based step.
    DurationDenominator(usize),
    /// Former refusal for a cleared equation that exceeds checked arithmetic.
    ///
    /// Replay now resolves these rows with exact residue checks.
    StepOverflow {
        /// The zero-based step index.
        step: usize,
        /// The zero-based row index.
        row: usize,
    },
    /// The cleared step equation fails.
    StepIdentity {
        /// The zero-based step index.
        step: usize,
        /// The zero-based row index.
        row: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Dimension => write!(f, "state dimension must be in 1..={MAX_DIMENSION}"),
            Self::TooManySteps => write!(f, "word exceeds the {MAX_STEPS}-step limit"),
            Self::InitialDenominator => f.write_str("initial state denominator is zero"),
            Self::EndpointShape => f.write_str("endpoint buffer has the wrong length"),
            Self::GeneratorShape => f.write_str("generator buffer has the wrong length"),
            Self::StateDenominator(step) => write!(f, "step {step} endpoint denominator is zero"),
            Self::GeneratorDenominator(step) => {
                write!(f, "step {step} generator denominator is zero")
            }
            Self::DurationDenominator(step) => {
                write!(f, "step {step} duration denominator is zero")
            }
            Self::StepOverflow { step, row } => {
                write!(f, "step {step} row {row} arithmetic overflow")
            }
            Self::StepIdentity { step, row } => {
                write!(f, "step {step} row {row} fails the Euler identity")
            }
        }
    }
}

impl std::error::Error for Error {}

/// Admit a rational trace satisfying the backward Euler equations.
///
/// Rational parts may be unreduced. Replay borrows the trace without allocation.
///
/// # Errors
/// Rejects a dimension outside the supported range, an oversized word, or a
/// zero initial denominator. The buffer lengths are checked before traversal
/// and each step checks its denominators before its row equations. A row that
/// exceeds checked arithmetic is tested exactly using four fixed residues.
pub fn verify(word: Word<'_>) -> Result<Admitted<'_>, Error> {
    let dimension = word.initial.numerators.len();
    if dimension == 0 {
        return Err(Error::Dimension);
    }
    if dimension > MAX_DIMENSION {
        return Err(Error::Dimension);
    }
    let count = word.steps.len();
    if count > MAX_STEPS {
        return Err(Error::TooManySteps);
    }
    if word.initial.denominator == 0 {
        return Err(Error::InitialDenominator);
    }
    // The dimension and step caps bound all lengths and offsets.
    let width = dimension * dimension;
    if word.generators.len() != count * width {
        return Err(Error::GeneratorShape);
    }
    if word.endpoints.len() != count * dimension {
        return Err(Error::EndpointShape);
    }
    if let Err(error) = replay_steps(word, dimension, width) {
        return Err(error);
    }
    Ok(Admitted {
        word,
        terminal: state_after(word, dimension, count),
    })
}

fn endpoint<'a>(word: Word<'a>, dimension: usize, step: usize, denominator: u32) -> State<'a> {
    let start = step * dimension;
    State {
        numerators: &word.endpoints[start..start + dimension],
        denominator,
    }
}

fn state_after<'a>(word: Word<'a>, dimension: usize, count: usize) -> State<'a> {
    if count == 0 {
        word.initial
    } else {
        let step = count - 1;
        endpoint(word, dimension, step, word.steps[step].next_denominator)
    }
}

fn check_at(word: Word<'_>, dimension: usize, width: usize, index: usize) -> Result<(), Error> {
    let current = state_after(word, dimension, index);
    let header = word.steps[index];
    let start = index * width;
    let step = Step {
        generator: Generator {
            numerators: &word.generators[start..start + width],
            denominator: header.generator_denominator,
        },
        next: endpoint(word, dimension, index, header.next_denominator),
        duration: header.duration,
    };
    check_step(current, step, index)
}

fn replay_steps(word: Word<'_>, dimension: usize, width: usize) -> Result<(), Error> {
    let mut index = 0;
    while index < word.steps.len() {
        if let Err(error) = check_at(word, dimension, width, index) {
            return Err(error);
        }
        index += 1;
    }
    Ok(())
}

fn check_step(current: State<'_>, step: Step<'_>, index: usize) -> Result<(), Error> {
    let dimension = current.numerators.len();
    if step.next.denominator == 0 {
        return Err(Error::StateDenominator(index));
    }
    if step.generator.denominator == 0 {
        return Err(Error::GeneratorDenominator(index));
    }
    if step.duration.denominator == 0 {
        return Err(Error::DurationDenominator(index));
    }

    let mut row = 0;
    while row < dimension {
        if let Err(error) = check_step_coordinate(current, step, index, row) {
            return Err(error);
        }
        row += 1;
    }
    Ok(())
}

fn check_step_coordinate(
    current: State<'_>,
    step: Step<'_>,
    index: usize,
    row: usize,
) -> Result<(), Error> {
    let equal = match checked_row_identity(current, step, row) {
        Some(equal) => equal,
        None => residue_row_identity(current, step, row),
    };
    if !equal {
        return Err(Error::StepIdentity { step: index, row });
    }
    Ok(())
}

fn checked_row_identity(current: State<'_>, step: Step<'_>, row: usize) -> Option<bool> {
    // Clear the generator and duration denominators on both sides.
    let scale = step.duration.denominator as i128 * step.generator.denominator as i128;
    let scaled_current = current.numerators[row] as i128 * step.next.denominator as i128;
    let Some(left) = scaled_current.checked_mul(scale) else {
        return None;
    };
    let Some(dot) = row_dot(step.generator, step.next, row) else {
        return None;
    };
    let Some(drift) = dot.checked_mul(step.duration.numerator as i128) else {
        return None;
    };
    // One i64 numerator times two u32 denominators fits in i128.
    let scaled_next = step.next.numerators[row] as i128 * scale;
    let Some(next) = scaled_next.checked_add(drift) else {
        return None;
    };
    let Some(right) = next.checked_mul(current.denominator as i128) else {
        return None;
    };
    Some(left == right)
}

fn row_dot(generator: Generator<'_>, state: State<'_>, row: usize) -> Option<i128> {
    let dimension = state.numerators.len();
    let offset = row * dimension;
    let mut column = 0;
    let mut dot = 0_i128;
    while column < dimension {
        let term = generator.numerators[offset + column] as i128 * state.numerators[column] as i128;
        let Some(next) = dot.checked_add(term) else {
            return None;
        };
        dot = next;
        column += 1;
    }
    Some(dot)
}

fn residue_row_identity(current: State<'_>, step: Step<'_>, row: usize) -> bool {
    // The pairwise coprime moduli are all greater than 2^49. Their
    // product exceeds 2^196, a strict bound on the cleared residual.
    const BASE: i128 = 1 << 50;
    row_residual_is_zero(current, step, row, BASE)
        && row_residual_is_zero(current, step, row, BASE - 1)
        && row_residual_is_zero(current, step, row, BASE - 3)
        && row_residual_is_zero(current, step, row, BASE - 5)
}

fn row_residual_is_zero(current: State<'_>, step: Step<'_>, row: usize, modulus: i128) -> bool {
    let scale = step.duration.denominator as i128 * step.generator.denominator as i128;
    let scaled_current = current.numerators[row] as i128 * step.next.denominator as i128;
    let left = (scaled_current % modulus) * scale;
    let dot = row_dot_residue_sum(step.generator, step.next, row, modulus);
    let scaled_next = step.next.numerators[row] as i128 * scale;
    // The dot sums at most 32 residues of magnitude below 2^50.
    // After both u32 factors, the assembled residual still fits in i128.
    let right = (scaled_next % modulus + dot * step.duration.numerator as i128)
        * current.denominator as i128;
    (left - right) % modulus == 0
}

fn row_dot_residue_sum(
    generator: Generator<'_>,
    state: State<'_>,
    row: usize,
    modulus: i128,
) -> i128 {
    let dimension = state.numerators.len();
    let offset = row * dimension;
    let mut column = 0;
    let mut dot = 0_i128;
    while column < dimension {
        let term = generator.numerators[offset + column] as i128 * state.numerators[column] as i128;
        dot += term % modulus;
        column += 1;
    }
    dot
}

pub mod window;
