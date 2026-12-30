//! Exact replay of rational implicit Euler steps for the fixed two-mode guard-face model.
//!
//! A word records its initial state and the endpoint of each chronological
//! step. Replay checks the implicit Euler identities against the generators in
//! [`crate::replay::euler::guard_face_envelope_replay`]. It also checks that the terminal displacement of
//! coordinate 2 squared is at most the read multiplier squared times the
//! Euclidean energy loss between the submitted endpoints.

#![allow(
    clippy::question_mark,
    reason = "Keep refusal branches explicit for extraction."
)]

use std::fmt;

use crate::guard_face_envelope_replay::{MATRIX_SCALE, Mode, lifted_generator_numerator};

/// The maximum number of submitted steps.
pub const MAX_STEPS: usize = 64;

/// Submitted coordinates over a common denominator, checked by [`verify`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    /// The signed numerator of each coordinate.
    pub numerators: [i64; 3],
    /// The shared denominator.
    pub denominator: u32,
}

/// A submitted nonnegative ratio. [`verify`] checks its denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ratio {
    /// The nonnegative numerator.
    pub numerator: u32,
    /// The denominator.
    pub denominator: u32,
}

/// One implicit Euler step from the preceding state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    /// The fixed generator used for this step.
    pub mode: Mode,
    /// The nonnegative step duration.
    pub duration: Ratio,
    /// The claimed state after the step.
    pub next: State,
}

/// A submitted Euler trace, ordered from the initial state to the terminal state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Word<'a> {
    /// The state before the first step.
    pub initial: State,
    /// The steps in chronological order.
    pub steps: &'a [Step],
    /// The claimed upper bound on every step duration.
    pub max_duration: Ratio,
    /// The claimed multiplier of the square root of terminal energy loss.
    pub read_multiplier: Ratio,
}

/// Evidence bound to the exact word checked by [`verify`].
#[derive(Clone, Copy, Debug)]
pub struct Admitted<'a> {
    word: Word<'a>,
}

impl<'a> Admitted<'a> {
    /// The submitted word checked against the fixed two-mode guard-face model.
    pub const fn word(&self) -> Word<'a> {
        self.word
    }
}

/// A refusal to admit a submitted word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The word exceeds [`MAX_STEPS`].
    TooManySteps,
    /// The initial state's denominator is zero.
    InitialDenominator,
    /// The maximum duration's denominator is zero.
    MaxDurationDenominator,
    /// The read multiplier's denominator is zero.
    ReadMultiplierDenominator,
    /// The duration denominator at this zero-based step is zero.
    DurationDenominator(usize),
    /// The endpoint denominator at this zero-based step is zero.
    StateDenominator(usize),
    /// The duration at this zero-based step exceeds the maximum.
    DurationLimit(usize),
    /// A cross-product in a step identity exceeds the arithmetic range.
    StepOverflow {
        /// The zero-based step index.
        step: usize,
        /// The zero-based coordinate index.
        coordinate: usize,
    },
    /// A submitted endpoint fails an implicit Euler identity.
    StepIdentity {
        /// The zero-based step index.
        step: usize,
        /// The zero-based coordinate index.
        coordinate: usize,
    },
    /// An intermediate in the terminal energy subtraction exceeds the arithmetic range.
    EnergyOverflow,
    /// The terminal energy exceeds the initial energy.
    NegativeLoss,
    /// An intermediate in the terminal read comparison exceeds the arithmetic range.
    ReadOverflow,
    /// The terminal squared read displacement exceeds the claimed bound.
    ReadBound,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::TooManySteps => write!(f, "word exceeds the {MAX_STEPS}-step limit"),
            Self::InitialDenominator => f.write_str("initial state denominator is zero"),
            Self::MaxDurationDenominator => f.write_str("maximum duration denominator is zero"),
            Self::ReadMultiplierDenominator => f.write_str("read multiplier denominator is zero"),
            Self::DurationDenominator(step) => {
                write!(f, "step {step} duration denominator is zero")
            }
            Self::StateDenominator(step) => write!(f, "step {step} endpoint denominator is zero"),
            Self::DurationLimit(step) => write!(f, "step {step} exceeds the maximum duration"),
            Self::StepOverflow { step, coordinate } => {
                write!(
                    f,
                    "step {step} coordinate {coordinate} cross-product overflow"
                )
            }
            Self::StepIdentity { step, coordinate } => {
                write!(
                    f,
                    "step {step} coordinate {coordinate} fails the Euler identity"
                )
            }
            Self::EnergyOverflow => f.write_str("terminal energy subtraction overflow"),
            Self::NegativeLoss => f.write_str("terminal energy exceeds initial energy"),
            Self::ReadOverflow => f.write_str("terminal read comparison overflow"),
            Self::ReadBound => f.write_str("terminal squared read displacement exceeds the bound"),
        }
    }
}

impl std::error::Error for Error {}

/// Admit a bounded rational implicit Euler trace for the fixed two-mode guard-face model.
///
/// Rational parts may be unreduced. An empty trace has the initial state as
/// its terminal state. Zero energy loss is admissible when the read is fixed.
///
/// # Errors
///
/// Returns the first failure in replay order. The maximum length and
/// word-level denominators are checked before traversal. Each step validates
/// its denominators and duration limit before the coordinate identities.
/// The energy and read comparison runs after all steps pass. Checked
/// arithmetic can refuse an otherwise exact word when an intermediate exceeds
/// its range.
pub fn verify(word: Word<'_>) -> Result<Admitted<'_>, Error> {
    if word.steps.len() > MAX_STEPS {
        return Err(Error::TooManySteps);
    }
    if word.initial.denominator == 0 {
        return Err(Error::InitialDenominator);
    }
    if word.max_duration.denominator == 0 {
        return Err(Error::MaxDurationDenominator);
    }
    if word.read_multiplier.denominator == 0 {
        return Err(Error::ReadMultiplierDenominator);
    }

    let current = match replay_steps(word.initial, word.steps, word.max_duration) {
        Ok(current) => current,
        Err(error) => return Err(error),
    };
    if let Err(error) = check_read(word.initial, current, word.read_multiplier) {
        return Err(error);
    }
    Ok(Admitted { word })
}

fn replay_steps(initial: State, steps: &[Step], max_duration: Ratio) -> Result<State, Error> {
    let mut index = 0;
    let mut current = initial;
    while index < steps.len() {
        let step = steps[index];
        if let Err(error) = check_step(current, step, index, max_duration) {
            return Err(error);
        }
        current = step.next;
        index += 1;
    }
    Ok(current)
}

fn check_step(current: State, step: Step, index: usize, max_duration: Ratio) -> Result<(), Error> {
    if step.duration.denominator == 0 {
        return Err(Error::DurationDenominator(index));
    }
    if step.next.denominator == 0 {
        return Err(Error::StateDenominator(index));
    }
    // The products of two u32 values fit in u64.
    let duration = step.duration.numerator as u64 * max_duration.denominator as u64;
    let limit = max_duration.numerator as u64 * step.duration.denominator as u64;
    if duration > limit {
        return Err(Error::DurationLimit(index));
    }
    if let Err(error) = check_step_coordinate(current, step, index, 0) {
        return Err(error);
    }
    if let Err(error) = check_step_coordinate(current, step, index, 1) {
        return Err(error);
    }
    check_step_coordinate(current, step, index, 2)
}

fn check_step_coordinate(
    current: State,
    step: Step,
    index: usize,
    coordinate: usize,
) -> Result<(), Error> {
    // The lifted entries have magnitude at most 50. Before the final
    // denominator products, both sides have magnitude below 2^104.
    let scaled_duration_den = MATRIX_SCALE as i128 * step.duration.denominator as i128;
    let scaled_current = current.numerators[coordinate] as i128 * step.next.denominator as i128;
    let Some(left) = scaled_current.checked_mul(scaled_duration_den) else {
        return Err(Error::StepOverflow {
            step: index,
            coordinate,
        });
    };
    let lifted = lifted_dot(step.mode, step.next.numerators, coordinate);
    let scaled_next = scaled_duration_den * step.next.numerators[coordinate] as i128
        - step.duration.numerator as i128 * lifted;
    let Some(right) = scaled_next.checked_mul(current.denominator as i128) else {
        return Err(Error::StepOverflow {
            step: index,
            coordinate,
        });
    };
    if left != right {
        return Err(Error::StepIdentity {
            step: index,
            coordinate,
        });
    }
    Ok(())
}

fn lifted_dot(mode: Mode, numerators: [i64; 3], row: usize) -> i128 {
    lifted_generator_numerator(mode, row, 0) as i128 * numerators[0] as i128
        + lifted_generator_numerator(mode, row, 1) as i128 * numerators[1] as i128
        + lifted_generator_numerator(mode, row, 2) as i128 * numerators[2] as i128
}

fn endpoint_coordinates(initial: State, terminal: State, coordinate: usize) -> (i128, i128) {
    // Both coordinates use the product of the endpoint denominators. The
    // scaled values have magnitude below 2^95, so sums and differences fit.
    (
        initial.numerators[coordinate] as i128 * terminal.denominator as i128,
        terminal.numerators[coordinate] as i128 * initial.denominator as i128,
    )
}

fn energy_loss_term(initial: State, terminal: State, coordinate: usize) -> Option<i128> {
    let (x, y) = endpoint_coordinates(initial, terminal, coordinate);
    (x - y).checked_mul(x + y)
}

fn check_read(initial: State, terminal: State, read_multiplier: Ratio) -> Result<(), Error> {
    let Some(first) = energy_loss_term(initial, terminal, 0) else {
        return Err(Error::EnergyOverflow);
    };
    let Some(second) = energy_loss_term(initial, terminal, 1) else {
        return Err(Error::EnergyOverflow);
    };
    let Some(third) = energy_loss_term(initial, terminal, 2) else {
        return Err(Error::EnergyOverflow);
    };
    let Some(planar) = first.checked_add(second) else {
        return Err(Error::EnergyOverflow);
    };
    let Some(loss) = planar.checked_add(third) else {
        return Err(Error::EnergyOverflow);
    };
    if loss < 0 {
        return Err(Error::NegativeLoss);
    }

    let (x, y) = endpoint_coordinates(initial, terminal, 2);
    let drift = x - y;
    let Some(read_square) = drift.checked_mul(drift) else {
        return Err(Error::ReadOverflow);
    };
    let numerator = read_multiplier.numerator as i128;
    let denominator = read_multiplier.denominator as i128;
    let Some(left) = read_square.checked_mul(denominator * denominator) else {
        return Err(Error::ReadOverflow);
    };
    let Some(right) = loss.checked_mul(numerator * numerator) else {
        return Err(Error::ReadOverflow);
    };
    if left > right {
        return Err(Error::ReadBound);
    }
    Ok(())
}
