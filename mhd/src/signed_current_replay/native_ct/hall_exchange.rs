//! Bounded Hall guide exchange on the six-layer periodic unit-cell strip.
//!
//! The guide is `(0, 0, 1)`, the coefficient is `[1, 1, 2, 2, 1, 1]`,
//! and the normalized time window is `[0, 1]`. Each transverse triple
//! expands as `[u₀, -u₀, u₁, -u₁, u₂, -u₂]`. At unit total squared
//! length the field has energy four, reduces to the guide, and has zero
//! initial fluctuation helicity. The coarse guide is stationary.
//!
//! The continuous native ODE and one exact implicit midpoint step span
//! the same window. Their signed exchanges have distinct receipt types.

use std::{error::Error, fmt, num::NonZeroU16};

mod kernel;

#[cfg(test)]
mod tests;

/// A signed energy-four checkpoint in the fixed strip's discarded pairs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    scale: NonZeroU16,
    x: [i16; 3],
    y: [i16; 3],
}

/// The signed coordinates have the wrong total squared length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckpointError {
    /// Sum of the six squared mantissas.
    pub squared_length: i64,
    /// Square of the supplied coordinate scale.
    pub required_squared_length: u64,
}

impl fmt::Display for CheckpointError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "strip checkpoint squared length {} must equal {}",
            self.squared_length, self.required_squared_length
        )
    }
}

impl Error for CheckpointError {}

impl Checkpoint {
    /// Admit the transverse mantissas with common denominator `scale`.
    /// Their six squares must sum to `scale²`.
    pub fn new(scale: NonZeroU16, x: [i16; 3], y: [i16; 3]) -> Result<Self, CheckpointError> {
        let (squared_length, _, _) = contractions(x, y);
        let required_squared_length = scale_squared(scale);
        if squared_length != required_squared_length as i64 {
            return Err(CheckpointError {
                squared_length,
                required_squared_length,
            });
        }
        Ok(Self { scale, x, y })
    }

    /// Common positive coordinate denominator.
    pub const fn scale(self) -> NonZeroU16 {
        self.scale
    }

    /// Signed mantissas of the x and y transverse triples, respectively.
    pub const fn mantissas(self) -> [[i16; 3]; 2] {
        [self.x, self.y]
    }

    /// Enclose the signed endpoint helicity change of the exact native ODE.
    pub fn replay_native_ode(self) -> NativeOdeReceipt {
        let (_, a, b) = contractions(self.x, self.y);
        let (lower, upper) = kernel::native_numerators(a, b);
        NativeOdeReceipt {
            checkpoint: self,
            signed_exchange: [lower, upper],
        }
    }

    /// Compute the signed exchange of the unique exact native unit midpoint step.
    pub fn replay_accepted_midpoint(self) -> AcceptedMidpointReceipt {
        let (_, a, b) = contractions(self.x, self.y);
        AcceptedMidpointReceipt {
            checkpoint: self,
            signed_exchange: kernel::midpoint_numerator(a, b),
        }
    }
}

fn contractions([x0, x1, x2]: [i16; 3], [y0, y1, y2]: [i16; 3]) -> (i64, i64, i64) {
    kernel::checkpoint(x0, x1, x2, y0, y1, y2)
}

fn scale_squared(scale: NonZeroU16) -> u64 {
    let scale = u64::from(scale.get());
    scale * scale
}

/// Outward signed exchange enclosure for the continuously evolved fine strip.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NativeOdeReceipt {
    checkpoint: Checkpoint,
    signed_exchange: [i128; 2],
}

impl NativeOdeReceipt {
    /// The admitted signed start.
    pub const fn checkpoint(self) -> Checkpoint {
        self.checkpoint
    }

    /// Lower and upper signed exchange numerators, both included.
    pub const fn exchange_numerators(self) -> [i128; 2] {
        self.signed_exchange
    }

    /// Common positive denominator of the enclosure.
    pub fn exchange_denominator(self) -> u64 {
        2_000_000 * scale_squared(self.checkpoint.scale())
    }
}

/// Exact signed exchange of the accepted unit midpoint step on the fine strip.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AcceptedMidpointReceipt {
    checkpoint: Checkpoint,
    signed_exchange: i128,
}

impl AcceptedMidpointReceipt {
    /// The admitted signed start.
    pub const fn checkpoint(self) -> Checkpoint {
        self.checkpoint
    }

    /// Signed exchange numerator.
    pub const fn exchange_numerator(self) -> i128 {
        self.signed_exchange
    }

    /// Positive denominator of the exact exchange.
    pub fn exchange_denominator(self) -> u64 {
        12_994 * scale_squared(self.checkpoint.scale())
    }
}

/// Check a scalar against every real native ODE start sharing the energy-four
/// record. The candidate and closed absolute tolerance are in millionths.
/// A false result means some compatible real start violates the tolerance.
pub fn native_ode_record_fits(candidate_millionths: i32, tolerance_millionths: u32) -> bool {
    kernel::native_record_fits(candidate_millionths, tolerance_millionths)
}
