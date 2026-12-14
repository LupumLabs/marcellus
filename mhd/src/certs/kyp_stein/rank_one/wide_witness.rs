//! Bounded exact replay of the normalized rank-one pencil with 3072-bit magnitude arithmetic.

use core::fmt;

pub(super) mod gram;
mod kernel;
mod limbs;

pub use super::grid_witness::{Ratio, Symmetric4, Witness};
pub use kernel::WideWitnessError as WitnessError;

impl fmt::Display for WitnessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("strict parameter domain or input bound failed"),
            Self::ArithmeticLimit => {
                f.write_str("exact witness arithmetic exceeded its limb capacity")
            }
            Self::Storage => f.write_str("could not certify I/2 < U < 2I"),
            Self::PencilAtW => f.write_str("could not certify strict pencil positivity at W"),
            Self::PencilAtV => f.write_str("could not certify strict pencil positivity at V"),
        }
    }
}

impl std::error::Error for WitnessError {}

/// Replay the [normalized pencil](super::grid_witness::verify_witness) by
/// clearing positive denominators and testing strict Sylvester minors exactly.
///
/// The checker derives `V = W rho`, then certifies `I/2 < U < 2I` and both
/// `G_W - margin I` and `G_V - margin I` positive definite. Rational pairs
/// may be unreduced. Each original numerator and denominator has magnitude at
/// most `2^103`. The checker also requires `|U_ij|, |a|, |b| <= 2` and
/// `W, margin <= 4`, in addition to the strict domain. All checked wide
/// intermediates must fit in 3072 magnitude bits.
pub fn verify_witness(witness: Witness) -> Result<(), WitnessError> {
    kernel::verify_witness(witness)
}

#[cfg(test)]
mod tests;
