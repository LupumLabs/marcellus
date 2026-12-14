//! Exact bounded replay of the rank-one gyroscopic pencil witnesses.

use core::fmt;

mod kernel;

pub use kernel::{Ratio, Symmetric4, Witness, WitnessAudit, WitnessError};

impl fmt::Display for WitnessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("strict parameter domain or input bound failed"),
            Self::MatrixBound => f.write_str("shifted grid matrix exceeds determinant entry bound"),
            Self::Storage => f.write_str("could not certify I/2 < U < 2I"),
            Self::PencilAtW => f.write_str("could not certify strict pencil positivity at W"),
            Self::PencilAtV => f.write_str("could not certify strict pencil positivity at V"),
        }
    }
}

impl std::error::Error for WitnessError {}

/// Verify `I/2 < U < 2I` and strict positivity of both `G_W - margin I` and
/// `G_V - margin I` for the normalized pencil.
///
/// `a`, `b`, and the normalized coupling fix the upper-triangular entries of `S`
/// to `S[0,1] = a`, `S[2,3] = b`, `S[0,2] = -1`, with all other strict upper
/// entries zero. `P1` and `P2` project onto the first and last two coordinates,
/// respectively. With `Q = U - (6/5) I` and `B = I - (3/2) U`, the pencil is
/// `G_omega = 2 omega (US - SU) - P1 + (7/5) P2 - N`, where
/// `N = (15/4) Q P2 Q + ((4/3 - t) / t) U P1 U + ((4/3 - t) / (t - 1)) B P2 B`.
/// `V` is computed as `W rho`.
///
/// Each rational matrix entry is reconstructed as a sum of signed fractions.
/// Integer floors on a `2^-28` grid and a diagonal shift certify matrix lower
/// bounds in PSD order. The checker applies the strict Sylvester test to these
/// lower bounds.
///
/// Denominators may be unreduced and must be positive. The bounds are `10^12`
/// for `U`, `t`, and the margin, `10^9` for `a`, `b`, and `rho`, and `10^6`
/// for `W`. The checker also requires each `|U_ij|`, `|a|`, and `|b|` to be at
/// most `2`, each of `W` and the margin to be in `(0, 4]`, and each entry of the
/// shifted grid matrices to be of magnitude at most `2^30` in grid units.
pub fn verify_witness(witness: Witness) -> Result<WitnessAudit, WitnessError> {
    kernel::verify_witness(witness)
}
