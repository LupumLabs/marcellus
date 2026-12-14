//! Separately rounded transfer between two distinct cell accumulators.

use super::operations::FiniteBinary64;

pub mod periodic;
pub mod shared_remesh;

/// The first operation whose rounded result is infinite.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FaceOverflow {
    RightProduct,
    LeftProduct,
    Flux,
    LeftAccumulator,
    RightAccumulator,
}

/// A shared finite flux and both finite updated accumulators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FaceUpdate {
    flux: FiniteBinary64,
    left: FiniteBinary64,
    right: FiniteBinary64,
}

impl FaceUpdate {
    pub fn flux(self) -> FiniteBinary64 {
        self.flux
    }

    pub fn left(self) -> FiniteBinary64 {
        self.left
    }

    pub fn right(self) -> FiniteBinary64 {
        self.right
    }
}

/// Evaluates one face in native RHS source order, with one rounding per operation.
///
/// Accumulators represent distinct cells. Signed finite coefficients are accepted;
/// physical rate validation belongs to the transport constructor. No caller state
/// changes on overflow, and this reference grants no authority to install a result.
pub fn face(
    right_rate: FiniteBinary64,
    left_rate: FiniteBinary64,
    left_value: FiniteBinary64,
    right_value: FiniteBinary64,
    left_accumulator: FiniteBinary64,
    right_accumulator: FiniteBinary64,
) -> Result<FaceUpdate, FaceOverflow> {
    let right_product = match FiniteBinary64::from_bits(right_rate.multiply(left_value)) {
        Some(value) => value,
        None => return Err(FaceOverflow::RightProduct),
    };
    let left_product = match FiniteBinary64::from_bits(left_rate.multiply(right_value)) {
        Some(value) => value,
        None => return Err(FaceOverflow::LeftProduct),
    };
    let flux = match FiniteBinary64::from_bits(right_product.subtract(left_product)) {
        Some(value) => value,
        None => return Err(FaceOverflow::Flux),
    };
    let left = match FiniteBinary64::from_bits(left_accumulator.subtract(flux)) {
        Some(value) => value,
        None => return Err(FaceOverflow::LeftAccumulator),
    };
    let right = match FiniteBinary64::from_bits(right_accumulator.add(flux)) {
        Some(value) => value,
        None => return Err(FaceOverflow::RightAccumulator),
    };
    Ok(FaceUpdate { flux, left, right })
}
