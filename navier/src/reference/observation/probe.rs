//! Exact cell averages and executed readout for the unit-height seam tent.

use super::upper::{BoundError, UpperBound};
use crate::{
    binary64::{Finite, Nonnegative},
    reference::{Register, operations::FiniteBinary64, product::product, signed::SignedSum},
};

#[derive(Debug)]
pub(crate) enum ProbeError {
    Dimension,
    Field { cell: usize },
    Arithmetic(BoundError),
}

impl From<BoundError> for ProbeError {
    fn from(error: BoundError) -> Self {
        Self::Arithmetic(error)
    }
}

pub(crate) struct Evaluation {
    pub(crate) coefficients: [u64; 64],
    pub(crate) value: u64,
    pub(crate) evaluation: Register<66>,
    pub(crate) coefficient: UpperBound,
    pub(crate) norm: UpperBound,
}

/// Cell averages of `max(1 - 4 dist(x, 0)/L, 0)`; denominator is `8*N`.
#[allow(clippy::manual_range_contains)] // Retain scalar branches in the source graph.
pub(crate) fn coefficient_ratio(cells: usize, cell: usize) -> Option<(u64, u64)> {
    if cells < 3 || cells > 64 || cell >= cells {
        return None;
    }
    let n = cells as u64;
    let mirror = cells - cell;
    let d = if cell <= mirror { cell } else { mirror } as u64;
    let numerator = if d == 0 {
        8 * (n - 1)
    } else if 4 * d + 2 <= n {
        8 * (n - 4 * d)
    } else if 4 * d < n + 2 {
        let width = n + 2 - 4 * d;
        width * width
    } else {
        0
    };
    Some((numerator, 8 * n))
}

fn coefficient(cells: usize, cell: usize) -> Result<(UpperBound, UpperBound), BoundError> {
    let (numerator, denominator) = coefficient_ratio(cells, cell).ok_or(BoundError::InvalidWord)?;
    let n = UpperBound::from_u64(numerator)?;
    let d = UpperBound::from_u64(denominator)?;
    let word = n.divide(d)?;
    let mut excess = product(
        Nonnegative::from_bits(word.bits()).map_err(|_| BoundError::InvalidWord)?,
        Nonnegative::from_bits(d.bits()).map_err(|_| BoundError::InvalidWord)?,
    );
    let exact_numerator = product(
        Nonnegative::from_bits(n.bits()).map_err(|_| BoundError::InvalidWord)?,
        Nonnegative::ONE,
    );
    // Upward quotient construction establishes excess >= exact_numerator.
    excess.subtract(&exact_numerator);
    let error = UpperBound::from_product_units(&excess)?.divide(d)?;
    Ok((word, error))
}

/// Evaluates stored coefficients with the existing integer nearest-even operations.
#[allow(clippy::manual_range_contains)] // Retain the dimension guard in the source graph.
pub(crate) fn evaluate(field: &[u64]) -> Result<Evaluation, ProbeError> {
    if field.len() < 3 || field.len() > 64 {
        return Err(ProbeError::Dimension);
    }
    let mut coefficients = [0; 64];
    let mut value = FiniteBinary64::ZERO;
    let mut exact = SignedSum {
        positive: Register::ZERO,
        negative: Register::ZERO,
    };
    let mut coefficient_error = UpperBound::ZERO;
    let mut norm = UpperBound::ZERO;
    for (cell, &bits) in field.iter().enumerate() {
        let amount = UpperBound::from_bits(bits).map_err(|_| ProbeError::Field { cell })?;
        let (weight, error) = coefficient(field.len(), cell)?;
        coefficients[cell] = weight.bits();
        if error.bits() > coefficient_error.bits() {
            coefficient_error = error;
        }
        norm = norm.add(amount)?;
        let rounded_product = FiniteBinary64::from_bits(weight.bits())
            .ok_or(BoundError::InvalidWord)?
            .multiply(FiniteBinary64::from_bits(bits).ok_or(BoundError::InvalidWord)?);
        let rounded_product =
            FiniteBinary64::from_bits(rounded_product).ok_or(BoundError::Overflow)?;
        value =
            FiniteBinary64::from_bits(value.add(rounded_product)).ok_or(BoundError::Overflow)?;
        exact
            .product(
                Nonnegative::from_bits(weight.bits()).map_err(|_| BoundError::InvalidWord)?,
                Finite::from_bits(bits).ok_or(BoundError::InvalidWord)?,
                false,
            )
            .map_err(|_| BoundError::Overflow)?;
    }
    exact
        .product(
            Nonnegative::ONE,
            Finite::from_bits(value.to_bits()).ok_or(BoundError::InvalidWord)?,
            true,
        )
        .map_err(|_| BoundError::Overflow)?;
    Ok(Evaluation {
        coefficients,
        value: value.to_bits(),
        evaluation: exact.magnitude(),
        coefficient: coefficient_error,
        norm,
    })
}

pub(crate) fn add_radius(radius: &mut Register<132>, value: UpperBound) -> Result<(), BoundError> {
    let decoded = Nonnegative::from_bits(value.bits()).map_err(|_| BoundError::InvalidWord)?;
    let magnitude = product(decoded, Nonnegative::ONE);
    let mut limbs = [0; 132];
    // Product units are 2^-2148; observation-radius units are 2^-4297.
    for index in 0..66 {
        let destination = index + 2149 / 64;
        limbs[destination] |= magnitude.limbs()[index] << (2149 % 64);
        limbs[destination + 1] |= magnitude.limbs()[index] >> (64 - 2149 % 64);
    }
    if radius.overflowing_add(&Register::from_limbs(limbs)) {
        return Err(BoundError::Overflow);
    }
    Ok(())
}
