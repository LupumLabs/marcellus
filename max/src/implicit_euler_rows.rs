//! Exact rational implicit Euler rows from a forward hull weight matrix.
//!
//! For a row-stochastic forward matrix `W` at duration `tau`, the implicit
//! duration `h` determines `gamma = h / (tau + h)`. The produced weight
//! matrix `V` satisfies `V (I - gamma W) = (1 - gamma) I`. A row describes
//! the successor weights in the same order as the forward hull pieces.

use std::fmt;
use std::num::{NonZeroU32, NonZeroU128};

use crate::error::zeros;

/// The largest supported number of forward hull pieces.
pub const MAX_ROWS: usize = 64;

/// A submitted row of nonnegative weights over a common denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForwardRow<'a> {
    /// Numerators in forward hull piece order.
    pub numerators: &'a [u32],
    /// The shared positive denominator of this row.
    pub denominator: NonZeroU32,
}

/// A nonnegative rational duration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Duration {
    /// The nonnegative numerator.
    pub numerator: u32,
    /// The positive denominator.
    pub denominator: NonZeroU32,
}

/// The exact stochastic coefficients produced for an implicit step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProducedRows {
    row_count: usize,
    denominator: NonZeroU128,
    numerators: Vec<u128>,
}

impl ProducedRows {
    /// The number of rows and columns in the coefficient matrix.
    pub const fn row_count(&self) -> usize {
        self.row_count
    }

    /// The shared positive denominator of all coefficients.
    pub const fn denominator(&self) -> NonZeroU128 {
        self.denominator
    }

    /// The numerators of a row in forward hull piece order, summing to the denominator.
    pub fn row(&self, index: usize) -> Option<&[u128]> {
        if index >= self.row_count {
            return None;
        }
        let start = index * self.row_count;
        Some(&self.numerators[start..start + self.row_count])
    }

    /// The numerator at the given row and column.
    pub fn get(&self, row: usize, column: usize) -> Option<u128> {
        self.row(row)?.get(column).copied()
    }
}

/// A refusal to produce implicit Euler coefficients.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// At least one forward row is required.
    EmptyMatrix,
    /// The forward matrix exceeds [`MAX_ROWS`].
    TooManyRows,
    /// This zero-based row has a width different from the row count.
    RowWidth(usize),
    /// This zero-based row's numerator sum differs from its denominator.
    RowMass(usize),
    /// The forward duration must be positive.
    ZeroForwardDuration,
    /// Allocation of the coefficient matrix or solve workspace failed.
    Allocation,
    /// A fraction-free elimination intermediate exceeds its arithmetic range.
    EliminationOverflow,
    /// An exact residual intermediate exceeds its arithmetic range.
    ResidualOverflow,
    /// An elimination, stochasticity, or exact residual invariant failed.
    Invariant,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyMatrix => f.write_str("forward matrix is empty"),
            Self::TooManyRows => write!(f, "forward matrix exceeds the {MAX_ROWS}-row limit"),
            Self::RowWidth(row) => write!(f, "forward row {row} has the wrong width"),
            Self::RowMass(row) => write!(f, "forward row {row} mass differs from its denominator"),
            Self::ZeroForwardDuration => f.write_str("forward duration must be positive"),
            Self::Allocation => {
                f.write_str("could not allocate implicit Euler coefficient workspace")
            }
            Self::EliminationOverflow => {
                f.write_str("fraction-free elimination exceeds i128 range")
            }
            Self::ResidualOverflow => {
                f.write_str("implicit Euler residual check exceeds i128 range")
            }
            Self::Invariant => f.write_str("implicit Euler coefficient invariant failed"),
        }
    }
}

impl std::error::Error for Error {}

/// Produce implicit Euler weights for `h` from forward weights at `tau`.
///
/// Each forward row must contain exactly one entry per piece and have a
/// numerator sum equal to its denominator. Durations and row fractions may
/// be unreduced. With zero implicit duration the result is the identity over
/// denominator one. Otherwise the solve and exact residual check use cubic
/// arithmetic work and quadratic storage in the number of pieces.
///
/// # Errors
///
/// Invalid dimensions, a zero forward duration, and invalid row masses are
/// rejected before allocating workspace. Elimination and residual checks use
/// signed 128-bit arithmetic and can refuse an exact solution when an
/// intermediate exceeds the range, even if the final coefficients fit.
pub fn produce(
    forward: &[ForwardRow<'_>],
    tau: Duration,
    h: Duration,
) -> Result<ProducedRows, Error> {
    let size = forward.len();
    if size == 0 {
        return Err(Error::EmptyMatrix);
    }
    if size > MAX_ROWS {
        return Err(Error::TooManyRows);
    }
    if tau.numerator == 0 {
        return Err(Error::ZeroForwardDuration);
    }
    for (index, row) in forward.iter().enumerate() {
        if row.numerators.len() != size {
            return Err(Error::RowWidth(index));
        }
        // At most MAX_ROWS terms of at most u32::MAX fit in u64.
        let mass: u64 = row.numerators.iter().copied().map(u64::from).sum();
        if mass != u64::from(row.denominator.get()) {
            return Err(Error::RowMass(index));
        }
    }

    let mut numerators = zeros(size * size, 0).map_err(|_| Error::Allocation)?;
    if h.numerator == 0 {
        for (index, row) in numerators.chunks_exact_mut(size).enumerate() {
            row[index] = 1;
        }
        return Ok(ProducedRows {
            row_count: size,
            denominator: NonZeroU128::MIN,
            numerators,
        });
    }

    // Cross-multiply the durations and reduce gamma to a/b.
    // Each product is below 2^64, so b < 2^65 and b times a row denominator
    // is below 2^97. The dimension cap bounds all matrix indices and lengths.
    let implicit = i128::from(h.numerator) * i128::from(tau.denominator.get());
    let explicit = i128::from(tau.numerator) * i128::from(h.denominator.get());
    let divisor = gcd(implicit, explicit);
    let a = implicit / divisor;
    let b = a + explicit / divisor;

    // With D the diagonal of forward row denominators, build [A | R] with
    // A = D (b I - a W) and R = (b - a) D.
    let stride = 2 * size;
    let mut augmented = zeros(size * stride, 0).map_err(|_| Error::Allocation)?;
    for (i, (row, system_row)) in forward
        .iter()
        .zip(augmented.chunks_exact_mut(stride))
        .enumerate()
    {
        let diagonal = b * i128::from(row.denominator.get());
        for (j, (entry, &weight)) in system_row[..size]
            .iter_mut()
            .zip(row.numerators)
            .enumerate()
        {
            *entry = cleared_entry(weight, a, diagonal, i == j);
        }
        system_row[size + i] = (b - a) * i128::from(row.denominator.get());
    }

    let determinant = eliminate(&mut augmented, size)?;
    let denominator = NonZeroU128::new(u128::try_from(determinant).map_err(|_| Error::Invariant)?)
        .ok_or(Error::Invariant)?;
    for (row, output) in augmented
        .chunks_exact(stride)
        .zip(numerators.chunks_exact_mut(size))
    {
        let mut mass_left = denominator.get();
        for (&entry, slot) in row[size..].iter().zip(output) {
            let numerator = u128::try_from(entry).map_err(|_| Error::Invariant)?;
            mass_left = mass_left.checked_sub(numerator).ok_or(Error::Invariant)?;
            *slot = numerator;
        }
        if mass_left != 0 {
            return Err(Error::Invariant);
        }
    }
    check_residual(forward, a, b, &augmented, determinant)?;
    Ok(ProducedRows {
        row_count: size,
        denominator,
        numerators,
    })
}

fn gcd(mut left: i128, mut right: i128) -> i128 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

fn cleared_entry(weight: u32, a: i128, diagonal: i128, on_diagonal: bool) -> i128 {
    let transport = a * i128::from(weight);
    if on_diagonal {
        diagonal - transport
    } else {
        -transport
    }
}

fn eliminate(augmented: &mut [i128], size: usize) -> Result<i128, Error> {
    // Fraction-free Gauss–Jordan on [A | R]. Each pivot is a leading
    // principal minor of A. Positive diagonal and strict row diagonal
    // dominance give positive leading minors without pivoting.
    let stride = 2 * size;
    let mut previous_pivot = 1;
    for k in 0..size {
        let (above, from_pivot) = augmented.split_at_mut(k * stride);
        let (pivot_row, below) = from_pivot.split_at_mut(stride);
        let pivot = pivot_row[k];
        if pivot <= 0 {
            return Err(Error::Invariant);
        }
        for row in above
            .chunks_exact_mut(stride)
            .chain(below.chunks_exact_mut(stride))
        {
            let factor = row[k];
            for (j, (entry, &pivot_entry)) in row.iter_mut().zip(pivot_row.iter()).enumerate() {
                if j == k {
                    *entry = 0;
                    continue;
                }
                let direct = pivot
                    .checked_mul(*entry)
                    .ok_or(Error::EliminationOverflow)?;
                let cross = factor
                    .checked_mul(pivot_entry)
                    .ok_or(Error::EliminationOverflow)?;
                let difference = direct
                    .checked_sub(cross)
                    .ok_or(Error::EliminationOverflow)?;
                if difference % previous_pivot != 0 {
                    return Err(Error::Invariant);
                }
                *entry = difference / previous_pivot;
            }
        }
        previous_pivot = pivot;
    }
    Ok(previous_pivot)
}

fn check_residual(
    forward: &[ForwardRow<'_>],
    a: i128,
    b: i128,
    augmented: &[i128],
    determinant: i128,
) -> Result<(), Error> {
    // The right half now holds numerators N. Recompute A from the submitted
    // weights and require A N = det(A) R before exposing any coefficients.
    let size = forward.len();
    let stride = 2 * size;
    for (i, row) in forward.iter().enumerate() {
        let row_denominator = i128::from(row.denominator.get());
        let diagonal = b * row_denominator;
        let right = determinant
            .checked_mul((b - a) * row_denominator)
            .ok_or(Error::ResidualOverflow)?;
        for j in 0..size {
            let mut left = 0_i128;
            for (k, (&weight, solution_row)) in row
                .numerators
                .iter()
                .zip(augmented.chunks_exact(stride))
                .enumerate()
            {
                let coefficient = cleared_entry(weight, a, diagonal, i == k);
                let product = coefficient
                    .checked_mul(solution_row[size + j])
                    .ok_or(Error::ResidualOverflow)?;
                left = left.checked_add(product).ok_or(Error::ResidualOverflow)?;
            }
            let expected = if i == j { right } else { 0 };
            if left != expected {
                return Err(Error::Invariant);
            }
        }
    }
    Ok(())
}
