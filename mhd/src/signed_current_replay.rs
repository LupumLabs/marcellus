//! Bounded exact replay of a supplied signed current on a fixed face model.
//!
//! The inputs are decoded integer mantissas in common binary units. Resistances
//! and duration are authoritative operands. Each face has two equal heat slots.
//! Replay verifies this candidate against all charge rows and owner intervals.

mod kernel;

pub mod dyadic_obstruction;

pub mod exterior;

pub mod midpoint;

pub mod wall_ledger;

pub mod hall;

pub mod native_ct;

pub mod restart_observation;

use std::{error::Error, fmt, num::NonZeroU64};

pub use kernel::{HeatInterval, ReplayFace};

/// Exponents of the common binary units used by one replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplayScales {
    /// A current mantissa is multiplied by this power of two in amperes.
    pub current_exponent: i16,
    /// A duration mantissa is multiplied by this power of two in seconds.
    pub duration_exponent: i16,
    /// A resistance mantissa is multiplied by this power of two in ohms.
    pub resistance_exponent: i16,
}

impl ReplayScales {
    /// The power of two in joules for owner heat bounds and diagnostics.
    pub const fn heat_exponent(self) -> i32 {
        kernel::heat_exponent(
            self.current_exponent,
            self.duration_exponent,
            self.resistance_exponent,
        )
    }
}

/// Limits the face work and the number of charge and heat accumulators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplayLimits {
    /// Maximum number of faces, including loops and parallel faces.
    pub faces: usize,
    /// Maximum number of charge rows.
    pub cells: usize,
    /// Maximum number of heat rows.
    pub owners: usize,
}

/// One of the dimensions bounded by [`ReplayLimits`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayDimension {
    /// Ordered faces and their signed currents.
    Faces,
    /// Charge rows.
    Cells,
    /// Owner heat rows.
    Owners,
}

impl fmt::Display for ReplayDimension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Faces => "faces",
            Self::Cells => "cells",
            Self::Owners => "owners",
        })
    }
}

/// Why a model or the supplied candidate could not be admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayError {
    /// The declared dimensions exceed the work or storage limits.
    LimitExceeded {
        /// Dimension whose cap was exceeded.
        dimension: ReplayDimension,
        /// Number of items in the input.
        count: usize,
        /// Configured cap.
        limit: usize,
    },
    /// A face names a cell outside the declared charge rows.
    InvalidCell {
        /// Position of the face.
        face: usize,
        /// Out-of-range cell index.
        cell: usize,
    },
    /// A deposition slot names an owner outside the declared heat rows.
    InvalidOwner {
        /// Position of the face.
        face: usize,
        /// Out-of-range owner index.
        owner: usize,
    },
    /// A receipt does not supply one value for each face or owner.
    CountMismatch {
        /// Dimension of the provided table.
        dimension: ReplayDimension,
        /// Number of entries required by the model.
        expected: usize,
        /// Number of supplied entries.
        actual: usize,
    },
    /// An accumulator buffer could not be reserved.
    Allocation(ReplayDimension),
    /// An intermediate exceeds the arithmetic capacity. Heat overflow proves
    /// that an owner's exact heat exceeds every representable upper endpoint.
    ArithmeticLimit {
        /// Table where the computation failed.
        dimension: ReplayDimension,
        /// Position in that table.
        index: usize,
    },
    /// The candidate has nonzero signed inflow at a cell.
    Imbalanced {
        /// First unbalanced charge row.
        cell: usize,
        /// Signed inflow in the model's current units.
        inflow: i128,
    },
    /// The candidate's heat is outside a declared owner interval.
    HeatOutside {
        /// First owner outside its interval.
        owner: usize,
        /// Computed heat in the model's half-face heat units.
        heat: u128,
        /// Interval supplied for that owner.
        interval: HeatInterval,
    },
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::LimitExceeded {
                dimension,
                count,
                limit,
            } => write!(f, "{count} {dimension} exceed the replay limit of {limit}"),
            Self::InvalidCell { face, cell } => write!(f, "face {face} names invalid cell {cell}"),
            Self::InvalidOwner { face, owner } => {
                write!(f, "face {face} names invalid owner {owner}")
            }
            Self::CountMismatch {
                dimension,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} entries for {dimension}, got {actual}"
            ),
            Self::Allocation(dimension) => {
                write!(f, "could not reserve replay rows for {dimension}")
            }
            Self::ArithmeticLimit { dimension, index } => {
                write!(f, "arithmetic limit exceeded at {dimension}[{index}]")
            }
            Self::Imbalanced { cell, inflow } => {
                write!(f, "cell {cell} has signed inflow mantissa {inflow}")
            }
            Self::HeatOutside {
                owner,
                heat,
                interval,
            } => {
                let (lower, upper) = interval.bounds();
                write!(
                    f,
                    "owner {owner} heat mantissa {heat} is outside [{lower}, {upper}]"
                )
            }
        }
    }
}

impl Error for ReplayError {}

/// A checked layout borrowing the immutable, authoritative face order.
#[derive(Debug)]
pub struct ReplayModel<'a> {
    faces: &'a [ReplayFace],
    cells: usize,
    owners: usize,
    duration: NonZeroU64,
    scales: ReplayScales,
}

impl<'a> ReplayModel<'a> {
    /// Check the declared dimensions and every charge and heat slot.
    pub fn new(
        faces: &'a [ReplayFace],
        cells: usize,
        owners: usize,
        duration: NonZeroU64,
        scales: ReplayScales,
        limits: ReplayLimits,
    ) -> Result<Self, ReplayError> {
        for (dimension, count, limit) in [
            (ReplayDimension::Faces, faces.len(), limits.faces),
            (ReplayDimension::Cells, cells, limits.cells),
            (ReplayDimension::Owners, owners, limits.owners),
        ] {
            if count > limit {
                return Err(ReplayError::LimitExceeded {
                    dimension,
                    count,
                    limit,
                });
            }
        }
        for (index, face) in faces.iter().enumerate() {
            for cell in [face.tail, face.head] {
                if cell >= cells {
                    return Err(ReplayError::InvalidCell { face: index, cell });
                }
            }
            for owner in [face.tail_owner, face.head_owner] {
                if owner >= owners {
                    return Err(ReplayError::InvalidOwner { face: index, owner });
                }
            }
        }
        Ok(Self {
            faces,
            cells,
            owners,
            duration,
            scales,
        })
    }

    /// Return the binary units bound to this model.
    pub const fn scales(&self) -> ReplayScales {
        self.scales
    }

    /// Check signed currents in face order and closed heat intervals in owner order.
    ///
    /// Charge must vanish exactly. Each slot receives the same heat mantissa
    /// `duration * resistance * current²`, using [`ReplayScales::heat_exponent`].
    /// The call uses one accumulator per declared cell and owner and one pass
    /// over the faces. Heat overflow proves a violation of an owner interval.
    /// The arithmetic error reports where accumulation stopped.
    pub fn verify(
        &self,
        currents: &[i64],
        heat_bounds: &[HeatInterval],
    ) -> Result<(), ReplayError> {
        for (dimension, expected, actual) in [
            (ReplayDimension::Faces, self.faces.len(), currents.len()),
            (ReplayDimension::Owners, self.owners, heat_bounds.len()),
        ] {
            if actual != expected {
                return Err(ReplayError::CountMismatch {
                    dimension,
                    expected,
                    actual,
                });
            }
        }
        let mut rows = zeroed(self.cells, 0_i128, ReplayDimension::Cells)?;
        let mut heats = zeroed(self.owners, 0_u128, ReplayDimension::Owners)?;
        let (dimension, index) = match kernel::accumulate_faces(
            self.faces,
            currents,
            self.duration.get(),
            &mut rows,
            &mut heats,
        ) {
            kernel::Accumulation::Complete => {
                if let Some(cell) = kernel::first_unbalanced(&rows) {
                    return Err(ReplayError::Imbalanced {
                        cell,
                        inflow: rows[cell],
                    });
                }
                if let Some(owner) = kernel::first_outside(&heats, heat_bounds) {
                    return Err(ReplayError::HeatOutside {
                        owner,
                        heat: heats[owner],
                        interval: heat_bounds[owner],
                    });
                }
                return Ok(());
            }
            kernel::Accumulation::FaceOverflow(face) => (ReplayDimension::Faces, face),
            kernel::Accumulation::ChargeOverflow(cell) => (ReplayDimension::Cells, cell),
            kernel::Accumulation::OwnerOverflow(owner) => (ReplayDimension::Owners, owner),
        };
        Err(ReplayError::ArithmeticLimit { dimension, index })
    }
}

fn zeroed<T: Copy>(
    count: usize,
    zero: T,
    dimension: ReplayDimension,
) -> Result<Vec<T>, ReplayError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| ReplayError::Allocation(dimension))?;
    values.resize(count, zero);
    Ok(values)
}

#[cfg(test)]
mod tests;
