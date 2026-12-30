//! Bounded midpoint heat verification for a signed current snapshot.
//!
//! Snapshots built via [`crate::StepReceipt::midpoint_replay`] are bound directly to a live
//! accepted quasi-static step. Snapshots built directly via [`MidpointModel::from_exact`]
//! verify heat bounds conditional on the caller-supplied exact topology, currents, resistances,
//! and units; linking those operands to a live accepted step is the caller's obligation.

use std::{error::Error, fmt, num::NonZeroU64};

use super::{HeatInterval, ReplayDimension, ReplayError, ReplayLimits, zeroed};

mod kernel;

pub use kernel::Face as MidpointFace;

impl MidpointFace {
    /// Construct an exact midpoint face joining two distinct cells with positive resistance.
    ///
    /// Returns `None` when `tail == head`.
    pub const fn new(
        tail: usize,
        head: usize,
        current: i64,
        resistance: NonZeroU64,
    ) -> Option<Self> {
        if tail == head {
            return None;
        }
        Some(Self {
            tail,
            head,
            j: current,
            r: resistance.get(),
        })
    }

    /// Tail and head cell in the accepted step's native order.
    pub const fn endpoints(&self) -> (usize, usize) {
        (self.tail, self.head)
    }

    /// The accepted signed current mantissa in the model's current unit.
    pub const fn current(&self) -> i64 {
        self.j
    }

    /// Positive coefficient multiplying the model's exact resistance unit.
    pub const fn resistance(&self) -> u64 {
        self.r
    }
}

/// Exact units shared by one prepared midpoint replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MidpointUnits {
    /// Current unit in amperes is two to this exponent.
    pub current_exponent: i16,
    /// Resistance unit in ohms is two to this exponent divided by `resistance_denominator`.
    pub resistance_exponent: i16,
    /// Common denominator of the resistance unit and all derived units.
    pub resistance_denominator: NonZeroU64,
    /// Positive odd significand of the accepted step's duration.
    pub duration_significand: NonZeroU64,
    /// Duration in seconds is `duration_significand` times two to this exponent.
    pub duration_exponent: i16,
}

impl MidpointUnits {
    /// The potential unit is two to this exponent divided by `resistance_denominator`, in volts.
    pub const fn potential_exponent(self) -> i32 {
        self.current_exponent as i32 + self.resistance_exponent as i32
    }

    /// The heat unit is `duration_significand / resistance_denominator` times two to this
    /// exponent, in joules. Each incident slot receives half of its face heat.
    pub const fn heat_exponent(self) -> i32 {
        self.potential_exponent() + self.current_exponent as i32 + self.duration_exponent as i32 - 3
    }
}

/// Evidence in the units and native order of a [`MidpointModel`].
#[derive(Clone, Copy, Debug)]
pub struct MidpointWitness<'a> {
    /// Signed feasible correction per face. Its incidence must equal that of the accepted current.
    pub correction: &'a [i64],
    /// Signed trial gradient per face, in the same unit as the correction.
    /// Its word times the resistance coefficient equals `potential[head] - potential[tail]`.
    pub gradient: &'a [i64],
    /// Cell potential mantissas in the model's potential unit.
    pub potential: &'a [i128],
}

/// One ordered input table to midpoint replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MidpointTable {
    /// Feasible correction, one signed word per face.
    Correction,
    /// Trial gradient, one signed word per face.
    Gradient,
    /// Trial potential, one signed word per cell.
    Potential,
    /// Allowed heat intervals, one per cell.
    HeatBounds,
}

/// Why preparation or certification did not succeed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MidpointError {
    /// A dimension, cell index, or scratch allocation could not be admitted.
    Layout(ReplayError),
    /// The duration is not finite and positive.
    Duration,
    /// A face does not join two distinct native cells.
    Topology {
        /// Face in the native order.
        face: usize,
    },
    /// An accepted current cannot be encoded exactly at the requested binary exponent in `i64`.
    CurrentUnits {
        /// First face that cannot be encoded.
        face: usize,
    },
    /// The conductance or its exact reciprocal needs a wider common denominator or coefficient.
    ResistanceUnits {
        /// Face at which normalization failed.
        face: usize,
    },
    /// An ordered table has the wrong size.
    CountMismatch {
        /// Input table with the wrong size.
        table: MidpointTable,
        /// Required entries.
        expected: usize,
        /// Supplied entries.
        actual: usize,
    },
    /// The signed gradient does not match the endpoint potential difference.
    GradientMismatch {
        /// Face whose exact gradient equation failed.
        face: usize,
    },
    /// An intermediate exceeds the arithmetic capacity. The heat guarantee remains unresolved.
    ArithmeticLimit {
        /// Face at which arithmetic stopped.
        face: usize,
    },
    /// The proposed correction changes the accepted current's incidence incorrectly.
    Unbalanced {
        /// First cell with different incidence.
        cell: usize,
        /// Net correction inflow minus accepted inflow, in current mantissas.
        difference: i128,
    },
    /// The computed midpoint enclosure does not fit inside the requested interval.
    Inconclusive {
        /// First cell whose heat enclosure could not be admitted.
        cell: usize,
    },
}

impl From<ReplayError> for MidpointError {
    fn from(error: ReplayError) -> Self {
        Self::Layout(error)
    }
}

impl fmt::Display for MidpointError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Layout(error) => fmt::Display::fmt(&error, f),
            Self::Duration => f.write_str("invalid midpoint replay duration"),
            Self::Topology { face } => write!(f, "face {face} does not join two distinct cells"),
            Self::CurrentUnits { face } => {
                write!(f, "face {face} current does not fit the exact replay unit")
            }
            Self::ResistanceUnits { face } => {
                write!(
                    f,
                    "exact resistance normalization exceeds the supported units at face {face}"
                )
            }
            Self::CountMismatch {
                table,
                expected,
                actual,
            } => {
                write!(f, "expected {expected} entries for {table:?}, got {actual}")
            }
            Self::GradientMismatch { face } => write!(f, "gradient mismatch at face {face}"),
            Self::ArithmeticLimit { face } => write!(f, "midpoint arithmetic limit at face {face}"),
            Self::Unbalanced { cell, difference } => {
                write!(
                    f,
                    "correction inflow differs by {difference} at cell {cell}"
                )
            }
            Self::Inconclusive { cell } => {
                write!(
                    f,
                    "midpoint enclosure does not certify the requested heat at cell {cell}"
                )
            }
        }
    }
}

impl Error for MidpointError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Layout(error) => Some(error),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct FaceInput {
    pub(crate) tail: usize,
    pub(crate) head: usize,
    pub(crate) current: f64,
}

/// An immutable, bounded exact snapshot of signed face currents, resistances, and duration.
///
/// Use [`crate::StepReceipt::midpoint_replay`] to bind a snapshot directly from an accepted
/// quasi-static step, or [`Self::from_exact`] to construct one from independently supplied
/// exact integer operands.
#[derive(Debug)]
pub struct MidpointModel {
    faces: Vec<MidpointFace>,
    cells: usize,
    units: MidpointUnits,
}

impl MidpointModel {
    /// Construct a midpoint heat verifier directly from caller-supplied exact integer faces
    /// and units.
    ///
    /// Trust boundary: this Tier-1 constructor performs no floating-point decoding and cannot
    /// establish that the supplied faces, currents, resistances, or duration match any live
    /// accepted step. Verification results are conditional on the caller's independent proof
    /// of correspondence; for live quasi-static steps, prefer
    /// [`crate::StepReceipt::midpoint_replay`].
    ///
    /// Enforces `limits`, valid distinct cell endpoints, positive face resistances, and the
    /// canonical odd `units.duration_significand` invariant (returning [`MidpointError::Duration`]
    /// if `units.duration_significand` is even).
    pub fn from_exact(
        cells: usize,
        faces: Vec<MidpointFace>,
        units: MidpointUnits,
        limits: ReplayLimits,
    ) -> Result<Self, MidpointError> {
        for (dimension, count, limit) in [
            (ReplayDimension::Faces, faces.len(), limits.faces),
            (ReplayDimension::Cells, cells, limits.cells),
            (ReplayDimension::Owners, cells, limits.owners),
        ] {
            if count > limit {
                return Err(ReplayError::LimitExceeded {
                    dimension,
                    count,
                    limit,
                }
                .into());
            }
        }
        if units.duration_significand.get().is_multiple_of(2) {
            return Err(MidpointError::Duration);
        }
        for (index, face) in faces.iter().enumerate() {
            for cell in [face.tail, face.head] {
                if cell >= cells {
                    return Err(ReplayError::InvalidCell { face: index, cell }.into());
                }
            }
            if face.tail == face.head {
                return Err(MidpointError::Topology { face: index });
            }
            if face.r == 0 {
                return Err(MidpointError::ResistanceUnits { face: index });
            }
        }
        Ok(Self {
            faces,
            cells,
            units,
        })
    }

    pub(crate) fn bind(
        cells: usize,
        source: impl ExactSizeIterator<Item = Result<FaceInput, MidpointError>>,
        conductances: &[f64],
        duration: f64,
        current_exponent: i16,
        limits: ReplayLimits,
    ) -> Result<Self, MidpointError> {
        for (dimension, count, limit) in [
            (ReplayDimension::Faces, source.len(), limits.faces),
            (ReplayDimension::Cells, cells, limits.cells),
            (ReplayDimension::Owners, cells, limits.owners),
        ] {
            if count > limit {
                return Err(ReplayError::LimitExceeded {
                    dimension,
                    count,
                    limit,
                }
                .into());
            }
        }
        if conductances.len() != source.len() {
            return Err(ReplayError::CountMismatch {
                dimension: ReplayDimension::Faces,
                expected: source.len(),
                actual: conductances.len(),
            }
            .into());
        }
        let (duration_significand, duration_exponent) =
            positive_word(duration).ok_or(MidpointError::Duration)?;
        let (denominator, conductance_exponent) = resistance_scale(conductances)?;
        let mut faces = Vec::new();
        faces
            .try_reserve_exact(source.len())
            .map_err(|_| ReplayError::Allocation(ReplayDimension::Faces))?;
        for (index, (face, &conductance)) in source.zip(conductances).enumerate() {
            let face = face?;
            for cell in [face.tail, face.head] {
                if cell >= cells {
                    return Err(ReplayError::InvalidCell { face: index, cell }.into());
                }
            }
            if face.tail == face.head {
                return Err(MidpointError::Topology { face: index });
            }
            let j = current_word(face.current, current_exponent)
                .ok_or(MidpointError::CurrentUnits { face: index })?;
            let (significand, exponent) =
                positive_word(conductance).ok_or(MidpointError::ResistanceUnits { face: index })?;
            let shift = (conductance_exponent - exponent) as u32;
            let r = 1_u64
                .checked_shl(shift)
                .and_then(|factor| (denominator.get() / significand).checked_mul(factor))
                .ok_or(MidpointError::ResistanceUnits { face: index })?;
            faces.push(MidpointFace {
                tail: face.tail,
                head: face.head,
                j,
                r,
            });
        }
        Ok(Self {
            faces,
            cells,
            units: MidpointUnits {
                current_exponent,
                resistance_exponent: -conductance_exponent,
                resistance_denominator: denominator,
                duration_significand,
                duration_exponent,
            },
        })
    }

    /// Read the signed endpoint operands in native face order.
    pub fn faces(&self) -> &[MidpointFace] {
        &self.faces
    }

    /// Number of native cells and equal-split heat owners.
    pub const fn cells(&self) -> usize {
        self.cells
    }

    /// The exact current, resistance, potential, and heat units of this snapshot.
    pub const fn units(&self) -> MidpointUnits {
        self.units
    }

    /// Verify that the minimum-resistance-energy conservation repair yields heat within all bounds.
    ///
    /// Bounds are closed, in the snapshot's heat unit. The midpoint is an enclosure center.
    /// Replay checks feasibility against the snapshot's signed current, the exact gradient equation,
    /// and containment of the midpoint enclosure. For models constructed via [`Self::from_exact`],
    /// this guarantee is conditional on the caller-supplied operands; live-step correspondence is
    /// established by [`crate::StepReceipt::midpoint_replay`]. Work is linear in faces and cells.
    ///
    /// # Errors
    ///
    /// Refuses malformed evidence, exhausted arithmetic or allocation, or a midpoint
    /// enclosure too wide to certify a requested interval.
    pub fn verify(
        &self,
        witness: MidpointWitness<'_>,
        heat_bounds: &[HeatInterval],
    ) -> Result<(), MidpointError> {
        for (table, expected, actual) in [
            (
                MidpointTable::Correction,
                self.faces.len(),
                witness.correction.len(),
            ),
            (
                MidpointTable::Gradient,
                self.faces.len(),
                witness.gradient.len(),
            ),
            (
                MidpointTable::Potential,
                self.cells,
                witness.potential.len(),
            ),
            (MidpointTable::HeatBounds, self.cells, heat_bounds.len()),
        ] {
            if expected != actual {
                return Err(MidpointError::CountMismatch {
                    table,
                    expected,
                    actual,
                });
            }
        }
        let mut rows = zeroed(self.cells, kernel::Row::default(), ReplayDimension::Cells)?;
        let words = kernel::WitnessWords {
            f: witness.correction,
            g: witness.gradient,
            potential: witness.potential,
        };
        let radius = match kernel::accumulate(&self.faces, words, &mut rows) {
            kernel::MidpointAccumulation::Complete(radius) => radius,
            kernel::MidpointAccumulation::GradientMismatch(face) => {
                return Err(MidpointError::GradientMismatch { face });
            }
            kernel::MidpointAccumulation::ArithmeticLimit(face) => {
                return Err(MidpointError::ArithmeticLimit { face });
            }
        };
        for (cell, row) in rows.iter().enumerate() {
            if row.charge != 0 {
                return Err(MidpointError::Unbalanced {
                    cell,
                    difference: row.charge,
                });
            }
        }
        for (cell, (row, bounds)) in rows.iter().zip(heat_bounds).enumerate() {
            let (lower, upper) = bounds.bounds();
            if !kernel::contains(row.heat, radius, lower, upper) {
                return Err(MidpointError::Inconclusive { cell });
            }
        }
        Ok(())
    }
}

fn resistance_scale(conductances: &[f64]) -> Result<(NonZeroU64, i16), MidpointError> {
    let mut denominator = NonZeroU64::MIN;
    let mut max_exponent = None;
    for (face, &conductance) in conductances.iter().enumerate() {
        let (significand, exponent) =
            positive_word(conductance).ok_or(MidpointError::ResistanceUnits { face })?;
        denominator =
            lcm(denominator, significand).ok_or(MidpointError::ResistanceUnits { face })?;
        max_exponent = Some(max_exponent.map_or(exponent, |previous: i16| previous.max(exponent)));
    }
    Ok((denominator, max_exponent.unwrap_or(0)))
}

fn lcm(a: NonZeroU64, b: NonZeroU64) -> Option<NonZeroU64> {
    let mut divisor = a.get();
    let mut remainder = b.get();
    while remainder != 0 {
        (divisor, remainder) = (remainder, divisor % remainder);
    }
    NonZeroU64::new((a.get() / divisor).checked_mul(b.get())?)
}

fn positive_word(value: f64) -> Option<(NonZeroU64, i16)> {
    let (word, exponent) = binary_word(value)?;
    Some((NonZeroU64::new(u64::try_from(word).ok()?)?, exponent))
}

fn current_word(value: f64, target: i16) -> Option<i64> {
    let (word, exponent) = binary_word(value)?;
    if word == 0 {
        return Some(0);
    }
    let shift = u32::try_from(i32::from(exponent) - i32::from(target)).ok()?;
    let scale = 1_u64.checked_shl(shift)?;
    i64::try_from(i128::from(word) * i128::from(scale)).ok()
}

fn binary_word(value: f64) -> Option<(i64, i16)> {
    let bits = value.to_bits();
    let biased = ((bits >> 52) & 0x7ff) as i16;
    let fraction = bits & ((1 << 52) - 1);
    if biased == 0x7ff {
        return None;
    }
    let (magnitude, exponent) = if biased == 0 {
        (fraction, -1074)
    } else {
        ((1 << 52) | fraction, biased - 1075)
    };
    if magnitude == 0 {
        return Some((0, 0));
    }
    let trailing = magnitude.trailing_zeros();
    let word = (magnitude >> trailing) as i64;
    let signed = if bits >> 63 == 0 { word } else { -word };
    Some((signed, exponent + trailing as i16))
}

#[cfg(test)]
mod tests;
