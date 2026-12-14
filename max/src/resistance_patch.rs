use std::fmt;

use crate::{Circuit, Face};

mod conductance;
mod kernel;

pub(crate) use kernel::preflight;

/// Exact inputs for a steady replay on an admitted circuit.
///
/// All slices follow the circuit's original cell, electrode, or face order.
/// The voltage and inflow words declare the load for this replay.
#[derive(Clone, Copy, Debug)]
pub struct ResistanceReplayLoad<'a> {
    /// The common conductance denominator is two to this power, up to 31.
    pub conductance_fraction_bits: u32,
    /// Positive conductance numerators up to 2²³, checked against each stored conductance.
    pub conductance_numerators: &'a [u32],
    /// Common positive denominator of the voltage inputs.
    pub voltage_denominator: u32,
    /// Old steady cell potential numerators in volts.
    pub base_potential: &'a [i32],
    /// Prescribed electrode potential numerators in volts.
    pub electrode_potential: &'a [i32],
    /// Prescribed oriented motional voltage numerators in volts.
    pub motional_voltage: &'a [i32],
    /// Prescribed ideal-port inflow numerators in amperes, over the product of the two denominators.
    pub port_inflow: &'a [i64],
}

/// Old-circuit responses to extra positive volts on original directed faces.
#[derive(Clone, Copy, Debug)]
pub struct ResistanceUnitResponses<'a> {
    /// One distinct original face index per response, in response order.
    pub face_ids: &'a [usize],
    /// Cell potential increments over the registered voltage denominator.
    /// Each response occupies one consecutive row in original cell order.
    pub potential_deltas: &'a [i32],
}

/// Proposed replacement data for one prepared response.
#[derive(Clone, Copy, Debug)]
pub struct ResistanceEdit {
    /// Original face index, in the same slot as its prepared response.
    pub face: usize,
    /// Signed resistance increment numerator, in ohms.
    pub resistance_delta: i32,
    /// Proposed edited steady current numerator, in amperes.
    pub current: i32,
}

/// Proposed solution of the simultaneous edit equations.
#[derive(Clone, Copy, Debug)]
pub struct ResistancePatchWitness<'a> {
    /// One entry per prepared response, in response order. A zero increment leaves that resistance fixed.
    pub edits: &'a [ResistanceEdit],
    /// Common positive denominator of the resistance increments.
    pub resistance_denominator: u32,
    /// Common positive denominator of the candidate currents.
    pub current_denominator: u32,
}

/// Refusal to prepare, verify, or read an exact resistance replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResistancePatchError {
    /// Could not allocate the temporary rows used during preparation.
    Allocation,
    /// A registered input does not cover the corresponding original index space.
    LoadShape,
    /// An input denominator or binary conductance exponent is invalid.
    LoadScale,
    /// The supplied conductance numerator is unsupported or disagrees with the original face.
    Conductance {
        /// Original face in the admitted circuit.
        face: usize,
    },
    /// A face uses an endpoint outside its original index space.
    Topology {
        /// Original face in the admitted circuit.
        face: usize,
    },
    /// More than 64 response columns were supplied.
    UnitCount,
    /// The response table has the wrong number of original cell increments.
    UnitShape,
    /// A response names a face outside the circuit.
    UnitFace {
        /// Response slot.
        slot: usize,
    },
    /// This response repeats a face from an earlier response.
    DuplicateUnitFace {
        /// Repeated response slot.
        slot: usize,
    },
    /// The old current replay fails continuity on an original cell.
    BaseRow {
        /// Original cell with the imbalanced row.
        cell: usize,
    },
    /// The unit response fails homogeneous continuity on an original cell.
    UnitRow {
        /// Response slot.
        slot: usize,
        /// Original cell with the imbalanced row.
        cell: usize,
    },
    /// The witness does not supply one edit per prepared response.
    WitnessShape,
    /// A witness denominator is zero.
    WitnessScale,
    /// An edit names a different face from the response in its slot.
    EditFace {
        /// Edit slot.
        slot: usize,
    },
    /// An edited resistance is zero or negative.
    NonpositiveResistance {
        /// Edit slot.
        slot: usize,
    },
    /// A candidate current fails the coupled equation for its face.
    Coupling {
        /// Edit slot.
        slot: usize,
    },
    /// A requested current index is outside the original face order.
    OutputFace {
        /// Requested face index.
        face: usize,
    },
    /// A requested potential index is outside the original cell order.
    OutputCell {
        /// Requested cell index.
        cell: usize,
    },
}

impl fmt::Display for ResistancePatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Allocation => f.write_str("could not allocate resistance replay rows"),
            Self::LoadShape => f.write_str("resistance replay load has the wrong shape"),
            Self::LoadScale => f.write_str("invalid resistance replay load scale"),
            Self::Conductance { face } => write!(f, "invalid conductance count on face {face}"),
            Self::Topology { face } => write!(f, "invalid endpoint on face {face}"),
            Self::UnitCount => f.write_str("resistance replay permits at most 64 unit responses"),
            Self::UnitShape => f.write_str("unit response table has the wrong shape"),
            Self::UnitFace { slot } => write!(f, "unit response {slot} has an invalid face"),
            Self::DuplicateUnitFace { slot } => write!(f, "unit response {slot} repeats a face"),
            Self::BaseRow { cell } => write!(f, "original steady replay fails at cell {cell}"),
            Self::UnitRow { slot, cell } => write!(f, "unit response {slot} fails at cell {cell}"),
            Self::WitnessShape => f.write_str("resistance edit witness has the wrong shape"),
            Self::WitnessScale => f.write_str("resistance edit witness denominator is zero"),
            Self::EditFace { slot } => write!(f, "edit {slot} names the wrong original face"),
            Self::NonpositiveResistance { slot } => {
                write!(f, "edit {slot} gives a nonpositive resistance")
            }
            Self::Coupling { slot } => write!(f, "edit {slot} fails its coupled current equation"),
            Self::OutputFace { face } => write!(f, "requested face {face} is out of range"),
            Self::OutputCell { cell } => write!(f, "requested cell {cell} is out of range"),
        }
    }
}

impl std::error::Error for ResistancePatchError {}

/// An exact signed value as an unreduced fraction with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExactResistanceValue {
    numerator: i128,
    denominator: u128,
}

impl ExactResistanceValue {
    /// Return the signed numerator.
    pub fn numerator(self) -> i128 {
        self.numerator
    }

    /// Return the positive denominator.
    pub fn denominator(self) -> u128 {
        self.denominator
    }
}

/// Old steady replay and verified unit responses borrowed for repeated edits.
#[derive(Clone, Copy, Debug)]
pub struct PreparedResistancePatch<'a> {
    faces: &'a [Face],
    load: ResistanceReplayLoad<'a>,
    units: ResistanceUnitResponses<'a>,
}

/// Exact edited steady replay on the original oriented circuit.
#[derive(Debug)]
pub struct VerifiedResistancePatch<'a, 'w> {
    prepared: PreparedResistancePatch<'a>,
    witness: ResistancePatchWitness<'w>,
}

pub(crate) fn admit_original<'a>(
    original: &'a Circuit,
    load: ResistanceReplayLoad<'a>,
    units: ResistanceUnitResponses<'a>,
    rows: &mut [i128],
) -> Result<PreparedResistancePatch<'a>, ResistancePatchError> {
    kernel::admit(
        original.faces(),
        &original.conductance,
        original.volumes.len(),
        original.electrode_count(),
        load,
        units,
        rows,
    )
}

impl<'a> PreparedResistancePatch<'a> {
    /// Check the coupled face-current equations and strictly positive edited resistances.
    ///
    /// This check uses quadratic work in the number of responses and no new allocations.
    pub fn verify<'w>(
        self,
        witness: ResistancePatchWitness<'w>,
    ) -> Result<VerifiedResistancePatch<'a, 'w>, ResistancePatchError> {
        match kernel::verify(self, witness) {
            Ok(()) => Ok(VerifiedResistancePatch {
                prepared: self,
                witness,
            }),
            Err(error) => Err(error),
        }
    }
}

impl VerifiedResistancePatch<'_, '_> {
    /// Reconstruct one edited current in amperes on an original directed face.
    pub fn current(&self, face: usize) -> Result<ExactResistanceValue, ResistancePatchError> {
        if face >= self.prepared.faces.len() {
            return Err(ResistancePatchError::OutputFace { face });
        }
        Ok(kernel::current(self.prepared, self.witness, face))
    }

    /// Reconstruct one exact edited cell potential in volts.
    ///
    /// Floating components, including isolated cells, inherit their gauges
    /// from the supplied base and response columns. A constant offset on a
    /// floating component in any column preserves all reconstructed currents.
    pub fn potential(&self, cell: usize) -> Result<ExactResistanceValue, ResistancePatchError> {
        if cell >= self.prepared.load.base_potential.len() {
            return Err(ResistancePatchError::OutputCell { cell });
        }
        Ok(kernel::potential(self.prepared, self.witness, cell))
    }
}
