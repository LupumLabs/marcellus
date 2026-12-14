use core::fmt;

use crate::domain::{FaceConnection, OUTLET_CONDUCTANCE};
use crate::{Domain, Face};

use decision::checked_sign;

mod decision;
#[cfg(test)]
mod tests;

const OUTLET_SLOT: usize = 3;
const _: () = assert!(OUTLET_CONDUCTANCE == 2);

/// Trial values and residual currents for one original grounded face query.
/// All four slices use the domain's X-fast cell order. Values and currents
/// are signed numerators over the same positive denominator.
#[derive(Clone, Copy)]
pub struct GroundedFaceSignWitness<'a> {
    pub denominator: u64,
    pub primal: &'a [i64],
    pub dual: &'a [i64],
    /// Currents for the primal residual, in slots +X, +Y, +Z and outlet.
    pub primal_currents: &'a [[i64; 4]],
    /// Currents for the dual residual, with the same slots and orientation.
    pub dual_currents: &'a [[i64; 4]],
}

impl GroundedFaceSignWitness<'_> {
    fn values(self, index: usize) -> [i128; 2] {
        [self.primal[index], self.dual[index]].map(i128::from)
    }

    fn currents(self, index: usize, slot: usize) -> [i64; 2] {
        [
            self.primal_currents[index][slot],
            self.dual_currents[index][slot],
        ]
    }
}

/// Certified sign of the original outward shared-face velocity in inlet-speed units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroundedFaceSign {
    Negative,
    ExactZero,
    Positive,
    Unresolved,
}

/// Evidence or arithmetic that could not be checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroundedFaceSignError {
    ZeroDenominator,
    WrongLength { expected: usize, actual: usize },
    NotSharedFace { cell: [usize; 3], face: Face },
    InactiveEvidence { cell: [usize; 3] },
    UnexpectedCurrent { cell: [usize; 3], slot: usize },
    InfeasiblePrimal { cell: [usize; 3] },
    InfeasibleDual { cell: [usize; 3] },
    ArithmeticRange,
}

impl fmt::Display for GroundedFaceSignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ZeroDenominator => write!(f, "residual evidence requires a positive denominator"),
            Self::WrongLength { expected, actual } => {
                write!(f, "expected {expected} evidence entries, received {actual}")
            }
            Self::NotSharedFace { cell, face } => {
                write!(f, "{face:?} of {cell:?} is not shared by active cells")
            }
            Self::InactiveEvidence { cell } => write!(f, "inactive cell {cell:?} carries evidence"),
            Self::UnexpectedCurrent { cell, slot } => {
                write!(f, "cell {cell:?} has no arc for current slot {slot}")
            }
            Self::InfeasiblePrimal { cell } => {
                write!(
                    f,
                    "primal current divergence differs from the residual at {cell:?}"
                )
            }
            Self::InfeasibleDual { cell } => {
                write!(
                    f,
                    "dual current divergence differs from the residual at {cell:?}"
                )
            }
            Self::ArithmeticRange => write!(f, "residual certificate exceeds the integer range"),
        }
    }
}

impl std::error::Error for GroundedFaceSignError {}

/// Verify the sign of the original grounded potential drop across a unit face.
///
/// The caller supplies the domain and the outward orientation from `cell`.
/// Primal and dual trials may be approximate. The checker verifies the current
/// divergences against every original row, with unit inlet forcing and outlet
/// conductance two. Ordinary currents point from each cell to its positive
/// axis neighbor, and outlet currents point to ground. Inactive cells and
/// missing arcs require zero entries. The checker uses bounded integer
/// arithmetic and constant temporary storage.
///
/// `Unresolved` means the certified interval still meets zero. A singleton at
/// zero gives `ExactZero`.
pub fn certify_grounded_face_sign(
    domain: &Domain,
    cell: [usize; 3],
    face: Face,
    witness: GroundedFaceSignWitness<'_>,
) -> Result<GroundedFaceSign, GroundedFaceSignError> {
    let denominator = i128::from(witness.denominator);
    if denominator == 0 {
        return Err(GroundedFaceSignError::ZeroDenominator);
    }
    let count = domain.grid().cell_count();
    for actual in [
        witness.primal.len(),
        witness.dual.len(),
        witness.primal_currents.len(),
        witness.dual_currents.len(),
    ] {
        if actual != count {
            return Err(GroundedFaceSignError::WrongLength {
                expected: count,
                actual,
            });
        }
    }
    let tail = domain
        .fluid_index(cell)
        .ok_or(GroundedFaceSignError::NotSharedFace { cell, face })?;
    let FaceConnection::Shared(head) = domain.face_connection(tail, face) else {
        return Err(GroundedFaceSignError::NotSharedFace { cell, face });
    };
    let raw = i128::from(witness.primal[tail]) - i128::from(witness.primal[head]);
    let mut corrected = raw
        .checked_mul(denominator)
        .ok_or(GroundedFaceSignError::ArithmeticRange)?;
    let mut gram = CurrentGram::default();
    for index in 0..count {
        let probe = denominator * (i128::from(index == tail) - i128::from(index == head));
        let residual = check_row(domain, index, witness, denominator, probe, &mut gram)?;
        let correction = i128::from(witness.dual[index])
            .checked_mul(residual)
            .ok_or(GroundedFaceSignError::ArithmeticRange)?;
        corrected = corrected
            .checked_add(correction)
            .ok_or(GroundedFaceSignError::ArithmeticRange)?;
    }
    match checked_sign(corrected, gram.cross, gram.primal, gram.dual) {
        Some(-1) => Ok(GroundedFaceSign::Negative),
        Some(0) => Ok(GroundedFaceSign::Unresolved),
        Some(1) => Ok(GroundedFaceSign::Positive),
        Some(2) => Ok(GroundedFaceSign::ExactZero),
        _ => Err(GroundedFaceSignError::ArithmeticRange),
    }
}

fn check_row(
    domain: &Domain,
    index: usize,
    witness: GroundedFaceSignWitness<'_>,
    denominator: i128,
    probe: i128,
    gram: &mut CurrentGram,
) -> Result<i128, GroundedFaceSignError> {
    let values = witness.values(index);
    let cell = domain.grid().cell_at_index(index);
    if domain.stencils[index] == 0 {
        if values != [0; 2]
            || witness.primal_currents[index] != [0; 4]
            || witness.dual_currents[index] != [0; 4]
        {
            return Err(GroundedFaceSignError::InactiveEvidence { cell });
        }
        return Ok(0);
    }

    let outlet = matches!(
        domain.face_connection(index, Face::XMax),
        FaceConnection::Outlet
    );
    let ground = witness.currents(index, OUTLET_SLOT);
    if outlet {
        gram.accumulate(ground, 1)?;
    } else if ground != [0; 2] {
        return Err(GroundedFaceSignError::UnexpectedCurrent {
            cell,
            slot: OUTLET_SLOT,
        });
    }
    let ground_weight = i128::from(OUTLET_CONDUCTANCE) * i128::from(outlet);
    let mut action = values.map(|value| ground_weight * value);
    let mut divergence = ground.map(i128::from);

    // Widen before all row operations. A row uses at most six differences
    // of i64 words, one shunt of weight two, and a u64 source denominator.
    for (slot, [negative, positive]) in Face::PAIRS.into_iter().enumerate() {
        for (face, outgoing) in [(negative, false), (positive, true)] {
            if let FaceConnection::Shared(other) = domain.face_connection(index, face) {
                let neighbor = witness.values(other);
                action[0] += values[0] - neighbor[0];
                action[1] += values[1] - neighbor[1];
                let tail = if outgoing { index } else { other };
                let current = witness.currents(tail, slot);
                let direction = if outgoing { 1 } else { -1 };
                divergence[0] += direction * i128::from(current[0]);
                divergence[1] += direction * i128::from(current[1]);
                if outgoing {
                    gram.accumulate(current, 2)?;
                }
            } else if outgoing && witness.currents(index, slot) != [0; 2] {
                return Err(GroundedFaceSignError::UnexpectedCurrent { cell, slot });
            }
        }
    }
    let inlet = matches!(
        domain.face_connection(index, Face::XMin),
        FaceConnection::Inlet
    );
    let residual = denominator * i128::from(inlet) - action[0];
    if divergence[0] != residual {
        return Err(GroundedFaceSignError::InfeasiblePrimal { cell });
    }
    if divergence[1] != probe - action[1] {
        return Err(GroundedFaceSignError::InfeasibleDual { cell });
    }
    Ok(residual)
}

#[derive(Default)]
struct CurrentGram {
    primal: i128,
    cross: i128,
    dual: i128,
}

impl CurrentGram {
    fn accumulate(
        &mut self,
        currents: [i64; 2],
        resistance_twice: i128,
    ) -> Result<(), GroundedFaceSignError> {
        let [primal, dual] = currents.map(i128::from);
        let accumulate = |sum: i128, product: i128| {
            product
                .checked_mul(resistance_twice)
                .and_then(|term| sum.checked_add(term))
                .ok_or(GroundedFaceSignError::ArithmeticRange)
        };
        self.primal = accumulate(self.primal, primal * primal)?;
        self.cross = accumulate(self.cross, primal * dual)?;
        self.dual = accumulate(self.dual, dual * dual)?;
        Ok(())
    }
}
