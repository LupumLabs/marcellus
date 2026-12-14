use core::fmt;
use std::collections::{HashMap, HashSet};

use super::impedance_words::{
    ImpedanceGramWords, accumulate_current_balance, accumulate_current_gram,
    interpolate_goal_energy,
};
use super::{LocalVelocityError, LocalVelocityTrace, VelocityComponent};
use crate::domain::{FaceConnection, OUTLET_CONDUCTANCE};
use crate::{Domain, Face, LOCAL_VELOCITY_SCALE};

/// Current numerators over [`LOCAL_VELOCITY_SCALE`] for the two face loads.
///
/// The edge is oriented from `cell` through its positive-axis `face` (`XMax`,
/// `YMax` or `ZMax`). It must be a shared face or a genuine outlet. A negative
/// word represents current in the opposite direction. The two words refer to
/// the observed voxel's lower and upper faces along the selected component.
#[derive(Clone, Copy, Debug)]
pub struct LocalVelocityBasisCurrent {
    pub cell: [usize; 3],
    pub face: Face,
    pub words: [i64; 2],
}

/// A checked two-face current Gram bound for one domain, cell and component.
///
/// It covers every interpolation fraction in that cell. It borrows the domain
/// and can be reused with different prepared primal candidates for that domain.
#[derive(Debug)]
pub struct LocalVelocityImpedance<'domain> {
    domain: &'domain Domain,
    index: usize,
    component: VelocityComponent,
    gram: ImpedanceGramWords,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalVelocityImpedanceError {
    Velocity(LocalVelocityError),
    InvalidEdge,
    DivergenceMismatch,
    ProbeMismatch,
}

impl fmt::Display for LocalVelocityImpedanceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Velocity(error) => return error.fmt(f),
            Self::InvalidEdge => "currents must identify distinct positive shared or outlet faces",
            Self::DivergenceMismatch => "the current columns do not match the two face loads",
            Self::ProbeMismatch => {
                "the impedance was checked for a different domain, cell or component"
            }
        })
    }
}

impl std::error::Error for LocalVelocityImpedanceError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Velocity(error) => Some(error),
            _ => None,
        }
    }
}

impl From<LocalVelocityError> for LocalVelocityImpedanceError {
    fn from(error: LocalVelocityError) -> Self {
        Self::Velocity(error)
    }
}

impl Domain {
    /// Checks a sparse current witness for the two face loads of one probe.
    ///
    /// Each column must have the divergence of the corresponding face's
    /// conductance times a unit current in the positive component direction.
    /// A prescribed inlet or sealed face has zero load. Unlisted edges have
    /// zero current. Scratch grows with the distinct edges and endpoints
    /// visited. The prepared witness retains their signed resistance Gram matrix.
    pub fn prepare_local_velocity_impedance(
        &self,
        cell: [usize; 3],
        component: VelocityComponent,
        currents: &[LocalVelocityBasisCurrent],
    ) -> Result<LocalVelocityImpedance<'_>, LocalVelocityImpedanceError> {
        let index = self
            .fluid_index(cell)
            .ok_or(LocalVelocityError::InvalidTrace)?;
        let cell_count = self.grid.cell_count();
        // Each cell can supply at most three distinct positive faces.
        if currents.len() > 3 * cell_count {
            return Err(LocalVelocityImpedanceError::InvalidEdge);
        }
        let mut seen = HashSet::new();
        let mut balance = HashMap::new();

        // Subtract the reference loads using the same two faces as the probe.
        let scale = i64::from(LOCAL_VELOCITY_SCALE);
        for (column, face) in Face::PAIRS[component as usize].into_iter().enumerate() {
            let (tail, head, conductance) = match self.face_connection(index, face) {
                FaceConnection::Shared(other) if column == 0 => (other, Some(index), 1),
                FaceConnection::Shared(other) => (index, Some(other), 1),
                FaceConnection::Outlet => (index, None, i64::from(OUTLET_CONDUCTANCE)),
                FaceConnection::Inlet | FaceConnection::Sealed => continue,
            };
            let mut words = [0; 2];
            words[column] = -conductance * scale;
            accumulate_balances(&mut balance, tail, head, words)?;
        }

        let mut gram = ImpedanceGramWords::default();
        for &LocalVelocityBasisCurrent { cell, face, words } in currents {
            let tail = self
                .fluid_index(cell)
                .ok_or(LocalVelocityImpedanceError::InvalidEdge)?;
            let edge = (tail, face as u8);
            if !matches!(face, Face::XMax | Face::YMax | Face::ZMax) || seen.contains(&edge) {
                return Err(LocalVelocityImpedanceError::InvalidEdge);
            }
            let head = match self.face_connection(tail, face) {
                FaceConnection::Shared(other) => Some(other),
                FaceConnection::Outlet => None,
                FaceConnection::Inlet | FaceConnection::Sealed => {
                    return Err(LocalVelocityImpedanceError::InvalidEdge);
                }
            };
            seen.try_reserve(1)
                .map_err(|_| LocalVelocityError::ScratchAllocation)?;
            seen.insert(edge);
            accumulate_balances(&mut balance, tail, head, words)?;
            gram = accumulate_current_gram(gram, words[0], words[1], head.is_none())
                .ok_or(LocalVelocityError::ArithmeticRange)?;
        }
        if balance.values().any(|&words| words != [0, 0]) {
            return Err(LocalVelocityImpedanceError::DivergenceMismatch);
        }
        Ok(LocalVelocityImpedance {
            domain: self,
            index,
            component,
            gram,
        })
    }
}

impl LocalVelocityImpedance<'_> {
    pub(super) fn energy_at(
        &self,
        domain: &Domain,
        index: usize,
        trace: LocalVelocityTrace,
        component: VelocityComponent,
    ) -> Result<Option<u128>, LocalVelocityImpedanceError> {
        if !core::ptr::eq(self.domain, domain) || self.index != index || self.component != component
        {
            return Err(LocalVelocityImpedanceError::ProbeMismatch);
        }
        // An energy outside the word range leaves the direct current available.
        Ok(interpolate_goal_energy(
            self.gram,
            trace.fractions[component as usize],
        ))
    }
}

fn accumulate_balances(
    balance: &mut HashMap<usize, [i128; 2]>,
    tail: usize,
    head: Option<usize>,
    words: [i64; 2],
) -> Result<(), LocalVelocityError> {
    for (vertex, is_head) in [(Some(tail), false), (head, true)] {
        if let Some(vertex) = vertex {
            let totals = match balance.get_mut(&vertex) {
                Some(totals) => totals,
                None => {
                    balance
                        .try_reserve(1)
                        .map_err(|_| LocalVelocityError::ScratchAllocation)?;
                    balance.entry(vertex).or_default()
                }
            };
            for (total, word) in totals.iter_mut().zip(words) {
                *total = accumulate_current_balance(*total, word, is_head)
                    .ok_or(LocalVelocityError::ArithmeticRange)?;
            }
        }
    }
    Ok(())
}
