//! Capacity admission and complete uniform reconstruction of stored shell amounts.

use super::release::audit::register;
use super::{NonZeroRegister, Register};
use crate::binary64::{InvalidWord, Nonnegative};
use std::cmp::Ordering;

mod collection;
mod rounding;

pub use collection::{
    CheckedUniformField, CollectionError, EncodingBound, EncodingLimit, EncodingLimitError,
    EncodingRefusal, ReconstructionBudget, UniformField,
};
pub use rounding::{ReconstructionError, RoundedCell, Roundoff, UniformGroup};

const MAX_FINE: usize = 4096;
const MAX_COARSE: usize = 64;

/// Every fine capacity has one coarse owner. Amounts and capacities use the same units.
#[derive(Debug, Clone, Copy)]
pub struct Words<'a> {
    pub owners: &'a [usize],
    pub capacities: &'a [u64],
    pub amounts: &'a [u64],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Component {
    Capacity { cell: usize },
    Amount { group: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum AdmissionError {
    #[error("handoff requires 1..=4096 fine cells and 1..=64 nonempty coarse groups")]
    Dimension,
    #[error("handoff owner and capacity lengths differ")]
    Shape,
    #[error("handoff cell {cell} has an out-of-range owner")]
    Owner { cell: usize },
    #[error("nonfinite handoff word at {component:?}")]
    Nonfinite { component: Component },
    #[error("negative handoff word at {component:?}")]
    Negative { component: Component },
    #[error("handoff fine capacity at cell {cell} must be positive")]
    ZeroCapacity { cell: usize },
    #[error("handoff group {group} is empty")]
    EmptyGroup { group: usize },
    #[error("handoff amount at group {group} exceeds its actual fine capacity")]
    OverCapacity { group: usize },
    #[error("handoff accumulator capacity exceeded")]
    Capacity,
}

/// A bounded conservative real-valued lift exists for these immutable inputs.
///
/// This admits capacity, not a rounded reconstruction or a physical geometry.
/// It grants no authority to install simulation state.
#[derive(Debug)]
pub struct Liftable<'a> {
    words: Words<'a>,
}

impl<'a> Liftable<'a> {
    /// Collects every fine cell into private fixed storage before publishing it.
    ///
    /// Reserves one attempt before reconstruction; refusals do not refund it.
    /// At most 128 owner scans, 4096 cell reconstructions and 64 fixed-width
    /// divisions occur. Storage includes 4096 output words and fixed registers.
    /// There are no allocations, input mutations or cancellation points.
    pub fn reconstruct_uniform(
        &self,
        budget: &mut ReconstructionBudget,
    ) -> Result<UniformField<'a>, CollectionError> {
        budget.charge()?;
        let mut amounts = [0; MAX_FINE];
        let bound = collection::collect(self.words, &mut amounts)?;
        Ok(UniformField {
            words: self.words,
            amounts,
            bound,
        })
    }

    /// Prepares one group without allocation, scanning at most 4096 fine owners.
    pub fn uniform_group(&self, group: usize) -> Result<UniformGroup<'a>, ReconstructionError> {
        if group >= self.words.amounts.len() {
            return Err(ReconstructionError::Group { group });
        }
        let total = capacity(self.words.owners, self.words.capacities, group)?;
        let denominator = match NonZeroRegister::new(total) {
            Some(value) => value,
            None => return Err(AdmissionError::EmptyGroup { group }.into()),
        };
        Ok(UniformGroup {
            words: self.words,
            group,
            denominator,
        })
    }

    pub fn words(&self) -> &Words<'a> {
        &self.words
    }
}

fn admit(word: u64, component: Component) -> Result<Nonnegative, AdmissionError> {
    match Nonnegative::from_bits(word) {
        Ok(value) => Ok(value),
        Err(InvalidWord::Nonfinite) => Err(AdmissionError::Nonfinite { component }),
        Err(InvalidWord::Negative) => Err(AdmissionError::Negative { component }),
    }
}

fn capacity(
    owners: &[usize],
    capacities: &[u64],
    group: usize,
) -> Result<Register<33>, AdmissionError> {
    let mut total = Register::ZERO;
    let mut cell = 0;
    while cell < capacities.len() {
        if owners[cell] == group {
            let value = admit(capacities[cell], Component::Capacity { cell })?;
            if value.parts().0 == 0 {
                return Err(AdmissionError::ZeroCapacity { cell });
            }
            if total.overflowing_add(&register(value)) {
                return Err(AdmissionError::Capacity);
            }
        }
        cell += 1;
    }
    Ok(total)
}

fn check_layout(words: Words<'_>) -> Result<(), AdmissionError> {
    let fine = words.capacities.len();
    let coarse = words.amounts.len();
    if fine == 0 || fine > MAX_FINE || coarse == 0 || coarse > MAX_COARSE || coarse > fine {
        return Err(AdmissionError::Dimension);
    }
    if words.owners.len() != fine {
        return Err(AdmissionError::Shape);
    }
    let mut cell = 0;
    while cell < fine {
        if words.owners[cell] >= coarse {
            return Err(AdmissionError::Owner { cell });
        }
        cell += 1;
    }
    Ok(())
}

fn check_groups(words: Words<'_>) -> Result<(), AdmissionError> {
    let mut group = 0;
    while group < words.amounts.len() {
        let amount = admit(words.amounts[group], Component::Amount { group })?;
        let available = capacity(words.owners, words.capacities, group)?;
        if available.is_zero() {
            return Err(AdmissionError::EmptyGroup { group });
        }
        if matches!(register(amount).compare(&available), Ordering::Greater) {
            return Err(AdmissionError::OverCapacity { group });
        }
        group += 1;
    }
    Ok(())
}

/// Checks exact stored-word capacity with bounded stack storage and no allocation.
///
/// At most 4096 * 65 owner comparisons and 4096 33-limb additions are needed.
/// Every refusal leaves the borrowed inputs unchanged. Calls have no cancellation
/// points; scheduling repeated checks is the caller's responsibility.
pub fn admit_lift(words: Words<'_>) -> Result<Liftable<'_>, AdmissionError> {
    check_layout(words)?;
    check_groups(words)?;
    Ok(Liftable { words })
}
