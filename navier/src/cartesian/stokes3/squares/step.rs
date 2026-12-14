//! Canonical eligibility and one debited exact row, without prepared custody.

use super::super::{momentum::MomentumFields3, work};
use crate::cartesian::Grid3;
use crate::reference::{squares, squares::RowSquares, triple};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct CursorError {
    pub(super) face: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum StepError {
    Budget(work::DebitError),
    Capture,
    Evaluation(triple::Error),
    Accumulation(squares::Error),
}

/// No quota or completed coverage refuses to start before cursor conversion.
pub(super) fn next_face(sum: &RowSquares, quota: usize) -> Result<Option<usize>, CursorError> {
    if quota == 0 || sum.count() >= sum.limit() {
        return Ok(None);
    }
    let face = sum.count();
    match usize::try_from(face) {
        Ok(face) => Ok(Some(face)),
        Err(_) => Err(CursorError { face }),
    }
}

/// The caller supplies the canonical eligible face and one cancellation poll.
/// A reached refusal retains the prefix and its spent debit; success appends.
pub(super) fn step_row(
    grid: &Grid3,
    fields: &MomentumFields3<'_>,
    face: usize,
    cancelled: bool,
    remaining: &mut u64,
    sum: &mut RowSquares,
) -> Result<(), StepError> {
    match work::debit(remaining, 1, cancelled) {
        Ok(()) => {}
        Err(error) => return Err(StepError::Budget(error)),
    }
    let stencil = match grid.momentum_stencil(face) {
        Some(stencil) => stencil,
        None => return Err(StepError::Capture),
    };
    let terms = fields.words(&stencil).terms();
    let row = match triple::evaluate(&terms) {
        Ok(row) => row,
        Err(error) => return Err(StepError::Evaluation(error)),
    };
    match sum.push(&row) {
        Ok(()) => Ok(()),
        Err(error) => Err(StepError::Accumulation(error)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        #[test]
        fn eligibility_retains_actual_prefix_and_uses_its_only_cursor(
            count in 0_u64..16,
            spare in 0_u64..16,
            quota in any::<usize>(),
        ) {
            let mut sum = RowSquares::new(count + spare);
            let row = triple::evaluate(&[]).unwrap();
            for _ in 0..count {
                sum.push(&row).unwrap();
            }
            let before = sum.clone();
            let eligible = next_face(&sum, quota).unwrap();
            if quota == 0 || spare == 0 {
                prop_assert_eq!(eligible, None);
            } else {
                prop_assert_eq!(eligible, Some(count as usize));
            }
            prop_assert_eq!(sum, before);
        }
    }
}
