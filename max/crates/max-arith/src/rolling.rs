//! Replay finite schedules for adaptive prefix identification with two false replies.
//!
//! Block widths follow the branch where every checkpoint answers yes.
//! Each row also reserves a complete continuation for a no answer.

/// Why a proposed rolling schedule cannot certify the supplied budget.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RollingError {
    /// A block makes no progress or exceeds the unguessed suffix.
    InvalidBlock,
    /// The schedule ends before the last digit is guessed.
    Incomplete,
    /// A checkpoint or one of its continuations exceeds the budget.
    InsufficientBudget,
}

/// Certify a budget before erasures for a binary word with up to two lies.
/// Every prefix must be available as a query.
/// Each block guesses its digits, then tests the whole tentative prefix once.
/// A yes certifies the previous tentative prefix. A no leaves one possible
/// lie below that previous prefix and none outside it. The final singleton
/// still needs a check unless the word was empty.
///
/// Runs in linear time in the number of blocks with constant extra space.
/// Rejection makes no claim about other schedules or the optimal budget.
pub fn verify_rolling_schedule(
    digits: u32,
    budget: u32,
    blocks: &[u32],
) -> Result<(), RollingError> {
    verify_from(digits, digits, budget, blocks)
}

// The remaining heights satisfy inner <= outer at every checkpoint.
fn verify_from(
    mut outer: u32,
    mut inner: u32,
    mut remaining: u32,
    blocks: &[u32],
) -> Result<(), RollingError> {
    let mut i = 0;
    while i < blocks.len() {
        let width = blocks[i];
        if width == 0 || width > inner {
            return Err(RollingError::InvalidBlock);
        }
        if width >= remaining {
            return Err(RollingError::InsufficientBudget);
        }
        remaining -= width + 1;
        if remaining <= outer {
            return Err(RollingError::InsufficientBudget);
        }

        // The mixed exit costs max(outer + 1, inner + E₁(outer)).
        // Here remaining > outer >= inner. Two u32 factors fit in u64.
        let extra = u64::from(remaining - inner);
        if extra * (extra - 1) < 2 * u64::from(outer) {
            return Err(RollingError::InsufficientBudget);
        }
        outer = inner;
        inner -= width;
        i += 1;
    }
    if inner != 0 {
        return Err(RollingError::Incomplete);
    }
    if outer != 0 && u64::from(remaining) < u64::from(outer) + 2 {
        return Err(RollingError::InsufficientBudget);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::RollingError::{Incomplete, InsufficientBudget, InvalidBlock};
    use super::verify_rolling_schedule as verify;

    #[test]
    fn empty_and_unfinished_words() {
        assert_eq!(verify(0, 0, &[]), Ok(()));
        assert_eq!(verify(0, 10, &[1]), Err(InvalidBlock));
        assert_eq!(verify(1, 5, &[]), Err(Incomplete));
        assert_eq!(verify(4, 11, &[2, 1]), Err(Incomplete));
        assert_eq!(verify(4, 11, &[2, 0, 2]), Err(InvalidBlock));
        assert_eq!(verify(4, 11, &[2, 3]), Err(InvalidBlock));
        assert_eq!(verify(1, 10, &[1, 1]), Err(InvalidBlock));
    }

    #[test]
    fn the_choice_of_checkpoint_changes_the_budget() {
        assert_eq!(verify(4, 11, &[2, 2]), Err(InsufficientBudget));
        assert_eq!(verify(4, 12, &[2, 2]), Ok(()));
        assert_eq!(verify(4, 11, &[2, 1, 1]), Ok(()));
        assert_eq!(verify(4, 10, &[2, 1, 1]), Err(InsufficientBudget));
    }

    #[test]
    fn hundred_digits() {
        let blocks = [9, 9, 8, 8, 8, 7, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 1];
        assert_eq!(verify(100, 126, &blocks), Ok(()));
        assert_eq!(verify(100, 125, &blocks), Err(InsufficientBudget));
    }

    #[test]
    fn extreme_inputs_do_not_wrap() {
        assert_eq!(verify(1, 0, &[1]), Err(InsufficientBudget));
        assert_eq!(
            verify(u32::MAX, u32::MAX, &[u32::MAX]),
            Err(InsufficientBudget)
        );
        assert_eq!(verify(u32::MAX, u32::MAX, &[1]), Err(InsufficientBudget));
        assert_eq!(verify(1, u32::MAX, &[1]), Ok(()));
        assert_eq!(verify(1, u32::MAX, &[u32::MAX]), Err(InvalidBlock));
    }

    // Price every possible first rejection and the all-yes path independently.
    fn cost(digits: u32, blocks: &[u32]) -> u32 {
        let mut outer = digits;
        let mut inner = digits;
        let mut spent = 0;
        let mut worst = 0;
        for &width in blocks {
            spent += width + 1;
            let extra = (1..).find(|&e| e * (e - 1) >= 2 * outer).unwrap();
            worst = worst.max(spent + (outer + 1).max(inner + extra));
            outer = inner;
            inner -= width;
        }
        worst.max(spent + outer + 2)
    }

    #[test]
    fn every_partition_through_ten_digits() {
        for n in 1..=10 {
            for cuts in 0..(1 << (n - 1)) {
                let mut widths = [0; 10];
                let mut count = 0;
                for digit in 0..n {
                    widths[count] += 1;
                    if cuts & (1 << digit) != 0 {
                        count += 1;
                    }
                }
                let blocks = &widths[..=count];
                let k = cost(n, blocks);
                assert_eq!(verify(n, k, blocks), Ok(()));
                assert_eq!(verify(n, k - 1, blocks), Err(InsufficientBudget));
            }
        }
    }
}
