//! Ordinary numeric debits after one native cancellation observation.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DebitError {
    Cancelled,
    Work,
}

/// Refusal preserves the allowance; cancellation precedes conversion and funds.
pub(super) fn debit(remaining: &mut u64, count: usize, cancelled: bool) -> Result<(), DebitError> {
    if cancelled {
        return Err(DebitError::Cancelled);
    }
    let count = match u64::try_from(count) {
        Ok(count) => count,
        Err(_) => return Err(DebitError::Work),
    };
    let next = match remaining.checked_sub(count) {
        Some(next) => next,
        None => return Err(DebitError::Work),
    };
    *remaining = next;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn cancellation_precedes_zero_count_and_unavailable_work() {
        for (available, count) in [(0, 0), (0, usize::MAX), (17, 1)] {
            let mut remaining = available;
            assert_eq!(
                debit(&mut remaining, count, true),
                Err(DebitError::Cancelled)
            );
            assert_eq!(remaining, available);
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn ordinary_debits_match_wide_integer_accounting(
            available in any::<u64>(),
            count in any::<usize>(),
            cancelled in any::<bool>(),
        ) {
            let mut remaining = available;
            let actual = debit(&mut remaining, count, cancelled);
            let requested = count as u128;
            let (expected, retained) = if cancelled {
                (Err(DebitError::Cancelled), available)
            } else if requested > u128::from(u64::MAX) || requested > u128::from(available) {
                (Err(DebitError::Work), available)
            } else {
                (Ok(()), (u128::from(available) - requested) as u64)
            };
            prop_assert_eq!(actual, expected);
            prop_assert_eq!(remaining, retained);
        }
    }
}
