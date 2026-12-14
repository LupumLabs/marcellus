//! INV1 checks exact values of stored binary64 cell inventories.
//!
//! A report describes a predicate, not installation authority or trajectory
//! accuracy. Native representation and checked installation remain separate obligations.

use std::{cmp::Ordering, num::NonZeroU64};

use crate::binary64::{InvalidWord, Nonnegative};

const MAX_CELLS: usize = 64;
const SUM_LIMBS: usize = 33;
const PRODUCT_LIMBS: usize = 34;

/// Fixed cell ordering and salt-amount units come from the live transport model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InventoryPolicy {
    cells: usize,
    numerator: u64,
    denominator: NonZeroU64,
}

impl InventoryPolicy {
    /// The tolerance is exactly `numerator / denominator`, in salt-amount units.
    pub fn new(cells: usize, numerator: u64, denominator: u64) -> Result<Self, InventoryError> {
        if cells == 0 || cells > MAX_CELLS {
            return Err(InventoryError::Dimension { actual: cells });
        }
        let Some(denominator) = NonZeroU64::new(denominator) else {
            return Err(InventoryError::Denominator);
        };
        Ok(Self {
            cells,
            numerator,
            denominator,
        })
    }

    pub fn cells(self) -> usize {
        self.cells
    }

    pub fn tolerance(self) -> (u64, NonZeroU64) {
        (self.numerator, self.denominator)
    }

    /// Checks both actual buffers without modifying or normalizing their words.
    ///
    /// One credit preauthorizes the entire bounded check, including conversion
    /// to words. Refusal consumes that credit; exhausted work consumes nothing.
    /// Copying this report grants no authority to install either buffer.
    pub fn check(
        self,
        source: &[f64],
        candidate: &[f64],
        budget: &mut InventoryBudget,
    ) -> Result<InventoryReport, InventoryError> {
        budget.charge()?;
        self.check_shape(source.len(), InventorySide::Source)?;
        self.check_shape(candidate.len(), InventorySide::Candidate)?;
        let mut source_words = [0; MAX_CELLS];
        let mut candidate_words = [0; MAX_CELLS];
        for cell in 0..self.cells {
            source_words[cell] = source[cell].to_bits();
            candidate_words[cell] = candidate[cell].to_bits();
        }
        self.check_words(&source_words[..self.cells], &candidate_words[..self.cells])
    }

    fn check_shape(self, actual: usize, side: InventorySide) -> Result<(), InventoryError> {
        if actual != self.cells {
            return Err(InventoryError::Shape {
                side,
                expected: self.cells,
                actual,
            });
        }
        Ok(())
    }

    // The stored-bit adapter proof uses this production integer kernel.
    // Native binary64 representation remains an external boundary.
    fn check_words(
        self,
        source: &[u64],
        candidate: &[u64],
    ) -> Result<InventoryReport, InventoryError> {
        self.check_shape(source.len(), InventorySide::Source)?;
        self.check_shape(candidate.len(), InventorySide::Candidate)?;
        let (source_sum, candidate_sum) = accumulate_words(source, candidate)?;
        let drift = source_sum.difference(candidate_sum);
        if !drift.within(self) {
            return Err(InventoryError::Drift);
        }
        Ok(InventoryReport {
            policy: self,
            drift,
        })
    }
}

/// Entitlements for whole INV1 checks, separate from provider call counts.
/// This counter does not measure CPU cycles or bound the FFT provider's work.
#[derive(Debug, PartialEq, Eq)]
pub struct InventoryBudget {
    remaining: u64,
}

impl InventoryBudget {
    pub fn new(checks: u64) -> Self {
        Self { remaining: checks }
    }

    pub fn remaining(&self) -> u64 {
        self.remaining
    }

    /// Observes available checker credit without reserving it.
    pub fn has_credit(&self) -> bool {
        self.remaining != 0
    }

    fn charge(&mut self) -> Result<(), InventoryError> {
        let Some(remaining) = self.remaining.checked_sub(1) else {
            return Err(InventoryError::Work);
        };
        self.remaining = remaining;
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InventorySide {
    Source,
    Candidate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InventoryError {
    #[error("INV1 requires 1..=64 cells, received {actual}")]
    Dimension { actual: usize },
    #[error("INV1 tolerance denominator must be positive")]
    Denominator,
    #[error("INV1 {side:?} requires {expected} inventories, received {actual}")]
    Shape {
        side: InventorySide,
        expected: usize,
        actual: usize,
    },
    #[error("nonfinite INV1 {side:?} inventory at cell {cell}")]
    Nonfinite { side: InventorySide, cell: usize },
    #[error("negative INV1 {side:?} inventory at cell {cell}")]
    Negative { side: InventorySide, cell: usize },
    #[error("exact cell-inventory drift exceeds the INV1 tolerance")]
    Drift,
    #[error("INV1 checker work allowance exhausted")]
    Work,
    #[error("INV1 accumulator capacity exceeded")]
    Capacity,
}

/// Diagnostic evidence for one check; it cannot construct a prepared delay.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InventoryReport {
    policy: InventoryPolicy,
    drift: ScaledInventory,
}

impl InventoryReport {
    pub fn policy(self) -> InventoryPolicy {
        self.policy
    }

    /// Exact absolute drift times 2^1074, as least-significant-first u64 limbs.
    pub fn scaled_drift(&self) -> &[u64; SUM_LIMBS] {
        &self.drift.0
    }

    /// Whether the checked source and candidate cell inventories are equal.
    pub fn is_exact(&self) -> bool {
        matches!(
            compare(&self.drift.0, &ScaledInventory::ZERO.0),
            Ordering::Equal
        )
    }
}

// A finite word needs 2,098 scaled bits; 64 entries need at most 2,104.
// The 2,112-bit accumulator retains subnormals without floating arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ScaledInventory([u64; SUM_LIMBS]);

// The caller validates equal lengths within MAX_CELLS before entering this loop.
fn accumulate_words(
    source: &[u64],
    candidate: &[u64],
) -> Result<(ScaledInventory, ScaledInventory), InventoryError> {
    let mut source_sum = ScaledInventory::ZERO;
    let mut candidate_sum = ScaledInventory::ZERO;
    let mut cell = 0;
    while cell < source.len() {
        source_sum.add_word(source[cell], InventorySide::Source, cell)?;
        candidate_sum.add_word(candidate[cell], InventorySide::Candidate, cell)?;
        cell += 1;
    }
    Ok((source_sum, candidate_sum))
}

impl ScaledInventory {
    const ZERO: Self = Self([0; SUM_LIMBS]);

    fn add_word(
        &mut self,
        word: u64,
        side: InventorySide,
        cell: usize,
    ) -> Result<(), InventoryError> {
        let decoded = match Nonnegative::from_bits(word) {
            Ok(decoded) => decoded,
            Err(InvalidWord::Nonfinite) => return Err(InventoryError::Nonfinite { side, cell }),
            Err(InvalidWord::Negative) => return Err(InventoryError::Negative { side, cell }),
        };
        let (significand, shift) = decoded.parts();
        let limb = shift / 64;
        let offset = shift % 64;
        self.add_limb(limb, significand << offset)?;
        if offset != 0 {
            self.add_limb(limb + 1, significand >> (64 - offset))?;
        }
        Ok(())
    }

    fn add_limb(&mut self, mut index: usize, mut value: u64) -> Result<(), InventoryError> {
        while value != 0 {
            let Some(limb) = self.0.get_mut(index) else {
                return Err(InventoryError::Capacity);
            };
            let (sum, carry) = limb.overflowing_add(value);
            *limb = sum;
            value = u64::from(carry);
            index += 1;
        }
        Ok(())
    }

    fn difference(self, other: Self) -> Self {
        let (mut larger, smaller) = if matches!(compare(&self.0, &other.0), Ordering::Less) {
            (other, self)
        } else {
            (self, other)
        };
        let mut borrow = false;
        let mut index = 0;
        while index < SUM_LIMBS {
            let (difference, first) = larger.0[index].overflowing_sub(smaller.0[index]);
            let (difference, second) = difference.overflowing_sub(u64::from(borrow));
            larger.0[index] = difference;
            borrow = first || second;
            index += 1;
        }
        larger
    }

    fn within(self, policy: InventoryPolicy) -> bool {
        self.product_within(policy.denominator.get(), policy.numerator)
    }

    // Compare the scaled integer product with a bound in whole inventory units.
    fn product_within(self, factor: u64, bound: u64) -> bool {
        let mut product = [0; PRODUCT_LIMBS];
        let mut carry = 0;
        let mut index = 0;
        while index < SUM_LIMBS {
            // (2^64-1)^2 + (2^64-1) fits u128.
            let wide = u128::from(self.0[index]) * u128::from(factor) + carry;
            product[index] = wide as u64;
            carry = wide >> 64;
            index += 1;
        }
        product[SUM_LIMBS] = carry as u64;
        let mut tolerance = [0; PRODUCT_LIMBS];
        tolerance[1074 / 64] = bound << (1074 % 64);
        tolerance[1074 / 64 + 1] = bound >> (64 - 1074 % 64);
        !matches!(compare(&product, &tolerance), Ordering::Greater)
    }
}

fn compare<const N: usize>(left: &[u64; N], right: &[u64; N]) -> Ordering {
    let mut index = N;
    while index != 0 {
        index -= 1;
        if left[index] < right[index] {
            return Ordering::Less;
        }
        if left[index] > right[index] {
            return Ordering::Greater;
        }
    }
    Ordering::Equal
}

mod transfer;
pub use transfer::{Ledger, LedgerReport};

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use proptest::prelude::*;

    fn integer(limbs: &[u64]) -> BigUint {
        BigUint::from_bytes_le(
            &limbs
                .iter()
                .flat_map(|x| x.to_le_bytes())
                .collect::<Vec<_>>(),
        )
    }

    #[test]
    fn carry_exhaustion_is_an_ordinary_refusal() {
        let mut full = ScaledInventory([u64::MAX; SUM_LIMBS]);
        assert_eq!(full.add_limb(0, 1), Err(InventoryError::Capacity));
        assert_eq!(full, ScaledInventory::ZERO);
        let mut empty = ScaledInventory::ZERO;
        assert_eq!(empty.add_limb(SUM_LIMBS, 1), Err(InventoryError::Capacity));
        assert_eq!(empty, ScaledInventory::ZERO);
    }

    #[test]
    fn out_of_range_addition_preserves_the_buffer() {
        let original = ScaledInventory([7; SUM_LIMBS]);
        let mut actual = original;
        assert_eq!(actual.add_limb(usize::MAX, 0), Ok(()));
        assert_eq!(actual, original);
        assert_eq!(
            actual.add_limb(usize::MAX, 1),
            Err(InventoryError::Capacity)
        );
        assert_eq!(actual, original);
    }

    #[test]
    fn word_validation_precedes_mutation_and_capacity() {
        let original = ScaledInventory([u64::MAX; SUM_LIMBS]);
        for side in [InventorySide::Source, InventorySide::Candidate] {
            for word in [
                0x7ff0_0000_0000_0000,
                0xfff0_0000_0000_0000,
                0x7ff0_0000_0000_0001,
                0xfff0_0000_0000_0001,
                0x7ff8_0000_0000_0000,
                0xfff8_0000_0000_0000,
            ] {
                let mut actual = original;
                assert_eq!(
                    actual.add_word(word, side, usize::MAX),
                    Err(InventoryError::Nonfinite {
                        side,
                        cell: usize::MAX,
                    })
                );
                assert_eq!(actual, original);
            }
            for value in [-f64::from_bits(1), -f64::MIN_POSITIVE, -f64::MAX] {
                let mut actual = original;
                assert_eq!(
                    actual.add_word(value.to_bits(), side, usize::MAX),
                    Err(InventoryError::Negative {
                        side,
                        cell: usize::MAX,
                    })
                );
                assert_eq!(actual, original);
            }
            for value in [0.0_f64, -0.0] {
                let mut actual = original;
                assert_eq!(actual.add_word(value.to_bits(), side, usize::MAX), Ok(()));
                assert_eq!(actual, original);
            }
        }
    }

    #[test]
    fn word_capacity_retains_only_the_applied_additions() {
        let mut low_overflow = ScaledInventory([u64::MAX; SUM_LIMBS]);
        assert_eq!(
            low_overflow.add_word((64 << 52) | 1, InventorySide::Source, 0),
            Err(InventoryError::Capacity)
        );
        assert_eq!(
            integer(&low_overflow.0),
            (BigUint::from(1_u8) << 63) - BigUint::from(1_u8)
        );

        let mut high_overflow = ScaledInventory([u64::MAX; SUM_LIMBS]);
        assert_eq!(
            high_overflow.add_word(64 << 52, InventorySide::Source, 0),
            Err(InventoryError::Capacity)
        );
        assert_eq!(
            integer(&high_overflow.0),
            (BigUint::from(1_u8) << 115) - BigUint::from(1_u8)
        );
    }

    #[test]
    fn tolerance_includes_equality_and_rejects_the_next_scaled_unit() {
        for numerator in [0, 1, (1 << 14) - 1, 1 << 14, u64::MAX] {
            let mut equality = ScaledInventory::ZERO;
            equality
                .add_limb(1074 / 64, numerator << (1074 % 64))
                .unwrap();
            equality
                .add_limb(1074 / 64 + 1, numerator >> (64 - 1074 % 64))
                .unwrap();
            assert!(equality.product_within(1, numerator));
            equality.add_limb(0, 1).unwrap();
            assert!(!equality.product_within(1, numerator));
        }
    }

    #[test]
    fn product_comparison_retains_the_final_carry_and_zero_factor() {
        let full = ScaledInventory([u64::MAX; SUM_LIMBS]);
        assert!(!full.product_within(u64::MAX, u64::MAX));
        let mut top_bit = ScaledInventory::ZERO;
        top_bit.0[SUM_LIMBS - 1] = 1 << 63;
        assert!(!top_bit.product_within(2, 0));
        assert!(full.product_within(0, 0));
        assert!(ScaledInventory::ZERO.product_within(u64::MAX, 0));
    }

    proptest! {
        #[test]
        fn product_comparison_matches_independent_integers(
            limbs in prop::collection::vec(any::<u64>(), 0..=SUM_LIMBS),
            factor in any::<u64>(),
            bound in any::<u64>(),
        ) {
            let expected = integer(&limbs) * BigUint::from(factor)
                <= BigUint::from(bound) << 1074;
            let mut actual = ScaledInventory::ZERO;
            actual.0[..limbs.len()].copy_from_slice(&limbs);
            prop_assert_eq!(actual.product_within(factor, bound), expected);
        }

        #[test]
        fn addition_and_capacity_match_independent_integers(
            limbs in any::<[u64; SUM_LIMBS]>(),
            index in 0..SUM_LIMBS + 2,
            input in any::<u64>(),
        ) {
            let total = integer(&limbs) + (BigUint::from(input) << (index * 64));
            let capacity = BigUint::from(1_u8) << (SUM_LIMBS * 64);
            let expected = if total < capacity { Ok(()) } else { Err(InventoryError::Capacity) };
            let mut actual = ScaledInventory(limbs);
            prop_assert_eq!(actual.add_limb(index, input), expected);
            prop_assert_eq!(integer(&actual.0), total % capacity);
        }

        #[test]
        fn all_finite_exponents_accumulate_exactly(
            fields in prop::collection::vec((0_u64..2047, 0_u64..(1 << 52)), 1..=64),
        ) {
            let mut actual = ScaledInventory::ZERO;
            let mut expected = BigUint::from(0_u8);
            for (cell, (exponent, fraction)) in fields.into_iter().enumerate() {
                actual.add_word((exponent << 52) | fraction, InventorySide::Source, cell).unwrap();
                expected += if exponent == 0 {
                    BigUint::from(fraction)
                } else {
                    BigUint::from((1 << 52) | fraction) << (exponent - 1) as usize
                };
                prop_assert_eq!(integer(&actual.0), expected.clone());
            }
        }

        #[test]
        fn word_addition_and_refusal_match_independent_integers(
            limbs in any::<[u64; SUM_LIMBS]>(),
            exponent in 0_u64..2047,
            fraction in 0_u64..(1 << 52),
        ) {
            let shift = exponent.saturating_sub(1) as usize;
            let increment = if exponent == 0 {
                BigUint::from(fraction)
            } else {
                BigUint::from((1 << 52) | fraction) << shift
            };
            let original = integer(&limbs);
            let capacity = BigUint::from(1_u8) << (SUM_LIMBS * 64);
            let total = &original + &increment;
            let lower = &increment % (BigUint::from(1_u8) << ((shift / 64 + 1) * 64));
            let applied = if &original + &lower < capacity { increment } else { lower };
            let mut actual = ScaledInventory(limbs);
            let expected = if total < capacity { Ok(()) } else { Err(InventoryError::Capacity) };
            prop_assert_eq!(
                actual.add_word((exponent << 52) | fraction, InventorySide::Source, 0),
                expected,
            );
            prop_assert_eq!(integer(&actual.0), (original + applied) % capacity);
        }

        #[test]
        fn borrow_and_product_carries_match_independent_integers(
            left in any::<[u64; SUM_LIMBS]>(),
            right in any::<[u64; SUM_LIMBS]>(),
            numerator in any::<u64>(),
            denominator in 1_u64..=u64::MAX,
        ) {
            let (a, b) = (integer(&left), integer(&right));
            let expected = if a >= b { a - b } else { b - a };
            let actual = ScaledInventory(left).difference(ScaledInventory(right));
            prop_assert_eq!(integer(&actual.0), expected.clone());
            let policy = InventoryPolicy::new(64, numerator, denominator).unwrap();
            prop_assert_eq!(actual.within(policy), expected * BigUint::from(denominator) <= BigUint::from(numerator) << 1074);
        }
    }
}
