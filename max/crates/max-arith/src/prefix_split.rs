//! Check one physical realization of a reference prefix query.
//!
//! Stream a fixed injection through each proposed split. Check every live
//! physical word, including those outside both prefixes. Extra reference
//! words need no match. The injection can survive candidate elimination.

/// One candidate at the time the injection was chosen.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WeightedWord<'a> {
    /// Physical or reference word, in query order.
    pub bits: &'a [bool],
    /// One plus the remaining lie allowance, or zero for a dead word.
    pub weight: u32,
}

/// How to feed the observed answer to the reference policy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReplyOrder {
    /// Both queries accept the same mapped words.
    Direct,
    /// The queries accept complementary sides of the entire mapped support.
    Reversed,
}

impl ReplyOrder {
    /// Translate a physical reply, including a false one.
    pub const fn translate(self, reply: bool) -> bool {
        match self {
            Self::Direct => reply,
            Self::Reversed => !reply,
        }
    }
}

/// Why a proposed query translation failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SplitError {
    /// A query exceeds its word length.
    Length,
    /// A physical candidate is dead or its weight exceeds its image's.
    Weight,
    /// A mapped word disagrees with the proposed orientation.
    Orientation,
}

fn accepts(prefix: &[bool], word: &[bool]) -> bool {
    let mut i = 0;
    while i < prefix.len() {
        if prefix[i] != word[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// A proposed translation of one reference query.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrefixSplit<'a> {
    /// Prefix to ask in the physical state.
    pub physical: &'a [bool],
    /// Prefix requested by the reference policy.
    pub reference: &'a [bool],
    /// One orientation for the entire mapped support.
    pub order: ReplyOrder,
}

impl PrefixSplit<'_> {
    /// Check both reply branches at one live word and its image.
    ///
    /// The caller binds words to the two residuals and checks coverage
    /// and injectivity separately. Use the empty physical prefix for a
    /// reference query constant on the image, reversing for constant no.
    pub fn verify_pair(
        self,
        physical: WeightedWord<'_>,
        reference: WeightedWord<'_>,
    ) -> Result<(), SplitError> {
        if self.physical.len() > physical.bits.len() || self.reference.len() > reference.bits.len()
        {
            return Err(SplitError::Length);
        }
        if physical.weight == 0 || physical.weight > reference.weight {
            return Err(SplitError::Weight);
        }
        let answer = accepts(self.physical, physical.bits);
        if self.order.translate(answer) != accepts(self.reference, reference.bits) {
            return Err(SplitError::Orientation);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{PrefixSplit, ReplyOrder, SplitError, WeightedWord};

    fn word(bits: &[bool], weight: u32) -> WeightedWord<'_> {
        WeightedWord { bits, weight }
    }

    #[test]
    fn local_complement_charges_the_exterior() {
        let split = PrefixSplit {
            physical: &[false, true],
            reference: &[false, false],
            order: ReplyOrder::Reversed,
        };
        for x in [word(split.physical, 1), word(split.reference, 1)] {
            assert_eq!(split.verify_pair(x, x), Ok(()));
        }
        let outside = word(&[true, false], 1);
        assert_eq!(
            split.verify_pair(outside, outside),
            Err(SplitError::Orientation)
        );
    }

    #[test]
    fn reject_overlong_queries_even_when_the_first_bit_misses() {
        let x = word(&[false], 1);
        for (physical, reference) in [(&[true, true][..], &[][..]), (&[][..], &[true, true][..])] {
            let split = PrefixSplit {
                physical,
                reference,
                order: ReplyOrder::Reversed,
            };
            assert_eq!(split.verify_pair(x, x), Err(SplitError::Length));
        }
    }

    #[test]
    fn constant_no_and_weight_boundaries() {
        let split = PrefixSplit {
            physical: &[],
            reference: &[false],
            order: ReplyOrder::Reversed,
        };
        let check = |a, b| split.verify_pair(word(&[], a), word(&[true], b));
        assert_eq!(check(0, 1), Err(SplitError::Weight));
        assert_eq!(check(1, 0), Err(SplitError::Weight));
        assert_eq!(check(u32::MAX, u32::MAX - 1), Err(SplitError::Weight));
        assert_eq!(check(u32::MAX, u32::MAX), Ok(()));
        assert_eq!(check(1, u32::MAX), Ok(()));
    }

    #[test]
    fn every_small_split_preserves_both_discrepancies() {
        // Heap indices 1..16 encode the empty prefix and all extensions to depth three.
        let bits = |i: u32| [i & 4 != 0, i & 2 != 0, i & 1 != 0];
        for x in 8u32..16 {
            for y in 8u32..16 {
                for p in 1u32..16 {
                    for q in 1u32..16 {
                        let dp = 3 - p.ilog2();
                        let dq = 3 - q.ilog2();
                        let physical = &bits(p)[dp as usize..];
                        let reference = &bits(q)[dq as usize..];
                        for (order, table) in [
                            (ReplyOrder::Direct, [false, true]),
                            (ReplyOrder::Reversed, [true, false]),
                        ] {
                            let split = PrefixSplit {
                                physical,
                                reference,
                                order,
                            };
                            let valid = split.verify_pair(word(&bits(x), 1), word(&bits(y), 2));
                            let matches = [false, true].into_iter().all(|r| {
                                let physical_miss = (x >> dp == p) != r;
                                let expected = table[usize::from(r)];
                                assert_eq!(order.translate(r), expected);
                                let reference_miss = (y >> dq == q) != expected;
                                physical_miss == reference_miss
                            });
                            assert_eq!(valid.is_ok(), matches);
                        }
                    }
                }
            }
        }
    }
}
