//! Streaming determinant budgets for rational columns in a common basis.
//!
//! Encode each column with a deeper pole as [`DyadicMinors::Excess`].
//! Otherwise set bit i exactly when row i has valuation -1. Use the
//! same numbering for every column, with at most 128 rows. The producer
//! must establish these valuations and coverage of the matrix.

/// Summary of all square minors, including the empty minor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum DyadicMinors {
    /// All entries have valuation at least -1. The nonzero columns of
    /// twice the matrix modulo two have this common support. Zero denotes
    /// the empty matrix or a matrix with only integral entries.
    Pattern(u128),
    /// Some entry or two-by-two minor has valuation at most -2.
    Excess,
}

/// Maximum denominator exponent over all square minors, capped at two.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum MinorLoss {
    /// Every minor is integral at two.
    Zero,
    /// Some minor needs a factor of two, and two clears all minors.
    One,
    /// A factor of two does not suffice.
    AtLeastTwo,
}

impl DyadicMinors {
    /// Concatenate column groups on the same rows. Associative with
    /// identity `Pattern(0)`. A zero column never displaces the pivot.
    pub const fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Pattern(a), Self::Pattern(b)) => {
                if a == 0 {
                    other
                } else if b == 0 || a == b {
                    self
                } else {
                    Self::Excess
                }
            }
            _ => Self::Excess,
        }
    }

    /// Forget the pivot after the last column of this block.
    pub const fn loss(self) -> MinorLoss {
        match self {
            Self::Pattern(0) => MinorLoss::Zero,
            Self::Pattern(_) => MinorLoss::One,
            Self::Excess => MinorLoss::AtLeastTwo,
        }
    }
}

impl MinorLoss {
    /// Combine independent diagonal blocks. Even matching nonempty
    /// patterns occupy different rows in different blocks.
    pub const fn direct_sum(self, other: Self) -> Self {
        match (self, other) {
            (Self::Zero, _) => other,
            (_, Self::Zero) => self,
            _ => Self::AtLeastTwo,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DyadicMinors::*, MinorLoss::*};

    #[test]
    fn shared_rows_and_disjoint_rows_differ() {
        let high = Pattern(1 << 127);
        assert_eq!(high.merge(Pattern(0)).merge(high).loss(), One);
        assert_eq!(high.loss().direct_sum(high.loss()), AtLeastTwo);
        assert_eq!(high.merge(Pattern(u128::MAX)).loss(), AtLeastTwo);
        assert_eq!(Pattern(0).merge(Excess).loss(), AtLeastTwo);
        assert_eq!(Excess.merge(high).loss(), AtLeastTwo);
    }

    #[test]
    fn all_four_by_four_binary_numerators() {
        // Enumerate pairs of rows and columns independently of the fold.
        for matrix in 0..=u16::MAX {
            let column = |j: u32| u128::from((matrix >> (4 * j)) & 15);
            let bit = |i: u32, j| (column(j) >> i) & 1;
            let odd_pair = (0..4).any(|i| {
                (0..i).any(|j| {
                    (0..4).any(|x| (0..x).any(|y| bit(i, x) * bit(j, y) != bit(j, x) * bit(i, y)))
                })
            });
            let expected = if odd_pair {
                AtLeastTwo
            } else if matrix == 0 {
                Zero
            } else {
                One
            };
            let group = |i, j| Pattern(column(i)).merge(Pattern(column(j)));
            let split = group(0, 1).merge(group(2, 3));
            assert_eq!(split.loss(), expected, "{matrix:#06x}");
            assert_eq!(
                split,
                (0..4).fold(Pattern(0), |s, j| s.merge(Pattern(column(j))))
            );
        }
    }
}
