use std::{cmp::Ordering, fmt, num::NonZeroU64};

/// A nonnegative rational in lowest terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Ratio {
    numerator: u64,
    denominator: NonZeroU64,
}

impl Ratio {
    pub(super) fn new(numerator: u64, denominator: u64) -> Self {
        let mut a = numerator;
        let mut b = NonZeroU64::new(denominator)
            .expect("positive model scale")
            .get();
        while b != 0 {
            (a, b) = (b, a % b);
        }
        Self {
            numerator: numerator / a,
            denominator: NonZeroU64::new(denominator / a).expect("positive reduced scale"),
        }
    }

    pub(super) const fn integer(value: u64) -> Self {
        Self {
            numerator: value,
            denominator: NonZeroU64::MIN,
        }
    }

    pub(super) const fn parts(self) -> (u64, u64) {
        (self.numerator, self.denominator.get())
    }
}

impl Ord for Ratio {
    fn cmp(&self, other: &Self) -> Ordering {
        (u128::from(self.numerator) * u128::from(other.denominator.get()))
            .cmp(&(u128::from(other.numerator) * u128::from(self.denominator.get())))
    }
}

impl PartialOrd for Ratio {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Ratio {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.numerator, self.denominator)
    }
}
