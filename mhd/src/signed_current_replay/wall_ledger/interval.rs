/// Inclusive mantissa bounds in the units of their ledger field.
///
/// The enclosed real value may be between grid points.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    lower: i128,
    upper: i128,
}

impl Interval {
    /// Admit ordered endpoints.
    pub const fn new(lower: i128, upper: i128) -> Option<Self> {
        if lower <= upper {
            Some(Self { lower, upper })
        } else {
            None
        }
    }

    /// Represent an exact mantissa.
    pub const fn exact(value: i128) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    /// Return the inclusive lower and upper mantissas.
    pub const fn bounds(self) -> (i128, i128) {
        (self.lower, self.upper)
    }

    pub(super) fn add(self, other: Self) -> Option<Self> {
        Some(Self {
            lower: self.lower.checked_add(other.lower)?,
            upper: self.upper.checked_add(other.upper)?,
        })
    }

    pub(super) fn sub(self, other: Self) -> Option<Self> {
        Some(Self {
            lower: self.lower.checked_sub(other.upper)?,
            upper: self.upper.checked_sub(other.lower)?,
        })
    }

    pub(super) fn mul(self, other: Self) -> Option<Self> {
        let first = self.lower.checked_mul(other.lower)?;
        let second = self.lower.checked_mul(other.upper)?;
        let third = self.upper.checked_mul(other.lower)?;
        let fourth = self.upper.checked_mul(other.upper)?;
        Some(Self {
            lower: first.min(second).min(third).min(fourth),
            upper: first.max(second).max(third).max(fourth),
        })
    }

    pub(super) fn square(self) -> Option<Self> {
        let first = self.lower.checked_mul(self.lower)?;
        let second = self.upper.checked_mul(self.upper)?;
        let lower = if self.lower <= 0 && 0 <= self.upper {
            0
        } else {
            first.min(second)
        };
        Some(Self {
            lower,
            upper: first.max(second),
        })
    }

    pub(super) fn neg(self) -> Option<Self> {
        Some(Self {
            lower: self.upper.checked_neg()?,
            upper: self.lower.checked_neg()?,
        })
    }

    pub(super) fn positive_part(self) -> Self {
        Self {
            lower: self.lower.max(0),
            upper: self.upper.max(0),
        }
    }

    pub(super) fn magnitude(self) -> u128 {
        self.lower.unsigned_abs().max(self.upper.unsigned_abs())
    }
}
