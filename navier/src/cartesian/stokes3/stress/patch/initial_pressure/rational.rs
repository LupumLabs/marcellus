use super::InitialPressure3Error;

/// A reduced exact signed rational. Denominators are positive.
///
/// Construction and every operation refuse on fixed integer capacity overflow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExactRational3 {
    pub(super) n: i128,
    pub(super) d: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let next = a % b;
        a = b;
        b = next;
    }
    a
}

impl ExactRational3 {
    pub const ZERO: Self = Self { n: 0, d: 1 };

    pub fn new(numerator: i128, denominator: i128) -> Result<Self, InitialPressure3Error> {
        if denominator <= 0 {
            return Err(InitialPressure3Error::Geometry);
        }
        let magnitude = numerator
            .checked_abs()
            .ok_or(InitialPressure3Error::Capacity)?;
        let common = gcd(magnitude, denominator);
        Ok(Self {
            n: numerator / common,
            d: denominator / common,
        })
    }

    pub const fn integer(value: i32) -> Self {
        Self {
            n: value as i128,
            d: 1,
        }
    }

    pub fn numerator(self) -> i128 {
        self.n
    }

    pub fn denominator(self) -> i128 {
        self.d
    }

    pub(super) fn negate(self) -> Self {
        // Admission excludes i128::MIN and reduction preserves that invariant.
        Self {
            n: -self.n,
            d: self.d,
        }
    }

    pub(super) fn add(self, other: Self) -> Result<Self, InitialPressure3Error> {
        let common = gcd(self.d, other.d);
        let left = other.d / common;
        let right = self.d / common;
        let numerator = self
            .n
            .checked_mul(left)
            .and_then(|a| other.n.checked_mul(right).and_then(|b| a.checked_add(b)))
            .ok_or(InitialPressure3Error::Capacity)?;
        let denominator = self
            .d
            .checked_mul(left)
            .ok_or(InitialPressure3Error::Capacity)?;
        Self::new(numerator, denominator)
    }

    pub(super) fn multiply(self, other: Self) -> Result<Self, InitialPressure3Error> {
        let first = gcd(self.n.abs(), other.d);
        let second = gcd(other.n.abs(), self.d);
        let numerator = (self.n / first)
            .checked_mul(other.n / second)
            .ok_or(InitialPressure3Error::Capacity)?;
        let denominator = (self.d / second)
            .checked_mul(other.d / first)
            .ok_or(InitialPressure3Error::Capacity)?;
        Self::new(numerator, denominator)
    }

    pub(super) fn divide(self, other: Self) -> Result<Self, InitialPressure3Error> {
        if other.n == 0 {
            return Err(InitialPressure3Error::Geometry);
        }
        let reciprocal = Self {
            n: if other.n < 0 { -other.d } else { other.d },
            d: other.n.abs(),
        };
        self.multiply(reciprocal)
    }
}
