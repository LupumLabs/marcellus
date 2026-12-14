use super::{PatchOrientation3, PatchTraction3Error, PeriodicPatch3, RationalTurn3, TurnSpan3};

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let next = a % b;
        a = b;
        b = next;
    }
    a
}

impl RationalTurn3 {
    /// Reduce an exact rational coordinate modulo one turn.
    pub fn new(numerator: u32, denominator: u32) -> Result<Self, PatchTraction3Error> {
        if denominator == 0 {
            return Err(PatchTraction3Error::Geometry);
        }
        let numerator = numerator % denominator;
        let divisor = gcd(u128::from(numerator), u128::from(denominator)) as u32;
        Ok(Self {
            numerator: numerator / divisor,
            denominator: denominator / divisor,
        })
    }
    pub fn numerator(self) -> u32 {
        self.numerator
    }
    pub fn denominator(self) -> u32 {
        self.denominator
    }
}

impl TurnSpan3 {
    /// Admit a positive span of at most one turn. One remains distinct from zero.
    pub fn new(numerator: u32, denominator: u32) -> Result<Self, PatchTraction3Error> {
        if numerator == 0 || denominator == 0 || numerator > denominator {
            return Err(PatchTraction3Error::Geometry);
        }
        let divisor = gcd(u128::from(numerator), u128::from(denominator)) as u32;
        Ok(Self {
            numerator: numerator / divisor,
            denominator: denominator / divisor,
        })
    }
    pub fn full() -> Self {
        Self {
            numerator: 1,
            denominator: 1,
        }
    }
    pub fn numerator(self) -> u32 {
        self.numerator
    }
    pub fn denominator(self) -> u32 {
        self.denominator
    }
    pub fn is_full(self) -> bool {
        self.numerator == self.denominator
    }
}

impl PeriodicPatch3 {
    /// Tangential order is cyclic: X uses (Y,Z), Y uses (Z,X), Z uses (X,Y).
    pub fn new(
        axis: super::Axis3,
        orientation: PatchOrientation3,
        plane: RationalTurn3,
        starts: [RationalTurn3; 2],
        spans: [TurnSpan3; 2],
    ) -> Self {
        Self {
            axis,
            orientation,
            plane,
            starts,
            spans,
        }
    }
    pub fn axis(self) -> super::Axis3 {
        self.axis
    }
    pub fn orientation(self) -> PatchOrientation3 {
        self.orientation
    }
    pub fn plane(self) -> RationalTurn3 {
        self.plane
    }
    pub fn starts(self) -> [RationalTurn3; 2] {
        self.starts
    }
    pub fn spans(self) -> [TurnSpan3; 2] {
        self.spans
    }
    pub(super) fn tangents(self) -> [usize; 2] {
        let a = self.axis.index();
        [(a + 1) % 3, (a + 2) % 3]
    }
}

/// Reduced nonnegative residue. Geometry admission bounds denominators below 2^118.
#[derive(Clone, Copy, Debug)]
pub(super) struct Ratio {
    pub n: u128,
    pub d: u128,
}
impl Ratio {
    pub fn new(n: u128, d: u128) -> Result<Self, PatchTraction3Error> {
        if d == 0 {
            return Err(PatchTraction3Error::Geometry);
        }
        let n = n % d;
        let common = gcd(n, d);
        Ok(Self {
            n: n / common,
            d: d / common,
        })
    }
    pub fn turn(value: RationalTurn3) -> Self {
        Self {
            n: u128::from(value.numerator),
            d: u128::from(value.denominator),
        }
    }
    pub fn end(start: RationalTurn3, span: TurnSpan3) -> Result<Self, PatchTraction3Error> {
        Self::new(
            u128::from(start.numerator) * u128::from(span.denominator)
                + u128::from(span.numerator) * u128::from(start.denominator),
            u128::from(start.denominator) * u128::from(span.denominator),
        )
    }
    pub fn relative(
        self,
        index: usize,
        count: usize,
        offset: u8,
    ) -> Result<Self, PatchTraction3Error> {
        if count < 3
            || (count as u128) > (1_u128 << 53)
            || index >= count
            || !(1..=2).contains(&offset)
        {
            return Err(PatchTraction3Error::Geometry);
        }
        let sample_d = 2 * count as u128;
        let sample_n = (2 * index as u128 + u128::from(offset)) % sample_d;
        let d = self
            .d
            .checked_mul(sample_d)
            .ok_or(PatchTraction3Error::Capacity)?;
        let left = self
            .n
            .checked_mul(sample_d)
            .ok_or(PatchTraction3Error::Capacity)?;
        let right = sample_n
            .checked_mul(self.d)
            .ok_or(PatchTraction3Error::Capacity)?;
        let n = if left >= right {
            left - right
        } else {
            d - (right - left)
        };
        Self::new(n, d)
    }
    fn add_mod(a: u128, b: u128, d: u128) -> u128 {
        if a >= d - b { a - (d - b) } else { a + b }
    }
    pub fn mode(self, mut mode: usize) -> Self {
        let mut n = 0;
        let mut addend = self.n;
        while mode != 0 {
            if mode & 1 != 0 {
                n = Self::add_mod(n, addend, self.d);
            }
            mode >>= 1;
            if mode != 0 {
                addend = Self::add_mod(addend, addend, self.d);
            }
        }
        Self { n, d: self.d }
    }
    /// Floor of 2^64*n/d without constructing the potentially 182-bit numerator.
    pub fn dyadic(self) -> Result<u64, PatchTraction3Error> {
        let mut remainder = self.n;
        let mut word = 0_u64;
        let mut bit = 0;
        while bit < 64 {
            remainder = remainder
                .checked_mul(2)
                .ok_or(PatchTraction3Error::Capacity)?;
            word <<= 1;
            if remainder >= self.d {
                remainder -= self.d;
                word |= 1;
            }
            bit += 1;
        }
        Ok(word)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    #[test]
    fn patch_rational_phase_conversion_keeps_large_denominators_and_seams() {
        let start = RationalTurn3::new(u32::MAX - 1, u32::MAX).unwrap();
        let span = TurnSpan3::new(u32::MAX - 3, u32::MAX - 2).unwrap();
        for count in [3, 17, 1_usize << 53] {
            for index in [0, count - 1] {
                for offset in [1, 2] {
                    let ratio = Ratio::end(start, span)
                        .unwrap()
                        .relative(index, count, offset)
                        .unwrap()
                        .mode((count - 1) / 2);
                    let expected = (BigInt::from(ratio.n) << 64) / BigInt::from(ratio.d);
                    assert_eq!(BigInt::from(ratio.dyadic().unwrap()), expected);
                    assert!(ratio.n < ratio.d);
                }
            }
        }
        let seam = Ratio::turn(RationalTurn3::new(0, 1).unwrap())
            .relative(4, 5, 2)
            .unwrap();
        assert_eq!(seam.n, 0);
    }
}
