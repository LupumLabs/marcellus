//! Bounded phase factors for rotating the two height coefficients together.

use super::Scaled;

const QUADRANT_Q65: u128 = 1 << 63;
const OCTANT_Q65: u128 = QUADRANT_Q65 / 2;
const FACTOR_BITS: i32 = 72;
const INTERNAL_BITS: u32 = 100;
const ONE: [i128; 2] = [1 << FACTOR_BITS; 2];

// Floors in units of 2^-100. Machin's formula and the alternating arctangent
// series bound pi; squaring the two adjacent integers bounds sqrt(2).
const PI: Positive = Positive::enclose(0x32_43f6_a888_5a30_8d31_3198_a2e0);
const SQRT_TWO: Positive = Positive::enclose(0x16_a09e_667f_3bcc_908b_2fb1_366e);

#[derive(Clone, Copy)]
pub(super) struct Rotation {
    cosine: [i128; 2],
    sine: [i128; 2],
}

impl Rotation {
    pub(super) fn new(center_q65: u128) -> Self {
        Self::at(center_q65, true)
    }

    pub(super) fn unit(center_q65: u128) -> Self {
        Self::at(center_q65, false)
    }

    fn at(center_q65: u128, normalized: bool) -> Self {
        let quadrant = (center_q65 / QUADRANT_Q65) % 4;
        let within = center_q65 % QUADRANT_Q65;
        let (cosine, sine) = if within == 0 {
            let peak = if normalized { SQRT_TWO.factor() } else { ONE };
            (peak, [0, 0])
        } else if within == OCTANT_Q65 {
            let equal = if normalized {
                ONE
            } else {
                SQRT_TWO.div(2).factor()
            };
            (equal, equal)
        } else {
            let flipped = within > OCTANT_Q65;
            let (cosine, sine) = octant(within.min(QUADRANT_Q65 - within));
            let factor = |component: Positive| {
                if normalized {
                    component.mul(SQRT_TWO).factor()
                } else {
                    // Each unit factor is bounded by one even when the
                    // Taylor enclosure extends above it near a cardinal.
                    component.factor().map(|word| word.min(ONE[0]))
                }
            };
            if flipped {
                (factor(sine), factor(cosine))
            } else {
                (factor(cosine), factor(sine))
            }
        };
        let (cosine, sine) = match quadrant {
            0 => (cosine, sine),
            1 => (negate(sine), cosine),
            2 => (negate(cosine), negate(sine)),
            _ => (sine, negate(cosine)),
        };
        Self { cosine, sine }
    }

    /// Coefficients of the cosine and sine in the centered height.
    pub(super) fn apply(self, a: Scaled, b: Scaled) -> [Scaled; 2] {
        [
            Scaled::linear_fixed([(a, self.cosine), (b, self.sine)], FACTOR_BITS),
            Scaled::linear_fixed([(b, self.cosine), (a, negate(self.sine))], FACTOR_BITS),
        ]
    }

    /// Adds the mixed wave after shifting it by this unit rotation.
    pub(super) fn add(self, [x, y]: [Scaled; 2], [a, b]: [Scaled; 2]) -> [Scaled; 2] {
        [
            Scaled::linear_fixed([(x, ONE), (a, self.cosine), (b, self.sine)], FACTOR_BITS),
            Scaled::linear_fixed(
                [(y, ONE), (b, self.cosine), (a, negate(self.sine))],
                FACTOR_BITS,
            ),
        ]
    }
}

fn negate([lower, upper]: [i128; 2]) -> [i128; 2] {
    [-upper, -lower]
}

fn octant(turns_q65: u128) -> (Positive, Positive) {
    // radians = pi * turns_q65 / 2^64. The dyadic factor is exact at Q100.
    let angle = PI.mul(Positive::point(turns_q65 << (INTERNAL_BITS - 64)));
    let square = angle.mul(angle);
    let cosine = series(Positive::point(1 << INTERNAL_BITS), square, 0);
    let sine = series(angle, square, 1);
    (cosine, sine)
}

/// The alternating sine or cosine series on the first octant. The terms
/// decrease in magnitude there, so partial sums 14 and 15 enclose the value.
fn series(first: Positive, square: Positive, power: u128) -> Positive {
    let mut term = first;
    let mut sum = first;
    for n in 1..=14 {
        let degree = power + 2 * n;
        term = term.mul(square).div(degree * (degree - 1));
        sum = if n % 2 == 0 {
            sum.add(term)
        } else {
            sum.sub(term)
        };
    }
    let degree = power + 30;
    let next = term.mul(square).div(degree * (degree - 1));
    Positive {
        lower: sum.lower.saturating_sub(next.upper),
        upper: sum.upper,
    }
}

#[derive(Clone, Copy)]
struct Positive {
    lower: u128,
    upper: u128,
}

impl Positive {
    const fn point(word: u128) -> Self {
        Self {
            lower: word,
            upper: word,
        }
    }

    const fn enclose(floor: u128) -> Self {
        Self {
            lower: floor,
            upper: floor + 1,
        }
    }

    fn add(self, rhs: Self) -> Self {
        Self {
            lower: self.lower + rhs.lower,
            upper: self.upper + rhs.upper,
        }
    }

    fn sub(self, rhs: Self) -> Self {
        Self {
            // All series partial sums on the first octant are nonnegative.
            lower: self.lower.saturating_sub(rhs.upper),
            upper: self.upper - rhs.lower,
        }
    }

    fn mul(self, rhs: Self) -> Self {
        let (lower, _) = product(self.lower, rhs.lower);
        let (upper, remainder) = product(self.upper, rhs.upper);
        Self {
            lower,
            upper: upper + u128::from(remainder),
        }
    }

    fn div(self, divisor: u128) -> Self {
        Self {
            lower: self.lower / divisor,
            upper: self.upper.div_ceil(divisor),
        }
    }

    fn factor(self) -> [i128; 2] {
        let shift = INTERNAL_BITS - FACTOR_BITS as u32;
        [
            (self.lower >> shift) as i128,
            self.upper.div_ceil(1 << shift) as i128,
        ]
    }
}

// Multiply Q100 words below 4 using 50-bit halves. Return the quotient and
// whether any discarded bit was set, so the caller can round either way.
fn product(a: u128, b: u128) -> (u128, bool) {
    const HALF: u32 = INTERNAL_BITS / 2;
    const MASK: u128 = (1 << HALF) - 1;
    let (a_hi, a_lo) = (a >> HALF, a & MASK);
    let (b_hi, b_lo) = (b >> HALF, b & MASK);
    let low = a_lo * b_lo;
    let middle = a_hi * b_lo + a_lo * b_hi + (low >> HALF);
    let high = a_hi * b_hi + (middle >> HALF);
    (high, (low | middle) & MASK != 0)
}
