use std::{cmp::Ordering, fmt, num::NonZeroU128};

const SQRT_BASE_FRACTION_BITS: u32 = 24;

/// A reduced exact fraction with a positive denominator and a symmetric
/// numerator range from `-i128::MAX` to `i128::MAX`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    numerator: i128,
    denominator: NonZeroU128,
}

impl Rational {
    /// The additive identity, represented as `0/1`.
    pub const ZERO: Self = Self::integer(0);

    /// The multiplicative identity, represented as `1/1`.
    pub const ONE: Self = Self::integer(1);

    /// Reduce a signed fraction, returning `None` if its reduced numerator
    /// exceeds the symmetric range.
    pub fn new(numerator: i128, denominator: NonZeroU128) -> Option<Self> {
        let magnitude = numerator.unsigned_abs();
        let denominator = denominator.get();
        let factor = gcd(magnitude, denominator);
        Self::from_reduced(magnitude / factor, denominator / factor, numerator < 0)
    }

    /// Represent an integer exactly.
    pub const fn integer(value: i64) -> Self {
        Self {
            numerator: value as i128,
            denominator: NonZeroU128::MIN,
        }
    }

    /// Decode a finite binary64 value exactly when its reduced fraction fits.
    /// Both signed zeros give [`Self::ZERO`].
    pub fn from_f64(value: f64) -> Option<Self> {
        const FRACTION_BITS: u32 = 52;
        const EXPONENT_MASK: u64 = 0x7ff;
        const EXPONENT_BIAS: i32 = 1023;

        let bits = value.to_bits();
        let biased_exponent = (bits >> FRACTION_BITS) & EXPONENT_MASK;
        if biased_exponent == EXPONENT_MASK {
            return None;
        }
        let mut significand = bits & ((1 << FRACTION_BITS) - 1);
        if biased_exponent != 0 {
            significand |= 1 << FRACTION_BITS;
        }
        if significand == 0 {
            return Some(Self::ZERO);
        }

        let zeros = significand.trailing_zeros();
        let magnitude = u128::from(significand >> zeros);
        let power =
            biased_exponent.max(1) as i32 - EXPONENT_BIAS - FRACTION_BITS as i32 + zeros as i32;
        let negative = bits >> 63 != 0;
        if power >= 0 {
            let scale = 1_u128.checked_shl(power as u32)?;
            Self::from_reduced(magnitude.checked_mul(scale)?, 1, negative)
        } else {
            let denominator = 1_u128.checked_shl(power.unsigned_abs())?;
            Self::from_reduced(magnitude, denominator, negative)
        }
    }

    /// The reduced signed numerator.
    pub const fn numerator(self) -> i128 {
        self.numerator
    }

    /// The reduced positive denominator.
    pub const fn denominator(self) -> NonZeroU128 {
        self.denominator
    }

    pub(super) const fn neg(self) -> Self {
        Self {
            numerator: -self.numerator,
            ..self
        }
    }

    pub(super) const fn abs(self) -> Self {
        Self {
            numerator: self.numerator.abs(),
            ..self
        }
    }

    pub(super) fn add(self, other: Self) -> Option<Self> {
        let left_denominator = self.denominator.get();
        let right_denominator = other.denominator.get();
        let shared = gcd(left_denominator, right_denominator);
        let left = self
            .numerator
            .unsigned_abs()
            .checked_mul(right_denominator / shared)?;
        let right = other
            .numerator
            .unsigned_abs()
            .checked_mul(left_denominator / shared)?;
        let left_negative = self.numerator < 0;
        let right_negative = other.numerator < 0;
        let (magnitude, negative) = if left_negative == right_negative {
            (left.checked_add(right)?, left_negative)
        } else if left >= right {
            (left - right, left_negative)
        } else {
            (right - left, right_negative)
        };

        // Only factors of the shared divisor can still cancel.
        let factor = gcd(magnitude, shared);
        let denominator = (left_denominator / factor).checked_mul(right_denominator / shared)?;
        Self::from_reduced(magnitude / factor, denominator, negative)
    }

    pub(super) fn sub(self, other: Self) -> Option<Self> {
        self.add(other.neg())
    }

    pub(super) fn mul(self, other: Self) -> Option<Self> {
        Self::product([self, other])
    }

    pub(super) fn div(self, other: Self) -> Option<Self> {
        Self::product_over([self], [other])
    }

    pub(super) fn product<const N: usize>(factors: [Self; N]) -> Option<Self> {
        Self::product_over(factors, [])
    }

    /// Cancel across the entire quotient before multiplying the reduced words.
    pub(super) fn product_over<const N: usize, const D: usize>(
        factors: [Self; N],
        divisors: [Self; D],
    ) -> Option<Self> {
        if divisors.contains(&Self::ZERO) {
            return None;
        }
        if factors.contains(&Self::ZERO) {
            return Some(Self::ZERO);
        }
        let negative = factors
            .iter()
            .chain(&divisors)
            .fold(false, |negative, factor| negative != (factor.numerator < 0));
        let mut numerators = factors.map(|factor| factor.numerator.unsigned_abs());
        let mut denominators = factors.map(|factor| factor.denominator.get());
        let mut reciprocal_numerators = divisors.map(|divisor| divisor.denominator.get());
        let mut reciprocal_denominators = divisors.map(|divisor| divisor.numerator.unsigned_abs());

        for numerator in numerators.iter_mut().chain(&mut reciprocal_numerators) {
            for denominator in denominators.iter_mut().chain(&mut reciprocal_denominators) {
                let factor = gcd(*numerator, *denominator);
                *numerator /= factor;
                *denominator /= factor;
            }
        }
        let magnitude = numerators
            .into_iter()
            .chain(reciprocal_numerators)
            .try_fold(1, u128::checked_mul)?;
        let denominator = denominators
            .into_iter()
            .chain(reciprocal_denominators)
            .try_fold(1, u128::checked_mul)?;
        Self::from_reduced(magnitude, denominator, negative)
    }

    /// Keep exact rational roots and refine the outward grid for small roots.
    pub(super) fn sqrt_upper(self) -> Option<Self> {
        self.sqrt_upper_grid(true)
    }

    /// Round the root up to the base grid for subsequent bounded arithmetic.
    pub(super) fn sqrt_upper_coarse(self) -> Option<Self> {
        self.sqrt_upper_grid(false)
    }

    fn sqrt_upper_grid(self, refine: bool) -> Option<Self> {
        let numerator = u128::try_from(self.numerator).ok()?;
        if numerator == 0 {
            return Some(Self::ZERO);
        }
        let denominator = self.denominator.get();
        let fraction_bits = if refine {
            let numerator_root = numerator.isqrt();
            if numerator_root * numerator_root == numerator {
                let denominator_root = denominator.isqrt();
                if denominator_root * denominator_root == denominator {
                    return Self::from_reduced(numerator_root, denominator_root, false);
                }
            }
            let exponent_gap = denominator.ilog2().saturating_sub(numerator.ilog2());
            SQRT_BASE_FRACTION_BITS + exponent_gap.div_ceil(2)
        } else {
            SQRT_BASE_FRACTION_BITS
        };
        let whole = numerator / denominator;
        let mut fraction = numerator % denominator;
        let mut root = whole.isqrt();
        let mut remainder = whole - root * root;
        for _ in 0..fraction_bits {
            // Append two quotient bits without forming four times the fraction.
            let mut digit = 0;
            for _ in 0..2 {
                digit *= 2;
                let complement = denominator - fraction;
                if fraction >= complement {
                    fraction -= complement;
                    digit += 1;
                } else {
                    fraction *= 2;
                }
            }

            // Raising the doubled root by one costs (2*root + 1)^2 - (2*root)^2.
            let trial = root.checked_mul(4)?.checked_add(1)?;
            remainder = remainder.checked_mul(4)?.checked_add(digit)?;
            root = root.checked_mul(2)?;
            if remainder >= trial {
                remainder -= trial;
                root = root.checked_add(1)?;
            }
        }
        if remainder != 0 || fraction != 0 {
            root = root.checked_add(1)?;
        }
        let grid = NonZeroU128::new(1_u128.checked_shl(fraction_bits)?)?;
        Self::new(i128::try_from(root).ok()?, grid)
    }

    fn from_reduced(magnitude: u128, denominator: u128, negative: bool) -> Option<Self> {
        let magnitude = i128::try_from(magnitude).ok()?;
        Some(Self {
            numerator: if negative { -magnitude } else { magnitude },
            denominator: NonZeroU128::new(denominator)?,
        })
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        let mut reverse = self.numerator < 0;
        if reverse != (other.numerator < 0) {
            return self.numerator.cmp(&other.numerator);
        }

        let mut left = self.numerator.unsigned_abs();
        let mut left_denominator = self.denominator.get();
        let mut right = other.numerator.unsigned_abs();
        let mut right_denominator = other.denominator.get();
        loop {
            let mut order = (left / left_denominator).cmp(&(right / right_denominator));
            if order == Ordering::Equal {
                let left_remainder = left % left_denominator;
                let right_remainder = right % right_denominator;
                if left_remainder != 0 && right_remainder != 0 {
                    // Equal integer parts leave the reciprocals of the fractions to compare.
                    (left, left_denominator) = (left_denominator, left_remainder);
                    (right, right_denominator) = (right_denominator, right_remainder);
                    reverse = !reverse;
                    continue;
                }
                order = left_remainder.cmp(&right_remainder);
            }
            return if reverse { order.reverse() } else { order };
        }
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.denominator == NonZeroU128::MIN {
            write!(f, "{}", self.numerator)
        } else {
            write!(f, "{}/{}", self.numerator, self.denominator)
        }
    }
}

fn gcd(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fraction(numerator: i128, denominator: u128) -> Rational {
        Rational::new(numerator, NonZeroU128::new(denominator).unwrap()).unwrap()
    }

    #[test]
    fn canonical_fractions_use_symmetric_numerators() {
        let value = fraction(-6, 8);
        assert_eq!(value.numerator(), -3);
        assert_eq!(value.denominator().get(), 4);
        assert_eq!(value.to_string(), "-3/4");
        assert_eq!(
            Rational::integer(i64::MIN).to_string(),
            i64::MIN.to_string()
        );
        assert_eq!(fraction(0, u128::MAX), Rational::ZERO);
        assert_eq!(Rational::new(i128::MIN, NonZeroU128::MIN), None);
        assert_eq!(fraction(i128::MIN, 2), fraction(-(1_i128 << 126), 1));
    }

    #[test]
    fn binary64_decoding_is_exact_and_bounded() {
        let power_of_two = |exponent: i32| f64::from_bits(((exponent + 1023) as u64) << 52);
        assert_eq!(Rational::from_f64(0.0), Some(Rational::ZERO));
        assert_eq!(Rational::from_f64(-0.0), Some(Rational::ZERO));
        assert_eq!(
            Rational::from_f64(-0.1),
            Some(fraction(-3_602_879_701_896_397, 36_028_797_018_963_968))
        );
        assert_eq!(
            Rational::from_f64(power_of_two(126)),
            Some(fraction(1_i128 << 126, 1))
        );
        assert_eq!(
            Rational::from_f64(power_of_two(-127)),
            Some(fraction(1, 1_u128 << 127))
        );
        for value in [
            power_of_two(127),
            -power_of_two(127),
            power_of_two(-128),
            f64::MAX,
            f64::from_bits(1),
            f64::INFINITY,
            f64::NAN,
        ] {
            assert_eq!(Rational::from_f64(value), None);
        }
    }

    #[test]
    fn arithmetic_reduces_before_checking_capacity() {
        let third = fraction(1, 3);
        let fifth = fraction(1, 5);
        assert_eq!(third.add(fifth), Some(fraction(8, 15)));
        assert_eq!(third.sub(fifth), Some(fraction(2, 15)));
        assert_eq!(fifth.sub(third), Some(fraction(-2, 15)));
        assert_eq!(third.sub(third), Some(Rational::ZERO));
        assert_eq!(third.neg().mul(fifth), Some(fraction(-1, 15)));
        assert_eq!(third.div(fifth.neg()), Some(fraction(-5, 3)));
        assert_eq!(third.neg().mul(third.neg()), Some(fraction(1, 9)));
        assert_eq!(third.neg().abs(), third);

        let shared = (u128::MAX / 20) * 5;
        assert_eq!(
            fraction(1, shared * 2).add(fraction(1, shared * 3)),
            Some(fraction(1, (shared / 5) * 6))
        );
        let half = fraction(i128::MAX, 2);
        let largest = fraction(i128::MAX, 1);
        assert_eq!(half.add(half), Some(largest));
        assert_eq!(largest.add(Rational::ONE), None);
        let smallest = fraction(1, u128::MAX);
        assert_eq!(smallest.div(smallest), Some(Rational::ONE));
        assert_eq!(largest.mul(smallest), Some(fraction(i128::MAX, u128::MAX)));
        assert_eq!(Rational::ONE.div(smallest), None);
        assert_eq!(smallest.div(Rational::ZERO), None);
        assert_eq!(smallest.mul(smallest), None);
    }

    #[test]
    fn products_cancel_across_all_factors() {
        let small = Rational::from_f64(0.0001).unwrap();
        assert_eq!(small.mul(small), None);
        assert_eq!(Rational::product_over([small, small], [small]), Some(small));
        assert_eq!(
            Rational::product_over([small, small], [small.neg(), small]),
            Some(Rational::integer(-1))
        );

        let tiny = fraction(1, 1_u128 << 70);
        let large = fraction(1_i128 << 100, 1);
        assert_eq!(
            Rational::product([tiny, tiny, large]),
            Some(fraction(1, 1_u128 << 40))
        );
        assert_eq!(
            Rational::product([tiny, tiny, Rational::ZERO]),
            Some(Rational::ZERO)
        );
        assert_eq!(
            Rational::product_over([Rational::ZERO], [Rational::ZERO]),
            None
        );
    }

    #[test]
    fn ordering_compares_full_width_rationals_exactly() {
        let left = fraction(i128::MAX - 1, u128::MAX - 2);
        let right = fraction(i128::MAX, u128::MAX);
        assert!(left < right);
        assert!(right < fraction(1, 2));
        assert!(right.neg() < left.neg());
        assert!(left.neg() < Rational::ZERO);
        assert!(Rational::ZERO < left);
        assert_eq!(fraction(5, 6).cmp(&fraction(10, 12)), Ordering::Equal);
    }

    #[test]
    fn square_root_keeps_exact_roots_and_rounds_others_outward() {
        assert_eq!(Rational::ZERO.sqrt_upper(), Some(Rational::ZERO));
        assert_eq!(Rational::ZERO.sqrt_upper_coarse(), Some(Rational::ZERO));
        assert_eq!(fraction(-1, 2).sqrt_upper(), None);
        assert_eq!(fraction(1, 9).sqrt_upper(), Some(fraction(1, 3)));
        assert_eq!(
            fraction(1, 9).sqrt_upper_coarse(),
            Some(fraction(5_592_406, 1 << SQRT_BASE_FRACTION_BITS))
        );
        assert_eq!(fraction(9, 16).sqrt_upper_coarse(), Some(fraction(3, 4)));
        assert_eq!(
            fraction(1, 1_u128 << 120).sqrt_upper(),
            Some(fraction(1, 1_u128 << 60))
        );
        let two = Rational::integer(2);
        let upper = two.sqrt_upper().unwrap();
        let grid = 1 << SQRT_BASE_FRACTION_BITS;
        let step = fraction(1, grid);
        assert!(upper.mul(upper).unwrap() >= two);
        let predecessor = upper.sub(step).unwrap();
        assert!(predecessor.mul(predecessor).unwrap() < two);
        let large_root = 1_i128 << 60;
        assert_eq!(
            fraction(large_root * large_root + 1, 1).sqrt_upper(),
            Some(fraction((large_root << SQRT_BASE_FRACTION_BITS) + 1, grid))
        );
    }

    #[test]
    fn square_root_refines_the_outward_grid_below_one() {
        let value = fraction(1, 1 << 59);
        let upper = value.sqrt_upper().unwrap();
        let grid = 1 << 54;
        assert_eq!(upper, fraction(23_726_567, grid));
        assert!(upper.mul(upper).unwrap() >= value);
        let predecessor = upper.sub(fraction(1, grid)).unwrap();
        assert!(predecessor.mul(predecessor).unwrap() < value);
        assert_eq!(value.sqrt_upper_coarse(), Some(fraction(1, 1 << 24)));
        assert_eq!(
            fraction(1, u128::MAX).sqrt_upper(),
            Some(fraction((1 << 24) + 1, 1 << 88))
        );
    }
}
