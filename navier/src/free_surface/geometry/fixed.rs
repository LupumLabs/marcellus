//! Private, checked Q48 endpoint arithmetic for the three-mode graph checker.
//! No floating operation participates in admission or a geometric conclusion.

use crate::binary64::Finite;

pub(super) const SCALE: i128 = 1_i128 << 48;
pub(super) const TAU_LOWER: i128 = 2 * 884_279_719_003_555;
pub(super) const TAU_UPPER: i128 = 2 * 884_279_719_003_556;

pub(super) const fn maximum(first: i128, second: i128) -> i128 {
    if first < second { second } else { first }
}

pub(super) fn checked<T>(value: Option<T>) -> Result<T, Capacity> {
    match value {
        Some(value) => Ok(value),
        None => Err(Capacity),
    }
}

pub(super) fn add3(first: i128, second: i128, third: i128) -> Result<i128, Capacity> {
    let pair = checked(first.checked_add(second))?;
    checked(pair.checked_add(third))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Capacity;

/// Closed endpoints, interpreted as the exact integers divided by `2^48`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Enclosure {
    pub(super) lower: i128,
    pub(super) upper: i128,
}

impl Enclosure {
    pub const fn lower_q48(self) -> i128 {
        self.lower
    }

    pub const fn upper_q48(self) -> i128 {
        self.upper
    }

    pub(super) const ZERO: Self = Self::point(0);
    pub(super) const ONE: Self = Self::point(SCALE);

    pub(super) const fn point(value: i128) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    pub(super) fn add(self, other: Self) -> Result<Self, Capacity> {
        Ok(Self {
            lower: checked(self.lower.checked_add(other.lower))?,
            upper: checked(self.upper.checked_add(other.upper))?,
        })
    }

    pub(super) fn neg(self) -> Result<Self, Capacity> {
        Ok(Self {
            lower: checked(0_i128.checked_sub(self.upper))?,
            upper: checked(0_i128.checked_sub(self.lower))?,
        })
    }

    pub(super) fn sub(self, other: Self) -> Result<Self, Capacity> {
        self.add(other.neg()?)
    }

    pub(super) fn mul(self, other: Self) -> Result<Self, Capacity> {
        let products = [
            checked(self.lower.checked_mul(other.lower))?,
            checked(self.lower.checked_mul(other.upper))?,
            checked(self.upper.checked_mul(other.lower))?,
            checked(self.upper.checked_mul(other.upper))?,
        ];
        let lower = products[0]
            .min(products[1])
            .min(products[2])
            .min(products[3]);
        let upper = maximum(
            maximum(maximum(products[0], products[1]), products[2]),
            products[3],
        );
        Ok(Self {
            lower: floor_div(lower, SCALE)?,
            upper: ceil_div(upper, SCALE)?,
        })
    }

    pub(super) fn div_positive(self, other: Self) -> Result<Self, Capacity> {
        if other.lower <= 0 {
            return Err(Capacity);
        }
        let low = checked(self.lower.checked_mul(SCALE))?;
        let high = checked(self.upper.checked_mul(SCALE))?;
        let lowers = [floor_div(low, other.lower)?, floor_div(low, other.upper)?];
        let uppers = [ceil_div(high, other.lower)?, ceil_div(high, other.upper)?];
        Ok(Self {
            lower: lowers[0].min(lowers[1]),
            upper: maximum(uppers[0], uppers[1]),
        })
    }

    pub(super) fn square(self) -> Result<Self, Capacity> {
        let first = checked(self.lower.checked_mul(self.lower))?;
        let second = checked(self.upper.checked_mul(self.upper))?;
        let low = if self.lower <= 0 && 0 <= self.upper {
            0
        } else {
            first.min(second)
        };
        Ok(Self {
            lower: floor_div(low, SCALE)?,
            upper: ceil_div(maximum(first, second), SCALE)?,
        })
    }

    pub(super) fn sqrt(self) -> Result<Self, Capacity> {
        if self.lower < 0 {
            return Err(Capacity);
        }
        let low = checked((self.lower as u128).checked_mul(SCALE as u128))?;
        let high = checked((self.upper as u128).checked_mul(SCALE as u128))?;
        Ok(Self {
            lower: sqrt_bounds(low)?.0 as i128,
            upper: sqrt_bounds(high)?.1 as i128,
        })
    }

    pub(super) fn expand(self, radius: i128) -> Result<Self, Capacity> {
        if radius < 0 {
            return Err(Capacity);
        }
        Ok(Self {
            lower: checked(self.lower.checked_sub(radius))?,
            upper: checked(self.upper.checked_add(radius))?,
        })
    }

    pub(super) fn magnitude(self) -> Result<i128, Capacity> {
        let lower = if self.lower < 0 {
            checked(0_i128.checked_sub(self.lower))?
        } else {
            self.lower
        };
        let upper = if self.upper < 0 {
            checked(0_i128.checked_sub(self.upper))?
        } else {
            self.upper
        };
        Ok(maximum(lower, upper))
    }

    pub(super) fn width(self) -> Result<i128, Capacity> {
        checked(self.upper.checked_sub(self.lower))
    }

    pub(super) fn midpoint(self) -> Result<i128, Capacity> {
        checked(self.lower.checked_add(self.width()? / 2))
    }
}

/// Decode the exact stored dyadic. A nonzero sub-Q48 value widens toward zero
/// and one quantum, never to an unjustified exact zero.
pub(super) fn decode(word: u64) -> Result<Enclosure, Capacity> {
    let finite = checked(Finite::from_bits(word))?;
    let (significand, shift) = finite.magnitude().parts();
    let interval = decode_magnitude(significand, shift)?;
    if finite.is_negative() {
        interval.neg()
    } else {
        Ok(interval)
    }
}

fn decode_magnitude(significand: u64, shift: usize) -> Result<Enclosure, Capacity> {
    let (lower, upper) = if significand == 0 {
        (0, 0)
    } else if shift >= 1026 {
        let power = shift - 1026;
        if power >= 127 {
            return Err(Capacity);
        }
        let factor = 1_i128 << (power as u32);
        let value = checked((significand as i128).checked_mul(factor))?;
        (value, value)
    } else {
        let right = 1026 - shift;
        if right >= 64 {
            (0, 1)
        } else {
            let lower = significand >> right;
            let remainder = significand & ((1_u64 << right) - 1);
            (
                (lower as i128),
                if remainder == 0 {
                    lower as i128
                } else {
                    (lower as i128) + 1
                },
            )
        }
    };
    Ok(Enclosure { lower, upper })
}

pub(super) fn floor_div(numerator: i128, denominator: i128) -> Result<i128, Capacity> {
    if denominator <= 0 {
        return Err(Capacity);
    }
    let quotient = checked(numerator.checked_div(denominator))?;
    let remainder = checked(numerator.checked_rem(denominator))?;
    if remainder < 0 {
        checked(quotient.checked_sub(1))
    } else {
        Ok(quotient)
    }
}

pub(super) fn ceil_div(numerator: i128, denominator: i128) -> Result<i128, Capacity> {
    let negative = checked(0_i128.checked_sub(numerator))?;
    let floor = floor_div(negative, denominator)?;
    checked(0_i128.checked_sub(floor))
}

/// Exactly 65 bounded proposal rounds, followed by checked endpoint squares.
/// The endpoints are
/// integers bracketing the real square root, including perfect squares.
pub(super) fn sqrt_bounds(value: u128) -> Result<(u128, u128), Capacity> {
    let mut state = Ok((0_u128, 1_u128 << 64));
    for _ in 0..65 {
        state = sqrt_round(state, value);
    }
    let (lower, upper) = state?;
    admit_root(value, lower, upper)
}

fn admit_root(value: u128, lower: u128, upper: u128) -> Result<(u128, u128), Capacity> {
    let square = checked(lower.checked_mul(lower))?;
    let gap = checked(upper.checked_sub(lower))?;
    if square > value || gap != 1 {
        return Err(Capacity);
    }
    if let Some(upper_square) = upper.checked_mul(upper)
        && upper_square < value
    {
        return Err(Capacity);
    }
    // An overflowing unsigned square is greater than u128::MAX, hence greater
    // than every possible input value. It is an upper bound, not lost evidence.
    if square == value {
        Ok((lower, lower))
    } else {
        Ok((lower, upper))
    }
}

fn sqrt_round(
    state: Result<(u128, u128), Capacity>,
    value: u128,
) -> Result<(u128, u128), Capacity> {
    let (lower, upper) = state?;
    let gap = checked(upper.checked_sub(lower))?;
    if gap <= 1 {
        return Ok((lower, upper));
    }
    let middle = checked(lower.checked_add(gap / 2))?;
    if checked(middle.checked_mul(middle))? <= value {
        Ok((middle, upper))
    } else {
        Ok((lower, middle))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn square_root_validator_refuses_bad_proposals_and_keeps_overflow_upper_bound() {
        assert_eq!(admit_root(100, 1, 2), Err(Capacity));
        assert_eq!(admit_root(100, 11, 12), Err(Capacity));
        assert_eq!(admit_root(100, 10, 10), Err(Capacity));
        assert_eq!(admit_root(100, 12, 11), Err(Capacity));
        assert_eq!(admit_root(100, u128::MAX - 1, u128::MAX), Err(Capacity));
        let upper = 1_u128 << 64;
        assert_eq!(
            admit_root(u128::MAX, upper - 1, upper),
            Ok((upper - 1, upper))
        );
        assert_eq!(admit_root(100, 10, 11), Ok((10, 10)));
    }

    #[test]
    fn guarded_shift_refuses_value_overflow_and_signed_minimum() {
        let positive = (1_101_u64) << 52; // Exact binary64 2^78.
        assert_eq!(decode(positive).unwrap(), Enclosure::point(1_i128 << 126));
        assert_eq!(
            decode(positive | (1_u64 << 63)).unwrap(),
            Enclosure::point(-(1_i128 << 126))
        );
        assert_eq!(decode((1_102_u64) << 52), Err(Capacity));
        assert_eq!(decode((1_155_u64) << 52), Err(Capacity));
        assert_eq!(Enclosure::point(i128::MIN).neg(), Err(Capacity));
        assert_eq!(Enclosure::point(i128::MIN).magnitude(), Err(Capacity));
        assert_eq!(ceil_div(i128::MIN, 1), Err(Capacity));
    }

    #[test]
    fn signed_word_decode_keeps_subnormals_and_exact_grid_values() {
        assert_eq!(decode(0).unwrap(), Enclosure::ZERO);
        assert_eq!(decode(1_u64 << 63).unwrap(), Enclosure::ZERO);
        assert_eq!(decode(1).unwrap(), Enclosure { lower: 0, upper: 1 });
        assert_eq!(
            decode((1_u64 << 63) | 1).unwrap(),
            Enclosure {
                lower: -1,
                upper: 0
            }
        );
        assert_eq!(
            decode((-0.25_f64).to_bits()).unwrap(),
            Enclosure::point(-SCALE / 4)
        );
        assert!(decode(f64::MAX.to_bits()).is_err());
        assert!(decode(f64::INFINITY.to_bits()).is_err());
    }

    #[test]
    fn directed_division_and_squares_include_negative_products() {
        assert_eq!(floor_div(-7, 3).unwrap(), -3);
        assert_eq!(ceil_div(-7, 3).unwrap(), -2);
        assert_eq!(floor_div(7, 3).unwrap(), 2);
        assert_eq!(ceil_div(7, 3).unwrap(), 3);
        let crossing = Enclosure {
            lower: -2,
            upper: 3,
        };
        assert_eq!(crossing.square().unwrap(), Enclosure { lower: 0, upper: 1 });
        assert_eq!(
            Enclosure::point(-1).mul(Enclosure::point(1)).unwrap(),
            Enclosure {
                lower: -1,
                upper: 0
            }
        );
    }

    #[test]
    fn integer_square_root_has_checked_endpoints_at_extremes() {
        for value in [0, 1, 2, 3, 4, u128::MAX - 1, u128::MAX] {
            let (lower, upper) = sqrt_bounds(value).unwrap();
            assert!(lower * lower <= value);
            if let Some(square) = upper.checked_mul(upper) {
                assert!(value <= square);
            } else {
                assert_eq!(upper, 1_u128 << 64);
            }
            assert!(upper - lower <= 1);
        }
    }
}
