//! Fixed-width signed arithmetic for the actual Q44 free-surface recurrence.
//! No arbitrary-precision integers, allocation or native floating operations.

use super::{NonZeroRegister, Register};
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Signed {
    pub(crate) negative: bool,
    pub(crate) magnitude: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Capacity;

pub(crate) fn decode(word: u64) -> Signed {
    if word >> 63 == 0 {
        Signed {
            negative: false,
            magnitude: u128::from(word),
        }
    } else {
        Signed {
            negative: true,
            magnitude: u128::from(!word) + 1,
        }
    }
}

pub(crate) fn encode(value: Signed) -> Result<u64, Capacity> {
    if value.negative && value.magnitude != 0 {
        if value.magnitude > 1 << 63 {
            return Err(Capacity);
        }
        Ok(!(value.magnitude as u64 - 1))
    } else {
        if value.magnitude >= 1 << 63 {
            return Err(Capacity);
        }
        Ok(value.magnitude as u64)
    }
}

pub(crate) fn negate(value: Signed) -> Signed {
    Signed {
        negative: !value.negative && value.magnitude != 0,
        magnitude: value.magnitude,
    }
}

pub(crate) fn add(left: Signed, right: Signed) -> Result<Signed, Capacity> {
    if left.negative == right.negative {
        let magnitude = match left.magnitude.checked_add(right.magnitude) {
            Some(value) => value,
            None => return Err(Capacity),
        };
        Ok(Signed {
            negative: left.negative && magnitude != 0,
            magnitude,
        })
    } else if left.magnitude >= right.magnitude {
        let magnitude = left.magnitude - right.magnitude;
        Ok(Signed {
            negative: left.negative && magnitude != 0,
            magnitude,
        })
    } else {
        Ok(Signed {
            negative: right.negative,
            magnitude: right.magnitude - left.magnitude,
        })
    }
}

fn multiply(value: Signed, factor: u128) -> Result<Signed, Capacity> {
    let magnitude = match value.magnitude.checked_mul(factor) {
        Some(value) => value,
        None => return Err(Capacity),
    };
    Ok(Signed {
        negative: value.negative && magnitude != 0,
        magnitude,
    })
}

pub(crate) fn q_numerator(
    force: u64,
    height: u64,
    kappa_numerator: u128,
    kappa_denominator: u128,
) -> Result<Signed, Capacity> {
    let force_term = multiply(decode(force), kappa_denominator)?;
    let height_term = multiply(decode(height), kappa_numerator)?;
    add(force_term, negate(height_term))
}

fn wide(value: u128) -> Register<4> {
    Register::from_limbs([value as u64, (value >> 64) as u64, 0, 0])
}

/// Exact square of any u128, using two fixed word-product rows.
pub(crate) fn square(value: u128) -> Result<Register<4>, Capacity> {
    let source = wide(value);
    let (mut low, low_carry) = source.mul_word(value as u64);
    let (high, high_carry) = source.mul_word((value >> 64) as u64);
    if low_carry != 0 || high_carry != 0 || high.limbs[3] != 0 {
        return Err(Capacity);
    }
    let shifted = Register::from_limbs([0, high.limbs[0], high.limbs[1], high.limbs[2]]);
    if low.overflowing_add(&shifted) {
        return Err(Capacity);
    }
    Ok(low)
}

pub(crate) fn within_q(q: [Signed; 2], denominator: u128) -> Result<bool, Capacity> {
    let mut squared = square(q[0].magnitude)?;
    let second = square(q[1].magnitude)?;
    if squared.overflowing_add(&second) {
        return Err(Capacity);
    }
    let (left, carry) = squared.mul_word(1 << 24);
    if carry != 0 {
        return Err(Capacity);
    }
    let scaled_denominator = match denominator.checked_mul(1 << 44) {
        Some(value) => value,
        None => return Err(Capacity),
    };
    let (right, carry) = square(scaled_denominator)?.mul_word(25);
    if carry != 0 {
        return Err(Capacity);
    }
    Ok(!matches!(left.compare(&right), Ordering::Greater))
}

/// Rounded signed beta*N/(kd*2^53), in Q44 integer units.
pub(crate) fn increment(q: Signed, beta: u64, denominator: u128) -> Result<Signed, Capacity> {
    let (numerator, carry) = wide(q.magnitude).mul_word(beta);
    if carry != 0 {
        return Err(Capacity);
    }
    let scaled = match denominator.checked_mul(1 << 53) {
        Some(value) => value,
        None => return Err(Capacity),
    };
    let divisor = match NonZeroRegister::new(wide(scaled)) {
        Some(value) => value,
        None => return Err(Capacity),
    };
    let rounded = numerator.div_round_ties_even(&divisor);
    if rounded.limbs[2] != 0 || rounded.limbs[3] != 0 {
        return Err(Capacity);
    }
    let magnitude = u128::from(rounded.limbs[0]) | (u128::from(rounded.limbs[1]) << 64);
    Ok(Signed {
        negative: q.negative && magnitude != 0,
        magnitude,
    })
}

pub(crate) fn advance(
    height: u64,
    q: Signed,
    beta: u64,
    denominator: u128,
) -> Result<u64, Capacity> {
    encode(add(decode(height), increment(q, beta, denominator)?)?)
}

/// Called only after separate component bounds; checked operations also bound refusal.
pub(crate) fn norm_squared(value: [Signed; 2]) -> Result<u128, Capacity> {
    let first = match value[0].magnitude.checked_mul(value[0].magnitude) {
        Some(value) => value,
        None => return Err(Capacity),
    };
    let second = match value[1].magnitude.checked_mul(value[1].magnitude) {
        Some(value) => value,
        None => return Err(Capacity),
    };
    match first.checked_add(second) {
        Some(value) => Ok(value),
        None => Err(Capacity),
    }
}
