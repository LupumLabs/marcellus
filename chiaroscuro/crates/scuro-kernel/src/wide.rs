//! Exact overflow-free 256-bit unsigned multiplication, GCD reduction,
//! exact signed/unsigned difference helpers, and ratio ordering.
//!
//! Uses pure Euclidean division and remainder so Charon and Aeneas keep all
//! arithmetic inside Lean's integer theory without bitvector casts.

/// `2^64`, the limb radix for splitting a `u128` into two 64-bit limbs.
pub const RADIX_64: u128 = 18_446_744_073_709_551_616;

/// `i128::MAX` as `u128` (`2^127 - 1`).
pub const I128_MAX_U128: u128 = 170_141_183_460_469_231_731_687_303_715_884_105_727;

/// `|i128::MIN|` as `u128` (`2^127`).
pub const I128_MIN_ABS_U128: u128 = 170_141_183_460_469_231_731_687_303_715_884_105_728;

/// Exact unsigned 256-bit integer `hi * 2^128 + lo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct U256 {
    pub hi: u128,
    pub lo: u128,
}

/// Exact order-independent 256-bit signed accumulator represented as
/// `pos - neg`, preventing spurious intermediate `i128` overflow when
/// opposite-sign terms cancel.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignedAcc256 {
    pub pos: U256,
    pub neg: U256,
}

impl SignedAcc256 {
    /// Zero accumulator.
    pub const ZERO: Self = Self {
        pos: U256 { hi: 0, lo: 0 },
        neg: U256 { hi: 0, lo: 0 },
    };
}

/// Exact unsigned addition `acc + rhs` in 256 bits.
#[allow(clippy::question_mark)]
pub fn add_u256_u128(acc: U256, rhs: u128) -> Option<U256> {
    let headroom = u128::MAX - acc.lo;
    if rhs <= headroom {
        Some(U256 {
            hi: acc.hi,
            lo: acc.lo + rhs,
        })
    } else {
        let Some(next_hi) = acc.hi.checked_add(1) else {
            return None;
        };
        let lo = (rhs - headroom) - 1;
        Some(U256 { hi: next_hi, lo })
    }
}

/// Exact difference `lhs - rhs` when `lhs >= rhs` and the result fits in `u128`.
#[allow(clippy::question_mark, clippy::comparison_chain)]
pub fn sub_u256_to_u128(lhs: U256, rhs: U256) -> Option<u128> {
    if lhs.hi == rhs.hi {
        if lhs.lo >= rhs.lo {
            Some(lhs.lo - rhs.lo)
        } else {
            None
        }
    } else if lhs.hi > rhs.hi {
        let hi_diff = lhs.hi - rhs.hi;
        if hi_diff == 1 && lhs.lo < rhs.lo {
            // (2^128 + lhs.lo) - rhs.lo = (u128::MAX - rhs.lo) + lhs.lo + 1.
            let tail = u128::MAX - rhs.lo;
            let Some(a) = tail.checked_add(lhs.lo) else {
                return None;
            };
            a.checked_add(1)
        } else {
            None
        }
    } else {
        None
    }
}

/// Add a signed `i128` term into a [`SignedAcc256`] without intermediate
/// cancellation overflow.
#[allow(clippy::question_mark)]
pub fn acc_add_i128(acc: SignedAcc256, value: i128) -> Option<SignedAcc256> {
    if let Some(pos_val) = non_negative_i128_to_u128(value) {
        let Some(next_pos) = add_u256_u128(acc.pos, pos_val) else {
            return None;
        };
        Some(SignedAcc256 {
            pos: next_pos,
            neg: acc.neg,
        })
    } else {
        let Some(neg_val) = negative_i128_magnitude(value) else {
            return None;
        };
        let Some(next_neg) = add_u256_u128(acc.neg, neg_val) else {
            return None;
        };
        Some(SignedAcc256 {
            pos: acc.pos,
            neg: next_neg,
        })
    }
}

/// Exact unsigned magnitude `|acc|` of a [`SignedAcc256`] after cancellation,
/// succeeding whenever `|acc| <= u128::MAX`.
pub fn acc_abs_u128(acc: SignedAcc256) -> Option<u128> {
    match cmp_u256(acc.pos, acc.neg) {
        RatioOrdering::Equal => Some(0),
        RatioOrdering::Greater => sub_u256_to_u128(acc.pos, acc.neg),
        RatioOrdering::Less => sub_u256_to_u128(acc.neg, acc.pos),
    }
}

/// Narrow a [`SignedAcc256`] to `i128` after exact cancellation of positive
/// and negative totals.
#[allow(clippy::question_mark)]
pub fn acc_to_i128(acc: SignedAcc256) -> Option<i128> {
    match cmp_u256(acc.pos, acc.neg) {
        RatioOrdering::Equal => Some(0),
        RatioOrdering::Greater => {
            let Some(mag) = sub_u256_to_u128(acc.pos, acc.neg) else {
                return None;
            };
            u128_to_non_negative_i128(mag)
        }
        RatioOrdering::Less => {
            let Some(mag) = sub_u256_to_u128(acc.neg, acc.pos) else {
                return None;
            };
            negate_u128_to_i128(mag)
        }
    }
}

/// Total ordering between two non-negative exact ratios.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RatioOrdering {
    Less,
    Equal,
    Greater,
}

/// Convert a `u128` to a non-negative `i128` when it fits in `0..=i128::MAX`.
#[allow(clippy::cast_possible_wrap)]
pub fn u128_to_non_negative_i128(value: u128) -> Option<i128> {
    if value <= I128_MAX_U128 {
        Some(value as i128)
    } else {
        None
    }
}

/// Convert a non-negative `i128` to `u128`.
#[allow(clippy::cast_sign_loss)]
pub fn non_negative_i128_to_u128(value: i128) -> Option<u128> {
    if value >= 0 {
        Some(value as u128)
    } else {
        None
    }
}

/// Exact unsigned magnitude `|value|` for strictly negative `i128`, including
/// `i128::MIN` (`|i128::MIN| = 2^127`).
#[allow(clippy::cast_sign_loss)]
pub fn negative_i128_magnitude(value: i128) -> Option<u128> {
    if value < 0 {
        // For `value <= -1`, `value + 1` lies in `(i128::MIN + 1)..=0`, so
        // `-(value + 1)` lies in `0..=i128::MAX` without overflow.
        let mag_minus_one = -(value + 1);
        Some((mag_minus_one as u128) + 1)
    } else {
        None
    }
}

/// Total unsigned magnitude `|value|` for any `i128`, including `i128::MIN`.
#[allow(clippy::cast_sign_loss)]
pub fn abs_i128_to_u128(value: i128) -> u128 {
    if value >= 0 {
        value as u128
    } else {
        let mag_minus_one = -(value + 1);
        (mag_minus_one as u128) + 1
    }
}

/// Exact signed negation `-mag` for `mag <= 2^127`, mapping `2^127` to
/// `i128::MIN`.
#[allow(clippy::cast_possible_wrap)]
pub fn negate_u128_to_i128(mag: u128) -> Option<i128> {
    if mag <= I128_MAX_U128 {
        Some(-(mag as i128))
    } else if mag == I128_MIN_ABS_U128 {
        Some(i128::MIN)
    } else {
        None
    }
}

/// Exact signed difference `lhs - rhs` of two `u128` operands, succeeding
/// whenever the mathematical difference lies in `i128::MIN..=i128::MAX`.
#[allow(clippy::cast_possible_wrap)]
pub fn checked_sub_u128_to_i128(lhs: u128, rhs: u128) -> Option<i128> {
    if lhs >= rhs {
        let diff = lhs - rhs;
        if diff <= I128_MAX_U128 {
            Some(diff as i128)
        } else {
            None
        }
    } else {
        let mag = rhs - lhs;
        negate_u128_to_i128(mag)
    }
}

/// Exact signed difference `lhs - rhs` of a signed `i128` and an unsigned
/// `u128`, succeeding whenever the mathematical difference lies in
/// `i128::MIN..=i128::MAX`.
#[allow(clippy::question_mark)]
pub fn checked_sub_i128_u128(lhs: i128, rhs: u128) -> Option<i128> {
    if let Some(non_neg) = non_negative_i128_to_u128(lhs) {
        checked_sub_u128_to_i128(non_neg, rhs)
    } else {
        // Explicit `let...else` avoids `Option::Try::branch` so Charon/Aeneas
        // extracts with zero external standard-library models.
        let Some(lhs_mag) = negative_i128_magnitude(lhs) else {
            return None;
        };
        let Some(total_mag) = lhs_mag.checked_add(rhs) else {
            return None;
        };
        negate_u128_to_i128(total_mag)
    }
}

/// Compute the greatest common divisor of `a` and `b` via Euclid's algorithm.
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let rem = a % b;
        a = b;
        b = rem;
    }
    a
}

/// Compute the exact 256-bit product `a * b` without overflow.
pub fn mul_u128_wide(a: u128, b: u128) -> U256 {
    let a_lo = a % RADIX_64;
    let a_hi = a / RADIX_64;
    let b_lo = b % RADIX_64;
    let b_hi = b / RADIX_64;

    let low_low = a_lo * b_lo;
    let low_high = a_lo * b_hi;
    let high_low = a_hi * b_lo;
    let high_high = a_hi * b_hi;

    let low_low_rem = low_low % RADIX_64;
    let low_low_carry = low_low / RADIX_64;

    let low_high_rem = low_high % RADIX_64;
    let low_high_carry = low_high / RADIX_64;

    let high_low_rem = high_low % RADIX_64;
    let high_low_carry = high_low / RADIX_64;

    // Each of `low_low_carry`, `low_high_rem`, `high_low_rem` is strictly below
    // `2^64`, so their sum is at most `3 * (2^64 - 1) < 2^66`, well within `u128`.
    let mid_sum = low_low_carry + low_high_rem + high_low_rem;
    let mid_lo = mid_sum % RADIX_64;
    let mid_carry = mid_sum / RADIX_64;

    let lo = mid_lo * RADIX_64 + low_low_rem;
    let hi = high_high + low_high_carry + high_low_carry + mid_carry;

    U256 { hi, lo }
}

/// Compare two unsigned 256-bit integers.
pub fn cmp_u256(lhs: U256, rhs: U256) -> RatioOrdering {
    if lhs.hi < rhs.hi {
        RatioOrdering::Less
    } else if lhs.hi > rhs.hi {
        RatioOrdering::Greater
    } else if lhs.lo < rhs.lo {
        RatioOrdering::Less
    } else if lhs.lo > rhs.lo {
        RatioOrdering::Greater
    } else {
        RatioOrdering::Equal
    }
}

/// Compare `lhs_num / lhs_den` against `rhs_num / rhs_den` by exact 256-bit
/// cross-multiplication (`lhs_num * rhs_den` vs `rhs_num * lhs_den`).
///
/// Callers must ensure both denominators are strictly positive when
/// interpreting the result as a rational ordering.
pub fn cmp_u128_ratio(lhs_num: u128, lhs_den: u128, rhs_num: u128, rhs_den: u128) -> RatioOrdering {
    let lhs = mul_u128_wide(lhs_num, rhs_den);
    let rhs = mul_u128_wide(rhs_num, lhs_den);
    cmp_u256(lhs, rhs)
}

/// Exact 256-bit unsigned addition `a + b`.
#[allow(clippy::question_mark)]
pub fn add_u256(a: U256, b: U256) -> Option<U256> {
    let Some(step) = add_u256_u128(a, b.lo) else {
        return None;
    };
    let Some(hi) = step.hi.checked_add(b.hi) else {
        return None;
    };
    Some(U256 { hi, lo: step.lo })
}

/// Exact 256-bit unsigned subtraction `lhs - rhs` when `lhs >= rhs`.
pub fn sub_u256(lhs: U256, rhs: U256) -> Option<U256> {
    if lhs.hi < rhs.hi {
        return None;
    }
    if lhs.lo >= rhs.lo {
        Some(U256 {
            hi: lhs.hi - rhs.hi,
            lo: lhs.lo - rhs.lo,
        })
    } else if lhs.hi > rhs.hi {
        let lo = (u128::MAX - rhs.lo) + lhs.lo + 1;
        Some(U256 {
            hi: (lhs.hi - rhs.hi) - 1,
            lo,
        })
    } else {
        None
    }
}

/// Exact 256-bit by 128-bit Euclidean division `(q, r)` satisfying
/// `x = q * d + r` and `r < d` for any `d > 0`, using pure Euclidean
/// arithmetic without bitvector operations.
pub fn div_rem_u256_by_u128(x: U256, d: u128) -> Option<(U256, u128)> {
    if d == 0 {
        return None;
    }
    let q_hi = x.hi / d;
    let mut rem = x.hi % d;
    let mut q_lo: u128 = 0;
    let mut cur_lo = x.lo;
    let mut step: usize = 0;
    while step < 128 {
        let (bit, next_cur_lo) = if cur_lo >= I128_MIN_ABS_U128 {
            (1_u128, (cur_lo - I128_MIN_ABS_U128) * 2)
        } else {
            (0_u128, cur_lo * 2)
        };
        let rem_plus_bit = rem + bit;
        let headroom = d - rem;
        if rem_plus_bit >= headroom {
            rem = rem_plus_bit - headroom;
            q_lo = q_lo * 2 + 1;
        } else {
            rem += rem_plus_bit;
            q_lo *= 2;
        }
        cur_lo = next_cur_lo;
        step += 1;
    }
    Some((U256 { hi: q_hi, lo: q_lo }, rem))
}

/// Greatest common divisor `gcd(x, d)` for a 256-bit unsigned integer `x` and
/// a positive 128-bit integer `d`.
#[allow(clippy::question_mark)]
pub fn gcd_u256_u128(x: U256, d: u128) -> Option<u128> {
    let Some((_, rem)) = div_rem_u256_by_u128(x, d) else {
        return None;
    };
    Some(gcd_u128(d, rem))
}

/// Reduce `x / d` (`d > 0`) in 256 bits before narrowing the reduced numerator
/// to `u128`.
#[allow(clippy::question_mark)]
pub fn reduce_u256_over_u128(x: U256, d: u128) -> Option<(u128, u128)> {
    let Some(g) = gcd_u256_u128(x, d) else {
        return None;
    };
    let Some((num_wide, _)) = div_rem_u256_by_u128(x, g) else {
        return None;
    };
    if num_wide.hi != 0 {
        return None;
    }
    Some((num_wide.lo, d / g))
}

/// Reduce `(pos - neg) / d` (`d > 0`) in 256 bits after exact cancellation and
/// GCD reduction before narrowing the reduced numerator to `i128`.
#[allow(clippy::question_mark)]
pub fn reduce_signed_u256_over_u128(pos: U256, neg: U256, d: u128) -> Option<(i128, u128)> {
    if d == 0 {
        return None;
    }
    match cmp_u256(pos, neg) {
        RatioOrdering::Equal => Some((0, 1)),
        RatioOrdering::Greater => {
            let Some(mag) = sub_u256(pos, neg) else {
                return None;
            };
            let Some((m_red, d_red)) = reduce_u256_over_u128(mag, d) else {
                return None;
            };
            let Some(num) = u128_to_non_negative_i128(m_red) else {
                return None;
            };
            Some((num, d_red))
        }
        RatioOrdering::Less => {
            let Some(mag) = sub_u256(neg, pos) else {
                return None;
            };
            let Some((m_red, d_red)) = reduce_u256_over_u128(mag, d) else {
                return None;
            };
            let Some(num) = negate_u128_to_i128(m_red) else {
                return None;
            };
            Some((num, d_red))
        }
    }
}
