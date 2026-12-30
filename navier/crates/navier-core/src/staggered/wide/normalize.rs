/// Zero never sets the scale when adding finite values.
pub(super) const POWER_OF_ZERO: i32 = i32::MIN / 4;
pub(super) const MAX_POWER: i32 = 1 << 20;

const SIGN: u64 = 1 << 63;
const FRACTION: u64 = (1 << 52) - 1;
const ONE: u64 = 1023 << 52;
pub(super) const EXPONENT: u64 = 2047 << 52;

/// Extract a subnormal's leading one into the implicit bit.
#[cold]
fn subnormal(fraction: u64) -> (u64, i64) {
    let shift = fraction.leading_zeros() - 11;
    ((fraction << shift) & FRACTION, -1022 - shift as i64)
}

#[inline]
fn rescale(sign: u64, tail: u64, own: i64, power: i64) -> (u64, i32) {
    if power > i64::from(MAX_POWER) - own {
        (sign | EXPONENT, 0)
    } else if power < -i64::from(MAX_POWER) - own {
        (sign, POWER_OF_ZERO)
    } else {
        (sign | ONE | tail, (power + own) as i32)
    }
}

/// Split `x * 2^power` into signed binary64 digits and an extended exponent.
/// Check the limits before addition so every i64 shift has a defined result.
#[inline]
pub(super) fn split(bits: u64, power: i64) -> (u64, i32) {
    let field = (bits >> 52) & 0x7ff;
    if field == 0x7ff {
        return (bits, 0);
    }
    let fraction = bits & FRACTION;
    let (tail, own) = if field == 0 {
        if fraction == 0 {
            return (bits, POWER_OF_ZERO);
        }
        subnormal(fraction)
    } else {
        (fraction, field as i64 - 1023)
    };
    rescale(bits & SIGN, tail, own, power)
}

/// Align two nonzero, finite Wide operands at the greater power.
/// Both input words have biased exponent 1023. Subtracting the gap
/// from that field leaves every significand and sign bit intact.
#[inline]
pub(super) fn align(a: (u64, i32), b: (u64, i32)) -> (u64, u64, i64) {
    let ((large, high), (small, low)) = if a.1 < b.1 { (b, a) } else { (a, b) };
    let power = i64::from(high);
    let gap = power - i64::from(low);
    // Even at 1 the predecessor is 2^-53 away. A gap of at least
    // 55 puts either sign of the smaller term strictly inside that midpoint.
    let shifted = if gap > 54 {
        0
    } else {
        small - ((gap as u64) << 52)
    };
    (large, shifted, power)
}
