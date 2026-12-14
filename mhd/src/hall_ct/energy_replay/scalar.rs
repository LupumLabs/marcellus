#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Dyadic {
    pub(super) coefficient: i64,
    pub(super) exponent: i32,
}

/// Decode a finite binary64 value as an integer times a power of two.
pub(super) fn decode(bits: u64) -> Option<Dyadic> {
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    if exponent == 0x7ff {
        return None;
    }
    let fraction = (bits & 0x000f_ffff_ffff_ffff) as i64;
    let (coefficient, exponent) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction + (1_i64 << 52), exponent - 1075)
    };
    let coefficient = if bits >> 63 == 0 {
        coefficient
    } else {
        -coefficient
    };
    Some(Dyadic {
        coefficient,
        exponent,
    })
}

/// Decode a finite binary64 word and multiply by an exact power of two.
#[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas extraction.
pub(super) fn decode_scaled(bits: u64, power: i32) -> Option<Dyadic> {
    let value = match decode(bits) {
        Some(value) => value,
        None => return None,
    };
    let exponent = match value.exponent.checked_add(power) {
        Some(exponent) => exponent,
        None => return None,
    };
    Some(Dyadic {
        coefficient: value.coefficient,
        exponent,
    })
}

/// Bound a positive dyadic above by a power of two.
pub(super) fn upper_exponent(value: Dyadic) -> Option<i32> {
    if value.coefficient <= 0 || value.coefficient >= (1_i64 << 53) {
        return None;
    }
    value.exponent.checked_add(53)
}

/// Find the position of the lowest nonzero bit of a decoded value.
pub(super) fn lowest_exponent(value: Dyadic) -> Option<i32> {
    if value.coefficient == 0 {
        return None;
    }
    Some(value.exponent + value.coefficient.trailing_zeros() as i32)
}

/// Return the low 128 bits of the exact integer in units of `2^base`.
pub(super) fn residue(value: Dyadic, base: i32) -> Option<u128> {
    if value.coefficient == 0 {
        return Some(0);
    }
    let shift = value.exponent as i64 - base as i64;
    if shift >= 128 {
        return Some(0);
    }
    if shift >= 0 {
        return Some((value.coefficient as u128) << shift);
    }
    let bits = -shift;
    if bits >= 64 {
        return None;
    }
    let divisor = 1_i128 << bits;
    let coefficient = value.coefficient as i128;
    if coefficient % divisor != 0 {
        return None;
    }
    Some((coefficient / divisor) as u128)
}
