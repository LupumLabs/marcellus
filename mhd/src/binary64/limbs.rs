//! Signed updates to a two's-complement sum in units of 2^-1074.

fn combine(limb: u64, part: u64, negative: bool) -> (u64, bool) {
    if negative {
        limb.overflowing_sub(part)
    } else {
        limb.overflowing_add(part)
    }
}

fn deposit(limbs: &mut [u64; 36], i: usize, pending: u128, negative: bool) {
    let (low, ripple) = combine(limbs[i], pending as u64, negative);
    // The shifted significand is below 2^116, so the high limb has room for the ripple.
    let high = (pending >> 64) as u64 + ripple as u64;
    let (upper, mut carry) = combine(limbs[i + 1], high, negative);
    limbs[i] = low;
    limbs[i + 1] = upper;
    let mut j = i + 2;
    while carry && j < 36 {
        (limbs[j], carry) = combine(limbs[j], 1, negative);
        j += 1;
    }
}

/// The caller bounds each signed prefix. As in two's-complement addition,
/// carry or borrow past the sign limb is discarded.
pub(crate) fn add(limbs: &mut [u64; 36], mantissa: i64, exponent: u32) {
    if mantissa == 0 {
        return;
    }
    let i = (exponent / 64) as usize;
    let shift = exponent % 64;
    if mantissa < 0 {
        deposit(limbs, i, (-mantissa as u128) << shift, true);
    } else {
        deposit(limbs, i, (mantissa as u128) << shift, false);
    }
}
