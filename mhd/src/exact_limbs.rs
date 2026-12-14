//! Shared `core`-only, division-free fixed-width unsigned limb arithmetic (`U256`, `U512`, `U640`)
//! for Tier-1 certification kernels.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero integer division or modulo.

#![allow(clippy::question_mark)]

/// Little-endian 256-bit unsigned integer (`4 * u64`), matching `crate::outward_log::kernel::U256`.
pub(crate) type U256 = [u64; 4];

/// Little-endian 512-bit unsigned integer (`8 * u64`) for exact high-degree rational clearing.
pub(crate) type U512 = [u64; 8];

/// Little-endian 640-bit unsigned integer (`10 * u64`) for exact 7th-degree Hall discriminants.
pub(crate) type U640 = [u64; 10];

// ---------------------------------------------------------------------------
// U256 primitives
// ---------------------------------------------------------------------------

/// Convert `u128` to little-endian `U256`.
pub(crate) const fn u256_from_u128(v: u128) -> U256 {
    [v as u64, (v >> 64) as u64, 0, 0]
}

/// Exact `a == 0` on `U256`.
pub(crate) const fn u256_is_zero(a: U256) -> bool {
    a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0
}

/// Exact bit length (`0..=256`) of a `U256` integer.
pub(crate) const fn u256_bit_len(a: U256) -> u32 {
    let mut i = 4_usize;
    while i > 0 {
        i -= 1;
        let mut w = a[i];
        if w != 0 {
            let mut bits = 0_u32;
            while w != 0 {
                w >>= 1;
                bits += 1;
            }
            return (i as u32) * 64 + bits;
        }
    }
    0
}

/// Exact `a <= b` on `U256`.
pub(crate) const fn u256_le(a: U256, b: U256) -> bool {
    let mut i = 4_usize;
    while i > 0 {
        i -= 1;
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
    }
    true
}

/// Exact `a < b` on `U256`.
pub(crate) const fn u256_lt(a: U256, b: U256) -> bool {
    !u256_le(b, a)
}

/// Checked exact `U256 + U256`.
pub(crate) const fn u256_add(a: U256, b: U256) -> Option<U256> {
    let mut out = [0_u64; 4];
    let mut carry = 0_u128;
    let mut i = 0_usize;
    while i < 4 {
        let sum = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

/// Checked exact `U256 - U256` (returns `None` on underflow).
pub(crate) const fn u256_sub(a: U256, b: U256) -> Option<U256> {
    let mut out = [0_u64; 4];
    let mut borrow = 0_u64;
    let mut i = 0_usize;
    while i < 4 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = if b1 || b2 { 1 } else { 0 };
        i += 1;
    }
    if borrow != 0 { None } else { Some(out) }
}

/// Exact `u128 * u128 -> U256` (always fits without overflow: `(2^128 - 1)^2 < 2^256`).
pub(crate) const fn u256_mul_u128_exact(a: u128, b: u128) -> U256 {
    let aa = [a as u64, (a >> 64) as u64];
    let bb = [b as u64, (b >> 64) as u64];
    let mut out = [0_u64; 4];
    let mut i = 0_usize;
    while i < 2 {
        let mut carry = 0_u128;
        let mut j = 0_usize;
        while j < 2 {
            let z = (aa[i] as u128) * (bb[j] as u128) + (out[i + j] as u128) + carry;
            out[i + j] = z as u64;
            carry = z >> 64;
            j += 1;
        }
        out[i + 2] = carry as u64;
        i += 1;
    }
    out
}

/// Checked exact `U256 * u64`.
pub(crate) const fn u256_mul_u64(a: U256, b: u64) -> Option<U256> {
    let mut out = [0_u64; 4];
    let mut carry = 0_u128;
    let mut i = 0_usize;
    while i < 4 {
        let prod = (a[i] as u128) * (b as u128) + carry;
        out[i] = prod as u64;
        carry = prod >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

/// Checked exact `U256 * u128`.
pub(crate) const fn u256_mul_u128(a: U256, b: u128) -> Option<U256> {
    let b_lo = b as u64;
    let b_hi = (b >> 64) as u64;
    let Some(lo_part) = u256_mul_u64(a, b_lo) else {
        return None;
    };
    if b_hi == 0 {
        return Some(lo_part);
    }
    let Some(hi_raw) = u256_mul_u64(a, b_hi) else {
        return None;
    };
    if hi_raw[3] != 0 {
        return None;
    }
    u256_add(lo_part, [0, hi_raw[0], hi_raw[1], hi_raw[2]])
}

/// Exact widening product `U256 * U256 -> U512` (never overflows).
pub(crate) const fn u256_mul_wide(a: U256, b: U256) -> U512 {
    let mut out = [0_u64; 8];
    let mut i = 0_usize;
    while i < 4 {
        let mut carry = 0_u128;
        let mut j = 0_usize;
        while j < 4 {
            let prod = (a[i] as u128) * (b[j] as u128) + (out[i + j] as u128) + carry;
            out[i + j] = prod as u64;
            carry = prod >> 64;
            j += 1;
        }
        out[i + 4] = carry as u64;
        i += 1;
    }
    out
}

/// Checked exact `U256 * U256` (returns `None` on overflow past 256 bits).
pub(crate) const fn u256_mul(a: U256, b: U256) -> Option<U256> {
    let wide = u256_mul_wide(a, b);
    if wide[4] != 0 || wide[5] != 0 || wide[6] != 0 || wide[7] != 0 {
        None
    } else {
        Some([wide[0], wide[1], wide[2], wide[3]])
    }
}

/// Checked exact `U256 << shift_bits`.
pub(crate) const fn u256_shl_checked(a: U256, shift_bits: u32) -> Option<U256> {
    if u256_is_zero(a) {
        return Some([0; 4]);
    }
    if shift_bits >= 256 {
        return None;
    }
    let word_shift = (shift_bits >> 6) as usize;
    let bit_shift = shift_bits & 63;
    let mut out = [0_u64; 4];
    let mut i = 0_usize;
    while i < 4 {
        let v = a[i];
        if v != 0 {
            let dst = i + word_shift;
            if dst >= 4 {
                return None;
            }
            out[dst] |= v << bit_shift;
            if bit_shift != 0 {
                let hi = v >> (64 - bit_shift);
                if hi != 0 {
                    if dst + 1 >= 4 {
                        return None;
                    }
                    out[dst + 1] |= hi;
                }
            }
        }
        i += 1;
    }
    Some(out)
}

/// Checked widening left shift `U256 << shift_bits -> U512` (always succeeds for `shift_bits <= 256`).
pub(crate) const fn u256_shl_to_u512(a: U256, shift_bits: u32) -> Option<U512> {
    if shift_bits > 256 {
        return None;
    }
    let word_shift = (shift_bits >> 6) as usize;
    let bit_shift = shift_bits & 63;
    let mut out = [0_u64; 8];
    let mut i = 0_usize;
    while i < 4 {
        let v = a[i];
        out[i + word_shift] |= v << bit_shift;
        if bit_shift != 0 {
            out[i + word_shift + 1] |= v >> (64 - bit_shift);
        }
        i += 1;
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// U512 primitives
// ---------------------------------------------------------------------------

/// Convert `u64` to little-endian `U512`.
pub(crate) const fn u512_from_u64(v: u64) -> U512 {
    [v, 0, 0, 0, 0, 0, 0, 0]
}

/// Convert `u128` to little-endian `U512`.
pub(crate) const fn u512_from_u128(v: u128) -> U512 {
    [v as u64, (v >> 64) as u64, 0, 0, 0, 0, 0, 0]
}

/// Convert `U256` to little-endian `U512`.
pub(crate) const fn u512_from_u256(v: U256) -> U512 {
    [v[0], v[1], v[2], v[3], 0, 0, 0, 0]
}

/// Exact `a <= b` on `U512`.
pub(crate) const fn u512_le(a: U512, b: U512) -> bool {
    let mut i = 8_usize;
    while i > 0 {
        i -= 1;
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
    }
    true
}

/// Exact `a < b` on `U512`.
pub(crate) const fn u512_lt(a: U512, b: U512) -> bool {
    !u512_le(b, a)
}

/// Exact `a == b` on `U512`.
pub(crate) const fn u512_eq(a: U512, b: U512) -> bool {
    let mut i = 0_usize;
    while i < 8 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Checked exact `U512 + U512`.
pub(crate) const fn u512_add(a: U512, b: U512) -> Option<U512> {
    let mut out = [0_u64; 8];
    let mut carry = 0_u128;
    let mut i = 0_usize;
    while i < 8 {
        let sum = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

/// Checked exact `U512 - U512` (returns `None` on underflow).
pub(crate) const fn u512_sub(a: U512, b: U512) -> Option<U512> {
    let mut out = [0_u64; 8];
    let mut borrow = 0_u64;
    let mut i = 0_usize;
    while i < 8 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = if b1 || b2 { 1 } else { 0 };
        i += 1;
    }
    if borrow != 0 { None } else { Some(out) }
}

/// Checked exact `U512 * u64`.
pub(crate) const fn u512_mul_u64(a: U512, b: u64) -> Option<U512> {
    let mut out = [0_u64; 8];
    let mut carry = 0_u128;
    let mut i = 0_usize;
    while i < 8 {
        let prod = (a[i] as u128) * (b as u128) + carry;
        out[i] = prod as u64;
        carry = prod >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

/// Checked exact `U512 * u128`.
pub(crate) const fn u512_mul_u128(a: U512, b: u128) -> Option<U512> {
    let b_lo = b as u64;
    let b_hi = (b >> 64) as u64;
    let Some(lo_part) = u512_mul_u64(a, b_lo) else {
        return None;
    };
    if b_hi == 0 {
        return Some(lo_part);
    }
    if a[7] != 0 {
        return None;
    }
    let Some(hi_raw) = u512_mul_u64(a, b_hi) else {
        return None;
    };
    if hi_raw[7] != 0 {
        return None;
    }
    u512_add(
        lo_part,
        [
            0, hi_raw[0], hi_raw[1], hi_raw[2], hi_raw[3], hi_raw[4], hi_raw[5], hi_raw[6],
        ],
    )
}

/// Checked exact `U512 * U256`.
pub(crate) const fn u512_mul_u256(a: U512, b: U256) -> Option<U512> {
    let mut out = [0_u64; 8];
    let mut i = 0_usize;
    while i < 8 {
        if a[i] != 0 {
            let mut carry = 0_u128;
            let mut j = 0_usize;
            while j < 4 {
                let dst = i + j;
                if dst < 8 {
                    let prod = (a[i] as u128) * (b[j] as u128) + (out[dst] as u128) + carry;
                    out[dst] = prod as u64;
                    carry = prod >> 64;
                } else if b[j] != 0 || carry != 0 {
                    return None;
                }
                j += 1;
            }
            if carry != 0 {
                if i + 4 < 8 {
                    let mut c = carry;
                    let mut k = i + 4;
                    while k < 8 && c != 0 {
                        let s = (out[k] as u128) + c;
                        out[k] = s as u64;
                        c = s >> 64;
                        k += 1;
                    }
                    if c != 0 {
                        return None;
                    }
                } else {
                    return None;
                }
            }
        }
        i += 1;
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// U640 primitives
// ---------------------------------------------------------------------------

/// Convert `u128` to little-endian `U640`.
pub(crate) const fn u640_from_u128(v: u128) -> U640 {
    [v as u64, (v >> 64) as u64, 0, 0, 0, 0, 0, 0, 0, 0]
}

/// Exact `a < b` on `U640`.
pub(crate) const fn u640_lt(a: U640, b: U640) -> bool {
    let mut i = 10_usize;
    while i > 0 {
        i -= 1;
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
    }
    false
}

/// Checked exact `U640 * u64`.
pub(crate) const fn u640_mul_u64(a: U640, b: u64) -> Option<U640> {
    let mut out = [0_u64; 10];
    let mut carry = 0_u128;
    let mut i = 0_usize;
    while i < 10 {
        let prod = (a[i] as u128) * (b as u128) + carry;
        out[i] = prod as u64;
        carry = prod >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn u256_u512_u640_carry_shift_and_overflow_edges() {
        assert_eq!(u256_bit_len([0; 4]), 0);
        assert_eq!(u256_bit_len([1, 0, 0, 0]), 1);
        assert_eq!(u256_bit_len([0, 0, 0, 1_u64 << 63]), 256);

        assert_eq!(u256_add([u64::MAX; 4], [1, 0, 0, 0]), None);
        assert_eq!(u256_sub([0; 4], [1, 0, 0, 0]), None);
        assert_eq!(
            u256_sub([0, 1, 0, 0], [1, 0, 0, 0]),
            Some([u64::MAX, 0, 0, 0])
        );
        assert_eq!(u256_mul([0, 0, 1, 0], [0, 0, 1, 0]), None);
        assert_eq!(
            u256_mul_wide([0, 0, 1, 0], [0, 0, 1, 0]),
            [0, 0, 0, 0, 1, 0, 0, 0]
        );
        assert_eq!(
            u256_shl_to_u512([1, 2, 3, 4], 256),
            Some([0, 0, 0, 0, 1, 2, 3, 4])
        );
        assert_eq!(u256_shl_to_u512([1, 0, 0, 0], 257), None);

        assert_eq!(u512_sub([0; 8], [1, 0, 0, 0, 0, 0, 0, 0]), None);
        assert_eq!(
            u512_sub([0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]),
            Some([u64::MAX, 0, 0, 0, 0, 0, 0, 0])
        );
        assert_eq!(u512_mul_u256([0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1]), None);
        assert_eq!(
            u512_mul_u256([0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1]),
            Some([0, 0, 0, 0, 0, 0, 0, 1])
        );

        let high_640 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1_u64 << 63];
        assert_eq!(u640_mul_u64(high_640, 2), None);
        assert!(u640_lt([u64::MAX, 0, 0, 0, 0, 0, 0, 0, 0, 0], high_640));
    }
}
