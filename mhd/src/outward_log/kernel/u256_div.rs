//! Fixed-width `U256` wrappers backed by [`crate::exact_limbs`], exact 512-bit shifted
//! multiplication, and pure `u64` restoring binary long division (zero `__udivti3`).

use super::U256;
use crate::exact_limbs::u256_mul_wide;

/// Return `true` iff `a == 0`.
pub const fn u256_is_zero(a: U256) -> bool {
    crate::exact_limbs::u256_is_zero(a)
}

/// Construct a [`U256`] from a `u64`.
pub const fn u256_from_u64(v: u64) -> U256 {
    [v, 0, 0, 0]
}

/// Construct a [`U256`] from a `u128`.
pub const fn u256_from_u128(v: u128) -> U256 {
    crate::exact_limbs::u256_from_u128(v)
}

/// Return `1 << bit_pos` as a [`U256`] for `bit_pos < 256`.
pub(super) const fn u256_pow2(bit_pos: u32) -> U256 {
    let mut out = [0_u64; 4];
    let limb = (bit_pos / 64) as usize;
    let shift = bit_pos % 64;
    if limb < 4 {
        out[limb] = 1_u64 << shift;
    }
    out
}

/// Compare two [`U256`] values, returning `-1` (`a < b`), `0` (`a == b`), or `1` (`a > b`).
pub const fn u256_cmp(a: U256, b: U256) -> i8 {
    let mut i = 4_usize;
    while i > 0 {
        i -= 1;
        if a[i] < b[i] {
            return -1;
        }
        if a[i] > b[i] {
            return 1;
        }
    }
    0
}

/// Return `true` iff `a <= b`.
pub const fn u256_le(a: U256, b: U256) -> bool {
    crate::exact_limbs::u256_le(a, b)
}

/// Checked addition `a + b` in [`U256`].
pub const fn u256_add(a: U256, b: U256) -> Option<U256> {
    crate::exact_limbs::u256_add(a, b)
}

/// Checked multiplication `a * b` of a [`U256`] by a `u64`.
pub const fn u256_mul_u64(a: U256, b: u64) -> Option<U256> {
    crate::exact_limbs::u256_mul_u64(a, b)
}

/// Checked multiplication `a * b` in [`U256`].
pub const fn u256_mul(a: U256, b: U256) -> Option<U256> {
    crate::exact_limbs::u256_mul(a, b)
}

/// Checked left shift `a << shift_bits` in [`U256`], returning `None` if any nonzero bit shifts out.
pub const fn u256_shl_checked(a: U256, shift_bits: u32) -> Option<U256> {
    crate::exact_limbs::u256_shl_checked(a, shift_bits)
}

/// Exact fixed-point product `(a * b) / 2^p` using a 512-bit intermediate, rounded down or up.
pub const fn u256_mul_shr_round(a: U256, b: U256, p: u32, round_up: bool) -> Option<U256> {
    let wide = u256_mul_wide(a, b);
    if p >= 512 {
        let nonzero =
            (wide[0] | wide[1] | wide[2] | wide[3] | wide[4] | wide[5] | wide[6] | wide[7]) != 0;
        return Some(if round_up && nonzero {
            u256_from_u64(1)
        } else {
            [0, 0, 0, 0]
        });
    }
    let words = (p / 64) as usize;
    let bits = p % 64;
    let mut sticky = false;
    let mut i = 0_usize;
    while i < words {
        if wide[i] != 0 {
            sticky = true;
        }
        i += 1;
    }
    if bits != 0 && words < 8 && (wide[words] & ((1_u64 << bits) - 1)) != 0 {
        sticky = true;
    }
    let mut hi_idx = words + 4;
    if bits != 0 {
        if hi_idx < 8 && (wide[hi_idx] >> bits) != 0 {
            return None;
        }
        hi_idx += 1;
    }
    while hi_idx < 8 {
        if wide[hi_idx] != 0 {
            return None;
        }
        hi_idx += 1;
    }
    let mut out = [0_u64; 4];
    let mut dst = 0_usize;
    while dst < 4 {
        let src = dst + words;
        let mut v = if src < 8 { wide[src] >> bits } else { 0 };
        if bits != 0 && src + 1 < 8 {
            v |= wide[src + 1] << (64 - bits);
        }
        out[dst] = v;
        dst += 1;
    }
    if round_up && sticky {
        u256_add(out, u256_from_u64(1))
    } else {
        Some(out)
    }
}

/// Return bit index (`0..=255`) of the highest set bit of a nonzero [`U256`].
const fn u256_highest_bit(a: U256) -> u32 {
    let mut limb = 4_usize;
    while limb > 0 {
        limb -= 1;
        if a[limb] != 0 {
            return (limb as u32) * 64 + (63 - a[limb].leading_zeros());
        }
    }
    0
}

/// Extract bit `pos` (`0..=255`) of `a` as `0` or `1`.
const fn u256_bit(a: U256, pos: u32) -> u64 {
    let limb = (pos / 64) as usize;
    let bit = pos % 64;
    if limb < 4 { (a[limb] >> bit) & 1 } else { 0 }
}

/// Compare a 5-limb unsigned integer `rem` against a 4-limb divisor `den` (`rem >= den`).
const fn rem5_ge_u256(rem: [u64; 5], den: U256) -> bool {
    if rem[4] != 0 {
        return true;
    }
    let mut i = 4_usize;
    while i > 0 {
        i -= 1;
        if rem[i] != den[i] {
            return rem[i] > den[i];
        }
    }
    true
}

/// Subtract `den` from 5-limb `rem` assuming `rem >= den`.
const fn rem5_sub_u256(rem: [u64; 5], den: U256) -> [u64; 5] {
    let mut out = [0_u64; 5];
    let mut borrow = 0_u64;
    let mut i = 0_usize;
    while i < 4 {
        let (t, b1) = rem[i].overflowing_sub(den[i]);
        let (d, b2) = t.overflowing_sub(borrow);
        out[i] = d;
        borrow = if b1 || b2 { 1 } else { 0 };
        i += 1;
    }
    out[4] = rem[4] - borrow;
    out
}

/// Shift 5-limb `rem` left by 1 bit and insert `bit` (`0` or `1`) at LSB.
const fn rem5_shl1_or(rem: [u64; 5], bit: u64) -> [u64; 5] {
    [
        (rem[0] << 1) | bit,
        (rem[1] << 1) | (rem[0] >> 63),
        (rem[2] << 1) | (rem[1] >> 63),
        (rem[3] << 1) | (rem[2] >> 63),
        (rem[4] << 1) | (rem[3] >> 63),
    ]
}

/// Exact restoring binary long division `(num * 2^shift_bits) / den` in [`U256`],
/// rounded down (`round_up == false`) or up (`round_up == true`).
///
/// Uses only `u64` shifts, compares, and subtracts (zero `__udivti3` / `__umodti3`).
pub const fn div_pow2_scaled_round(
    num: U256,
    shift_bits: u32,
    den: U256,
    round_up: bool,
) -> Option<U256> {
    if u256_is_zero(den) {
        return None;
    }
    if u256_is_zero(num) {
        return Some([0, 0, 0, 0]);
    }
    let top_num = u256_highest_bit(num);
    let Some(total_top) = top_num.checked_add(shift_bits) else {
        return None;
    };
    let mut rem = [0_u64; 5];
    let mut quot = [0_u64; 4];
    let mut step = total_top;
    loop {
        let next_bit = if step >= shift_bits {
            u256_bit(num, step - shift_bits)
        } else {
            0
        };
        rem = rem5_shl1_or(rem, next_bit);
        if rem5_ge_u256(rem, den) {
            if step >= 256 {
                return None;
            }
            rem = rem5_sub_u256(rem, den);
            let limb = (step / 64) as usize;
            let bit = step % 64;
            quot[limb] |= 1_u64 << bit;
        }
        if step == 0 {
            break;
        }
        step -= 1;
    }
    let has_rem = rem[0] != 0 || rem[1] != 0 || rem[2] != 0 || rem[3] != 0 || rem[4] != 0;
    if round_up && has_rem {
        u256_add(quot, u256_from_u64(1))
    } else {
        Some(quot)
    }
}
