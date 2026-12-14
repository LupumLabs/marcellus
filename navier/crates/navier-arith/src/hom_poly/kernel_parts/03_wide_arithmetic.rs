fn u512_from_u128(v: u128) -> U512 {
    U512 {
        limbs: [v as u64, (v >> 64) as u64, 0, 0, 0, 0, 0, 0],
    }
}

fn u512_mul_u64(a: U512, k: u64) -> Option<U512> {
    if k == 0 || u512_is_zero(a) {
        return Some(U512_ZERO);
    }
    let mut out = [0u64; 8];
    let mut carry = 0u128;
    let mut i = 0usize;
    while i < 8 {
        let cur = (a.limbs[i] as u128) * (k as u128) + carry;
        out[i] = cur as u64;
        carry = cur >> 64;
        i += 1;
    }
    if carry != 0 {
        None
    } else {
        Some(U512 { limbs: out })
    }
}

fn u512_shl(a: U512, shift: u32) -> Option<U512> {
    if u512_is_zero(a) {
        return Some(U512_ZERO);
    }
    if shift >= 512 {
        return None;
    }
    let word_shift = (shift / 64) as usize;
    let bit_shift = shift % 64;
    let mut out = [0u64; 8];
    let mut ok = true;
    let mut i = 0usize;
    while i < 8 {
        let limb = a.limbs[i];
        if ok && limb != 0 {
            let dst = i + word_shift;
            if dst >= 8 {
                ok = false;
            } else if bit_shift == 0 {
                out[dst] |= limb;
            } else {
                out[dst] |= limb << bit_shift;
                let hi = limb >> (64 - bit_shift);
                if hi != 0 {
                    if dst + 1 >= 8 {
                        ok = false;
                    } else {
                        out[dst + 1] |= hi;
                    }
                }
            }
        }
        i += 1;
    }
    if ok { Some(U512 { limbs: out }) } else { None }
}

fn u512_mul_u128(a: U512, b: u128) -> Option<U512> {
    let lo = b as u64;
    let hi = (b >> 64) as u64;
    let p_lo = match u512_mul_u64(a, lo) {
        Some(v) => v,
        None => return None,
    };
    if hi == 0 {
        return Some(p_lo);
    }
    let p_hi = match u512_mul_u64(a, hi) {
        Some(v) => v,
        None => return None,
    };
    let p_hi_shifted = match u512_shl(p_hi, 64) {
        Some(v) => v,
        None => return None,
    };
    u512_add(p_lo, p_hi_shifted)
}

fn i256_cmp(a: I256, b: I256) -> i8 {
    let an = if i256_mag_is_zero(a) {
        false
    } else {
        a.negative
    };
    let bn = if i256_mag_is_zero(b) {
        false
    } else {
        b.negative
    };
    if an != bn {
        if an { -1 } else { 1 }
    } else if an {
        -cmp_mag4(a.limbs, b.limbs)
    } else {
        cmp_mag4(a.limbs, b.limbs)
    }
}

fn i512_cmp(a_neg: bool, a_mag: U512, b_neg: bool, b_mag: U512) -> i8 {
    let a_zero = u512_is_zero(a_mag);
    let b_zero = u512_is_zero(b_mag);
    let an = if a_zero { false } else { a_neg };
    let bn = if b_zero { false } else { b_neg };
    if an != bn {
        if an { -1 } else { 1 }
    } else if an {
        -u512_cmp(a_mag, b_mag)
    } else {
        u512_cmp(a_mag, b_mag)
    }
}

fn i320_from_i256(a: I256) -> I320 {
    I320 {
        negative: if i256_mag_is_zero(a) {
            false
        } else {
            a.negative
        },
        limbs: [a.limbs[0], a.limbs[1], a.limbs[2], a.limbs[3], 0],
    }
}
