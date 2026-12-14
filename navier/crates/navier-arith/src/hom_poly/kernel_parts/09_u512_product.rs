/// Exact `a - b` on 512-bit unsigned words assuming `a >= b`.
fn u512_sub_ge(a: U512, b: U512) -> U512 {
    let mut out = [0u64; 8];
    let mut borrow = 0u128;
    let mut i = 0usize;
    while i < 8 {
        let av = a.limbs[i] as u128;
        let bv = (b.limbs[i] as u128) + borrow;
        if av >= bv {
            out[i] = (av - bv) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + av - bv) as u64;
            borrow = 1;
        }
        i += 1;
    }
    U512 { limbs: out }
}

/// Exact checked `a * b` on 512-bit unsigned words, returning `None` if the product
/// reaches or exceeds `2^512`.
fn u512_mul(a: U512, b: U512) -> Option<U512> {
    let mut out = [0u64; 8];
    let mut ok = true;
    let mut i = 0usize;
    while i < 8 {
        let ai = a.limbs[i] as u128;
        if ok && ai != 0 {
            let mut carry = 0u128;
            let mut j = 0usize;
            while j < 8 {
                let prod = ai * (b.limbs[j] as u128) + carry;
                let idx = i + j;
                if idx < 8 {
                    let sum = (out[idx] as u128) + (prod & 0xFFFF_FFFF_FFFF_FFFFu128);
                    out[idx] = sum as u64;
                    carry = (prod >> 64) + (sum >> 64);
                } else if prod != 0 {
                    ok = false;
                    carry = 0;
                }
                j += 1;
            }
            if carry != 0 {
                ok = false;
            }
        }
        i += 1;
    }
    if ok { Some(U512 { limbs: out }) } else { None }
}
