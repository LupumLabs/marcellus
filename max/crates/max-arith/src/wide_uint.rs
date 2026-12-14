//! Monomorphic fixed-limb 256-bit (`U256`, `S256`) and 384-bit (`U384`, `S384`)
//! exact integer arithmetic with zero wide division instructions.
//!
//! Designed for direct dual-profile Charon/Aeneas extraction (`#![no_std]`,
//! `#![forbid(unsafe_code)]`, zero heap allocation, zero floats, zero array
//! `PartialEq` / `Ord` trait dispatches, zero nested loops, zero early returns
//! inside loops, and zero wide division instructions; the small-modulus helpers
//! [`U256::mod_small_u64`] and [`U384::mod_small_u64`] are the sole exceptions
//! using native `u128` remainder on a single `u64` divisor).
//!
//! `U384` / `S384` support the `M < 10^30` five-prime S-unit ceiling (`M^3 = 10^90 ~ 2^299`)
//! certified, which exceeds `U256` (`10^25`) and clears `U384` with headroom
//! for `p^k` moduli and 3x3 adjugate box exclusions.

/// Unsigned 256-bit integer stored in little-endian 64-bit limbs
/// `value = sum_{i < 4} limbs[i] * 2^(64 * i)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct U256(pub [u64; 4]);

/// Signed-magnitude 256-bit integer (`(-1)^neg * mag`) with canonical zero
/// (`mag == 0 => !neg`), enforced by private fields and normalizing construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct S256 {
    mag: U256,
    neg: bool,
}

#[inline(never)]
const fn sub_limb(a: u64, b: u64, borrow: u128) -> (u64, u128) {
    let base = 1u128 << 64;
    let lhs = a as u128;
    let rhs = (b as u128) + borrow;
    if lhs >= rhs {
        ((lhs - rhs) as u64, 0)
    } else {
        (((base + lhs) - rhs) as u64, 1)
    }
}

impl U256 {
    /// Additive identity `0`.
    pub const ZERO: Self = Self([0, 0, 0, 0]);

    /// Multiplicative identity `1`.
    pub const ONE: Self = Self([1, 0, 0, 0]);

    /// Maximum representable value `2^256 - 1`.
    pub const MAX: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX]);

    /// Constructs a `U256` from a `u64`.
    #[must_use]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    /// Constructs a `U256` from a `u128`.
    #[must_use]
    pub const fn from_u128(v: u128) -> Self {
        Self([v as u64, (v >> 64) as u64, 0, 0])
    }

    /// Returns `true` iff `self == 0`.
    #[must_use]
    pub const fn is_zero(self) -> bool {
        self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0
    }

    /// Monomorphic equality comparison without array `PartialEq` dispatch.
    #[must_use]
    pub const fn eq_u256(self, rhs: Self) -> bool {
        self.0[0] == rhs.0[0]
            && self.0[1] == rhs.0[1]
            && self.0[2] == rhs.0[2]
            && self.0[3] == rhs.0[3]
    }

    /// Monomorphic three-way comparison returning `-1` (`self < rhs`),
    /// `0` (`self == rhs`), or `1` (`self > rhs`).
    #[inline(never)]
    #[must_use]
    pub const fn cmp_u256(self, rhs: Self) -> i8 {
        if self.0[3] != rhs.0[3] {
            if self.0[3] < rhs.0[3] { -1 } else { 1 }
        } else if self.0[2] != rhs.0[2] {
            if self.0[2] < rhs.0[2] { -1 } else { 1 }
        } else if self.0[1] != rhs.0[1] {
            if self.0[1] < rhs.0[1] { -1 } else { 1 }
        } else if self.0[0] != rhs.0[0] {
            if self.0[0] < rhs.0[0] { -1 } else { 1 }
        } else {
            0
        }
    }

    /// Returns the bit at position `bit` (`0 <= bit < 256`), or `false` if out of range.
    #[must_use]
    pub const fn bit(self, bit: u32) -> bool {
        if bit >= 256 {
            return false;
        }
        let limb = (bit / 64) as usize;
        let shift = bit % 64;
        ((self.0[limb] >> shift) & 1) != 0
    }

    /// Checked unsigned addition `self + rhs`, returning `None` on 256-bit overflow.
    #[inline(never)]
    #[must_use]
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let s0 = (self.0[0] as u128) + (rhs.0[0] as u128);
        let c0 = s0 >> 64;
        let s1 = (self.0[1] as u128) + (rhs.0[1] as u128) + c0;
        let c1 = s1 >> 64;
        let s2 = (self.0[2] as u128) + (rhs.0[2] as u128) + c1;
        let c2 = s2 >> 64;
        let s3 = (self.0[3] as u128) + (rhs.0[3] as u128) + c2;
        if (s3 >> 64) != 0 {
            None
        } else {
            Some(Self([s0 as u64, s1 as u64, s2 as u64, s3 as u64]))
        }
    }

    /// Checked unsigned subtraction `self - rhs`, returning `None` if `self < rhs`.
    #[inline(never)]
    #[must_use]
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let (w0, br0) = sub_limb(self.0[0], rhs.0[0], 0);
        let (w1, br1) = sub_limb(self.0[1], rhs.0[1], br0);
        let (w2, br2) = sub_limb(self.0[2], rhs.0[2], br1);
        let (w3, br3) = sub_limb(self.0[3], rhs.0[3], br2);
        if br3 != 0 {
            None
        } else {
            Some(Self([w0, w1, w2, w3]))
        }
    }

    /// Checked multiplication by a `u64` scalar, returning `None` on 256-bit overflow.
    #[must_use]
    pub const fn checked_mul_u64(self, rhs: u64) -> Option<Self> {
        let r = rhs as u128;
        let p0 = (self.0[0] as u128) * r;
        let p1 = (self.0[1] as u128) * r + (p0 >> 64);
        let p2 = (self.0[2] as u128) * r + (p1 >> 64);
        let p3 = (self.0[3] as u128) * r + (p2 >> 64);
        if (p3 >> 64) != 0 {
            None
        } else {
            Some(Self([p0 as u64, p1 as u64, p2 as u64, p3 as u64]))
        }
    }

    /// Checked full 256x256 -> 256 multiplication, returning `None` if the exact
    /// product reaches or exceeds `2^256`.
    #[inline(never)]
    #[must_use]
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        let a0 = self.0[0] as u128;
        let a1 = self.0[1] as u128;
        let a2 = self.0[2] as u128;
        let a3 = self.0[3] as u128;
        let b0 = rhs.0[0] as u128;
        let b1 = rhs.0[1] as u128;
        let b2 = rhs.0[2] as u128;
        let b3 = rhs.0[3] as u128;

        // Any pair with i + j >= 4 that has both limbs nonzero overflows 256 bits.
        if (a1 != 0 && b3 != 0)
            || (a2 != 0 && (b2 != 0 || b3 != 0))
            || (a3 != 0 && (b1 != 0 || b2 != 0 || b3 != 0))
        {
            return None;
        }

        // Column 0: a0*b0.
        let c0 = a0 * b0;
        let w0 = c0 as u64;
        let carry0 = c0 >> 64;

        // Column 1: a0*b1 + a1*b0 + carry0.
        let p01 = a0 * b1;
        let p10 = a1 * b0;
        let s1_lo = (p01 as u64 as u128) + (p10 as u64 as u128) + carry0;
        let w1 = s1_lo as u64;
        let carry1 = (p01 >> 64) + (p10 >> 64) + (s1_lo >> 64);

        // Column 2: a0*b2 + a1*b1 + a2*b0 + carry1.
        let p02 = a0 * b2;
        let p11 = a1 * b1;
        let p20 = a2 * b0;
        let s2_lo = (p02 as u64 as u128)
            + (p11 as u64 as u128)
            + (p20 as u64 as u128)
            + (carry1 as u64 as u128);
        let w2 = s2_lo as u64;
        let carry2 = (p02 >> 64) + (p11 >> 64) + (p20 >> 64) + (carry1 >> 64) + (s2_lo >> 64);
        if (carry2 >> 64) != 0 {
            return None;
        }

        // Column 3: a0*b3 + a1*b2 + a2*b1 + a3*b0 + carry2 (must fit in 64 bits).
        let p03 = a0 * b3;
        let p12 = a1 * b2;
        let p21 = a2 * b1;
        let p30 = a3 * b0;
        if (p03 >> 64) != 0 || (p12 >> 64) != 0 || (p21 >> 64) != 0 || (p30 >> 64) != 0 {
            return None;
        }
        let s3 = p03 + p12 + p21 + p30 + carry2;
        if (s3 >> 64) != 0 {
            return None;
        }
        Some(Self([w0, w1, w2, s3 as u64]))
    }

    /// Checked binary exponentiation `base^exp` in `U256`.
    #[must_use]
    pub const fn checked_pow_u64(base: u64, mut exp: u32) -> Option<Self> {
        let mut acc = Self::ONE;
        let mut b = Self::from_u64(base);
        let mut overflow = false;
        while exp != 0 && !overflow {
            if (exp & 1) != 0 {
                if let Some(next) = acc.checked_mul(b) {
                    acc = next;
                } else {
                    overflow = true;
                }
            }
            exp >>= 1;
            if exp != 0 && !overflow {
                if let Some(sq) = b.checked_mul(b) {
                    b = sq;
                } else {
                    overflow = true;
                }
            }
        }
        if overflow { None } else { Some(acc) }
    }

    /// Overflow-free modular addition `(a + b) mod m` for `a < m`, `b < m`, `m > 0`.
    ///
    /// Uses gap subtraction `gap = m - b`: even when `m` uses all 256 bits,
    /// `a + b` never overflows because `a >= gap` branches to `a - gap`.
    #[inline(never)]
    #[must_use]
    pub const fn add_mod(a: Self, b: Self, m: Self) -> Self {
        let Some(gap) = m.checked_sub(b) else {
            return Self::ZERO;
        };
        if a.cmp_u256(gap) >= 0 {
            match a.checked_sub(gap) {
                Some(v) => v,
                None => Self::ZERO,
            }
        } else {
            match a.checked_add(b) {
                Some(v) => v,
                None => Self::ZERO,
            }
        }
    }

    /// Division-free exact modular reduction `x mod m` for any `m > 0` up to `U256::MAX`.
    #[inline(never)]
    #[must_use]
    pub const fn reduce_mod(x: Self, m: Self) -> Self {
        if m.is_zero() || m.eq_u256(Self::ONE) {
            return Self::ZERO;
        }
        if x.cmp_u256(m) < 0 {
            return x;
        }
        let mut rem = Self::ZERO;
        let mut idx = 256u32;
        while idx > 0 {
            idx -= 1;
            rem = Self::add_mod(rem, rem, m);
            if x.bit(idx) {
                rem = Self::add_mod(rem, Self::ONE, m);
            }
        }
        rem
    }

    /// Division-free exact modular multiplication `(a * b) mod m` for `a < m`, `b < m`,
    /// `m > 0` (handles full 256-bit `m` with zero overflow).
    #[inline(never)]
    #[must_use]
    pub const fn mul_mod(a: Self, b: Self, m: Self) -> Self {
        if m.is_zero() || m.eq_u256(Self::ONE) {
            return Self::ZERO;
        }
        let mut acc = Self::ZERO;
        let mut cur = a;
        let mut idx = 0u32;
        while idx < 256 {
            if b.bit(idx) {
                acc = Self::add_mod(acc, cur, m);
            }
            cur = Self::add_mod(cur, cur, m);
            idx += 1;
        }
        acc
    }

    /// Exact remainder `self % p` for any nonzero `p : u64`.
    #[must_use]
    pub const fn mod_small_u64(self, p: u64) -> u64 {
        if p <= 1 {
            return 0;
        }
        let pm = p as u128;
        let r3 = self.0[3] as u128 % pm;
        let r2_hi = ((r3 << 32) | ((self.0[2] >> 32) as u128)) % pm;
        let r2 = ((r2_hi << 32) | ((self.0[2] & 0xffff_ffff) as u128)) % pm;
        let r1_hi = ((r2 << 32) | ((self.0[1] >> 32) as u128)) % pm;
        let r1 = ((r1_hi << 32) | ((self.0[1] & 0xffff_ffff) as u128)) % pm;
        let r0_hi = ((r1 << 32) | ((self.0[0] >> 32) as u128)) % pm;
        let r0 = ((r0_hi << 32) | ((self.0[0] & 0xffff_ffff) as u128)) % pm;
        r0 as u64
    }
}

const fn abs_i64_to_u64(v: i64) -> u64 {
    if v == i64::MIN {
        1u64 << 63
    } else if v < 0 {
        (-v) as u64
    } else {
        v as u64
    }
}

const fn abs_i128_to_u128(v: i128) -> u128 {
    if v == i128::MIN {
        1u128 << 127
    } else if v < 0 {
        (-v) as u128
    } else {
        v as u128
    }
}

impl S256 {
    /// Canonical zero (`mag = 0, neg = false`).
    pub const ZERO: Self = Self {
        mag: U256::ZERO,
        neg: false,
    };

    /// Constructs a canonical `S256`, normalizing `-0` to `+0`.
    #[must_use]
    pub const fn new(mag: U256, neg: bool) -> Self {
        Self {
            mag,
            neg: neg && !mag.is_zero(),
        }
    }

    /// Returns the unsigned magnitude `|self|`.
    #[must_use]
    pub const fn mag(self) -> U256 {
        self.mag
    }

    /// Returns `true` iff `self < 0` (always `false` for zero).
    #[must_use]
    pub const fn is_neg(self) -> bool {
        self.neg
    }

    /// Constructs an `S256` from an `i64`.
    #[must_use]
    pub const fn from_i64(v: i64) -> Self {
        Self::new(U256::from_u64(abs_i64_to_u64(v)), v < 0)
    }

    /// Constructs an `S256` from an `i128`.
    #[must_use]
    pub const fn from_i128(v: i128) -> Self {
        Self::new(U256::from_u128(abs_i128_to_u128(v)), v < 0)
    }

    /// Returns `-self` with canonical zero.
    #[must_use]
    pub const fn negate(self) -> Self {
        Self::new(self.mag, !self.neg)
    }

    /// Checked signed addition `self + rhs`.
    #[inline(never)]
    #[must_use]
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let a = Self::new(self.mag, self.neg);
        let b = Self::new(rhs.mag, rhs.neg);
        if a.neg == b.neg {
            let Some(sum) = a.mag.checked_add(b.mag) else {
                return None;
            };
            Some(Self::new(sum, a.neg))
        } else {
            let ord = a.mag.cmp_u256(b.mag);
            if ord == 0 {
                Some(Self::ZERO)
            } else if ord > 0 {
                let Some(diff) = a.mag.checked_sub(b.mag) else {
                    return None;
                };
                Some(Self::new(diff, a.neg))
            } else {
                let Some(diff) = b.mag.checked_sub(a.mag) else {
                    return None;
                };
                Some(Self::new(diff, b.neg))
            }
        }
    }

    /// Checked signed subtraction `self - rhs`.
    #[must_use]
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        self.checked_add(rhs.negate())
    }

    /// Checked signed multiplication `self * rhs`.
    #[inline(never)]
    #[must_use]
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        let Some(mag) = self.mag.checked_mul(rhs.mag) else {
            return None;
        };
        Some(Self::new(mag, self.neg != rhs.neg))
    }

    /// Checked signed multiplication by `i64`.
    #[must_use]
    pub const fn checked_mul_i64(self, rhs: i64) -> Option<Self> {
        let Some(mag) = self.mag.checked_mul_u64(abs_i64_to_u64(rhs)) else {
            return None;
        };
        Some(Self::new(mag, self.neg != (rhs < 0)))
    }

    /// Canonical residue `self mod m` in `[0, m)` for `m > 0`.
    #[must_use]
    pub const fn rem_mod(self, m: U256) -> U256 {
        let r = U256::reduce_mod(self.mag, m);
        if self.neg && !r.is_zero() {
            match m.checked_sub(r) {
                Some(v) => v,
                None => U256::ZERO,
            }
        } else {
            r
        }
    }

    /// Exact modular product `(self * c) mod m` for `0 <= c < m` and `m > 0`.
    #[must_use]
    pub const fn mul_mod_u256(self, c: U256, m: U256) -> U256 {
        let r = self.rem_mod(m);
        U256::mul_mod(r, c, m)
    }
}

/// Unsigned 384-bit integer stored in little-endian 64-bit limbs
/// `value = sum_{i < 6} limbs[i] * 2^(64 * i)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct U384(pub [u64; 6]);

/// Signed-magnitude 384-bit integer (`(-1)^neg * mag`) with canonical zero
/// (`mag == 0 => !neg`), enforced by private fields and normalizing construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct S384 {
    mag: U384,
    neg: bool,
}

#[inline(never)]
const fn nz_u64(x: u64) -> u8 {
    if x != 0 { 1 } else { 0 }
}

#[inline(never)]
const fn has_hi_mul_overflow_u384(a: [u64; 6], b: [u64; 6]) -> bool {
    let b5 = b[5];
    let b45 = b[4] | b5;
    let b345 = b[3] | b45;
    let b2345 = b[2] | b345;
    let b12345 = b[1] | b2345;
    let o1 = nz_u64(a[1]) & nz_u64(b5);
    let o2 = nz_u64(a[2]) & nz_u64(b45);
    let o3 = nz_u64(a[3]) & nz_u64(b345);
    let o4 = nz_u64(a[4]) & nz_u64(b2345);
    let o5 = nz_u64(a[5]) & nz_u64(b12345);
    (o1 | o2 | o3 | o4 | o5) != 0
}

#[inline(never)]
const fn mul_col_add(lo: u128, hi: u128, x: u64, y: u64) -> (u128, u128) {
    let p = (x as u128) * (y as u128);
    (lo + (p as u64 as u128), hi + (p >> 64))
}

#[inline(never)]
const fn mul_col1_u384(a: [u64; 6], b: [u64; 6], carry: u128) -> (u64, u128) {
    let (lo, hi) = (carry as u64 as u128, carry >> 64);
    let (lo, hi) = mul_col_add(lo, hi, a[0], b[1]);
    let (lo, hi) = mul_col_add(lo, hi, a[1], b[0]);
    (lo as u64, hi + (lo >> 64))
}

#[inline(never)]
const fn mul_col2_u384(a: [u64; 6], b: [u64; 6], carry: u128) -> (u64, u128) {
    let (lo, hi) = (carry as u64 as u128, carry >> 64);
    let (lo, hi) = mul_col_add(lo, hi, a[0], b[2]);
    let (lo, hi) = mul_col_add(lo, hi, a[1], b[1]);
    let (lo, hi) = mul_col_add(lo, hi, a[2], b[0]);
    (lo as u64, hi + (lo >> 64))
}

#[inline(never)]
const fn mul_col3_u384(a: [u64; 6], b: [u64; 6], carry: u128) -> (u64, u128) {
    let (lo, hi) = (carry as u64 as u128, carry >> 64);
    let (lo, hi) = mul_col_add(lo, hi, a[0], b[3]);
    let (lo, hi) = mul_col_add(lo, hi, a[1], b[2]);
    let (lo, hi) = mul_col_add(lo, hi, a[2], b[1]);
    let (lo, hi) = mul_col_add(lo, hi, a[3], b[0]);
    (lo as u64, hi + (lo >> 64))
}

#[inline(never)]
const fn mul_col4_u384(a: [u64; 6], b: [u64; 6], carry: u128) -> (u64, u128) {
    let (lo, hi) = (carry as u64 as u128, carry >> 64);
    let (lo, hi) = mul_col_add(lo, hi, a[0], b[4]);
    let (lo, hi) = mul_col_add(lo, hi, a[1], b[3]);
    let (lo, hi) = mul_col_add(lo, hi, a[2], b[2]);
    let (lo, hi) = mul_col_add(lo, hi, a[3], b[1]);
    let (lo, hi) = mul_col_add(lo, hi, a[4], b[0]);
    (lo as u64, hi + (lo >> 64))
}

#[inline(never)]
const fn mul_col5_u384(a: [u64; 6], b: [u64; 6], carry: u128) -> Option<u64> {
    let (lo, hi) = (carry, 0u128);
    let (lo, hi) = mul_col_add(lo, hi, a[0], b[5]);
    let (lo, hi) = mul_col_add(lo, hi, a[1], b[4]);
    let (lo, hi) = mul_col_add(lo, hi, a[2], b[3]);
    let (lo, hi) = mul_col_add(lo, hi, a[3], b[2]);
    let (lo, hi) = mul_col_add(lo, hi, a[4], b[1]);
    let (lo, hi) = mul_col_add(lo, hi, a[5], b[0]);
    if hi != 0 || (lo >> 64) != 0 {
        None
    } else {
        Some(lo as u64)
    }
}

impl U384 {
    /// Additive identity `0`.
    pub const ZERO: Self = Self([0, 0, 0, 0, 0, 0]);

    /// Multiplicative identity `1`.
    pub const ONE: Self = Self([1, 0, 0, 0, 0, 0]);

    /// Maximum representable value `2^384 - 1`.
    pub const MAX: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX, u64::MAX, u64::MAX]);

    /// Constructs a `U384` from a `u64`.
    #[must_use]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0, 0, 0])
    }

    /// Constructs a `U384` from a `u128`.
    #[must_use]
    pub const fn from_u128(v: u128) -> Self {
        Self([v as u64, (v >> 64) as u64, 0, 0, 0, 0])
    }

    /// Widens a `U256` losslessly into a `U384`.
    #[must_use]
    pub const fn from_u256(v: U256) -> Self {
        Self([v.0[0], v.0[1], v.0[2], v.0[3], 0, 0])
    }

    /// Returns `true` iff `self == 0`.
    #[inline(never)]
    #[must_use]
    pub const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4] | self.0[5]) == 0
    }

    /// Monomorphic equality comparison without array `PartialEq` dispatch.
    #[inline(never)]
    #[must_use]
    pub const fn eq_u384(self, rhs: Self) -> bool {
        ((self.0[0] ^ rhs.0[0])
            | (self.0[1] ^ rhs.0[1])
            | (self.0[2] ^ rhs.0[2])
            | (self.0[3] ^ rhs.0[3])
            | (self.0[4] ^ rhs.0[4])
            | (self.0[5] ^ rhs.0[5]))
            == 0
    }

    /// Monomorphic three-way comparison returning `-1` (`self < rhs`),
    /// `0` (`self == rhs`), or `1` (`self > rhs`).
    #[inline(never)]
    #[must_use]
    pub const fn cmp_u384(self, rhs: Self) -> i8 {
        if self.0[5] != rhs.0[5] {
            if self.0[5] < rhs.0[5] { -1 } else { 1 }
        } else if self.0[4] != rhs.0[4] {
            if self.0[4] < rhs.0[4] { -1 } else { 1 }
        } else if self.0[3] != rhs.0[3] {
            if self.0[3] < rhs.0[3] { -1 } else { 1 }
        } else if self.0[2] != rhs.0[2] {
            if self.0[2] < rhs.0[2] { -1 } else { 1 }
        } else if self.0[1] != rhs.0[1] {
            if self.0[1] < rhs.0[1] { -1 } else { 1 }
        } else if self.0[0] != rhs.0[0] {
            if self.0[0] < rhs.0[0] { -1 } else { 1 }
        } else {
            0
        }
    }

    /// Returns the bit at position `bit` (`0 <= bit < 384`), or `false` if out of range.
    #[must_use]
    pub const fn bit(self, bit: u32) -> bool {
        if bit >= 384 {
            return false;
        }
        let limb = (bit / 64) as usize;
        let shift = bit % 64;
        ((self.0[limb] >> shift) & 1) != 0
    }

    /// Checked unsigned addition `self + rhs`, returning `None` on 384-bit overflow.
    #[inline(never)]
    #[must_use]
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let s0 = (self.0[0] as u128) + (rhs.0[0] as u128);
        let c0 = s0 >> 64;
        let s1 = (self.0[1] as u128) + (rhs.0[1] as u128) + c0;
        let c1 = s1 >> 64;
        let s2 = (self.0[2] as u128) + (rhs.0[2] as u128) + c1;
        let c2 = s2 >> 64;
        let s3 = (self.0[3] as u128) + (rhs.0[3] as u128) + c2;
        let c3 = s3 >> 64;
        let s4 = (self.0[4] as u128) + (rhs.0[4] as u128) + c3;
        let c4 = s4 >> 64;
        let s5 = (self.0[5] as u128) + (rhs.0[5] as u128) + c4;
        if (s5 >> 64) != 0 {
            None
        } else {
            Some(Self([
                s0 as u64, s1 as u64, s2 as u64, s3 as u64, s4 as u64, s5 as u64,
            ]))
        }
    }

    /// Checked unsigned subtraction `self - rhs`, returning `None` if `self < rhs`.
    #[inline(never)]
    #[must_use]
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let (w0, br0) = sub_limb(self.0[0], rhs.0[0], 0);
        let (w1, br1) = sub_limb(self.0[1], rhs.0[1], br0);
        let (w2, br2) = sub_limb(self.0[2], rhs.0[2], br1);
        let (w3, br3) = sub_limb(self.0[3], rhs.0[3], br2);
        let (w4, br4) = sub_limb(self.0[4], rhs.0[4], br3);
        let (w5, br5) = sub_limb(self.0[5], rhs.0[5], br4);
        if br5 != 0 {
            None
        } else {
            Some(Self([w0, w1, w2, w3, w4, w5]))
        }
    }

    /// Checked multiplication by a `u64` scalar, returning `None` on 384-bit overflow.
    #[must_use]
    pub const fn checked_mul_u64(self, rhs: u64) -> Option<Self> {
        let r = rhs as u128;
        let p0 = (self.0[0] as u128) * r;
        let p1 = (self.0[1] as u128) * r + (p0 >> 64);
        let p2 = (self.0[2] as u128) * r + (p1 >> 64);
        let p3 = (self.0[3] as u128) * r + (p2 >> 64);
        let p4 = (self.0[4] as u128) * r + (p3 >> 64);
        let p5 = (self.0[5] as u128) * r + (p4 >> 64);
        if (p5 >> 64) != 0 {
            None
        } else {
            Some(Self([
                p0 as u64, p1 as u64, p2 as u64, p3 as u64, p4 as u64, p5 as u64,
            ]))
        }
    }

    /// Checked full 384x384 -> 384 multiplication, returning `None` if the exact
    /// product reaches or exceeds `2^384`.
    #[inline(never)]
    #[must_use]
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        // Any pair with i + j >= 6 that has both limbs nonzero overflows 384 bits.
        if has_hi_mul_overflow_u384(self.0, rhs.0) {
            return None;
        }

        // Column 0: a0*b0.
        let c0 = (self.0[0] as u128) * (rhs.0[0] as u128);
        let w0 = c0 as u64;
        let carry0 = c0 >> 64;

        let (w1, carry1) = mul_col1_u384(self.0, rhs.0, carry0);
        let (w2, carry2) = mul_col2_u384(self.0, rhs.0, carry1);
        let (w3, carry3) = mul_col3_u384(self.0, rhs.0, carry2);
        let (w4, carry4) = mul_col4_u384(self.0, rhs.0, carry3);
        if (carry4 >> 64) != 0 {
            return None;
        }
        let Some(w5) = mul_col5_u384(self.0, rhs.0, carry4) else {
            return None;
        };
        Some(Self([w0, w1, w2, w3, w4, w5]))
    }

    /// Checked binary exponentiation `base^exp` in `U384`.
    #[must_use]
    pub const fn checked_pow_u64(base: u64, mut exp: u32) -> Option<Self> {
        let mut acc = Self::ONE;
        let mut b = Self::from_u64(base);
        let mut overflow = false;
        while exp != 0 && !overflow {
            if (exp & 1) != 0 {
                if let Some(next) = acc.checked_mul(b) {
                    acc = next;
                } else {
                    overflow = true;
                }
            }
            exp >>= 1;
            if exp != 0 && !overflow {
                if let Some(sq) = b.checked_mul(b) {
                    b = sq;
                } else {
                    overflow = true;
                }
            }
        }
        if overflow { None } else { Some(acc) }
    }

    /// Overflow-free modular addition `(a + b) mod m` for `a < m`, `b < m`, `m > 0`.
    ///
    /// Uses gap subtraction `gap = m - b`: even when `m` uses all 384 bits,
    /// `a + b` never overflows because `a >= gap` branches to `a - gap`.
    #[inline(never)]
    #[must_use]
    pub const fn add_mod(a: Self, b: Self, m: Self) -> Self {
        let Some(gap) = m.checked_sub(b) else {
            return Self::ZERO;
        };
        if a.cmp_u384(gap) >= 0 {
            match a.checked_sub(gap) {
                Some(v) => v,
                None => Self::ZERO,
            }
        } else {
            match a.checked_add(b) {
                Some(v) => v,
                None => Self::ZERO,
            }
        }
    }

    /// Division-free exact modular reduction `x mod m` for any `m > 0` up to `U384::MAX`.
    #[inline(never)]
    #[must_use]
    pub const fn reduce_mod(x: Self, m: Self) -> Self {
        if m.is_zero() || m.eq_u384(Self::ONE) {
            return Self::ZERO;
        }
        if x.cmp_u384(m) < 0 {
            return x;
        }
        let mut rem = Self::ZERO;
        let mut idx = 384u32;
        while idx > 0 {
            idx -= 1;
            rem = Self::add_mod(rem, rem, m);
            if x.bit(idx) {
                rem = Self::add_mod(rem, Self::ONE, m);
            }
        }
        rem
    }

    /// Division-free exact modular multiplication `(a * b) mod m` for `a < m`, `b < m`,
    /// `m > 0` (handles full 384-bit `m` with zero overflow).
    #[inline(never)]
    #[must_use]
    pub const fn mul_mod(a: Self, b: Self, m: Self) -> Self {
        if m.is_zero() || m.eq_u384(Self::ONE) {
            return Self::ZERO;
        }
        let mut acc = Self::ZERO;
        let mut cur = a;
        let mut idx = 0u32;
        while idx < 384 {
            if b.bit(idx) {
                acc = Self::add_mod(acc, cur, m);
            }
            cur = Self::add_mod(cur, cur, m);
            idx += 1;
        }
        acc
    }

    /// Exact remainder `self % p` for any nonzero `p : u64`.
    #[must_use]
    pub const fn mod_small_u64(self, p: u64) -> u64 {
        if p <= 1 {
            return 0;
        }
        let pm = p as u128;
        let r5 = self.0[5] as u128 % pm;
        let r4_hi = ((r5 << 32) | ((self.0[4] >> 32) as u128)) % pm;
        let r4 = ((r4_hi << 32) | ((self.0[4] & 0xffff_ffff) as u128)) % pm;
        let r3_hi = ((r4 << 32) | ((self.0[3] >> 32) as u128)) % pm;
        let r3 = ((r3_hi << 32) | ((self.0[3] & 0xffff_ffff) as u128)) % pm;
        let r2_hi = ((r3 << 32) | ((self.0[2] >> 32) as u128)) % pm;
        let r2 = ((r2_hi << 32) | ((self.0[2] & 0xffff_ffff) as u128)) % pm;
        let r1_hi = ((r2 << 32) | ((self.0[1] >> 32) as u128)) % pm;
        let r1 = ((r1_hi << 32) | ((self.0[1] & 0xffff_ffff) as u128)) % pm;
        let r0_hi = ((r1 << 32) | ((self.0[0] >> 32) as u128)) % pm;
        let r0 = ((r0_hi << 32) | ((self.0[0] & 0xffff_ffff) as u128)) % pm;
        r0 as u64
    }
}

impl S384 {
    /// Canonical zero (`mag = 0, neg = false`).
    pub const ZERO: Self = Self {
        mag: U384::ZERO,
        neg: false,
    };

    /// Constructs a canonical `S384`, normalizing `-0` to `+0`.
    #[must_use]
    pub const fn new(mag: U384, neg: bool) -> Self {
        Self {
            mag,
            neg: neg && !mag.is_zero(),
        }
    }

    /// Returns the unsigned magnitude `|self|`.
    #[must_use]
    pub const fn mag(self) -> U384 {
        self.mag
    }

    /// Returns `true` iff `self < 0` (always `false` for zero).
    #[must_use]
    pub const fn is_neg(self) -> bool {
        self.neg
    }

    /// Constructs an `S384` from an `i64`.
    #[must_use]
    pub const fn from_i64(v: i64) -> Self {
        Self::new(U384::from_u64(abs_i64_to_u64(v)), v < 0)
    }

    /// Constructs an `S384` from an `i128`.
    #[inline(never)]
    #[must_use]
    pub const fn from_i128(v: i128) -> Self {
        Self::new(U384::from_u128(abs_i128_to_u128(v)), v < 0)
    }

    /// Widens an `S256` losslessly into an `S384`.
    #[must_use]
    pub const fn from_s256(v: S256) -> Self {
        Self::new(U384::from_u256(v.mag()), v.is_neg())
    }

    /// Returns `-self` with canonical zero.
    #[must_use]
    pub const fn negate(self) -> Self {
        Self::new(self.mag, !self.neg)
    }

    /// Checked signed addition `self + rhs`.
    #[inline(never)]
    #[must_use]
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let a = Self::new(self.mag, self.neg);
        let b = Self::new(rhs.mag, rhs.neg);
        if a.neg == b.neg {
            let Some(sum) = a.mag.checked_add(b.mag) else {
                return None;
            };
            Some(Self::new(sum, a.neg))
        } else {
            let ord = a.mag.cmp_u384(b.mag);
            if ord == 0 {
                Some(Self::ZERO)
            } else if ord > 0 {
                let Some(diff) = a.mag.checked_sub(b.mag) else {
                    return None;
                };
                Some(Self::new(diff, a.neg))
            } else {
                let Some(diff) = b.mag.checked_sub(a.mag) else {
                    return None;
                };
                Some(Self::new(diff, b.neg))
            }
        }
    }

    /// Checked signed subtraction `self - rhs`.
    #[must_use]
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        self.checked_add(rhs.negate())
    }

    /// Checked signed multiplication `self * rhs`.
    #[inline(never)]
    #[must_use]
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        let Some(mag) = self.mag.checked_mul(rhs.mag) else {
            return None;
        };
        Some(Self::new(mag, self.neg != rhs.neg))
    }

    /// Checked signed multiplication by `i64`.
    #[must_use]
    pub const fn checked_mul_i64(self, rhs: i64) -> Option<Self> {
        let Some(mag) = self.mag.checked_mul_u64(abs_i64_to_u64(rhs)) else {
            return None;
        };
        Some(Self::new(mag, self.neg != (rhs < 0)))
    }

    /// Canonical residue `self mod m` in `[0, m)` for `m > 0`.
    #[must_use]
    pub const fn rem_mod(self, m: U384) -> U384 {
        let r = U384::reduce_mod(self.mag, m);
        if self.neg && !r.is_zero() {
            match m.checked_sub(r) {
                Some(v) => v,
                None => U384::ZERO,
            }
        } else {
            r
        }
    }

    /// Exact modular product `(self * c) mod m` for `0 <= c < m` and `m > 0`.
    #[must_use]
    pub const fn mul_mod_u384(self, c: U384, m: U384) -> U384 {
        let r = self.rem_mod(m);
        U384::mul_mod(r, c, m)
    }
}

#[cfg(test)]
pub(crate) mod test_util {
    use super::{S256, S384, U256, U384};

    pub(crate) fn parse_u256(s: &str) -> U256 {
        let mut acc = U256::ZERO;
        for b in s.bytes() {
            assert!(b.is_ascii_digit(), "invalid digit in {s}");
            acc = acc
                .checked_mul_u64(10)
                .and_then(|v| v.checked_add(U256::from_u64((b - b'0') as u64)))
                .expect("u256 literal overflow");
        }
        acc
    }

    pub(crate) fn parse_s256(s: &str) -> S256 {
        if let Some(rest) = s.strip_prefix('-') {
            S256::new(parse_u256(rest), true)
        } else {
            S256::new(parse_u256(s), false)
        }
    }

    pub(crate) fn parse_u384(s: &str) -> U384 {
        let mut acc = U384::ZERO;
        for b in s.bytes() {
            assert!(b.is_ascii_digit(), "invalid digit in {s}");
            acc = acc
                .checked_mul_u64(10)
                .and_then(|v| v.checked_add(U384::from_u64((b - b'0') as u64)))
                .expect("u384 literal overflow");
        }
        acc
    }

    pub(crate) fn parse_s384(s: &str) -> S384 {
        if let Some(rest) = s.strip_prefix('-') {
            S384::new(parse_u384(rest), true)
        } else {
            S384::new(parse_u384(s), false)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::test_util::{parse_s256, parse_s384, parse_u256, parse_u384};
    use super::*;

    #[test]
    fn u256_checked_ops_and_peak_256bit_mod_arithmetic() {
        // Exact 5^110 = 77037197775489434122239117703397092741524065928615527809597551822662353515625 (256 bits).
        let q5 = U256::checked_pow_u64(5, 110).expect("5^110 fits in U256");
        let q5_expected = parse_u256(
            "77037197775489434122239117703397092741524065928615527809597551822662353515625",
        );
        assert!(q5.eq_u256(q5_expected));
        // 5^111 overflows U256.
        assert_eq!(U256::checked_pow_u64(5, 111), None);

        // add_mod never overflows even at full 256-bit modulus m = U256::MAX.
        let m_max = U256::MAX;
        let a = m_max.checked_sub(U256::ONE).unwrap();
        let b = m_max.checked_sub(U256::from_u64(2)).unwrap();
        // (m - 1) + (m - 2) == m - 3 (mod m).
        assert!(U256::add_mod(a, b, m_max).eq_u256(m_max.checked_sub(U256::from_u64(3)).unwrap()));

        // mul_mod on 256-bit q5: (q5 - 1) * (q5 - 1) == 1 (mod q5).
        let q5_m1 = q5.checked_sub(U256::ONE).unwrap();
        assert!(U256::mul_mod(q5_m1, q5_m1, q5).eq_u256(U256::ONE));

        // mod_small_u64 exactness: 5^110 % 5 == 0, (5^110 + 3) % 5 == 3, 2^255 % 7 == 1.
        assert_eq!(q5.mod_small_u64(5), 0);
        assert_eq!(
            q5.checked_add(U256::from_u64(3)).unwrap().mod_small_u64(5),
            3
        );
        let p2_255 = U256::checked_pow_u64(2, 255).unwrap();
        assert_eq!(p2_255.mod_small_u64(7), 1);

        // Signed cancellation and canonical zero (including negative-zero normalization).
        let x = parse_s256("-10000000000000000000000000");
        let y = parse_s256("10000000000000000000000000");
        let z = x.checked_add(y).unwrap();
        assert_eq!(z, S256::ZERO);
        assert!(!z.is_neg());
        assert_eq!(S256::new(U256::ZERO, true), S256::ZERO);
        assert!(!S256::new(U256::ZERO, true).is_neg());
    }

    #[test]
    fn u384_checked_ops_and_peak_384bit_mod_arithmetic() {
        // M = 10^30 and M^3 = 10^90 (~299 bits, overflows U256, fits cleanly in U384).
        let m30 = U384::checked_pow_u64(10, 30).expect("10^30 fits in U384");
        let m90 = m30
            .checked_mul(m30)
            .and_then(|v| v.checked_mul(m30))
            .expect("10^90 fits in U384");
        assert!(m90.eq_u384(U384::checked_pow_u64(10, 90).unwrap()));
        assert_eq!(U256::checked_pow_u64(10, 90), None);

        // Peak power of 5: 5^165 fits in U384 (~383.1 bits), 5^166 overflows U384.
        let q5 = U384::checked_pow_u64(5, 165).expect("5^165 fits in U384");
        assert_eq!(U384::checked_pow_u64(5, 166), None);
        assert_eq!(q5.mod_small_u64(5), 0);
        assert_eq!(
            q5.checked_add(U384::from_u64(4)).unwrap().mod_small_u64(5),
            4
        );

        // Peak power of 2: 2^383 fits, 2^384 overflows; 2^383 % 7 == 4 (since 383 = 3*127 + 2).
        let p2_383 = U384::checked_pow_u64(2, 383).expect("2^383 fits in U384");
        assert_eq!(U384::checked_pow_u64(2, 384), None);
        assert_eq!(p2_383.mod_small_u64(7), 4);
        assert_eq!(p2_383.checked_add(p2_383), None);

        // Full 384-bit add_mod and mul_mod without overflow.
        let m_max = U384::MAX;
        let a = m_max.checked_sub(U384::ONE).unwrap();
        let b = m_max.checked_sub(U384::from_u64(2)).unwrap();
        assert!(U384::add_mod(a, b, m_max).eq_u384(m_max.checked_sub(U384::from_u64(3)).unwrap()));
        let q5_m1 = q5.checked_sub(U384::ONE).unwrap();
        assert!(U384::mul_mod(q5_m1, q5_m1, q5).eq_u384(U384::ONE));

        // Carry propagation across all 6 limbs: (2^192 - 1)^2 = 2^384 - 2^193 + 1 < 2^384.
        let half_max = U384([u64::MAX, u64::MAX, u64::MAX, 0, 0, 0]);
        let sq = half_max
            .checked_mul(half_max)
            .expect("(2^192 - 1)^2 fits in U384");
        let expected_sq = U384([1, 0, 0, u64::MAX - 1, u64::MAX, u64::MAX]);
        assert!(sq.eq_u384(expected_sq));
        // (2^192)^2 = 2^384 overflows U384.
        let half_p1 = U384([0, 0, 0, 1, 0, 0]);
        assert_eq!(half_p1.checked_mul(half_p1), None);

        // Signed cancellation, negation, and canonical zero at 10^30 scale.
        let x = parse_s384("-1000000000000000000000000000000");
        let y = parse_s384("1000000000000000000000000000000");
        let z = x.checked_add(y).unwrap();
        assert_eq!(z, S384::ZERO);
        assert!(!z.is_neg());
        assert_eq!(S384::new(U384::ZERO, true), S384::ZERO);
        assert!(!S384::new(U384::ZERO, true).is_neg());
        assert!(parse_u384("1000000000000000000000000000000").eq_u384(m30));
    }
}
