//! Outward-rounded dyadic interval arithmetic (`F44` and wide exact `F88` / signed `I256`)
//! plus exact integer square roots and `U256` limb wrappers backed by [`crate::exact_limbs`].

use super::{ENDPOINT_CAP, FRAC_BITS, ONE_F44, RepairReject, U256};
use crate::exact_limbs::{U512, u256_mul_u64, u256_shl_checked, u256_sub};

/// Outward-rounded dyadic interval `[lo / 2^44, hi / 2^44]` in signed F44 units.
///
/// Private fields guarantee `lo <= hi` and `-ENDPOINT_CAP <= lo <= hi <= ENDPOINT_CAP`
/// on every instance, making inverted or uncapped intervals unrepresentable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    lo: i64,
    hi: i64,
}

impl Interval {
    /// Exact additive identity `[0, 0]`.
    pub const ZERO: Self = Self { lo: 0, hi: 0 };

    /// Exact multiplicative identity `[1, 1]` in F44 (`2^44`).
    pub const ONE: Self = Self {
        lo: ONE_F44,
        hi: ONE_F44,
    };

    /// Construct a validated outward interval `[lo, hi]` in F44 units.
    pub const fn new(lo: i64, hi: i64) -> Option<Self> {
        if lo > hi || lo < -ENDPOINT_CAP || hi > ENDPOINT_CAP {
            None
        } else {
            Some(Self { lo, hi })
        }
    }

    /// Construct an exact point interval `[v, v]` in F44 units.
    pub const fn point(v: i64) -> Option<Self> {
        Self::new(v, v)
    }

    /// Construct an exact dyadic point interval for an integer `k` (`k * 2^44`), if within cap.
    pub const fn from_int(k: i64) -> Option<Self> {
        let Some(scaled) = k.checked_shl(FRAC_BITS) else {
            return None;
        };
        if (scaled >> FRAC_BITS) != k {
            return None;
        }
        Self::point(scaled)
    }

    /// Lower endpoint in F44 units (`lo / 2^44`).
    pub const fn lo(self) -> i64 {
        self.lo
    }

    /// Upper endpoint in F44 units (`hi / 2^44`).
    pub const fn hi(self) -> i64 {
        self.hi
    }

    /// Exact negation `[-hi, -lo]`.
    pub const fn neg(self) -> Self {
        Self {
            lo: -self.hi,
            hi: -self.lo,
        }
    }

    /// Exact outward upper bound on `|x|` for `x in self`, in F44 units (`>= 0`).
    pub const fn abs_upper(self) -> i64 {
        let a = if self.lo < 0 { -self.lo } else { self.lo };
        let b = if self.hi < 0 { -self.hi } else { self.hi };
        if a >= b { a } else { b }
    }

    /// Checked outward interval addition `self + rhs`.
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let Some(lo) = self.lo.checked_add(rhs.lo) else {
            return None;
        };
        let Some(hi) = self.hi.checked_add(rhs.hi) else {
            return None;
        };
        Self::new(lo, hi)
    }

    /// Checked outward interval subtraction `self - rhs`.
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        self.checked_add(rhs.neg())
    }

    /// Outward division by 2: `[floor(lo / 2), ceil(hi / 2)]`.
    pub const fn half(self) -> Self {
        let lo = self.lo >> 1;
        let hi = (self.hi + (self.hi & 1)) >> 1;
        Self { lo, hi }
    }

    /// Checked outward multiplication `self * rhs` in F44 units (`>> 44` rounded outward).
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        let p0 = (self.lo as i128) * (rhs.lo as i128);
        let p1 = (self.lo as i128) * (rhs.hi as i128);
        let p2 = (self.hi as i128) * (rhs.lo as i128);
        let p3 = (self.hi as i128) * (rhs.hi as i128);

        let mut min_p = p0;
        if p1 < min_p {
            min_p = p1;
        }
        if p2 < min_p {
            min_p = p2;
        }
        if p3 < min_p {
            min_p = p3;
        }

        let mut max_p = p0;
        if p1 > max_p {
            max_p = p1;
        }
        if p2 > max_p {
            max_p = p2;
        }
        if p3 > max_p {
            max_p = p3;
        }

        let lo_128 = min_p >> FRAC_BITS;
        let Some(max_biased) = max_p.checked_add((ONE_F44 as i128) - 1) else {
            return None;
        };
        let hi_128 = max_biased >> FRAC_BITS;
        if lo_128 < -(ENDPOINT_CAP as i128) || hi_128 > (ENDPOINT_CAP as i128) {
            return None;
        }
        Self::new(lo_128 as i64, hi_128 as i64)
    }

    /// Checked outward square root enclosing `[sqrt(lo), sqrt(hi)]` in F44 units.
    pub const fn checked_sqrt(self) -> Result<Self, RepairReject> {
        if self.lo < 0 {
            return Err(RepairReject::NegativeSqrt);
        }
        let lo_scaled = (self.lo as u128) << FRAC_BITS;
        let hi_scaled = (self.hi as u128) << FRAC_BITS;
        let lo_r = floor_sqrt_u128(lo_scaled);
        let hi_r = ceil_sqrt_u128(hi_scaled);
        if hi_r > (ENDPOINT_CAP as u64) {
            return Err(RepairReject::Cap);
        }
        let Some(out) = Self::new(lo_r as i64, hi_r as i64) else {
            return Err(RepairReject::Shape);
        };
        Ok(out)
    }

    /// Division-free necessary-and-sufficient check that `1 / x in cand` for every `x in self`.
    ///
    /// - For `0 < a <= b`: `[1/b, 1/a] subset [c, d]` iff `c * b <= 1 <= d * a` (holds for any
    ///   candidate interval `cand`, including enclosures touching or crossing zero).
    /// - For `a <= b < 0`: equivalent via simultaneous negation of `self` and `cand`.
    /// - For `0 in self`: always `false`.
    pub const fn verify_reciprocal(self, cand: Self) -> bool {
        let one_sq = (ONE_F44 as i128) * (ONE_F44 as i128);
        if self.lo > 0 {
            let cb = (cand.lo as i128) * (self.hi as i128);
            let da = (cand.hi as i128) * (self.lo as i128);
            cb <= one_sq && one_sq <= da
        } else if self.hi < 0 {
            let neg_s = self.neg();
            let neg_c = cand.neg();
            let cb = (neg_c.lo as i128) * (neg_s.hi as i128);
            let da = (neg_c.hi as i128) * (neg_s.lo as i128);
            cb <= one_sq && one_sq <= da
        } else {
            false
        }
    }
}

/// Outward-rounded complex dyadic interval `re + i * im` in signed F44 units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComplexInterval {
    /// Real part enclosure.
    pub re: Interval,
    /// Imaginary part enclosure.
    pub im: Interval,
}

impl ComplexInterval {
    /// Complex additive identity `0 + 0i`.
    pub const ZERO: Self = Self {
        re: Interval::ZERO,
        im: Interval::ZERO,
    };

    /// Complex multiplicative identity `1 + 0i`.
    pub const ONE: Self = Self {
        re: Interval::ONE,
        im: Interval::ZERO,
    };

    /// Construct a [`ComplexInterval`] from validated real and imaginary enclosures.
    pub const fn new(re: Interval, im: Interval) -> Self {
        Self { re, im }
    }

    /// Complex conjugate `re - i * im`.
    pub const fn conj(self) -> Self {
        Self {
            re: self.re,
            im: self.im.neg(),
        }
    }

    /// Complex negation `-re - i * im`.
    pub const fn neg(self) -> Self {
        Self {
            re: self.re.neg(),
            im: self.im.neg(),
        }
    }

    /// Checked outward addition `self + rhs`.
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let Some(re) = self.re.checked_add(rhs.re) else {
            return None;
        };
        let Some(im) = self.im.checked_add(rhs.im) else {
            return None;
        };
        Some(Self { re, im })
    }

    /// Checked outward subtraction `self - rhs`.
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let Some(re) = self.re.checked_sub(rhs.re) else {
            return None;
        };
        let Some(im) = self.im.checked_sub(rhs.im) else {
            return None;
        };
        Some(Self { re, im })
    }

    /// Checked outward multiplication `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`,
    /// combining exact F88 products before outward conversion and cap checking.
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        let Some(prod) = WideComplexF88::from_complex_mul(self, rhs) else {
            return None;
        };
        let Some(re) = prod.re.to_interval_f44() else {
            return None;
        };
        let Some(im) = prod.im.to_interval_f44() else {
            return None;
        };
        Some(Self { re, im })
    }

    /// Outward L1 upper bound `|re|_max + |im|_max >= |z|` in F44 units (matching Bloch norms).
    pub const fn abs_l1_upper(self) -> Option<u128> {
        let ar = self.re.abs_upper() as u128;
        let ai = self.im.abs_upper() as u128;
        ar.checked_add(ai)
    }

    /// Checked outward squared modulus `|re|^2 + |im|^2` in F44 units,
    /// summing exact nonnegative F88 squares before outward conversion and cap checking.
    pub const fn checked_abs_sq(self) -> Option<Interval> {
        let r2 = WideF88Interval::from_f44_sq(self.re);
        let i2 = WideF88Interval::from_f44_sq(self.im);
        let Some(sum) = r2.checked_add(i2) else {
            return None;
        };
        sum.to_interval_f44()
    }
}

/// Exact integer floor square root `floor(sqrt(x))` across the entire `u128` range (`0..=u128::MAX`),
/// using bit-by-bit restoring binary search with zero 128-bit division.
pub const fn floor_sqrt_u128(x: u128) -> u64 {
    let mut root = 0_u64;
    let mut bit = 64_u32;
    while bit > 0 {
        bit -= 1;
        let cand = root | (1_u64 << bit);
        let sq = (cand as u128) * (cand as u128);
        if sq <= x {
            root = cand;
        }
    }
    root
}

/// Exact integer ceiling square root `ceil(sqrt(x))` for `x <= (u64::MAX)^2`,
/// returning `None` only when `ceil(sqrt(x)) == 2^64` (i.e. `x > (u64::MAX)^2`).
pub const fn ceil_sqrt_u128_checked(x: u128) -> Option<u64> {
    let fl = floor_sqrt_u128(x);
    let sq = (fl as u128) * (fl as u128);
    if sq == x { Some(fl) } else { fl.checked_add(1) }
}

/// Exact ceiling square root for values guaranteed `<= (2^63)^2 = 2^126` (never overflows `u64`).
const fn ceil_sqrt_u128(x: u128) -> u64 {
    let fl = floor_sqrt_u128(x);
    let sq = (fl as u128) * (fl as u128);
    if sq == x { fl } else { fl + 1 }
}

/// Construct a [`U256`] from a `u128`.
pub const fn u256_from_u128(v: u128) -> U256 {
    crate::exact_limbs::u256_from_u128(v)
}

/// Compare `a <= b` in exact unsigned 256-bit arithmetic.
pub const fn u256_le(a: U256, b: U256) -> bool {
    crate::exact_limbs::u256_le(a, b)
}

/// Checked addition `a + b` in [`U256`].
pub const fn u256_add(a: U256, b: U256) -> Option<U256> {
    crate::exact_limbs::u256_add(a, b)
}

/// Checked multiplication `a * b` in [`U256`].
pub const fn u256_mul(a: U256, b: U256) -> Option<U256> {
    crate::exact_limbs::u256_mul(a, b)
}

/// Multiply two unsigned F44 quantities (`a / 2^44`, `b / 2^44`) rounded UP in F44 (`ceil(a*b / 2^44)`).
pub(super) const fn mul_f44_up(a: u128, b: u128) -> Option<u128> {
    let Some(prod) = a.checked_mul(b) else {
        return None;
    };
    let Some(biased) = prod.checked_add((ONE_F44 as u128) - 1) else {
        return None;
    };
    Some(biased >> FRAC_BITS)
}

/// Exact ceiling of `v / 2^264` as `u128`, returning `None` if the quotient overflows `u128`.
pub(super) const fn u512_shr_264_ceil_u128(v: U512) -> Option<u128> {
    let has_rem = v[0] != 0 || v[1] != 0 || v[2] != 0 || v[3] != 0 || (v[4] & 0xff) != 0;
    let q0 = (v[4] >> 8) | (v[5] << 56);
    let q1 = (v[5] >> 8) | (v[6] << 56);
    let q2 = (v[6] >> 8) | (v[7] << 56);
    let q3 = v[7] >> 8;
    if q2 != 0 || q3 != 0 {
        return None;
    }
    let q_floor = (q0 as u128) | ((q1 as u128) << 64);
    if has_rem {
        q_floor.checked_add(1)
    } else {
        Some(q_floor)
    }
}

/// Exact signed 256-bit integer (`neg` is always `false` when `mag` is zero), used to evaluate
/// dense Woodbury solve residuals and coarse defects in exact F176 (`2^-176`) units without any
/// intermediate rounding or cap truncation.
#[derive(Clone, Copy)]
pub(super) struct I256 {
    pub(super) neg: bool,
    pub(super) mag: U256,
}

impl I256 {
    pub(super) const ZERO: Self = Self {
        neg: false,
        mag: [0; 4],
    };

    pub(super) const fn is_zero(self) -> bool {
        self.mag[0] == 0 && self.mag[1] == 0 && self.mag[2] == 0 && self.mag[3] == 0
    }

    pub(super) const fn from_i128(v: i128) -> Self {
        Self {
            neg: v < 0,
            mag: u256_from_u128(v.unsigned_abs()),
        }
    }

    pub(super) const fn from_i128_shl(v: i128, shift_bits: u32) -> Option<Self> {
        let Some(mag) = u256_shl_checked(u256_from_u128(v.unsigned_abs()), shift_bits) else {
            return None;
        };
        let is_zero = mag[0] == 0 && mag[1] == 0 && mag[2] == 0 && mag[3] == 0;
        Some(Self {
            neg: if is_zero { false } else { v < 0 },
            mag,
        })
    }

    pub(super) const fn mul_i64(self, rhs: i64) -> Option<Self> {
        if rhs == 0 || self.is_zero() {
            return Some(Self::ZERO);
        }
        let Some(mag) = u256_mul_u64(self.mag, rhs.unsigned_abs()) else {
            return None;
        };
        Some(Self {
            neg: self.neg ^ (rhs < 0),
            mag,
        })
    }

    pub(super) const fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.neg == rhs.neg {
            let Some(mag) = u256_add(self.mag, rhs.mag) else {
                return None;
            };
            let is_zero = mag[0] == 0 && mag[1] == 0 && mag[2] == 0 && mag[3] == 0;
            return Some(Self {
                neg: if is_zero { false } else { self.neg },
                mag,
            });
        }
        if u256_le(rhs.mag, self.mag) {
            let Some(mag) = u256_sub(self.mag, rhs.mag) else {
                return None;
            };
            let is_zero = mag[0] == 0 && mag[1] == 0 && mag[2] == 0 && mag[3] == 0;
            Some(Self {
                neg: if is_zero { false } else { self.neg },
                mag,
            })
        } else {
            let Some(mag) = u256_sub(rhs.mag, self.mag) else {
                return None;
            };
            let is_zero = mag[0] == 0 && mag[1] == 0 && mag[2] == 0 && mag[3] == 0;
            Some(Self {
                neg: if is_zero { false } else { rhs.neg },
                mag,
            })
        }
    }

    pub(super) const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let neg_rhs = if rhs.is_zero() {
            Self::ZERO
        } else {
            Self {
                neg: !rhs.neg,
                mag: rhs.mag,
            }
        };
        self.checked_add(neg_rhs)
    }
}

/// Internal exact F88 (`2^-88` units) `i128` interval for cap-free complex dot products.
#[derive(Clone, Copy)]
pub(super) struct WideF88Interval {
    lo: i128,
    hi: i128,
}

impl WideF88Interval {
    pub(super) const ZERO: Self = Self { lo: 0, hi: 0 };
    pub(super) const ONE: Self = Self {
        lo: 1_i128 << (2 * FRAC_BITS),
        hi: 1_i128 << (2 * FRAC_BITS),
    };

    pub(super) const fn from_f44_mul(a: Interval, b: Interval) -> Self {
        let p1 = (a.lo as i128) * (b.lo as i128);
        let p2 = (a.lo as i128) * (b.hi as i128);
        let p3 = (a.hi as i128) * (b.lo as i128);
        let p4 = (a.hi as i128) * (b.hi as i128);
        let lo12 = if p1 <= p2 { p1 } else { p2 };
        let lo34 = if p3 <= p4 { p3 } else { p4 };
        let hi12 = if p1 >= p2 { p1 } else { p2 };
        let hi34 = if p3 >= p4 { p3 } else { p4 };
        Self {
            lo: if lo12 <= lo34 { lo12 } else { lo34 },
            hi: if hi12 >= hi34 { hi12 } else { hi34 },
        }
    }

    pub(super) const fn from_f44_sq(a: Interval) -> Self {
        let lo_sq = (a.lo as i128) * (a.lo as i128);
        let hi_sq = (a.hi as i128) * (a.hi as i128);
        let hi = if lo_sq >= hi_sq { lo_sq } else { hi_sq };
        let lo = if a.lo <= 0 && a.hi >= 0 {
            0
        } else if lo_sq <= hi_sq {
            lo_sq
        } else {
            hi_sq
        };
        Self { lo, hi }
    }

    pub(super) const fn to_interval_f44(self) -> Option<Interval> {
        let lo_128 = self.lo >> FRAC_BITS;
        let Some(hi_biased) = self.hi.checked_add((ONE_F44 as i128) - 1) else {
            return None;
        };
        let hi_128 = hi_biased >> FRAC_BITS;
        if lo_128 < -(ENDPOINT_CAP as i128) || hi_128 > (ENDPOINT_CAP as i128) {
            return None;
        }
        Interval::new(lo_128 as i64, hi_128 as i64)
    }

    pub(super) const fn checked_add(self, rhs: Self) -> Option<Self> {
        let Some(lo) = self.lo.checked_add(rhs.lo) else {
            return None;
        };
        let Some(hi) = self.hi.checked_add(rhs.hi) else {
            return None;
        };
        Some(Self { lo, hi })
    }

    pub(super) const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let Some(lo) = self.lo.checked_sub(rhs.hi) else {
            return None;
        };
        let Some(hi) = self.hi.checked_sub(rhs.lo) else {
            return None;
        };
        Some(Self { lo, hi })
    }

    pub(super) const fn abs_upper_u128(self) -> u128 {
        let a = self.lo.unsigned_abs();
        let b = self.hi.unsigned_abs();
        if a >= b { a } else { b }
    }
}

/// Internal exact F88 complex interval for `I - P B` accumulation in Bloch verification.
#[derive(Clone, Copy)]
pub(super) struct WideComplexF88 {
    pub(super) re: WideF88Interval,
    pub(super) im: WideF88Interval,
}

impl WideComplexF88 {
    pub(super) const ZERO: Self = Self {
        re: WideF88Interval::ZERO,
        im: WideF88Interval::ZERO,
    };
    pub(super) const ONE: Self = Self {
        re: WideF88Interval::ONE,
        im: WideF88Interval::ZERO,
    };

    pub(super) const fn from_complex_mul(a: ComplexInterval, b: ComplexInterval) -> Option<Self> {
        let rr = WideF88Interval::from_f44_mul(a.re, b.re);
        let ii = WideF88Interval::from_f44_mul(a.im, b.im);
        let ri = WideF88Interval::from_f44_mul(a.re, b.im);
        let ir = WideF88Interval::from_f44_mul(a.im, b.re);
        let Some(re) = rr.checked_sub(ii) else {
            return None;
        };
        let Some(im) = ri.checked_add(ir) else {
            return None;
        };
        Some(Self { re, im })
    }

    pub(super) const fn checked_add(self, rhs: Self) -> Option<Self> {
        let Some(re) = self.re.checked_add(rhs.re) else {
            return None;
        };
        let Some(im) = self.im.checked_add(rhs.im) else {
            return None;
        };
        Some(Self { re, im })
    }

    pub(super) const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let Some(re) = self.re.checked_sub(rhs.re) else {
            return None;
        };
        let Some(im) = self.im.checked_sub(rhs.im) else {
            return None;
        };
        Some(Self { re, im })
    }

    /// Exact F88 (`2^-88` units) upper bound on `|re| + |im|` (which upper-bounds `|z|_2`).
    pub(super) const fn abs_l1_upper_f88(self) -> Option<U256> {
        u256_add(
            u256_from_u128(self.re.abs_upper_u128()),
            u256_from_u128(self.im.abs_upper_u128()),
        )
    }
}
