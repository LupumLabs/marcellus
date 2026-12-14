//! Sealed signed-interval quotient enclosure and cancellation-free close-input Biermann weight kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::{MAX_QUOTIENT_SCALE_BITS, WallCertReject};
use crate::exact_limbs::{U512, u256_is_zero, u256_le, u256_mul_wide, u256_shl_to_u512, u512_le};
use crate::outward_log::kernel::U256;

/// Canonical sign-magnitude 512-bit integer (zero always has `neg == false`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SignedI512 {
    neg: bool,
    mag: U512,
}

impl SignedI512 {
    const fn new(neg: bool, mag: U512) -> Self {
        let is_zero = mag[0] == 0
            && mag[1] == 0
            && mag[2] == 0
            && mag[3] == 0
            && mag[4] == 0
            && mag[5] == 0
            && mag[6] == 0
            && mag[7] == 0;
        Self {
            neg: neg && !is_zero,
            mag,
        }
    }

    const fn le(self, rhs: Self) -> bool {
        if self.neg && !rhs.neg {
            true
        } else if !self.neg && rhs.neg {
            false
        } else if !self.neg {
            u512_le(self.mag, rhs.mag)
        } else {
            u512_le(rhs.mag, self.mag)
        }
    }

    const fn min(self, rhs: Self) -> Self {
        if self.le(rhs) { self } else { rhs }
    }

    const fn max(self, rhs: Self) -> Self {
        if self.le(rhs) { rhs } else { self }
    }
}

/// Canonical sign-magnitude 256-bit integer matching H5 (`-0` canonicalized to `+0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedI256 {
    neg: bool,
    mag: U256,
}

impl SignedI256 {
    /// Construct a canonical signed 256-bit integer (zero is always nonnegative).
    pub const fn new(neg: bool, mag: U256) -> Self {
        Self {
            neg: neg && !u256_is_zero(mag),
            mag,
        }
    }

    /// Construct from a signed `i64`.
    pub const fn from_i64(v: i64) -> Self {
        Self::new(v < 0, [v.unsigned_abs(), 0, 0, 0])
    }

    /// Return `true` iff this value is strictly negative (`< 0`).
    pub const fn is_negative(self) -> bool {
        self.neg
    }

    /// Return `true` iff this value is strictly positive (`> 0`).
    pub const fn is_strictly_positive(self) -> bool {
        !self.neg && !u256_is_zero(self.mag)
    }

    /// Unsigned 256-bit magnitude limbs (little-endian).
    pub const fn magnitude(self) -> U256 {
        self.mag
    }

    /// Exact `self <= rhs`.
    pub const fn le(self, rhs: Self) -> bool {
        if self.neg && !rhs.neg {
            true
        } else if !self.neg && rhs.neg {
            false
        } else if !self.neg {
            u256_le(self.mag, rhs.mag)
        } else {
            u256_le(rhs.mag, self.mag)
        }
    }
}

/// Sealed closed interval `[lo, hi]` over [`SignedI256`], enforcing `lo <= hi` at construction
/// (permanently preventing `tier1_mirror.cpp:83`'s inverted-denominator soundness bug).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DyadicIv {
    lo: SignedI256,
    hi: SignedI256,
}

impl DyadicIv {
    /// Construct a validated closed interval `[lo, hi]`, failing closed with
    /// [`WallCertReject::Domain`] whenever `lo > hi`.
    pub const fn new(lo: SignedI256, hi: SignedI256) -> Result<Self, WallCertReject> {
        if lo.le(hi) {
            Ok(Self { lo, hi })
        } else {
            Err(WallCertReject::Domain)
        }
    }

    /// Lower endpoint `lo <= hi`.
    pub const fn lo(self) -> SignedI256 {
        self.lo
    }

    /// Upper endpoint `hi >= lo`.
    pub const fn hi(self) -> SignedI256 {
        self.hi
    }
}

/// Verify the division-free signed-interval quotient enclosure
/// `claim` encloses `2^scale_bits * (x / d)` for every `x in num` and `d in den` in exact
/// `SignedI512` (zero divisions, never overflows for `scale_bits <= MAX_QUOTIENT_SCALE_BITS`),
/// matching Lean `division_free_interval_quotient_sound_and_inverted_counterexample`.
///
/// Requires strictly positive denominator (`den.lo > 0`, with `den.lo <= den.hi` enforced by
/// [`DyadicIv::new`], closing `tier1_mirror.cpp:83`'s inverted-denominator bug).
pub const fn verify_interval_quotient_enclosure(
    num: DyadicIv,
    den: DyadicIv,
    claim: DyadicIv,
    scale_bits: u32,
) -> Result<(), WallCertReject> {
    if scale_bits > MAX_QUOTIENT_SCALE_BITS {
        return Err(WallCertReject::Domain);
    }
    if !den.lo.is_strictly_positive() {
        return Err(WallCertReject::Domain);
    }
    let Some(x_lo_mag) = u256_shl_to_u512(num.lo.mag, scale_bits) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(x_hi_mag) = u256_shl_to_u512(num.hi.mag, scale_bits) else {
        return Err(WallCertReject::Overflow);
    };
    let x_lo = SignedI512::new(num.lo.neg, x_lo_mag);
    let x_hi = SignedI512::new(num.hi.neg, x_hi_mag);

    let l_d0 = SignedI512::new(
        claim.lo.neg != den.lo.neg,
        u256_mul_wide(claim.lo.mag, den.lo.mag),
    );
    let l_d1 = SignedI512::new(
        claim.lo.neg != den.hi.neg,
        u256_mul_wide(claim.lo.mag, den.hi.mag),
    );
    let u_d0 = SignedI512::new(
        claim.hi.neg != den.lo.neg,
        u256_mul_wide(claim.hi.mag, den.lo.mag),
    );
    let u_d1 = SignedI512::new(
        claim.hi.neg != den.hi.neg,
        u256_mul_wide(claim.hi.mag, den.hi.mag),
    );

    let upper_lower = l_d0.max(l_d1);
    let lower_upper = u_d0.min(u_d1);
    if upper_lower.le(x_lo) && x_hi.le(lower_upper) {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// Outward-rounded Q64 signed interval `[lo_q64, hi_q64]` enclosing `(A(a, b) - L(a, b)) / (b - a)`
/// (in exact units of `2^-64`), where `A = (a + b) / 2` and `L = (b - a) / (ln b - ln a)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CloseBiermannWeightQ64 {
    /// Outward lower bound `lo_q64 / 2^64 <= (A - L) / (b - a)`.
    pub lo_q64: i128,
    /// Outward upper bound `(A - L) / (b - a) <= hi_q64 / 2^64`.
    pub hi_q64: i128,
}

/// Outward Q64 enclosure of a strictly sub-unit nonnegative rational `num / den`
/// (`0 <= num < den < 2^127`, keeping doubled remainders inside `u128`) using binary restoring
/// shift-subtract (zero 128-bit division intrinsics, 64 iterations).
const fn ratio_q64_unit_outward(num: u128, den: u128) -> (u128, u128) {
    // Computes exact floor(num * 2^64 / den) and ceil(num * 2^64 / den) for 0 <= num < den < 2^127.
    let mut rem = num;
    let mut q = 0_u128;
    let mut bit = 0_u32;
    while bit < 64 {
        rem <<= 1;
        q <<= 1;
        if rem >= den {
            rem -= den;
            q |= 1;
        }
        bit += 1;
    }
    if rem == 0 { (q, q) } else { (q, q + 1) }
}

/// Exact division-free `floor(x / d)` and `ceil(x / d)` for small odd `d in {1, 3, ..., 21}`
/// and `0 <= x < 2^64` (uses 64-bit hardware division only, zero 128-bit division intrinsics).
const fn div_small_u64_outward(x: u64, d: u64) -> (u64, u64) {
    let q = x / d;
    let r = x % d;
    if r == 0 { (q, q) } else { (q, q + 1) }
}

/// Outward Q64 product `[lo, hi]` of two nonnegative Q64 intervals `[a_lo, a_hi]`, `[b_lo, b_hi]`
/// (`<= 2^64`, so `a * b < 2^128` and shifting by 64 is exact).
const fn mul_q64_nonneg_outward(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> (u64, u64) {
    let p_lo = (a_lo as u128) * (b_lo as u128);
    let p_hi = (a_hi as u128) * (b_hi as u128);
    let lo = (p_lo >> 64) as u64;
    let hi_floor = (p_hi >> 64) as u64;
    let hi = if (p_hi & (u64::MAX as u128)) == 0 {
        hi_floor
    } else {
        hi_floor + 1
    };
    (lo, hi)
}

/// Compute the cancellation-free Q64 outward enclosure of the close-input Biermann weight
/// `(A(a, b) - L(a, b)) / (b - a)` for positive temperatures `a, b > 0` in the close regime
/// `|z| = |b - a| / (b + a) <= 1 / 8`, matching Lean `close_biermann_series_exact_identity_and_bounds`:
/// - Returns exact `[0, 0]` when `a == b`;
/// - For `a != b` with `8 * |b - a| <= a + b`, evaluates the positive 10-term series ratio
///   `(|z| / 2) * (sum_{j=0}^9 t^j / (2j + 3) + R_{10,3}) / (sum_{j=0}^9 t^j / (2j + 1) + R_{10,1})`
///   (`t = z^2 <= 1/64`, positive tail `0 <= R_{10,d} <= t^10 / ((20 + d) * (1 - t)) < 2^-64`),
///   then restores the sign of `b - a`.
/// - Zero floats, zero 128-bit division intrinsics, zero catastrophic cancellation down to `|b - a| = 1`.
pub const fn enclose_close_biermann_weight(
    a: u64,
    b: u64,
) -> Result<CloseBiermannWeightQ64, WallCertReject> {
    if a == 0 || b == 0 {
        return Err(WallCertReject::Domain);
    }
    if a == b {
        return Ok(CloseBiermannWeightQ64 {
            lo_q64: 0,
            hi_q64: 0,
        });
    }
    let neg = b < a;
    let diff = if neg { a - b } else { b - a } as u128;
    let sum = (a as u128) + (b as u128);
    if diff * 8 > sum {
        return Err(WallCertReject::OutOfCloseRegime);
    }

    // |z| = diff / sum in (0, 1/8], so z_hi <= 2^61 < u64::MAX.
    let (z_lo_128, z_hi_128) = ratio_q64_unit_outward(diff, sum);
    let z_lo = z_lo_128 as u64;
    let z_hi = z_hi_128 as u64;

    // t = z^2 in [0, 1/64].
    let (t_lo, t_hi) = mul_q64_nonneg_outward(z_lo, z_hi, z_lo, z_hi);

    // Accumulate 10 positive terms j = 0..10 so even at |z| = 1/8 (t = 1/64), t^10 <= 2^-60
    // gives full Q64 accuracy (<= 2 ULP tail):
    //   num_sum = sum_{j=0}^9 t^j / (2j + 3)   in [1/3, 0.34]
    //   den_sum = sum_{j=0}^9 t^j / (2j + 1)   in [1, 1.006]
    let mut pow_lo = 1_u64 << 63; // track 1/2 * t^j in Q64 so j = 0 fits in u64 without overflow!
    let mut pow_hi = 1_u64 << 63;
    let mut num_lo = 0_u128;
    let mut num_hi = 0_u128;
    let mut den_lo = 0_u128;
    let mut den_hi = 0_u128;
    let mut j = 0_u64;
    while j < 10 {
        let d_num = 2 * j + 3;
        let d_den = 2 * j + 1;
        let (nl, _) = div_small_u64_outward(pow_lo, d_num);
        let (_, nh2) = div_small_u64_outward(pow_hi, d_num);
        num_lo += (nl as u128) << 1;
        num_hi += (nh2 as u128) << 1;

        let (dl, _) = div_small_u64_outward(pow_lo, d_den);
        let (_, dh) = div_small_u64_outward(pow_hi, d_den);
        den_lo += (dl as u128) << 1;
        den_hi += (dh as u128) << 1;

        let (next_lo, next_hi) = mul_q64_nonneg_outward(pow_lo, pow_hi, t_lo, t_hi);
        pow_lo = next_lo;
        pow_hi = next_hi;
        j += 1;
    }
    // Now pow_hi upper-bounds (1/2) * t^10 in Q64 (<= 2^4 + 16 since t <= 1/64).
    // Since 23 * 63/64 = 22.640625 > 22 and 21 * 63/64 = 20.671875 > 20:
    //   R_{10, 3} <= t^10 / (23 * (1 - t)) < (2 * pow_hi) / 22 + 1,
    //   R_{10, 1} <= t^10 / (21 * (1 - t)) < (2 * pow_hi) / 20 + 1.
    let r_num_tight = ((pow_hi * 2) / 22) as u128 + 1;
    let r_den_tight = ((pow_hi * 2) / 20) as u128 + 1;
    num_hi += r_num_tight;
    den_hi += r_den_tight;

    // Ratio q = num / den in (0, 1/2), since num_hi < den_lo.
    let (q_lo, _) = ratio_q64_unit_outward(num_lo, den_hi);
    let (_, q_hi) = ratio_q64_unit_outward(num_hi, den_lo);

    // Multiply by |z| / 2:
    //   mag_lo = floor((z_lo * q_lo) / 2^65), mag_hi = ceil((z_hi * q_hi) / 2^65).
    let p_lo = (z_lo as u128) * q_lo;
    let p_hi = (z_hi as u128) * q_hi;
    let mag_lo = (p_lo >> 65) as i128;
    let mask65 = (1_u128 << 65) - 1;
    let mag_hi = ((p_hi >> 65) + if (p_hi & mask65) == 0 { 0 } else { 1 }) as i128;

    if neg {
        Ok(CloseBiermannWeightQ64 {
            lo_q64: -mag_hi,
            hi_q64: -mag_lo,
        })
    } else {
        Ok(CloseBiermannWeightQ64 {
            lo_q64: mag_lo,
            hi_q64: mag_hi,
        })
    }
}
