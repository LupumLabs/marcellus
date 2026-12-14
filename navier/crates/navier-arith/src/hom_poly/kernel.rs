//! Pure `no_std` fixed-width homogeneous-Bernstein, outward-dyadic price,
//! de Casteljau subdivision, and dual-price LP verification kernels.
//!
//! All types and functions are written in the Charon/Aeneas extractable dialect:
//! fixed arrays, explicit `while` loops without early returns, checked arithmetic,
//! no heap allocation, and typed refusal rather than silent overflow collapse.

// Explicit `match` avoids `core::ops::Try::branch` external stubs in Aeneas extraction.
#![allow(clippy::question_mark)]

/// Maximum polynomial degree supported by the fixed-width homogeneous kernel.
pub const HOM_MAX_DEGREE: usize = 32;

/// Number of coefficient slots in a [`HomPoly`] (`HOM_MAX_DEGREE + 1`).
pub const HOM_COEFF_SLOTS: usize = HOM_MAX_DEGREE + 1;

/// Degree of the cubic-squared Navier-Stokes residual polynomial (`6 + 6 = 12`).
pub const DEG12: usize = 12;

/// Number of control slots in a degree-12 Bernstein polynomial (`13`).
pub const DEG12_SLOTS: usize = DEG12 + 1;

/// Signed 256-bit magnitude integer (`negative` is always `false` when all limbs are zero).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct I256 {
    /// Sign flag (`false` for non-negative values including zero).
    pub negative: bool,
    /// Little-endian base-`2^64` magnitude limbs.
    pub limbs: [u64; 4],
}

/// Unsigned 512-bit integer in little-endian base-`2^64` limbs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct U512 {
    /// Little-endian base-`2^64` limbs.
    pub limbs: [u64; 8],
}

/// Internal 5-limb (320-bit) signed-magnitude accumulator preventing order-dependent
/// false overflow during homogeneous polynomial convolution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct I320 {
    negative: bool,
    limbs: [u64; 5],
}

/// Typed outcome separating mathematical falsification from width/input refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HomStatus {
    /// Verification succeeded.
    Ok,
    /// Degree exceeded [`HOM_MAX_DEGREE`] or trailing slots were non-zero.
    InvalidDegree,
    /// Non-canonical signed zero (`negative == true` with zero magnitude).
    InvalidWord,
    /// Scale, denominator, shift, or matrix shape/row-count/inactive-column bound was
    /// zero, negative, or out of range.
    InvalidScale,
    /// Exact integer operation exceeded fixed limb width.
    WidthLimit,
    /// Sign condition (non-negative or strictly positive) failed.
    SignFailed,
    /// Polynomial equality check found a differing coefficient after elevation.
    EqualityFailed,
    /// Outward dyadic enclosure or dual-price inequality failed.
    BracketFailed,
}

/// Homogeneous Bernstein polynomial `h_m(a)(u) = sum_{k=0}^m a_k u^k (1 - u)^(m - k)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HomPoly {
    /// Degree `m <= HOM_MAX_DEGREE`.
    pub degree: usize,
    /// Coefficient array (`coeffs[k]` must be canonical zero for `k > degree`).
    pub coeffs: [I256; HOM_COEFF_SLOTS],
}

/// Result of a checked polynomial operation returning a [`HomPoly`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HomPolyResult {
    /// Typed status (`HomStatus::Ok` when `poly` is valid).
    pub status: HomStatus,
    /// Output polynomial (zero polynomial on non-`Ok` status).
    pub poly: HomPoly,
}

/// Result of a checked degree-12 de Casteljau bisection (`2^12 * p(u/2)` and `2^12 * p((1+u)/2)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Deg12HalvesResult {
    /// Typed status (`HomStatus::Ok` when `left` and `right` are valid).
    pub status: HomStatus,
    /// Left half controls scaled by `2^12`.
    pub left: [I256; DEG12_SLOTS],
    /// Right half controls scaled by `2^12`.
    pub right: [I256; DEG12_SLOTS],
}

/// Canonical zero [`I256`].
pub const I256_ZERO: I256 = I256 {
    negative: false,
    limbs: [0, 0, 0, 0],
};

/// Canonical zero [`U512`].
pub const U512_ZERO: U512 = U512 {
    limbs: [0, 0, 0, 0, 0, 0, 0, 0],
};

/// Canonical zero [`HomPoly`].
pub const HOM_POLY_ZERO: HomPoly = HomPoly {
    degree: 0,
    coeffs: [I256_ZERO; HOM_COEFF_SLOTS],
};

/// Construct a canonical [`I256`] from a signed 64-bit integer.
pub fn i256_from_i64(v: i64) -> I256 {
    if v < 0 {
        let mag = 0u64.wrapping_sub(v as u64);
        I256 {
            negative: true,
            limbs: [mag, 0, 0, 0],
        }
    } else {
        I256 {
            negative: false,
            limbs: [v as u64, 0, 0, 0],
        }
    }
}

/// Construct a canonical [`I256`] from a signed 128-bit integer.
pub fn i256_from_i128(v: i128) -> I256 {
    if v < 0 {
        let mag = 0u128.wrapping_sub(v as u128);
        I256 {
            negative: true,
            limbs: [mag as u64, (mag >> 64) as u64, 0, 0],
        }
    } else {
        let mag = v as u128;
        I256 {
            negative: false,
            limbs: [mag as u64, (mag >> 64) as u64, 0, 0],
        }
    }
}

/// Construct an unsigned 512-bit integer from a `u64`.
pub fn u512_from_u64(v: u64) -> U512 {
    U512 {
        limbs: [v, 0, 0, 0, 0, 0, 0, 0],
    }
}

/// Return `true` if all four magnitude limbs of `a` are zero.
pub fn i256_mag_is_zero(a: I256) -> bool {
    a.limbs[0] == 0 && a.limbs[1] == 0 && a.limbs[2] == 0 && a.limbs[3] == 0
}

/// Return `true` if `a` is canonical (never `-0`).
pub fn i256_is_canonical(a: I256) -> bool {
    !a.negative || !i256_mag_is_zero(a)
}

/// Return `true` if all eight limbs of `a` are zero.
pub fn u512_is_zero(a: U512) -> bool {
    let mut zero = true;
    let mut i = 0usize;
    while i < 8 {
        if a.limbs[i] != 0 {
            zero = false;
        }
        i += 1;
    }
    zero
}

/// Negate a canonical [`I256`], keeping zero non-negative.
pub fn i256_neg(a: I256) -> I256 {
    if i256_mag_is_zero(a) {
        I256_ZERO
    } else {
        I256 {
            negative: !a.negative,
            limbs: a.limbs,
        }
    }
}

fn cmp_mag4(a: [u64; 4], b: [u64; 4]) -> i8 {
    let mut ord = 0i8;
    let mut idx = 4usize;
    while idx > 0 {
        idx -= 1;
        if ord == 0 {
            if a[idx] < b[idx] {
                ord = -1;
            } else if a[idx] > b[idx] {
                ord = 1;
            }
        }
    }
    ord
}

fn cmp_mag5(a: [u64; 5], b: [u64; 5]) -> i8 {
    let mut ord = 0i8;
    let mut idx = 5usize;
    while idx > 0 {
        idx -= 1;
        if ord == 0 {
            if a[idx] < b[idx] {
                ord = -1;
            } else if a[idx] > b[idx] {
                ord = 1;
            }
        }
    }
    ord
}

/// Compare two [`U512`] values: `-1` if `a < b`, `0` if `a == b`, `1` if `a > b`.
pub fn u512_cmp(a: U512, b: U512) -> i8 {
    let mut ord = 0i8;
    let mut idx = 8usize;
    while idx > 0 {
        idx -= 1;
        if ord == 0 {
            if a.limbs[idx] < b.limbs[idx] {
                ord = -1;
            } else if a.limbs[idx] > b.limbs[idx] {
                ord = 1;
            }
        }
    }
    ord
}

fn add_mag4(a: [u64; 4], b: [u64; 4]) -> Option<[u64; 4]> {
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    let mut i = 0usize;
    while i < 4 {
        let sum = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

fn sub_mag4_ge(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let mut out = [0u64; 4];
    let mut borrow = 0u128;
    let mut i = 0usize;
    while i < 4 {
        let ai = a[i] as u128;
        let bi = (b[i] as u128) + borrow;
        if ai >= bi {
            out[i] = (ai - bi) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + ai - bi) as u64;
            borrow = 1;
        }
        i += 1;
    }
    out
}

fn add_mag5(a: [u64; 5], b: [u64; 5]) -> Option<[u64; 5]> {
    let mut out = [0u64; 5];
    let mut carry = 0u128;
    let mut i = 0usize;
    while i < 5 {
        let sum = (a[i] as u128) + (b[i] as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

fn sub_mag5_ge(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
    let mut out = [0u64; 5];
    let mut borrow = 0u128;
    let mut i = 0usize;
    while i < 5 {
        let ai = a[i] as u128;
        let bi = (b[i] as u128) + borrow;
        if ai >= bi {
            out[i] = (ai - bi) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + ai - bi) as u64;
            borrow = 1;
        }
        i += 1;
    }
    out
}

/// Checked addition of two canonical [`I256`] values.
pub fn i256_add(a: I256, b: I256) -> Option<I256> {
    if !i256_is_canonical(a) || !i256_is_canonical(b) {
        return None;
    }
    if a.negative == b.negative {
        match add_mag4(a.limbs, b.limbs) {
            Some(limbs) => {
                let res = I256 {
                    negative: a.negative,
                    limbs,
                };
                if i256_mag_is_zero(res) {
                    Some(I256_ZERO)
                } else {
                    Some(res)
                }
            }
            None => None,
        }
    } else {
        let ord = cmp_mag4(a.limbs, b.limbs);
        if ord == 0 {
            Some(I256_ZERO)
        } else if ord > 0 {
            Some(I256 {
                negative: a.negative,
                limbs: sub_mag4_ge(a.limbs, b.limbs),
            })
        } else {
            Some(I256 {
                negative: b.negative,
                limbs: sub_mag4_ge(b.limbs, a.limbs),
            })
        }
    }
}

/// Checked subtraction `a - b` of two canonical [`I256`] values.
pub fn i256_sub(a: I256, b: I256) -> Option<I256> {
    if !i256_is_canonical(b) {
        return None;
    }
    i256_add(a, i256_neg(b))
}

/// Checked multiplication of two canonical [`I256`] values.
pub fn i256_mul(a: I256, b: I256) -> Option<I256> {
    if !i256_is_canonical(a) || !i256_is_canonical(b) {
        return None;
    }
    if i256_mag_is_zero(a) || i256_mag_is_zero(b) {
        return Some(I256_ZERO);
    }
    let prod = mul_mag4_full(a.limbs, b.limbs);
    if prod[4] != 0 || prod[5] != 0 || prod[6] != 0 || prod[7] != 0 {
        return None;
    }
    Some(I256 {
        negative: a.negative != b.negative,
        limbs: [prod[0], prod[1], prod[2], prod[3]],
    })
}

/// Checked multiplication of a canonical [`I256`] by an unsigned `u64`.
pub fn i256_mul_u64(a: I256, k: u64) -> Option<I256> {
    if !i256_is_canonical(a) {
        return None;
    }
    if k == 0 || i256_mag_is_zero(a) {
        return Some(I256_ZERO);
    }
    let mut out = [0u64; 4];
    let mut carry = 0u128;
    let mut i = 0usize;
    while i < 4 {
        let p = (a.limbs[i] as u128) * (k as u128) + carry;
        out[i] = p as u64;
        carry = p >> 64;
        i += 1;
    }
    if carry != 0 {
        None
    } else {
        Some(I256 {
            negative: a.negative,
            limbs: out,
        })
    }
}

fn mul_mag4_propagate_carry(acc: &mut [u64; 8], start: usize, mut carry: u128) {
    let mut k = start;
    while carry != 0 && k < 8 {
        let cur = (acc[k] as u128) + carry;
        acc[k] = cur as u64;
        carry = cur >> 64;
        k += 1;
    }
}

fn mul_mag4_row(acc: &mut [u64; 8], a_i: u64, b: [u64; 4], i: usize) {
    let mut carry = 0u128;
    let mut j = 0usize;
    while j < 4 {
        let idx = i + j;
        let cur = (acc[idx] as u128) + (a_i as u128) * (b[j] as u128) + carry;
        acc[idx] = cur as u64;
        carry = cur >> 64;
        j += 1;
    }
    mul_mag4_propagate_carry(acc, i + 4, carry);
}

/// Exact 4-limb by 4-limb unsigned product into 8 limbs (`U512`).
pub fn mul_mag4_full(a: [u64; 4], b: [u64; 4]) -> [u64; 8] {
    let mut acc = [0u64; 8];
    let mut i = 0usize;
    while i < 4 {
        mul_mag4_row(&mut acc, a[i], b, i);
        i += 1;
    }
    acc
}

/// Checked addition of two [`U512`] values.
pub fn u512_add(a: U512, b: U512) -> Option<U512> {
    let mut out = [0u64; 8];
    let mut carry = 0u128;
    let mut i = 0usize;
    while i < 8 {
        let s = (a.limbs[i] as u128) + (b.limbs[i] as u128) + carry;
        out[i] = s as u64;
        carry = s >> 64;
        i += 1;
    }
    if carry != 0 {
        None
    } else {
        Some(U512 { limbs: out })
    }
}

/// Checked left shift of a 4-limb unsigned integer by `shift` bits into [`U512`].
pub fn u256_shl_to_u512(a: [u64; 4], shift: u32) -> Option<U512> {
    if shift >= 512 {
        if a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0 {
            return Some(U512_ZERO);
        }
        return None;
    }
    let word_shift = (shift / 64) as usize;
    let bit_shift = shift % 64;
    let mut out = [0u64; 8];
    let mut ok = true;
    let mut i = 0usize;
    while i < 4 {
        let limb = a[i];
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

fn i320_add(a: I320, b: I320) -> Option<I320> {
    if a.negative == b.negative {
        match add_mag5(a.limbs, b.limbs) {
            Some(limbs) => {
                let is_zero = limbs[0] == 0
                    && limbs[1] == 0
                    && limbs[2] == 0
                    && limbs[3] == 0
                    && limbs[4] == 0;
                Some(I320 {
                    negative: if is_zero { false } else { a.negative },
                    limbs,
                })
            }
            None => None,
        }
    } else {
        let ord = cmp_mag5(a.limbs, b.limbs);
        if ord == 0 {
            Some(I320 {
                negative: false,
                limbs: [0, 0, 0, 0, 0],
            })
        } else if ord > 0 {
            Some(I320 {
                negative: a.negative,
                limbs: sub_mag5_ge(a.limbs, b.limbs),
            })
        } else {
            Some(I320 {
                negative: b.negative,
                limbs: sub_mag5_ge(b.limbs, a.limbs),
            })
        }
    }
}

fn i320_from_product(a: I256, b: I256) -> Option<I320> {
    if i256_mag_is_zero(a) || i256_mag_is_zero(b) {
        return Some(I320 {
            negative: false,
            limbs: [0, 0, 0, 0, 0],
        });
    }
    let prod = mul_mag4_full(a.limbs, b.limbs);
    if prod[5] != 0 || prod[6] != 0 || prod[7] != 0 {
        return None;
    }
    Some(I320 {
        negative: a.negative != b.negative,
        limbs: [prod[0], prod[1], prod[2], prod[3], prod[4]],
    })
}

// Keep these items in hom_poly::kernel so the Rust API and Charon entry
// points retain their paths. Charon sorts declarations by file name, then line.
include!("kernel_parts/01_polynomial.rs");
include!("kernel_parts/02_observations.rs");
include!("kernel_parts/03_wide_arithmetic.rs");
include!("kernel_parts/04_linear_wronskian.rs");
include!("kernel_parts/05_bounds.rs");
include!("kernel_parts/06_sobolev.rs");
include!("kernel_parts/07_fractions.rs");
include!("kernel_parts/08_dyadic_add.rs");
include!("kernel_parts/09_u512_product.rs");
include!("kernel_parts/10_energy_enstrophy.rs");
include!("kernel_parts/11_terminal.rs");
include!("kernel_parts/12_polynomial_matrix.rs");
include!("kernel_parts/13_symmetric_matrix.rs");
include!("kernel_parts/14_contraction.rs");
include!("kernel_parts/15_continuation.rs");
include!("kernel_parts/16_residual.rs");
