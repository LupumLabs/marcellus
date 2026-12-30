//! Positive binary64 significands in [1, 2). Keep the absolute exponent
//! separate so the only rounding is the upward integer division below.

const ONE: u64 = 1 << 52;
const BIAS: u64 = 1022 * ONE;

/// The exact ratio in units of 2^-52 lies in [ONE, 2 * ONE).
/// Its ceiling may carry into the next binade.
#[inline]
fn upper(n: u128, d: u128, shift: i32) -> (u64, i32) {
    // Positive numerator. Keep the ceiling transparent to Charon.
    let m = ((n - 1) / d + 1) as u64;
    if m == 2 * ONE {
        (BIAS + ONE, shift + 1)
    } else {
        (BIAS + m, shift)
    }
}

#[inline]
pub(super) fn product(a: u64, b: u64) -> (u64, i32) {
    let p = u128::from(a - BIAS) * u128::from(b - BIAS);
    if p < 1 << 105 {
        upper(p, 1 << 52, 0)
    } else {
        upper(p, 1 << 53, 1)
    }
}

#[inline]
pub(super) fn quotient(a: u64, b: u64) -> (u64, i32) {
    let x = u128::from(a - BIAS);
    let y = u128::from(b - BIAS);
    if x < y {
        upper(x << 53, y, -1)
    } else {
        upper(x << 52, y, 0)
    }
}

/// Once the low term is smaller than one high ulp only its presence
/// matters. Clamping the exponent gap keeps the common numerator in u128.
#[inline]
pub(super) fn sum(hi: u64, lo: u64, gap: u32) -> (u64, i32) {
    let scale = 1_u128 << if gap > 53 { 53 } else { gap };
    let n = u128::from(hi - BIAS) * scale + u128::from(lo - BIAS);
    if n < (1 << 53) * scale {
        upper(n, scale, 0)
    } else {
        upper(n, 2 * scale, 1)
    }
}

/// Subnormals and exact cancellation residues need at most 52 doublings.
#[inline]
fn normalize(mut m: u64, mut e: i32) -> (u64, i32) {
    if m == 0 {
        return (0, 0);
    }
    while m < ONE {
        m *= 2;
        e -= 1;
    }
    (BIAS + m, e)
}

/// A finite magnitude in binary64.
#[inline]
pub(super) fn decode(bits: u64) -> (u64, i32) {
    let field = bits >> 52;
    if field == 0 {
        return normalize(bits, -1022);
    }
    let fraction = bits & (ONE - 1);
    (BIAS + ONE + fraction, field as i32 - 1023)
}

/// Positive magnitudes in descending order. Compute the ceiling in half
/// units of the high grid. Crossing below half the high binade requires
/// a gap of at most one, where the alignment is exact.
#[inline]
pub(super) fn difference(hi: u64, lo: u64, gap: u32) -> (u64, i32) {
    let x = hi - BIAS;
    let y = lo - BIAS;
    let aligned = if gap == 0 {
        2 * y
    } else if gap <= 53 {
        y >> (gap - 1)
    } else {
        0
    };
    let twice = 2 * x - aligned;
    if twice >= 2 * ONE {
        (BIAS + ((twice + 1) >> 1), 0)
    } else {
        normalize(twice, -1)
    }
}

/// Two successors cover nearest rounding of the velocity difference
/// and product. Rescan if the peak is tiny or either successor overflows.
#[inline]
pub(super) fn drag_ceiling(peak: u64) -> Option<u64> {
    let normal = peak >= ONE;
    let room = peak < 2047 * ONE - 2;
    if normal && room { Some(peak + 2) } else { None }
}

/// Ordered finite magnitudes. Decoded exponents lie in -1074..=1023,
/// leaving room for both the gap and the cancellation shift.
#[inline]
fn distance_ordered(hi: u64, lo: u64, opposite: bool) -> (u64, i32) {
    if lo == 0 {
        return decode(hi);
    }
    if !opposite && hi == lo {
        return (0, 0);
    }
    let (x, e) = decode(hi);
    let (y, f) = decode(lo);
    let gap = (e - f) as u32;
    let (bits, shift) = if opposite {
        sum(x, y, gap)
    } else {
        difference(x, y, gap)
    };
    (bits, e + shift)
}

/// Absolute difference of two finite signed binary64 words, rounded up
/// without forming a binary64 difference that may overflow.
#[inline]
pub(super) fn distance(a: u64, b: u64) -> (u64, i32) {
    let mask = !(1_u64 << 63);
    let x = a & mask;
    let y = b & mask;
    let opposite = a >> 63 != b >> 63;
    if x >= y {
        distance_ordered(x, y, opposite)
    } else {
        distance_ordered(y, x, opposite)
    }
}
