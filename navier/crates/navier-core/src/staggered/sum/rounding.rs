//! One nearest-even conversion from little-endian magnitude words.

enum Grid {
    Zero,
    Finite { scale: u64, guard: u32 },
    Overflow,
}

/// `weight` is the exponent of bit zero of the highest nonzero word.
/// A significand increment has weight 2^(scale - 1074). The guard bit
/// is one position below it, measured from the low end of the top pair.
#[inline]
fn grid(top: u64, weight: i64) -> Grid {
    let exponent = weight + 63 - top.leading_zeros() as i64;
    if exponent < -1075 {
        return Grid::Zero;
    }
    if exponent > 1023 {
        return Grid::Overflow;
    }
    let scale = if exponent > -1022 { exponent + 1022 } else { 0 };
    let guard = scale - 1075 - (weight - 64);
    Grid::Finite {
        scale: scale as u64,
        guard: guard as u32,
    }
}

/// At most 53 retained bits followed by the guard bit, plus any
/// discarded nonzero bit in this pair. The guard lies in 11..=127.
#[inline]
fn leading_pair(top: u64, next: u64, guard: u32) -> (u64, bool) {
    let pair = (u128::from(top) << 64) | u128::from(next);
    let prefix = pair >> guard;
    (prefix as u64, pair != prefix << guard)
}

#[inline]
fn rounded(prefix: u64, sticky: bool) -> u64 {
    let kept = prefix >> 1;
    let up = prefix & 1 != 0 && (sticky || kept & 1 != 0);
    kept + u64::from(up)
}

#[inline]
fn sign(negative: bool) -> u64 {
    if negative { 1_u64 << 63 } else { 0 }
}

/// The implicit leading bit supplies one exponent unit for normals.
/// An upward carry crosses binade boundaries, including into infinity.
#[inline]
fn pack(negative: bool, scale: u64, prefix: u64, sticky: bool) -> u64 {
    sign(negative) + (scale << 52) + rounded(prefix, sticky)
}

#[inline]
fn used(words: &[u64]) -> usize {
    let mut len = words.len();
    while len != 0 && words[len - 1] == 0 {
        len -= 1;
    }
    len
}

#[inline]
fn any_below(words: &[u64], end: usize) -> bool {
    let mut i = 0;
    while i < end {
        if words[i] != 0 {
            return true;
        }
        i += 1;
    }
    false
}

/// Bit zero of the first word has weight 2^base. A nonzero division
/// remainder is below that bit and requires at least two used words.
#[inline]
pub(super) fn binary64(words: &[u64], base: i64, negative: bool, remainder: bool) -> u64 {
    let len = used(words);
    if len == 0 {
        return sign(negative);
    }
    let last = len - 1;
    let top = words[last];
    match grid(top, base + 64 * last as i64) {
        Grid::Zero => sign(negative),
        Grid::Overflow => sign(negative) + 0x7ff0_0000_0000_0000,
        Grid::Finite { scale, guard } => {
            let next = if last == 0 { 0 } else { words[last - 1] };
            let (prefix, low) = leading_pair(top, next, guard);
            let sticky = low || remainder || (last > 1 && any_below(words, last - 1));
            pack(negative, scale, prefix, sticky)
        }
    }
}

/// Put the binary point just above the last used limb. A nonzero
/// magnitude is now in [2^-64, 1), safe for one normal rounding.
pub(super) fn extended(words: &[u64], base: i64, negative: bool) -> (u64, i64) {
    let width = 64 * used(words) as i64;
    (binary64(words, -width, negative, false), base + width)
}

/// For at most 2^60 squares, the absolute underflow allowance from
/// products and additions is at most 2^-1014. Above 2^-961 this
/// costs at most one further unit roundoff relative to the result.
#[inline]
pub(super) fn ordinary_square_row(bits: u64) -> bool {
    let exponent = bits >> 52;
    exponent > 61 && exponent < 2047
}
