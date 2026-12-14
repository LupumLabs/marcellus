//! Outward rounding on a grid with 32 fractional bits.

const Q: u128 = 1 << 32;

// Scale only after division. The remainder is below den ≤ 2^96, so even
// its full product by Q fits in a word.
fn scaled(num: u128, den: u128) -> (u128, u128) {
    let whole = num / den;
    let fraction = (num % den) * Q;
    (whole * Q + fraction / den, fraction % den)
}

/// Requires 0 < den ≤ 2^96 and low ≤ high ≤ u64::MAX * den.
pub(crate) fn refine(low: u128, high: u128, den: u128) -> (u128, u128) {
    let (lower, _) = scaled(low, den);
    let (upper, rem) = scaled(high, den);
    (lower, if rem == 0 { upper } else { upper + 1 })
}
