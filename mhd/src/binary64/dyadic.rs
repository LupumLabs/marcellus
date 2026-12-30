//! Binary64 decomposition for exact accumulation.

/// For finite words, return (m, s) such that x = m * 2^(s - 1074).
pub(crate) fn split_bits(bits: u64) -> (i64, u32) {
    let exponent = (bits >> 52 & 0x7ff) as u32;
    let fraction = (bits & 0x000f_ffff_ffff_ffff) as i64;
    let (mantissa, shift) = if exponent == 0 {
        (fraction, 0)
    } else {
        (fraction + 0x0010_0000_0000_0000, exponent - 1)
    };
    if bits < 0x8000_0000_0000_0000 {
        (mantissa, shift)
    } else {
        (-mantissa, shift)
    }
}
