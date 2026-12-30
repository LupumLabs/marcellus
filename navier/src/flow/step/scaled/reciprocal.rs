//! Exact downward binary64 conversion of a positive rate's reciprocal.

/// `sig_bits` encodes a binary64 significand in [1, 2). The output is
/// the greatest finite nonnegative step with `step * rate <= 1`, or
/// positive infinity when every finite step fits and the true limit
/// exceeds the finite range.
#[inline]
pub(super) fn bits(sig_bits: u64, exp: i32) -> u64 {
    if exp > 1074 {
        return 0;
    }
    if exp < -1024 {
        return 0x7ff0_0000_0000_0000;
    }
    let mantissa = sig_bits - (1022_u64 << 52);
    if exp >= 1022 {
        // The subnormal grid, including the least normal at its upper end.
        return ((1_u128 << (1126 - exp)) / u128::from(mantissa)) as u64;
    }
    // A reciprocal significand is in (1/2, 1]. Its hidden bit supplies one
    // exponent unit. An exact 1 carries into the next binade, up to infinity.
    let units = (1_u128 << 105) / u128::from(mantissa);
    (((1021 - exp) as u64) << 52) + units as u64
}
