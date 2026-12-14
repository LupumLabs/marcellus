const RADIX: u64 = 4_503_599_627_370_496;

#[allow(
    clippy::manual_range_contains,
    reason = "Keep the exact word checks in the extraction"
)]
pub(super) fn matches(bits: u64, numerator: u32, fraction_bits: u32) -> bool {
    if numerator == 0 || numerator > 8_388_608 || fraction_bits > 31 {
        return false;
    }
    let adjusted_exponent = bits / RADIX + fraction_bits as u64;
    if adjusted_exponent < 1023 || adjusted_exponent > 1046 {
        return false;
    }
    // The sign and exponent bounds select a positive normal word.
    let significand = RADIX + bits % RADIX;
    let scale = 1_u64 << (1075 - adjusted_exponent);
    numerator as u128 * scale as u128 == significand as u128
}
