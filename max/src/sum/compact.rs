/// Compare a compact exact sum with a previously validated tolerance.
///
/// Finite binary64 magnitudes follow unsigned word order once the sign bit
/// is cleared. At a tie, a nonzero remainder of the same sign increases
/// the exact magnitude beyond the rounded high word.
pub(super) fn exceeds(high: u64, low: u64, tolerance: u64) -> bool {
    let magnitude_bits = 0x7fff_ffff_ffff_ffff;
    let sign_bit = 0x8000_0000_0000_0000;
    let high_magnitude = high & magnitude_bits;
    let tolerance_magnitude = tolerance & magnitude_bits;
    if high_magnitude == tolerance_magnitude {
        low & magnitude_bits != 0 && high & sign_bit == low & sign_bit
    } else {
        high_magnitude > tolerance_magnitude
    }
}
