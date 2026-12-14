//! Upper sum of squared dyadic samples at a shared binary scale.

/// Charge ceil(m² / 2^(42 + 2 lag)) for a 53-bit significand m.
/// Each charge is at most 2^64, so any u64 count fits in u128.
pub(crate) fn add_square(sum: u128, significand: u64, lag: u32) -> Option<u128> {
    if significand >= 1_u64 << 53 {
        return None;
    }
    if significand == 0 {
        return Some(sum);
    }
    if lag >= 32 {
        return sum.checked_add(1);
    }
    let m = significand as u128;
    let charge = ((m * m - 1) >> (42 + 2 * lag)) + 1;
    sum.checked_add(charge)
}
