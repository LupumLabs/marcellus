//! Q48 upper bounds for a positive-radius local contraction ball.

pub(crate) const SCALE: u64 = 1 << 48;

/// The defect and candidate distance are relative to the same ball radius.
pub(crate) fn admit(
    gain_upper: u64,
    relative_defect_upper: u64,
    relative_distance_upper: u64,
) -> bool {
    gain_upper < SCALE
        && relative_defect_upper <= SCALE - gain_upper
        && relative_distance_upper <= SCALE
}
