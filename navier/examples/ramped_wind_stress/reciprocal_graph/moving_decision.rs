//! Outward Q48 bounds on a preconditioned residual over a positive-radius ball.

pub(crate) const SCALE: u64 = 1 << 48;

/// The center defect is scaled by the radius. Both gains use the same norm.
pub(crate) fn admit(
    center_gain_upper: u64,
    variation_gain_upper: u64,
    relative_defect_upper: u64,
) -> bool {
    center_gain_upper < SCALE
        && variation_gain_upper < SCALE - center_gain_upper
        && relative_defect_upper <= SCALE - center_gain_upper - variation_gain_upper
}
