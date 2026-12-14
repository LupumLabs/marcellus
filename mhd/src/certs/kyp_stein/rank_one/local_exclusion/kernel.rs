//! Fixed rotation square, with a variable closed ratio ceiling and cost cap.

/// Failure to certify a local exclusion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExclusionError {
    /// The ratio ceiling in thousandths must lie in [1000, 1400).
    InvalidRatio,
    /// The lower bound does not strictly exceed the requested cap.
    Inconclusive,
}

/// Check that every feasible point with both rotations in [37/50, 19/25]
/// and ratio in [1, ratio_milli / 1000] has cost strictly above `cap`.
///
/// The fixed dual gives `121993219 W² ≥ 403875000`. The cost coefficient
/// decreases with the ratio. An inconclusive comparison leaves feasibility open.
pub fn verify_exclusion(ratio_milli: u16, cap: u16) -> Result<(), ExclusionError> {
    if ratio_milli < 1000 {
        return Err(ExclusionError::InvalidRatio);
    }
    if ratio_milli >= 1400 {
        return Err(ExclusionError::InvalidRatio);
    }

    // Both products fit u64 even at the largest u16 cap and valid ratio.
    let r = ratio_milli as u64;
    let lower = 403_875_000 * 32 * r * (7000 - 5 * r);
    let requested = 121_993_219 * 1_000_000 * cap as u64;
    if requested < lower {
        Ok(())
    } else {
        Err(ExclusionError::Inconclusive)
    }
}
