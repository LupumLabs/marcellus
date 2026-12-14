//! Exact orientation words for testing measured Hall links on a periodic grid.
//!
//! Each link uses the sign of the midpoint sine at twice the carrier frequency.
//! Ties go forward. Reflect the completed word to obtain the comparison medium.

/// Which of the two reflected cell profiles occupies this link.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Orientation {
    /// Positive profile amplitude, including both kinds of sine zero.
    Forward,
    /// Negative profile amplitude.
    Reflected,
}

/// Exchange the two profiles, including at ties.
#[must_use]
pub const fn opposite(orientation: Orientation) -> Orientation {
    match orientation {
        Orientation::Forward => Orientation::Reflected,
        Orientation::Reflected => Orientation::Forward,
    }
}

/// The doubled carrier must lie strictly below the Nyquist frequency.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CarrierError {
    /// A constant carrier cannot select a reflected pair.
    ZeroMode,
    /// The grid needs strictly more than four cells per carrier period.
    Undersampled,
}

impl core::fmt::Display for CarrierError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ZeroMode => "resonant carrier mode must be positive",
            Self::Undersampled => "resonant carrier requires more than four cells per period",
        })
    }
}

impl std::error::Error for CarrierError {}

/// Select one link without assembling the word or evaluating a trigonometric function.
///
/// The zero-based link index extends periodically. Reversing a profile changes
/// the signs of its mixed moments, including the signed bubble coupling.
///
/// # Errors
/// Rejects a zero mode or a grid with `cells <= 4 * mode`.
pub fn orientation(cells: u32, mode: u32, link: u32) -> Result<Orientation, CarrierError> {
    if mode == 0 {
        return Err(CarrierError::ZeroMode);
    }
    let n = cells as u64;
    let m = mode as u64;
    if 4 * m >= n {
        return Err(CarrierError::Undersampled);
    }

    // m < 2^30, so even the last u32 midpoint gives a product below 2^63.
    let residue = m * (2 * link as u64 + 1) % n;
    if 2 * residue <= n {
        Ok(Orientation::Forward)
    } else {
        Ok(Orientation::Reflected)
    }
}

#[cfg(test)]
mod layer_tests;
