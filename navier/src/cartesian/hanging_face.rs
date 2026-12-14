//! Exact enclosures of the two five-average readouts on a flat 2:1 hanging face.
//!
//! In coordinates `X = x/h`, `Y = y/h`, the interface is at `X = 0` and
//! both normals point from coarse to fine along `+x`. The lower and upper
//! subfaces cover `Y` in `[-1, 0]` and `[0, 1]` respectively.
//!
//! These readouts use the normalization `h * q / kappa` for a face-average
//! flux `q`. Positive physical scaling by `kappa/h` is external to the API.
//! A continuum sign requires a separate comparison bound.

use std::num::NonZeroU64;

mod leaf;
mod midpoint_pairing;

pub use leaf::HangingFaceFluxSign;
pub use midpoint_pairing::{
    HangingFaceNormal, HangingFaceObservationWidth, HangingFacePairingInterval,
    HangingFaceSymmetricWitness,
};

/// Ordered signed pressure words for one cell average.
///
/// With a common pressure denominator `D`, the average lies in
/// `[lo / D, hi / D]`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HangingFacePressureInterval {
    endpoints: (i64, i64),
}

impl HangingFacePressureInterval {
    /// Construct an interval when `lo <= hi`.
    pub const fn new(lo: i64, hi: i64) -> Option<Self> {
        if lo <= hi {
            Some(Self {
                endpoints: (lo, hi),
            })
        } else {
            None
        }
    }

    /// A cell average with one exact pressure word.
    pub const fn exact(word: i64) -> Self {
        Self {
            endpoints: (word, word),
        }
    }

    /// The ordered endpoints `(lo, hi)`.
    pub const fn endpoints(self) -> (i64, i64) {
        self.endpoints
    }
}

/// Pressure averages of the five fixed squares in normalized coordinates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HangingFacePressureAverages {
    /// `C = [-2, 0] × [-1, 1]`.
    pub coarse: HangingFacePressureInterval,
    /// `F_- = [0, 1] × [-1, 0]`.
    pub fine_lower: HangingFacePressureInterval,
    /// `F_+ = [0, 1] × [0, 1]`.
    pub fine_upper: HangingFacePressureInterval,
    /// `G_- = [1, 2] × [-1, 0]`.
    pub far_lower: HangingFacePressureInterval,
    /// `G_+ = [1, 2] × [0, 1]`.
    pub far_upper: HangingFacePressureInterval,
}

/// An ordered interval for one normalized readout, with its positive denominator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HangingFaceFluxInterval {
    numerators: (i128, i128),
    denominator: u128,
}

impl HangingFaceFluxInterval {
    /// The inclusive lower and upper numerators over [`Self::denominator`].
    pub const fn numerators(self) -> (i128, i128) {
        self.numerators
    }

    /// The positive denominator of both endpoints.
    pub const fn denominator(self) -> u128 {
        self.denominator
    }

    /// The sign forced by this interval for the normalized stencil readout.
    /// Exact zero requires two zero endpoints. A wider interval containing
    /// zero is unresolved. Positive scaling by `κ/h` preserves the sign.
    /// A continuum sign requires the quadratic cell-average premises of
    /// [`enclose_hanging_face_flux`] or a comparison bound that preserves the verdict.
    pub fn sign(self) -> HangingFaceFluxSign {
        leaf::interval_sign(self.numerators)
    }
}

/// The two normalized flux intervals and their common positive denominator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HangingFaceFluxEnclosure {
    lower_numerators: (i128, i128),
    upper_numerators: (i128, i128),
    denominator: u128,
}

impl HangingFaceFluxEnclosure {
    /// The subface in `Y ∈ [-1, 0]`, oriented along `+x`.
    pub const fn lower(self) -> HangingFaceFluxInterval {
        HangingFaceFluxInterval {
            numerators: self.lower_numerators,
            denominator: self.denominator,
        }
    }

    /// The subface in `Y ∈ [0, 1]`, oriented along `+x`.
    pub const fn upper(self) -> HangingFaceFluxInterval {
        HangingFaceFluxInterval {
            numerators: self.upper_numerators,
            denominator: self.denominator,
        }
    }

    /// The common denominator, `8 * D` for pressure denominator `D`.
    pub const fn denominator(self) -> u128 {
        self.denominator
    }
}

/// Enclose each normalized readout over the product of the five intervals.
///
/// The upper row is `(4C - 5F_- + 3F_+ + 3G_- - 5G_+)/8`. The lower row
/// exchanges the two fine and the two far labels. The endpoints are exact
/// extrema for each row over the input box.
///
/// For a pressure polynomial of total degree at most two, the normalized
/// readout equals `h * q / κ` when the named inputs are the true square-cell
/// averages. If the inputs enclose those averages, multiply the returned
/// interval by `κ/h` to enclose the physical subface mean `q` of `-κ ∂p/∂x`.
/// This uses a positive mesh size `h`, constant `κ > 0`, and the `+x`
/// orientation on both halves. For other pressure fields, a continuum sign
/// requires a separate comparison bound.
pub fn enclose_hanging_face_flux(
    pressures: HangingFacePressureAverages,
    pressure_denominator: NonZeroU64,
) -> HangingFaceFluxEnclosure {
    let coarse = pressures.coarse.endpoints();
    let fine_lower = pressures.fine_lower.endpoints();
    let fine_upper = pressures.fine_upper.endpoints();
    let far_lower = pressures.far_lower.endpoints();
    let far_upper = pressures.far_upper.endpoints();

    HangingFaceFluxEnclosure {
        lower_numerators: leaf::lower_numerator_range(
            coarse, fine_lower, fine_upper, far_lower, far_upper,
        ),
        upper_numerators: leaf::upper_numerator_range(
            coarse, fine_lower, fine_upper, far_lower, far_upper,
        ),
        denominator: 8 * u128::from(pressure_denominator.get()),
    }
}

#[cfg(test)]
mod tests;
