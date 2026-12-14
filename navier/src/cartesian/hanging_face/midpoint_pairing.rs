//! Midpoint pairing for the symmetry class of the fixed one-element rectangle.

mod leaf;

/// Width of the upper segment `{0} × [0, h]` in the original coordinates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HangingFaceObservationWidth {
    /// `h = 1/2`.
    Half,
    /// `h = 1/4`.
    Quarter,
    /// `h = 1/8`.
    Eighth,
    /// `h = 1/16`.
    Sixteenth,
    /// `h = 1/32`.
    ThirtySecond,
    /// `h = 1/64`.
    SixtyFourth,
}

impl HangingFaceObservationWidth {
    const fn level(self) -> u8 {
        match self {
            Self::Half => 1,
            Self::Quarter => 2,
            Self::Eighth => 3,
            Self::Sixteenth => 4,
            Self::ThirtySecond => 5,
            Self::SixtyFourth => 6,
        }
    }
}

/// Orientation of the normal on the same upper segment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HangingFaceNormal {
    /// Normal along positive x.
    CoarseToFine,
    /// Normal along negative x.
    FineToCoarse,
}

/// Closed interval for the midpoint defect correction in flux units of `2^-45`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HangingFacePairingInterval {
    lower: i64,
    upper: i64,
}

impl HangingFacePairingInterval {
    /// Common denominator of the endpoint words.
    pub const DENOMINATOR: u64 = 1 << 45;

    /// Construct an interval from ordered inclusive endpoints.
    pub const fn new(lower: i64, upper: i64) -> Option<Self> {
        if lower <= upper {
            Some(Self { lower, upper })
        } else {
            None
        }
    }

    /// The lower and upper endpoint words.
    pub const fn endpoints(self) -> (i64, i64) {
        (self.lower, self.upper)
    }
}

/// One-element witness on `(-3, 3) × (-2, 2)` with unit conductivity and zero load.
///
/// The potential is the prescribed cubic boundary lift `x³ - 3xy²` plus
/// `a x (9 - x²)(4 - y²)`. The equilibrated flux is the curl
/// `(∂y ψ, -∂x ψ)` of `ψ = b y + c x²y + d y³`. The streamfunction's
/// additive constant is immaterial. All four coefficients have denominator
/// `2^32`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HangingFaceSymmetricWitness {
    /// Coefficient word for the zero-boundary potential correction.
    pub potential_bubble: i64,
    /// Coefficient word for the linear streamfunction term.
    pub stream_y: i64,
    /// Coefficient word for the mixed streamfunction term.
    pub stream_xxy: i64,
    /// Coefficient word for the cubic streamfunction term.
    pub stream_yyy: i64,
}

impl HangingFaceSymmetricWitness {
    /// Common denominator of the four coefficient words.
    pub const DENOMINATOR: u64 = 1 << 32;

    /// Check an outward enclosure of the signed defect weight paired with
    /// this witness's flux midpoint. The swept disks have radius `h / 2`,
    /// and the row uses the five original pressure squares.
    ///
    /// This checks the midpoint center. A sharp-flux certificate also needs
    /// the pressure-row enclosure and the bound on the constitutive mismatch.
    /// The linear streamfunction term adds a constant horizontal flux, whose
    /// pairing with the defect weight is zero.
    pub fn check_midpoint_pairing(
        self,
        width: HangingFaceObservationWidth,
        normal: HangingFaceNormal,
        enclosure: HangingFacePairingInterval,
    ) -> bool {
        leaf::check(
            self.potential_bubble,
            self.stream_xxy,
            self.stream_yyy,
            width.level(),
            matches!(normal, HangingFaceNormal::FineToCoarse),
            enclosure.lower,
            enclosure.upper,
        )
    }
}

#[cfg(test)]
mod tests;
