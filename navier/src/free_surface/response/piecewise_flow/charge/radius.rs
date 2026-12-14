//! Dimensional conditional energy radii. Words denote values in sqrt(J/m²).
//! Candidate words grant no history or outward-bound authority.

use super::ChargeRefusal;

pub mod kernel;
mod propose;

pub use propose::propose_radius;

/// Assessment range, not a physical-parameter validity or universal completion
/// rule. The full water fixture uses exponents -87 through -75.
pub const RADIUS_MIN_EXPONENT: i32 = -1024;
pub const RADIUS_MAX_EXPONENT: i32 = 1024;

/// Exact dyadic `significand * 2^exponent`. Zero is (0,0); positive values
/// have their top significand bit set. No floating conversion defines it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RadiusWordsV1 {
    pub significand: u64,
    pub exponent: i32,
}

impl RadiusWordsV1 {
    pub const ZERO: Self = Self {
        significand: 0,
        exponent: 0,
    };
}

/// Admitted nonnegative dimensional words. Admission asserts no PDE premise.
#[derive(Clone, Copy, Debug)]
pub struct DimensionalRadius {
    words: RadiusWordsV1,
}

impl DimensionalRadius {
    pub const ZERO: Self = Self {
        words: RadiusWordsV1::ZERO,
    };

    pub fn admit(words: RadiusWordsV1) -> Result<Self, RadiusRefusal> {
        validate(words)?;
        Ok(Self { words })
    }

    pub const fn words(&self) -> RadiusWordsV1 {
        self.words
    }

    pub const fn is_zero(&self) -> bool {
        self.words.significand == 0
    }

    /// Approximate diagnostic output only; never used by acceptance decisions.
    pub fn approximate(&self) -> Option<f64> {
        if self.is_zero() {
            Some(0.0)
        } else {
            let magnitude = crate::reference::Register::from_limbs([self.words.significand]);
            super::diagnostic_dyadic(&magnitude, false, (2148 + self.words.exponent) as usize)
        }
    }
}

/// Untrusted proposed uppers for sqrt(X²+I/4), sqrt(D*K/2), and their sum.
#[derive(Clone, Copy, Debug)]
pub struct RadiusCandidates {
    pub combined_root: RadiusWordsV1,
    pub kinematic_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

#[derive(Clone, Copy, Debug)]
pub enum RadiusRefusal {
    Noncanonical,
    Range,
    NonfiniteDuration,
    NonpositiveDuration,
    ZeroDenominator,
    NonzeroForZero,
    InsufficientRoot,
    InsufficientSum,
    Proposal,
    Arithmetic(ChargeRefusal),
}

impl From<ChargeRefusal> for RadiusRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Arithmetic(value)
    }
}

impl std::fmt::Display for RadiusRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "dimensional radius refusal: {self:?}")
    }
}
impl std::error::Error for RadiusRefusal {}

#[derive(Clone, Copy, Debug)]
pub struct RadiusStatistics {
    pub maximum_intermediate_bits: u32,
    pub arithmetic_operations: u64,
    pub limb_work: u64,
}

/// Only successful exact checking constructs this actual outward result.
#[derive(Clone, Copy, Debug)]
pub struct RadiusAssessment {
    radius: DimensionalRadius,
    statistics: RadiusStatistics,
}

impl RadiusAssessment {
    pub const fn radius(&self) -> DimensionalRadius {
        self.radius
    }
    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

fn validate(words: RadiusWordsV1) -> Result<(), RadiusRefusal> {
    if words.significand == 0 {
        if words.exponent != 0 {
            return Err(RadiusRefusal::Noncanonical);
        }
    } else {
        if words.significand & (1_u64 << 63) == 0 {
            return Err(RadiusRefusal::Noncanonical);
        }
        if words.exponent < RADIUS_MIN_EXPONENT || words.exponent > RADIUS_MAX_EXPONENT {
            return Err(RadiusRefusal::Range);
        }
    }
    Ok(())
}

pub use kernel::mixed::MixedRadiusCandidates;
pub use propose::mixed::propose_radius as propose_mixed_radius;
