//! Exact moment bounds from a prescribed base-stress window starting at rest.

use super::super::super::RadiusWordsV1;
use super::super::{Context, RadiusRefusal, Ratio, at_least, product, represented, square};

mod affine;
mod rising;

pub use affine::{
    AffineBaseStressWords, AffineMomentAssessment, AffineMomentRefusal, BaseStressWord,
    evaluate_affine_moment,
};
pub use rising::{
    RisingAffineMomentAssessment, RisingMomentAssessment, RisingMomentRefusal, RisingRampWord,
    RisingRampWords, SurvivingUpperWords, evaluate_rising_affine_moment, evaluate_rising_moment,
};

/// An upper for the accumulated surface flux per density, in m²/s.
/// The exact value is `significand * 2^exponent`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImpulseUpperWords {
    pub significand: u64,
    pub exponent: i32,
}

/// A proposed upper for `∫₀ʰ y U(t, y)² dy`, in m⁴/s².
/// The depth coordinate `y` increases downward from the free surface (`0`)
/// to the bed (`h`).
/// The exact value is `significand * 2^exponent`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MomentUpperWords {
    pub significand: u64,
    pub exponent: i32,
}

#[derive(Clone, Copy, Debug)]
pub enum MomentRefusal {
    Impulse(RadiusRefusal),
    Moment(RadiusRefusal),
    Arithmetic(RadiusRefusal),
    Insufficient,
}

impl From<RadiusRefusal> for MomentRefusal {
    fn from(cause: RadiusRefusal) -> Self {
        Self::Arithmetic(cause)
    }
}

impl std::fmt::Display for MomentRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Impulse(cause) => write!(f, "impulse word: {cause}"),
            Self::Moment(cause) => write!(f, "moment word: {cause}"),
            Self::Arithmetic(cause) => write!(f, "moment comparison: {cause}"),
            Self::Insufficient => f.write_str("moment word does not enclose the impulse bound"),
        }
    }
}

impl std::error::Error for MomentRefusal {}

/// The original moment words checked against the supplied impulse upper.
#[derive(Clone, Copy, Debug)]
pub(super) struct CheckedMoment {
    words: MomentUpperWords,
}

impl CheckedMoment {
    pub(super) const fn words(self) -> MomentUpperWords {
        self.words
    }
}

/// Decode a scalar word with the same exact encoding as the radius format.
/// The encoding carrier is temporary. The caller supplies its physical unit.
fn decode_word(ctx: &mut Context, significand: u64, exponent: i32) -> Result<Ratio, RadiusRefusal> {
    represented(
        ctx,
        RadiusWordsV1 {
            significand,
            exponent,
        },
    )
}

/// Check `Q_hi² <= pi_lo * M_b` in the original words. Zero uses exponent
/// zero. Positive words use a normalized significand and exponent in
/// `[-1024, 1024]`. The caller supplies the physical impulse upper.
pub(super) fn evaluate_moment(
    impulse: ImpulseUpperWords,
    moment: MomentUpperWords,
) -> Result<CheckedMoment, MomentRefusal> {
    let mut ctx = Context::new();
    let impulse_value = match decode_word(&mut ctx, impulse.significand, impulse.exponent) {
        Ok(value) => value,
        Err(cause) => return Err(MomentRefusal::Impulse(cause)),
    };
    let moment_value = match decode_word(&mut ctx, moment.significand, moment.exponent) {
        Ok(value) => value,
        Err(cause) => return Err(MomentRefusal::Moment(cause)),
    };
    // The lower Q48 pi endpoint, normalized at exponent -62.
    let pi = decode_word(&mut ctx, 884_279_719_003_555_u64 << 14, -62)?;
    let lhs = square(&mut ctx, &impulse_value)?;
    let rhs = product(&mut ctx, &pi, &moment_value)?;
    let enough = at_least(&mut ctx, &rhs, &lhs)?;
    if !enough {
        return Err(MomentRefusal::Insufficient);
    }
    Ok(CheckedMoment { words: moment })
}

#[cfg(test)]
mod tests;
