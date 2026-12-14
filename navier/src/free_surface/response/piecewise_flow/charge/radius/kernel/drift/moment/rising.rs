//! Original-word moment assessment for the constant-viscosity rising ramp.

use super::super::super::port::{PortRefusal, parameter};
use super::super::super::{
    ChargeRefusal, Context, RadiusRefusal, Ratio, at_least, product, square,
};
use super::{AffineBaseStressWords, MomentUpperWords, decode_word};

mod affine_bound;

pub use affine_bound::{
    AffineBoundAssessment as RisingAffineMomentAssessment,
    evaluate_rising_affine_bound as evaluate_rising_affine_moment,
};

const NEGATIVE_ZERO: u64 = 0x8000_0000_0000_0000;

/// Original data for a from-rest slab with absorbing bed and constant viscosity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RisingRampWords {
    /// Original duration, density and endpoint base stresses. The first stress must be zero.
    pub stress_window: AffineBaseStressWords,
    /// Positive finite slab depth in m, as an IEEE binary64 bit pattern.
    pub depth: u64,
    /// Positive finite dynamic viscosity in Pa s, as an IEEE binary64 bit pattern.
    pub dynamic_viscosity: u64,
}

/// A proposed upper for the surviving momentum per density in m²/s.
/// The exact value is `significand * 2^exponent`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SurvivingUpperWords {
    pub significand: u64,
    pub exponent: i32,
}

/// The original scalar rejected by rising-ramp admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RisingRampWord {
    Duration,
    Density,
    StressAtStart,
    StressAtEnd,
    Depth,
    DynamicViscosity,
}

#[derive(Clone, Copy, Debug)]
pub enum RisingMomentRefusal {
    Input(RisingRampWord),
    NonzeroInitialStress,
    Surviving(RadiusRefusal),
    InsufficientSurviving,
    Moment(RadiusRefusal),
    InsufficientMoment,
    Arithmetic(RadiusRefusal),
}

impl From<RadiusRefusal> for RisingMomentRefusal {
    fn from(cause: RadiusRefusal) -> Self {
        Self::Arithmetic(cause)
    }
}

impl From<ChargeRefusal> for RisingMomentRefusal {
    fn from(cause: ChargeRefusal) -> Self {
        Self::Arithmetic(RadiusRefusal::Arithmetic(cause))
    }
}

impl std::fmt::Display for RisingMomentRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "rising base-stress moment refusal: {self:?}")
    }
}

impl std::error::Error for RisingMomentRefusal {}

/// Checked arithmetic on the original slab, stress and bound words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RisingMomentAssessment {
    ramp: RisingRampWords,
    surviving: SurvivingUpperWords,
    moment: MomentUpperWords,
}

impl RisingMomentAssessment {
    pub const fn ramp(&self) -> RisingRampWords {
        self.ramp
    }

    pub const fn surviving_upper(&self) -> SurvivingUpperWords {
        self.surviving
    }

    pub const fn moment_upper(&self) -> MomentUpperWords {
        self.moment
    }
}

fn positive_parameter(
    ctx: &mut Context,
    word: u64,
    role: RisingRampWord,
) -> Result<Ratio, RisingMomentRefusal> {
    match parameter(ctx, word) {
        Ok(value) => Ok(value),
        Err(PortRefusal::Radius(cause)) => Err(RisingMomentRefusal::Arithmetic(cause)),
        Err(_) => Err(RisingMomentRefusal::Input(role)),
    }
}

fn initial_stress(ctx: &mut Context, word: u64) -> Result<(), RisingMomentRefusal> {
    if matches!(word, 0 | NEGATIVE_ZERO) {
        return Ok(());
    }
    positive_parameter(ctx, word, RisingRampWord::StressAtStart)?;
    Err(RisingMomentRefusal::NonzeroInitialStress)
}

fn terminal_stress(ctx: &mut Context, word: u64) -> Result<Ratio, RisingMomentRefusal> {
    if matches!(word, 0 | NEGATIVE_ZERO) {
        return Ok(Ratio {
            numerator: ctx.natural::<160>(0)?,
            denominator: ctx.natural::<160>(1)?,
        });
    }
    positive_parameter(ctx, word, RisingRampWord::StressAtEnd)
}

/// Check surviving momentum and its moment bound for an affine rise from zero.
///
/// The exact rows are `stress_end * depth² <= dynamic_viscosity * I_hi`
/// and `I_hi² <= 2 * M_b`. The former is a uniform upper on `[0, duration]`
/// for the matching from-rest, constant-viscosity image profile. The dynamic
/// viscosity is the same one that defines the kinematic viscosity with the
/// original density. The consumer must identify that profile on its cell.
/// The two dyadic proposals use a normalized significand and exponent in
/// `[-1024, 1024]`, with `(0, 0)` as the unique zero word.
///
/// # Errors
///
/// Returns an invalid original word or unsupported initial stress, an invalid
/// or too small bound proposal, or a bounded arithmetic refusal.
pub fn evaluate_rising_moment(
    ramp: RisingRampWords,
    surviving: SurvivingUpperWords,
    moment: MomentUpperWords,
) -> Result<RisingMomentAssessment, RisingMomentRefusal> {
    let mut ctx = Context::new();
    let window = ramp.stress_window;
    positive_parameter(&mut ctx, window.duration, RisingRampWord::Duration)?;
    positive_parameter(&mut ctx, window.density, RisingRampWord::Density)?;
    initial_stress(&mut ctx, window.stress[0])?;
    let stress = terminal_stress(&mut ctx, window.stress[1])?;
    let depth = positive_parameter(&mut ctx, ramp.depth, RisingRampWord::Depth)?;
    let viscosity = positive_parameter(
        &mut ctx,
        ramp.dynamic_viscosity,
        RisingRampWord::DynamicViscosity,
    )?;

    let upper = match decode_word(&mut ctx, surviving.significand, surviving.exponent) {
        Ok(upper) => upper,
        Err(cause) => return Err(RisingMomentRefusal::Surviving(cause)),
    };
    let depth_squared = square(&mut ctx, &depth)?;
    let target = product(&mut ctx, &stress, &depth_squared)?;
    let limit = product(&mut ctx, &viscosity, &upper)?;
    if !at_least(&mut ctx, &limit, &target)? {
        return Err(RisingMomentRefusal::InsufficientSurviving);
    }

    let bound = match decode_word(&mut ctx, moment.significand, moment.exponent) {
        Ok(bound) => bound,
        Err(cause) => return Err(RisingMomentRefusal::Moment(cause)),
    };
    let upper_squared = square(&mut ctx, &upper)?;
    let twice_bound = Ratio {
        numerator: ctx.word_nat(&bound.numerator, 2)?,
        denominator: bound.denominator,
    };
    if !at_least(&mut ctx, &twice_bound, &upper_squared)? {
        return Err(RisingMomentRefusal::InsufficientMoment);
    }

    Ok(RisingMomentAssessment {
        ramp,
        surviving,
        moment,
    })
}

#[cfg(test)]
mod tests;
