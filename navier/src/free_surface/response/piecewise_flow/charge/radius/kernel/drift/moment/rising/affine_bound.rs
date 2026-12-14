//! Original-word assessment for the affine surviving-moment bound.

use super::super::super::super::{Context, RadiusRefusal, Ratio, add, at_least, product, square};
use super::{
    MomentUpperWords, RisingMomentRefusal, RisingRampWord, RisingRampWords, SurvivingUpperWords,
    decode_word, initial_stress, positive_parameter, terminal_stress,
};

const INTERCEPT: u64 = 115_817_705_300;
const SLOPE: u64 = 462_522_886_962;
const SCALE: u64 = 1_000_000_000_000;

fn injected_impulse(
    ctx: &mut Context,
    stress: &Ratio,
    duration: &Ratio,
    density: &Ratio,
) -> Result<Ratio, RadiusRefusal> {
    let total = product(ctx, stress, duration)?;
    let numerator = ctx.mul_nat(&total.numerator, &density.denominator)?;
    let denominator = ctx.mul_nat(&total.denominator, &density.numerator)?;
    Ok(Ratio {
        numerator,
        denominator: ctx.word_nat(&denominator, 2)?,
    })
}

fn scale(ctx: &mut Context, value: &Ratio, factor: u64) -> Result<Ratio, RadiusRefusal> {
    Ok(Ratio {
        numerator: ctx.word_nat(&value.numerator, factor)?,
        denominator: value.denominator.clone(),
    })
}

/// Checks `(C Q + D I_hi)^2 <= L^2 M_b` on admitted nonnegative ratios.
/// All three inputs have positive denominators. The scales fit one word each.
fn check_affine_moment(
    ctx: &mut Context,
    impulse: &Ratio,
    surviving: &Ratio,
    moment: &Ratio,
) -> Result<bool, RadiusRefusal> {
    let cq = scale(ctx, impulse, INTERCEPT)?;
    let di = scale(ctx, surviving, SLOPE)?;
    let sum = add(ctx, &cq, &di)?;
    let target = square(ctx, &sum)?;
    let scaled = ctx.word_nat(&moment.numerator, SCALE)?;
    let limit = Ratio {
        numerator: ctx.word_nat(&scaled, SCALE)?,
        denominator: moment.denominator.clone(),
    };
    at_least(ctx, &limit, &target)
}

/// The original ramp and bound words admitted by the affine moment check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineBoundAssessment {
    ramp: RisingRampWords,
    surviving: SurvivingUpperWords,
    moment: MomentUpperWords,
}

impl AffineBoundAssessment {
    /// Original duration, medium and stress words for the admitted ramp.
    pub const fn ramp(&self) -> RisingRampWords {
        self.ramp
    }

    /// Original surviving-momentum upper word.
    pub const fn surviving_upper(&self) -> SurvivingUpperWords {
        self.surviving
    }

    /// Original depth moment upper word.
    pub const fn moment_upper(&self) -> MomentUpperWords {
        self.moment
    }
}

/// Check an affine moment bound for a rising stress from zero.
///
/// The exact rows are `stress_end * depth² <= dynamic_viscosity * I_hi` and
/// `(115817705300 * Q + 462522886962 * I_hi)² <= 10²⁴ * M_b`, where
/// `Q = stress_end * duration / (2 * density)` uses the original words.
/// Both bound proposals use a normalized significand and exponent in
/// `[-1024, 1024]` with `(0, 0)` as the unique zero word.
///
/// In the matching from-rest slab with an absorbing bed and constant
/// depth-uniform viscosity, the accepted `M_b` bounds
/// `∫₀ʰ y U(t, y)² dy` throughout the original window. Here `y` increases
/// downward from the surface to the bed. The consumer identifies the
/// matching velocity profile and any contained cell.
///
/// # Errors
///
/// Checks the physical words first. A positive finite initial stress returns
/// `NonzeroInitialStress`. Checks the surviving word and its sufficiency
/// before decoding the moment proposal. Exact arithmetic may refuse at any
/// check that exceeds its capacity.
pub fn evaluate_rising_affine_bound(
    ramp: RisingRampWords,
    surviving: SurvivingUpperWords,
    moment: MomentUpperWords,
) -> Result<AffineBoundAssessment, RisingMomentRefusal> {
    let mut ctx = Context::new();
    let window = ramp.stress_window;
    let duration = positive_parameter(&mut ctx, window.duration, RisingRampWord::Duration)?;
    let density = positive_parameter(&mut ctx, window.density, RisingRampWord::Density)?;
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
    let impulse = injected_impulse(&mut ctx, &stress, &duration, &density)?;
    if !check_affine_moment(&mut ctx, &impulse, &upper, &bound)? {
        return Err(RisingMomentRefusal::InsufficientMoment);
    }
    Ok(AffineBoundAssessment {
        ramp,
        surviving,
        moment,
    })
}

#[cfg(test)]
mod tests;
