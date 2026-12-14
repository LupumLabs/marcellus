//! Rate radii in sqrt(J/m²)/s on the state lane's dyadic word format. The
//! checker mirrors the state step's exact square/sum inequalities on the
//! actual represented words; candidate words grant nothing by themselves.
use super::*;
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RADIUS_MAX_EXPONENT, RADIUS_MIN_EXPONENT, RadiusStatistics,
};
use crate::free_surface::response::residual::arithmetic::compare;
use std::cmp::Ordering;

mod propose;

pub use propose::{propose_mixed_rate_radius, propose_rate_radius, propose_rest_start_radius};

type Checked<T> = Result<T, RadiusRefusal>;

/// Admitted nonnegative rate radius in sqrt(J/m²)/s. Admission asserts no
/// PDE premise and is never interchangeable with a state radius.
#[derive(Clone, Copy, Debug)]
pub struct RateRadius {
    words: RadiusWordsV1,
}

impl RateRadius {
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
            let magnitude = Register::from_limbs([self.words.significand]);
            diagnostic_dyadic(&magnitude, false, (2148 + self.words.exponent) as usize)
        }
    }
}

/// Untrusted uppers for sqrt(X_rate²+I_rate/4), sqrt(D*K_rate/2), their sum.
#[derive(Clone, Copy, Debug)]
pub struct RateRadiusCandidates {
    pub combined_root: RadiusWordsV1,
    pub kinematic_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

/// Untrusted uppers for sqrt(X_rate²+I_mix,rate/4), sqrt(D*J_rate/2), sum.
#[derive(Clone, Copy, Debug)]
pub struct MixedRateRadiusCandidates {
    pub combined_root: RadiusWordsV1,
    pub hilbert_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

/// Only successful exact checking constructs this actual outward result.
#[derive(Clone, Copy, Debug)]
pub struct RateRadiusAssessment {
    radius: RateRadius,
    statistics: RadiusStatistics,
}

impl RateRadiusAssessment {
    pub const fn radius(&self) -> RateRadius {
        self.radius
    }
    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

fn validate(words: RadiusWordsV1) -> Checked<()> {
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

struct Ratio {
    numerator: Nat,
    denominator: Nat,
}

struct Targets {
    combined: Ratio,
    second: Ratio,
}

fn zero(value: &Ratio) -> bool {
    value.numerator.is_zero()
}

fn original(ctx: &mut Context, value: &ExactChargeRatio) -> Checked<Ratio> {
    if value.denominator().register().is_zero() {
        return Err(RadiusRefusal::ZeroDenominator);
    }
    ctx.note(value.numerator())?;
    ctx.note(value.denominator().register())?;
    Ok(Ratio {
        numerator: value.numerator().clone(),
        denominator: value.denominator().register().clone(),
    })
}

fn dyadic(ctx: &mut Context, mantissa: u64, power: i32) -> Checked<Ratio> {
    let m = ctx.natural::<160>(mantissa)?;
    let one = ctx.natural::<160>(1)?;
    if power >= 0 {
        Ok(Ratio {
            numerator: ctx.shift(&m, power as usize)?,
            denominator: one,
        })
    } else {
        Ok(Ratio {
            numerator: m,
            denominator: ctx.shift(&one, (-power) as usize)?,
        })
    }
}

fn represented(ctx: &mut Context, words: RadiusWordsV1) -> Checked<Ratio> {
    validate(words)?;
    dyadic(ctx, words.significand, words.exponent)
}

fn duration(ctx: &mut Context, original_duration_word: u64) -> Checked<Ratio> {
    let decoded = parts(original_duration_word).map_err(|_| RadiusRefusal::NonfiniteDuration)?;
    let (mantissa, power, negative) = decoded;
    if mantissa == 0 || negative {
        return Err(RadiusRefusal::NonpositiveDuration);
    }
    dyadic(ctx, mantissa, power)
}

fn square(ctx: &mut Context, value: &Ratio) -> Checked<Ratio> {
    product(ctx, value, value)
}

fn add(ctx: &mut Context, left: &Ratio, right: &Ratio) -> Checked<Ratio> {
    let first: Nat = ctx.mul_nat(&left.numerator, &right.denominator)?;
    let second: Nat = ctx.mul_nat(&right.numerator, &left.denominator)?;
    let sum = ctx.add(&Large::signed(first, false), &Large::signed(second, false))?;
    let denominator = ctx.mul_nat(&left.denominator, &right.denominator)?;
    Ok(Ratio {
        numerator: sum.magnitude,
        denominator,
    })
}

fn product(ctx: &mut Context, left: &Ratio, right: &Ratio) -> Checked<Ratio> {
    let numerator = ctx.mul_nat(&left.numerator, &right.numerator)?;
    let denominator = ctx.mul_nat(&left.denominator, &right.denominator)?;
    Ok(Ratio {
        numerator,
        denominator,
    })
}

fn divided(ctx: &mut Context, value: Ratio, divisor: u64) -> Checked<Ratio> {
    let denominator = ctx.word_nat(&value.denominator, divisor)?;
    Ok(Ratio {
        numerator: value.numerator,
        denominator,
    })
}

/// X_rate²+strain/4 and D*second/2, with the original duration word.
fn targets(
    ctx: &mut Context,
    prior: &RateRadius,
    original_duration_word: u64,
    strain: &ExactChargeRatio,
    second: &ExactChargeRatio,
) -> Checked<Targets> {
    let x = represented(ctx, prior.words)?;
    let x2 = square(ctx, &x)?;
    let i = original(ctx, strain)?;
    let quarter_i = divided(ctx, i, 4)?;
    let combined = add(ctx, &x2, &quarter_i)?;
    let d = duration(ctx, original_duration_word)?;
    let k = original(ctx, second)?;
    let dk = product(ctx, &d, &k)?;
    let second = divided(ctx, dk, 2)?;
    Ok(Targets { combined, second })
}

fn at_least(ctx: &mut Context, left: &Ratio, right: &Ratio) -> Checked<bool> {
    let first: Nat = ctx.mul_nat(&left.numerator, &right.denominator)?;
    let second: Nat = ctx.mul_nat(&right.numerator, &left.denominator)?;
    Ok(!matches!(compare(&first, &second), Ordering::Less))
}

fn root_check(ctx: &mut Context, target: &Ratio, word: RadiusWordsV1) -> Checked<Ratio> {
    if zero(target) && word.significand != 0 {
        return Err(RadiusRefusal::NonzeroForZero);
    }
    let value = represented(ctx, word)?;
    let squared = square(ctx, &value)?;
    if !at_least(ctx, &squared, target)? {
        return Err(RadiusRefusal::InsufficientRoot);
    }
    Ok(value)
}

fn sum_check(ctx: &mut Context, first: &Ratio, second: &Ratio, word: RadiusWordsV1) -> Checked<()> {
    let sum = add(ctx, first, second)?;
    if zero(&sum) && word.significand != 0 {
        return Err(RadiusRefusal::NonzeroForZero);
    }
    let value = represented(ctx, word)?;
    if !at_least(ctx, &value, &sum)? {
        return Err(RadiusRefusal::InsufficientSum);
    }
    Ok(())
}

fn assessment(ctx: &Context, words: RadiusWordsV1) -> RateRadiusAssessment {
    RateRadiusAssessment {
        radius: RateRadius { words },
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    }
}

fn step(
    prior: &RateRadius,
    original_duration_word: u64,
    strain: &ExactChargeRatio,
    second: &ExactChargeRatio,
    words: [RadiusWordsV1; 3],
) -> Checked<RateRadiusAssessment> {
    let [combined_root, second_root, next] = words;
    validate(prior.words)?;
    validate(combined_root)?;
    validate(second_root)?;
    validate(next)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let target = targets(&mut ctx, prior, original_duration_word, strain, second)?;
    let first = root_check(&mut ctx, &target.combined, combined_root)?;
    let second = root_check(&mut ctx, &target.second, second_root)?;
    sum_check(&mut ctx, &first, &second, next)?;
    Ok(assessment(&ctx, next))
}

/// Success identifies the actual returned words and encloses
/// sqrt(X_rate²+I_rate/4)+sqrt(D*K_rate/2), conditional on the prior bound.
/// D is the duration carried by the checked charge.
pub fn evaluate_rate_radius(
    prior: &RateRadius,
    charge: &ExactRateCellCharge,
    candidates: &RateRadiusCandidates,
) -> Result<RateRadiusAssessment, RadiusRefusal> {
    step(
        prior,
        charge.duration_word,
        charge.momentum(),
        charge.kinematic(),
        [
            candidates.combined_root,
            candidates.kinematic_root,
            candidates.next,
        ],
    )
}

/// The mixed rate recurrence with I_mix,rate, J_rate and the charge's duration.
pub fn evaluate_mixed_rate_radius(
    prior: &RateRadius,
    charge: &ExactMixedRateCellCharge,
    candidates: &MixedRateRadiusCandidates,
) -> Result<RateRadiusAssessment, RadiusRefusal> {
    step(
        prior,
        charge.duration_word,
        charge.strain_dual(),
        charge.hilbert(),
        [
            candidates.combined_root,
            candidates.hilbert_root,
            candidates.next,
        ],
    )
}

/// Success gives candidate² >= E(U~_t(0)) with the actual candidate words.
pub fn evaluate_rest_start_radius(
    rest: &RestStartRate,
    candidate: RadiusWordsV1,
) -> Result<RateRadiusAssessment, RadiusRefusal> {
    validate(candidate)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let target = original(&mut ctx, rest.energy())?;
    root_check(&mut ctx, &target, candidate)?;
    Ok(assessment(&ctx, candidate))
}
