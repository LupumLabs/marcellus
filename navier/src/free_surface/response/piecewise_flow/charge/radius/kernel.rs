//! Pure actual-output checker. Candidate generation stays outside this root.
use super::*;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Context, Large, Nat, parts,
};
use crate::free_surface::response::piecewise_flow::charge::{
    ChargeStage, ExactCellCharge, ExactChargeRatio,
};
use crate::free_surface::response::residual::arithmetic::compare;
use std::cmp::Ordering;

pub(super) type Checked<T> = Result<T, RadiusRefusal>;

pub(super) struct Ratio {
    pub numerator: Nat,
    pub denominator: Nat,
}

pub(super) struct Targets {
    pub combined: Ratio,
    pub kinematic: Ratio,
}

pub(super) fn zero(value: &Ratio) -> bool {
    value.numerator.is_zero()
}

fn denominator_zero(value: &ExactChargeRatio) -> bool {
    value.denominator().register().is_zero()
}

fn original_ratio(ctx: &mut Context, value: &ExactChargeRatio) -> Checked<Ratio> {
    let invalid = denominator_zero(value);
    if invalid {
        return Err(RadiusRefusal::ZeroDenominator);
    }
    ctx.note(value.numerator())?;
    ctx.note(value.denominator().register())?;
    Ok(Ratio {
        numerator: value.numerator().clone(),
        denominator: value.denominator().register().clone(),
    })
}

pub(super) fn represented(ctx: &mut Context, words: RadiusWordsV1) -> Checked<Ratio> {
    validate(words)?;
    let m = ctx.natural::<160>(words.significand)?;
    let one = ctx.natural::<160>(1)?;
    if words.exponent >= 0 {
        Ok(Ratio {
            numerator: ctx.shift(&m, words.exponent as usize)?,
            denominator: one,
        })
    } else {
        Ok(Ratio {
            numerator: m,
            denominator: ctx.shift(&one, (-words.exponent) as usize)?,
        })
    }
}

fn duration(ctx: &mut Context, original_duration_word: u64) -> Checked<Ratio> {
    let decoded = parts(original_duration_word).map_err(|_| RadiusRefusal::NonfiniteDuration)?;
    let (mantissa, power, negative) = decoded;
    if mantissa == 0 || negative {
        return Err(RadiusRefusal::NonpositiveDuration);
    }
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

pub(super) fn square(ctx: &mut Context, value: &Ratio) -> Checked<Ratio> {
    let numerator = ctx.mul_nat(&value.numerator, &value.numerator)?;
    let denominator = ctx.mul_nat(&value.denominator, &value.denominator)?;
    Ok(Ratio {
        numerator,
        denominator,
    })
}

pub(super) fn add(ctx: &mut Context, left: &Ratio, right: &Ratio) -> Checked<Ratio> {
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

pub(super) fn targets(
    ctx: &mut Context,
    prior: &DimensionalRadius,
    original_duration_word: u64,
    charge: &ExactCellCharge,
) -> Checked<Targets> {
    let x = represented(ctx, prior.words)?;
    let x2 = square(ctx, &x)?;
    let i = original_ratio(ctx, charge.momentum())?;
    let quarter_i = divided(ctx, i, 4)?;
    let combined = add(ctx, &x2, &quarter_i)?;
    let d = duration(ctx, original_duration_word)?;
    let k = original_ratio(ctx, charge.kinematic())?;
    let dk = product(ctx, &d, &k)?;
    let kinematic = divided(ctx, dk, 2)?;
    Ok(Targets {
        combined,
        kinematic,
    })
}

pub(super) fn at_least(ctx: &mut Context, left: &Ratio, right: &Ratio) -> Checked<bool> {
    let first: Nat = ctx.mul_nat(&left.numerator, &right.denominator)?;
    let second: Nat = ctx.mul_nat(&right.numerator, &left.denominator)?;
    Ok(!matches!(compare(&first, &second), Ordering::Less))
}

fn root_check(ctx: &mut Context, target: &Ratio, word: RadiusWordsV1) -> Checked<Ratio> {
    let exact_zero = zero(target);
    if exact_zero && word.significand != 0 {
        return Err(RadiusRefusal::NonzeroForZero);
    }
    let value = represented(ctx, word)?;
    let squared = square(ctx, &value)?;
    let sufficient = at_least(ctx, &squared, target)?;
    if !sufficient {
        return Err(RadiusRefusal::InsufficientRoot);
    }
    Ok(value)
}

fn sum_check(ctx: &mut Context, first: &Ratio, second: &Ratio, word: RadiusWordsV1) -> Checked<()> {
    let sum = add(ctx, first, second)?;
    let exact_zero = zero(&sum);
    if exact_zero && word.significand != 0 {
        return Err(RadiusRefusal::NonzeroForZero);
    }
    let value = represented(ctx, word)?;
    let sufficient = at_least(ctx, &value, &sum)?;
    if !sufficient {
        return Err(RadiusRefusal::InsufficientSum);
    }
    Ok(())
}

/// Revalidates and checks actual represented words. Success grants the returned
/// radius's arithmetic enclosure, conditional on the supplied prior bound;
/// it grants no PDE initial condition or history installation authority.
pub fn evaluate_radius(
    prior: &DimensionalRadius,
    original_duration_word: u64,
    charge: &ExactCellCharge,
    candidates: &RadiusCandidates,
) -> Result<RadiusAssessment, RadiusRefusal> {
    validate(prior.words)?;
    validate(candidates.combined_root)?;
    validate(candidates.kinematic_root)?;
    validate(candidates.next)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let target = targets(&mut ctx, prior, original_duration_word, charge)?;
    let first = root_check(&mut ctx, &target.combined, candidates.combined_root)?;
    let second = root_check(&mut ctx, &target.kinematic, candidates.kinematic_root)?;
    sum_check(&mut ctx, &first, &second, candidates.next)?;
    Ok(RadiusAssessment {
        radius: DimensionalRadius {
            words: candidates.next,
        },
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    })
}

pub mod drift;
pub mod mixed;
pub mod port;
