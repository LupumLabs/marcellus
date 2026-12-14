//! Untrusted fixed-register candidate construction. Only kernel checks grant
//! an actual outward result. This module is outside that source root.
use super::kernel::{self, Checked, Ratio};
use super::*;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{Context, Nat};
use crate::free_surface::response::piecewise_flow::charge::{ChargeStage, ExactCellCharge};
use crate::free_surface::response::residual::arithmetic::compare;
use crate::reference::Register;
use std::cmp::Ordering;

fn bits(value: &Nat) -> i32 {
    value
        .highest_bit()
        .map_or(0, |p| (p.limb() * 64 + p.bit() as usize + 1) as i32)
}

fn floor_log(ctx: &mut Context, value: &Ratio) -> Checked<i32> {
    let guess = bits(&value.numerator) - bits(&value.denominator);
    let order = if guess >= 0 {
        let denominator = ctx.shift(&value.denominator, guess as usize)?;
        compare(&value.numerator, &denominator)
    } else {
        let numerator = ctx.shift(&value.numerator, (-guess) as usize)?;
        compare(&numerator, &value.denominator)
    };
    Ok(if matches!(order, Ordering::Less) {
        guess - 1
    } else {
        guess
    })
}

fn grid(ctx: &mut Context, value: &Ratio, exponent: i32) -> Checked<Ratio> {
    if exponent >= 0 {
        Ok(Ratio {
            numerator: value.numerator.clone(),
            denominator: ctx.shift(&value.denominator, exponent as usize)?,
        })
    } else {
        Ok(Ratio {
            numerator: ctx.shift(&value.numerator, (-exponent) as usize)?,
            denominator: value.denominator.clone(),
        })
    }
}

fn candidate_at_least(
    ctx: &mut Context,
    target: &Ratio,
    value: u128,
    squared: bool,
) -> Checked<bool> {
    let m = Register::from_limbs([value as u64, (value >> 64) as u64]);
    let value: Nat = if squared {
        ctx.mul_nat(&m, &m)?
    } else {
        crate::free_surface::response::residual::arithmetic::widen(&m)
            .map_err(|_| RadiusRefusal::Proposal)?
    };
    let left: Nat = ctx.mul_nat(&value, &target.denominator)?;
    Ok(!matches!(compare(&left, &target.numerator), Ordering::Less))
}

fn search(ctx: &mut Context, target: &Ratio, squared: bool) -> Checked<u128> {
    let mut lower = 1_u128 << 63;
    let mut upper = 1_u128 << 64;
    for _ in 0..64 {
        if lower < upper {
            let middle = lower + (upper - lower) / 2;
            if candidate_at_least(ctx, target, middle, squared)? {
                upper = middle;
            } else {
                lower = middle + 1;
            }
        }
    }
    if lower != upper {
        return Err(RadiusRefusal::Proposal);
    }
    Ok(lower)
}

fn normalize(mantissa: u128, exponent: i32) -> Checked<RadiusWordsV1> {
    let words = if mantissa == 1_u128 << 64 {
        RadiusWordsV1 {
            significand: 1_u64 << 63,
            exponent: exponent.checked_add(1).ok_or(RadiusRefusal::Range)?,
        }
    } else {
        RadiusWordsV1 {
            significand: mantissa as u64,
            exponent,
        }
    };
    validate(words)?;
    Ok(words)
}

fn upper(ctx: &mut Context, target: &Ratio, squared: bool) -> Checked<RadiusWordsV1> {
    if kernel::zero(target) {
        return Ok(RadiusWordsV1::ZERO);
    }
    let log = floor_log(ctx, target)?;
    let exponent = if squared { log.div_euclid(2) } else { log } - 63;
    if !(RADIUS_MIN_EXPONENT..=RADIUS_MAX_EXPONENT).contains(&exponent) {
        return Err(RadiusRefusal::Range);
    }
    let shift = if squared { 2 * exponent } else { exponent };
    let target = grid(ctx, target, shift)?;
    let candidate = search(ctx, &target, squared)?;
    normalize(candidate, exponent)
}

/// Computes proposals only. `kernel::evaluate_radius` must independently check
/// all returned words before any conditional history publishes them.
pub fn propose_radius(
    prior: &DimensionalRadius,
    original_duration_word: u64,
    charge: &ExactCellCharge,
) -> Result<RadiusCandidates, RadiusRefusal> {
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let target = kernel::targets(&mut ctx, prior, original_duration_word, charge)?;
    let combined_root = upper(&mut ctx, &target.combined, true)?;
    let kinematic_root = upper(&mut ctx, &target.kinematic, true)?;
    let a = kernel::represented(&mut ctx, combined_root)?;
    let b = kernel::represented(&mut ctx, kinematic_root)?;
    let sum = kernel::add(&mut ctx, &a, &b)?;
    let next = upper(&mut ctx, &sum, false)?;
    Ok(RadiusCandidates {
        combined_root,
        kinematic_root,
        next,
    })
}

pub mod mixed;
