//! The entry and the readout of a shifted history.
use super::super::radius::{DriftEntryPremise, DriftRadiusRefusal, covers, statistics};
use super::{ShiftedHeightRadius, ShiftedRadius, ShiftedStepRefusal};
use crate::free_surface::response::piecewise_flow::charge::ChargeStage;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Ratio, add, divided, duration, product, represented,
};
use crate::free_surface::response::piecewise_flow::charge::radius::{RadiusWordsV1, validate};

/// Checks `R_0 >= e` on actual words, `e` the premise's discrepancy (Lean
/// `entry` with the premise), and starts a shifted history at `s(0) = 0` at
/// the premise's source, whose every packet must carry the parameter words
/// `parameters`. Success grants no step and no history installation
/// authority; the parameter words are checked by the steps' kernels.
pub fn evaluate_shifted_entry(
    premise: &DriftEntryPremise,
    parameters: [u64; 6],
    radius: RadiusWordsV1,
) -> Result<ShiftedRadius, ShiftedStepRefusal> {
    validate(radius)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let discrepancy = represented(&mut ctx, premise.discrepancy())?;
    if !covers(&mut ctx, &discrepancy, radius)? {
        return Err(DriftRadiusRefusal::InsufficientEntry.into());
    }
    Ok(ShiftedRadius {
        words: radius,
        stepped: 0,
        clock: [0, 0],
        state: *premise.source(),
        parameters,
        peak: (0, RadiusWordsV1::ZERO),
        statistics: statistics(&ctx),
    })
}

/// Checks `H >= R_N + (4/81) D_k Y_k` on actual words, `k` the step of
/// largest `D Y` and `N >= 1` the number of steps: Lean `readout` of
/// `ShiftedRadiusRows` at `G = 1` for every radius cell, since `D_n Y_n <=
/// D_k Y_k`. `(4/81) D Y` is the size of the shift on its cell
/// (`shifted_readout`): the word bounds the height error of the STORED
/// quadratic. Success is conditional on the premises `ShiftedRadius` names.
pub fn evaluate_shifted_readout(
    last: &ShiftedRadius,
    height: RadiusWordsV1,
) -> Result<ShiftedHeightRadius, ShiftedStepRefusal> {
    if last.stepped == 0 {
        return Err(ShiftedStepRefusal::Unstepped);
    }
    validate(height)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let radius = represented(&mut ctx, last.words)?;
    let elapsed = duration(&mut ctx, last.peak.0)?;
    let size = represented(&mut ctx, last.peak.1)?;
    let size = product(&mut ctx, &elapsed, &size)?;
    let size = divided(&mut ctx, size, 81)?;
    let numerator = ctx.word_nat(&size.numerator, 4)?;
    let size = Ratio {
        numerator,
        denominator: size.denominator,
    };
    let target = add(&mut ctx, &radius, &size)?;
    if !covers(&mut ctx, &target, height)? {
        return Err(ShiftedStepRefusal::InsufficientHeight);
    }
    Ok(ShiftedHeightRadius {
        words: height,
        steps: last.stepped,
        statistics: statistics(&ctx),
    })
}
