//! Actual outward checker for the distinct mixed I_mix,J operands.
use super::*;
use crate::free_surface::response::piecewise_flow::charge::ExactMixedCellCharge;

/// Untrusted uppers for sqrt(X²+I_mix/4), sqrt(D*J/2), and their sum.
#[derive(Clone, Copy, Debug)]
pub struct MixedRadiusCandidates {
    pub combined_root: RadiusWordsV1,
    pub hilbert_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

pub(in crate::free_surface::response::piecewise_flow::charge::radius) struct MixedTargets {
    pub combined: Ratio,
    pub hilbert: Ratio,
}

pub(in crate::free_surface::response::piecewise_flow::charge::radius) fn targets(
    ctx: &mut Context,
    prior: &DimensionalRadius,
    original_duration_word: u64,
    charge: &ExactMixedCellCharge,
) -> Checked<MixedTargets> {
    let x = represented(ctx, prior.words)?;
    let x2 = square(ctx, &x)?;
    let i = original_ratio(ctx, charge.strain_dual())?;
    let quarter_i = divided(ctx, i, 4)?;
    let combined = add(ctx, &x2, &quarter_i)?;
    let d = duration(ctx, original_duration_word)?;
    let j = original_ratio(ctx, charge.hilbert())?;
    let dj = product(ctx, &d, &j)?;
    let hilbert = divided(ctx, dj, 2)?;
    Ok(MixedTargets { combined, hilbert })
}

/// Success identifies the actual returned words and encloses the complete
/// mixed recurrence. The incoming physical discrepancy remains a premise.
pub fn evaluate_radius(
    prior: &DimensionalRadius,
    original_duration_word: u64,
    charge: &ExactMixedCellCharge,
    candidates: &MixedRadiusCandidates,
) -> Result<RadiusAssessment, RadiusRefusal> {
    validate(prior.words)?;
    validate(candidates.combined_root)?;
    validate(candidates.hilbert_root)?;
    validate(candidates.next)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let target = targets(&mut ctx, prior, original_duration_word, charge)?;
    let first = root_check(&mut ctx, &target.combined, candidates.combined_root)?;
    let second = root_check(&mut ctx, &target.hilbert, candidates.hilbert_root)?;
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
