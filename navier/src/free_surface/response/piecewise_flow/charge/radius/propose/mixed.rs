//! Untrusted mixed candidates; only the distinct mixed checker grants bounds.
use super::*;
use crate::free_surface::response::piecewise_flow::charge::ExactMixedCellCharge;

pub fn propose_radius(
    prior: &DimensionalRadius,
    original_duration_word: u64,
    charge: &ExactMixedCellCharge,
) -> Result<MixedRadiusCandidates, RadiusRefusal> {
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let target = kernel::mixed::targets(&mut ctx, prior, original_duration_word, charge)?;
    let combined_root = upper(&mut ctx, &target.combined, true)?;
    let hilbert_root = upper(&mut ctx, &target.hilbert, true)?;
    let a = kernel::represented(&mut ctx, combined_root)?;
    let b = kernel::represented(&mut ctx, hilbert_root)?;
    let sum = kernel::add(&mut ctx, &a, &b)?;
    let next = upper(&mut ctx, &sum, false)?;
    Ok(MixedRadiusCandidates {
        combined_root,
        hilbert_root,
        next,
    })
}
