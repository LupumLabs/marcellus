//! Extinction reset: move the whole residual stock into two cells, remove the grain.

use super::{
    Context, ExtinctionReceipt, GrainId, SuspensionError, SuspensionState, event::measure,
    flow::deposit,
};
use crate::NumericalError;

/// Candidate and measured receipt of `extinguish(grain)`. The time word is unchanged.
///
/// The caller checks the guard and the order first. The whole stock word
/// moves with an exact split, so `major + minor == residual` exactly. Only the
/// two cell additions round.
pub(super) fn build(
    context: &Context,
    state: &SuspensionState,
    grain: GrainId,
) -> Result<(SuspensionState, ExtinctionReceipt), SuspensionError> {
    let model = &context.model;
    if state.dissolved.len() != model.transport().cells() {
        let (expected, actual) = (model.transport().cells(), state.dissolved.len());
        return Err(NumericalError::Shape { expected, actual }.into());
    }
    let Some(index) = state.grains.iter().position(|record| record.id == grain) else {
        return Err(SuspensionError::UnknownGrain { grain });
    };
    let record = state.grains[index];
    let mut dissolved = state.dissolved.clone();
    let (major, minor) = deposit(model, &mut dissolved, record.position, record.stock);
    let mut grains = state.grains.clone();
    grains.remove(index);
    let candidate = SuspensionState {
        time: state.time,
        dissolved,
        grains,
    };
    let measured = measure(context, &candidate)?;
    let receipt = ExtinctionReceipt {
        at: state.time,
        grain,
        position: record.position,
        residual: record.stock,
        major,
        minor,
        total_salt: measured.total_salt,
        mass_error: measured.mass_error,
        minimum_dissolved: measured.minimum_dissolved,
        remaining_grains: candidate.grains.len() as u64,
    };
    Ok((candidate, receipt))
}
