use helena::{Conditioning, GlobalLatent, Result, Tensor};

use super::controls::{SweepAxis, SweepRange, SweepStepCount};

/// Build clip-level `z_global` rows with one validated axis swept across the
/// validated range. Endpoint values are preserved exactly.
pub(super) fn synthetic_sweep(
    cond_dim: usize,
    axis: SweepAxis,
    range: SweepRange,
    steps: SweepStepCount,
) -> Result<Vec<Conditioning>> {
    (0..steps.get())
        .map(|i| {
            let mut row = vec![0.0; cond_dim];
            row[axis.get()] = range.value_at(i, steps);
            let global = GlobalLatent::new(Tensor::new([1, cond_dim], row)?)?;
            Ok(Conditioning::new().with_global(global))
        })
        .collect()
}
