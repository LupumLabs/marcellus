use burn::prelude::*;
use burn::tensor::activation::tanh;

/// Bound frame-rate polyphase logits and shuffle their phase axis into time.
pub(super) fn bounded_phase_shuffle(
    logits: Tensor<3>,
    channels: usize,
    samples_per_frame: usize,
    max_abs: f64,
) -> Tensor<3> {
    let [batch, rows, frames] = logits.dims();
    debug_assert_eq!(rows, channels * samples_per_frame);
    tanh(logits)
        .mul_scalar(max_abs)
        .reshape([batch, channels, samples_per_frame, frames])
        .swap_dims(2, 3)
        .reshape([batch, channels, frames * samples_per_frame])
}
