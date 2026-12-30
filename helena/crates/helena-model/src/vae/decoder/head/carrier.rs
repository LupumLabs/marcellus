use burn::prelude::*;
use burn::tensor::activation::tanh;

use super::super::{Decoder, DecoderCarrierConfig};

impl Decoder {
    pub(in crate::vae::decoder) fn carrier_amplitudes(
        &self,
        shared_logits: &Tensor<3>,
    ) -> (Tensor<3>, usize) {
        match self.carrier {
            DecoderCarrierConfig::Direct => (
                self.amplitude_activation
                    .apply(shared_logits.clone().narrow(1, 0, self.bands)),
                self.bands,
            ),
            DecoderCarrierConfig::ShapeAndLevel {
                channels,
                max_level,
            } => {
                let shape_logits = shared_logits.clone().narrow(1, 0, self.bands);
                let level_logits = shared_logits.clone().narrow(1, self.bands, channels);
                (
                    shape_and_level_amplitudes(
                        shape_logits,
                        level_logits,
                        channels,
                        max_level.get(),
                    ),
                    self.bands + channels,
                )
            }
        }
    }
}

fn shape_and_level_amplitudes(
    shape_logits: Tensor<3>,
    level_logits: Tensor<3>,
    channels: usize,
    max_level: f64,
) -> Tensor<3> {
    let [batch, amplitude_channels, frames] = shape_logits.dims();
    let bands_per_channel = amplitude_channels / channels;
    let shape = crate::index_safe_softmax(
        shape_logits.reshape([batch, channels, bands_per_channel, frames]),
        2,
    );
    let norm = shape.clone().square().sum_dim(2).sqrt();
    let unit_shape = shape.div(norm);
    let level = tanh(level_logits)
        .mul_scalar(max_level)
        .unsqueeze_dim::<4>(2);
    unit_shape
        .mul(level)
        .reshape([batch, amplitude_channels, frames])
}

#[cfg(test)]
pub(in crate::vae) fn test_shape_and_level_amplitudes(
    shape_logits: Tensor<3>,
    level_logits: Tensor<3>,
    channels: usize,
    max_level: f64,
) -> Tensor<3> {
    shape_and_level_amplitudes(shape_logits, level_logits, channels, max_level)
}

#[cfg(all(test, not(target_family = "wasm")))]
#[test]
fn narrow_index_reductions_carrier_respects_late_peak() {
    crate::testutil::with_f32_i8_device(|device| {
        let mut logits = [0.0f32; 257];
        logits[256] = 200.0;
        let amplitudes = shape_and_level_amplitudes(
            Tensor::<1>::from_floats(logits.as_slice(), &device).reshape([1, 257, 1]),
            Tensor::ones([1, 1, 1], &device),
            1,
            1.0,
        );
        let peak = amplitudes.narrow(1, 256, 1).into_scalar::<f32>();
        assert!((peak - 1.0f32.tanh()).abs() < 1e-6);
    });
}
