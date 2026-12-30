use burn::module::Param;
use burn::prelude::*;
use burn::tensor::activation::tanh;
use helena::{Error, Result};

use crate::causal::CausalConv1d;

use super::super::output::{
    BoundedMaximumGainFineDetail, BoundedProjectionDecompositionFineDetail,
    DecoderFineDetailOutput, ForcedGainFineDetail, LatentSkipFineDetail,
};
use super::super::{DecoderBoundedLatentSkipGain, DecoderLatentSkipGain};
use super::{LatentSkipFrameExpansion, phase_expand_frames, repeat_frames};

/// Identity-initialized, bounded additive coupling from decoder latents to
/// fine-detail logits.
#[derive(Module, Debug)]
pub(in crate::vae::decoder) struct BoundedLatentSkip {
    projection: CausalConv1d,
    raw_gain: Param<Tensor<1>>,
    #[module(skip)]
    max_gain: DecoderLatentSkipGain,
}

impl BoundedLatentSkip {
    pub(in crate::vae::decoder) fn new(
        projection: CausalConv1d,
        max_gain: DecoderLatentSkipGain,
        device: &Device,
    ) -> Self {
        Self {
            projection,
            raw_gain: Param::from_tensor(Tensor::zeros([1], device)),
            max_gain,
        }
    }

    pub(super) fn forward(
        &self,
        latent: Tensor<3>,
        frame_factor: usize,
        expansion: LatentSkipFrameExpansion,
    ) -> Tensor<3> {
        let mixed = bounded_latent_skip_mix(
            self.projection.forward_prevalidated(latent),
            self.raw_gain.val(),
            self.max_gain,
        );
        expand_frames(mixed, frame_factor, expansion)
    }

    pub(super) fn forward_attributed(
        &self,
        latent: Tensor<3>,
        frame_factor: usize,
        expansion: LatentSkipFrameExpansion,
    ) -> BoundedLatentSkipLogits {
        let projected = self.projection.forward_prevalidated(latent.clone());
        let combined = expand_frames(
            bounded_latent_skip_mix(projected.clone(), self.raw_gain.val(), self.max_gain),
            frame_factor,
            expansion,
        );
        let projection_decomposition = self.projection.has_bias().then(|| {
            let frames = latent.dims()[2];
            let temporal_mean = latent.clone().mean_dim(2).repeat_dim(2, frames);
            let temporally_centered = latent.clone() - temporal_mean;
            let weight_only = self.projection.forward_without_bias(latent);
            let temporally_centered_weight_only =
                self.projection.forward_without_bias(temporally_centered);
            let bias_only = projected.clone() - weight_only.clone();
            BoundedProjectionDecompositionLogits {
                weight_only: bounded_maximum_gain_logits(
                    weight_only,
                    frame_factor,
                    self.max_gain,
                    expansion,
                ),
                temporally_centered_weight_only: bounded_maximum_gain_logits(
                    temporally_centered_weight_only,
                    frame_factor,
                    self.max_gain,
                    expansion,
                ),
                bias_only: bounded_maximum_gain_logits(
                    bias_only,
                    frame_factor,
                    self.max_gain,
                    expansion,
                ),
            }
        });
        BoundedLatentSkipLogits {
            combined,
            maximum_gain: bounded_maximum_gain_logits(
                projected,
                frame_factor,
                self.max_gain,
                expansion,
            ),
            projection_decomposition,
        }
    }

    pub(in crate::vae::decoder) fn gain(&self) -> Result<DecoderBoundedLatentSkipGain> {
        let data =
            self.raw_gain.val().try_into_data().map_err(|e| {
                Error::validation(format!("cannot read bounded latent-skip gain: {e}"))
            })?;
        let values = data.as_slice::<f32>().map_err(|e| {
            Error::validation(format!("bounded latent-skip gain requires F32: {e}"))
        })?;
        let [raw_gain] = values else {
            return Err(Error::validation(
                "bounded latent-skip gain requires shape [1]",
            ));
        };
        DecoderBoundedLatentSkipGain::from_raw(*raw_gain, self.max_gain)
    }

    #[cfg(test)]
    pub(in crate::vae::decoder) fn raw_gain(&self) -> Tensor<1> {
        self.raw_gain.val()
    }

    #[cfg(test)]
    pub(in crate::vae::decoder) fn projection_has_bias(&self) -> bool {
        self.projection.has_bias()
    }

    #[cfg(test)]
    pub(in crate::vae::decoder) fn projection_raw_weight(&self) -> Tensor<3> {
        self.projection.raw_weight()
    }

    #[cfg(test)]
    pub(in crate::vae::decoder) fn set_raw_gain(&mut self, raw_gain: f64) {
        self.raw_gain = Param::from_tensor(self.raw_gain.val().ones_like().mul_scalar(raw_gain));
    }
}

pub(in crate::vae) fn bounded_latent_skip_mix(
    projected: Tensor<3>,
    raw_gain: Tensor<1>,
    max_gain: DecoderLatentSkipGain,
) -> Tensor<3> {
    let gain = tanh(raw_gain).mul_scalar(max_gain.get()).reshape([1, 1, 1]);
    tanh(projected).mul(gain)
}

fn bounded_maximum_gain_logits(
    projected: Tensor<3>,
    frame_factor: usize,
    max_gain: DecoderLatentSkipGain,
    expansion: LatentSkipFrameExpansion,
) -> BoundedMaximumGainLogits {
    let bounded = tanh(projected);
    BoundedMaximumGainLogits {
        positive: expand_frames(
            bounded.clone().mul_scalar(max_gain.get()),
            frame_factor,
            expansion,
        ),
        negative: expand_frames(bounded.mul_scalar(-max_gain.get()), frame_factor, expansion),
    }
}

fn expand_frames(
    values: Tensor<3>,
    factor: usize,
    expansion: LatentSkipFrameExpansion,
) -> Tensor<3> {
    match expansion {
        LatentSkipFrameExpansion::Repeated => repeat_frames(values, factor),
        LatentSkipFrameExpansion::PhaseExpanded => phase_expand_frames(values, factor),
    }
}

pub(super) struct LatentSkipLogits {
    pub(super) without: Tensor<3>,
    // Keep the evaluation-only tensors off the ordinary and ablation paths.
    pub(super) forced_gain: Option<Box<ForcedGainLogits>>,
}

pub(super) struct ForcedGainLogits {
    pub(super) maximum: BoundedMaximumGainLogits,
    pub(super) projection_decomposition: Option<BoundedProjectionDecompositionLogits>,
}

impl LatentSkipLogits {
    pub(super) fn ablation(without: Tensor<3>) -> Self {
        Self {
            without,
            forced_gain: None,
        }
    }

    pub(super) fn map(
        self,
        output: &impl Fn(Tensor<3>) -> DecoderFineDetailOutput,
    ) -> LatentSkipFineDetail {
        LatentSkipFineDetail {
            without: output(self.without),
            forced_gain: self.forced_gain.map(|forced| {
                Box::new(ForcedGainFineDetail {
                    maximum: forced.maximum.map(output),
                    projection_decomposition: forced
                        .projection_decomposition
                        .map(|decomposition| decomposition.map(output)),
                })
            }),
        }
    }
}

pub(super) struct BoundedLatentSkipLogits {
    pub(super) combined: Tensor<3>,
    pub(super) maximum_gain: BoundedMaximumGainLogits,
    pub(super) projection_decomposition: Option<BoundedProjectionDecompositionLogits>,
}

pub(super) struct BoundedMaximumGainLogits {
    positive: Tensor<3>,
    negative: Tensor<3>,
}

impl BoundedMaximumGainLogits {
    pub(super) fn with_base(self, base: Tensor<3>) -> Self {
        Self {
            positive: base.clone() + self.positive,
            negative: base + self.negative,
        }
    }

    fn map(
        self,
        output: &impl Fn(Tensor<3>) -> DecoderFineDetailOutput,
    ) -> BoundedMaximumGainFineDetail {
        BoundedMaximumGainFineDetail::new(output(self.positive), output(self.negative))
    }
}

pub(super) struct BoundedProjectionDecompositionLogits {
    weight_only: BoundedMaximumGainLogits,
    temporally_centered_weight_only: BoundedMaximumGainLogits,
    bias_only: BoundedMaximumGainLogits,
}

impl BoundedProjectionDecompositionLogits {
    pub(super) fn with_base(self, base: Tensor<3>) -> Self {
        Self {
            weight_only: self.weight_only.with_base(base.clone()),
            temporally_centered_weight_only: self
                .temporally_centered_weight_only
                .with_base(base.clone()),
            bias_only: self.bias_only.with_base(base),
        }
    }

    fn map(
        self,
        output: &impl Fn(Tensor<3>) -> DecoderFineDetailOutput,
    ) -> BoundedProjectionDecompositionFineDetail {
        BoundedProjectionDecompositionFineDetail::new(
            self.weight_only.map(output),
            self.temporally_centered_weight_only.map(output),
            self.bias_only.map(output),
        )
    }
}
