use burn::prelude::*;
use burn::tensor::activation::{silu, tanh};

use crate::causal::CausalConv1d;

use super::output::{FineDetailOutputs, LatentSkipFineDetail, direct_waveform_output};
use super::{
    Decoder, DecoderEnergyEnvelopeConfig, DecoderEnergyEnvelopeOutput, DecoderFineDetailConfig,
    DecoderFineDetailHead, DecoderFineDetailOutput, DecoderLatentSkipAblationOutput, DecoderOutput,
};

mod carrier;
mod latent_skip;

#[cfg(test)]
pub(in crate::vae) use carrier::test_shape_and_level_amplitudes;
pub(super) use latent_skip::BoundedLatentSkip;
#[cfg(test)]
pub(in crate::vae) use latent_skip::bounded_latent_skip_mix;
use latent_skip::{ForcedGainLogits, LatentSkipLogits};

/// A dedicated pointwise network for the fine-detail residual logits.
///
/// A stack of kernel-1 causal convs with `silu` between them (none after the last,
/// so the output stays raw logits for the branch's own `tanh`/`max_abs` bounding).
/// Pointwise, so it is stateless across time: refining is exact on any framing, which
/// is what lets the decoder apply it on both the full and the streamed path with no
/// cache while keeping streaming bit-exact. Built only for
/// a dedicated [`DecoderFineDetailHead`] variant, so `layers` is always non-empty.
#[derive(Module, Debug)]
pub struct FineDetailMlp {
    layers: Vec<CausalConv1d>,
}

impl FineDetailMlp {
    pub(super) fn new(layers: Vec<CausalConv1d>) -> Self {
        Self { layers }
    }

    /// Map pointwise features to `[batch, fine_detail_width, frames]` logits.
    fn forward(&self, features: Tensor<3>) -> Tensor<3> {
        let mut h = features;
        for (i, conv) in self.layers.iter().enumerate() {
            if i > 0 {
                h = silu(h);
            }
            h = conv.forward_prevalidated(h);
        }
        h
    }
}

pub(in crate::vae) fn repeat_frames(values: Tensor<3>, factor: usize) -> Tensor<3> {
    let [batch, channels, frames] = values.dims();
    let expanded: Tensor<4> = values.unsqueeze_dim(3).repeat_dim(3, factor);
    expanded.reshape([batch, channels, frames * factor])
}

pub(in crate::vae) fn phase_expand_frames(values: Tensor<3>, factor: usize) -> Tensor<3> {
    let [batch, expanded_channels, frames] = values.dims();
    assert!(factor > 0, "phase expansion factor must be positive");
    assert!(
        expanded_channels.is_multiple_of(factor),
        "phase-expanded channels {expanded_channels} must be divisible by factor {factor}"
    );
    let channels = expanded_channels / factor;
    values
        .reshape([batch, channels, factor, frames])
        .swap_dims(2, 3)
        .reshape([batch, channels, frames * factor])
}

impl Decoder {
    fn fine_detail_logits(
        &self,
        body: Option<&Tensor<3>>,
        latent: Option<&Tensor<3>>,
        shared_logits: &Tensor<3>,
        offset: &mut usize,
        width: usize,
        latent_skip_retention: LatentSkipRetention,
    ) -> FineDetailLogits {
        match (
            &self.fine_detail_head_kind,
            &self.fine_detail_head,
            &self.fine_detail_latent_skip,
            &self.fine_detail_bounded_latent_skip,
        ) {
            (DecoderFineDetailHead::Shared, None, None, None) => {
                let logits = shared_logits.clone().narrow(1, *offset, width);
                *offset += width;
                FineDetailLogits::combined(logits)
            }
            (DecoderFineDetailHead::Mlp { .. }, Some(mlp), None, None) => {
                let logits = shared_logits.clone().narrow(1, *offset, width);
                *offset += width;
                FineDetailLogits::combined(mlp.forward(logits))
            }
            (DecoderFineDetailHead::BodyMlp { .. }, Some(mlp), None, None) => {
                FineDetailLogits::combined(
                    mlp.forward(
                        body.expect("body-feature head requires the decoder body tap")
                            .clone(),
                    ),
                )
            }
            (
                DecoderFineDetailHead::LatentSkipMlp { .. }
                | DecoderFineDetailHead::IdentityLatentSkipMlp { .. },
                Some(mlp),
                Some(skip),
                None,
            ) => {
                let logits = shared_logits.clone().narrow(1, *offset, width);
                *offset += width;
                let refined = mlp.forward(logits);
                let projected = skip.forward_prevalidated(
                    latent
                        .expect("latent-skip head requires the decoder input")
                        .clone(),
                );
                let without_latent_skip = latent_skip_retention
                    .retains_ablation()
                    .then(|| refined.clone());
                FineDetailLogits {
                    combined: refined + repeat_frames(projected, self.total_upsample),
                    latent_skip: without_latent_skip.map(LatentSkipLogits::ablation),
                }
            }
            (
                DecoderFineDetailHead::BoundedLatentSkipMlp { .. }
                | DecoderFineDetailHead::BiasFreeBoundedLatentSkipMlp { .. }
                | DecoderFineDetailHead::PhaseExpandedBoundedLatentSkipMlp { .. },
                Some(mlp),
                None,
                Some(skip),
            ) => {
                let logits = shared_logits.clone().narrow(1, *offset, width);
                *offset += width;
                let refined = mlp.forward(logits);
                let latent = latent
                    .expect("bounded latent-skip head requires the decoder input")
                    .clone();
                let expansion = if self.fine_detail_head_kind.uses_phase_expanded_latent_skip() {
                    LatentSkipFrameExpansion::PhaseExpanded
                } else {
                    LatentSkipFrameExpansion::Repeated
                };
                if latent_skip_retention.retains_forced_gain() {
                    let skip = skip.forward_attributed(latent, self.total_upsample, expansion);
                    FineDetailLogits {
                        combined: refined.clone() + skip.combined,
                        latent_skip: Some(LatentSkipLogits {
                            without: refined.clone(),
                            forced_gain: Some(Box::new(ForcedGainLogits {
                                maximum: skip.maximum_gain.with_base(refined.clone()),
                                projection_decomposition: skip
                                    .projection_decomposition
                                    .map(|decomposition| decomposition.with_base(refined)),
                            })),
                        }),
                    }
                } else if latent_skip_retention.retains_ablation() {
                    let combined =
                        refined.clone() + skip.forward(latent, self.total_upsample, expansion);
                    FineDetailLogits {
                        combined,
                        latent_skip: Some(LatentSkipLogits::ablation(refined)),
                    }
                } else {
                    FineDetailLogits {
                        combined: refined + skip.forward(latent, self.total_upsample, expansion),
                        latent_skip: None,
                    }
                }
            }
            _ => unreachable!("validated fine-detail head kind and module must agree"),
        }
    }

    pub(super) fn split_head(
        &self,
        body: Option<Tensor<3>>,
        latent: Option<Tensor<3>>,
        shared_logits: Tensor<3>,
    ) -> DecoderOutput {
        self.split_head_inner(body, latent, shared_logits, LatentSkipRetention::None)
            .0
    }

    pub(super) fn split_head_with_ablation(
        &self,
        body: Option<Tensor<3>>,
        latent: Option<Tensor<3>>,
        shared_logits: Tensor<3>,
    ) -> DecoderLatentSkipAblationOutput {
        let (output, latent_skip) =
            self.split_head_inner(body, latent, shared_logits, LatentSkipRetention::Ablation);
        DecoderLatentSkipAblationOutput::new(output, latent_skip)
    }

    pub(super) fn split_head_inner(
        &self,
        body: Option<Tensor<3>>,
        latent: Option<Tensor<3>>,
        shared_logits: Tensor<3>,
        latent_skip_retention: LatentSkipRetention,
    ) -> (DecoderOutput, Option<LatentSkipFineDetail>) {
        let [batch, channels, frames] = shared_logits.dims();
        assert_eq!(
            channels, self.shared_head_channels,
            "decoder shared head emitted {channels} channels, expected {}",
            self.shared_head_channels
        );
        let (amplitudes, mut offset) = self.carrier_amplitudes(&shared_logits);
        let fine_detail = match self.fine_detail {
            DecoderFineDetailConfig::Disabled => FineDetailOutputs::disabled(),
            DecoderFineDetailConfig::DirectWaveform {
                channels,
                samples_per_frame,
                max_abs,
            } => {
                let width = channels * samples_per_frame;
                self.fine_detail_logits(
                    body.as_ref(),
                    latent.as_ref(),
                    &shared_logits,
                    &mut offset,
                    width,
                    latent_skip_retention,
                )
                .map(|logits| {
                    direct_waveform_output(
                        logits,
                        batch,
                        channels,
                        frames,
                        samples_per_frame,
                        max_abs,
                    )
                })
            }
            DecoderFineDetailConfig::HarmonicSource {
                channels,
                partials,
                samples_per_frame,
                fundamental_hz,
                stretch,
                max_abs,
            } => {
                let width = channels * partials;
                self.fine_detail_logits(
                    body.as_ref(),
                    latent.as_ref(),
                    &shared_logits,
                    &mut offset,
                    width,
                    latent_skip_retention,
                )
                .map(|envelopes| DecoderFineDetailOutput::HarmonicSource {
                    envelopes,
                    partials,
                    samples_per_frame,
                    fundamental_hz,
                    stretch,
                    max_abs,
                })
            }
        };
        let energy_envelope = match self.energy_envelope {
            DecoderEnergyEnvelopeConfig::Disabled => DecoderEnergyEnvelopeOutput::Disabled,
            DecoderEnergyEnvelopeConfig::PerChannel { channels, max_gain } => {
                let gains = shared_logits.narrow(1, offset, channels);
                offset += channels;
                let gains = tanh(gains).mul_scalar(max_gain.ln()).exp();
                DecoderEnergyEnvelopeOutput::PerChannel { gains }
            }
        };
        debug_assert_eq!(offset, channels);
        let (fine_detail, latent_skip) = fine_detail.into_parts();
        (
            DecoderOutput::new(
                amplitudes,
                self.carrier.channels(),
                fine_detail,
                energy_envelope,
                self.noise_band_gain,
            ),
            latent_skip,
        )
    }
}

#[derive(Clone, Copy)]
pub(super) enum LatentSkipFrameExpansion {
    Repeated,
    PhaseExpanded,
}

#[derive(Clone, Copy)]
pub(super) enum LatentSkipRetention {
    None,
    Ablation,
    Attribution,
}

impl LatentSkipRetention {
    fn retains_ablation(self) -> bool {
        !matches!(self, Self::None)
    }

    fn retains_forced_gain(self) -> bool {
        matches!(self, Self::Attribution)
    }
}

struct FineDetailLogits {
    combined: Tensor<3>,
    latent_skip: Option<LatentSkipLogits>,
}

impl FineDetailLogits {
    fn combined(combined: Tensor<3>) -> Self {
        Self {
            combined,
            latent_skip: None,
        }
    }

    fn map(self, output: impl Fn(Tensor<3>) -> DecoderFineDetailOutput) -> FineDetailOutputs {
        FineDetailOutputs::new(
            output(self.combined),
            self.latent_skip.map(|latent_skip| latent_skip.map(&output)),
        )
    }
}
