use helena::{Continuous, Latent, Result};
use helena_model::DecoderBoundedLatentSkipCounterfactual;

use super::attribution::{
    VaeDecodeAttributionParts, body_film_modulation_stats_batch, energy_envelope_stats_batch,
    input_film_modulation_stats_batch,
};
use super::batch::UploadedDecodeBatch;
use super::{
    VaeBoundedLatentSkipAttribution, VaeBoundedLatentSkipCounterfactual,
    VaeBoundedLatentSkipProjectionDecomposition, VaeCarrierProjectionAttribution, VaeCodec,
    VaeDecodeAttribution, VaeDecodeInput, VaeDecoderBodyFilmAttribution,
    VaeDecoderInputFilmAttribution, VaeLatentSkipAttribution,
};

impl VaeCodec {
    fn pcm_batch_from_bounded_counterfactual(
        &self,
        counterfactual: &DecoderBoundedLatentSkipCounterfactual,
        expected_batch: usize,
        label: &str,
    ) -> Result<Vec<VaeBoundedLatentSkipCounterfactual>> {
        let positive = self.pcm_batch_from_channel_major(
            counterfactual.positive_maximum_effect().clone(),
            expected_batch,
            &format!("{label} positive-maximum effect"),
        )?;
        let negative = self.pcm_batch_from_channel_major(
            counterfactual.negative_maximum_effect().clone(),
            expected_batch,
            &format!("{label} negative-maximum effect"),
        )?;
        Ok(positive
            .into_iter()
            .zip(negative)
            .map(|(positive, negative)| VaeBoundedLatentSkipCounterfactual::new(positive, negative))
            .collect())
    }

    /// Decode same-shaped latents and report the decoder strata that produced each waveform.
    pub fn decode_attribution_batch(
        &self,
        latents: &[Latent<Continuous>],
    ) -> Result<Vec<VaeDecodeAttribution>> {
        let inputs = latents
            .iter()
            .map(VaeDecodeInput::latent_only)
            .collect::<Vec<_>>();
        self.decode_attribution_conditioned_batch(&inputs)
    }

    /// Decode same-shaped inputs and report the decoder strata that produced each waveform.
    pub fn decode_attribution_conditioned_batch(
        &self,
        inputs: &[VaeDecodeInput<'_>],
    ) -> Result<Vec<VaeDecodeAttribution>> {
        let Some(UploadedDecodeBatch {
            z,
            conditioning,
            batch_size,
        }) = self.upload_decode_batch(inputs)?
        else {
            return Ok(Vec::new());
        };
        let input = self.vae.decoder_input(z, conditioning)?;
        let attributed_output = self.vae.decoder().forward_attributed_input(input)?;
        let output = attributed_output.output();
        let carrier = self.pcm_batch_from_channel_major(
            output.render_carrier(self.vae.synth())?,
            batch_size,
            "decoded VAE carrier stratum",
        )?;
        let carrier_projection =
            attributed_output.render_carrier_projection_attribution(self.vae.synth())?;
        let carrier_weight_only = self.pcm_batch_from_channel_major(
            carrier_projection.weight_only().clone(),
            batch_size,
            "decoded VAE carrier with weight-only output projection",
        )?;
        let carrier_centered_weight_only = self.pcm_batch_from_channel_major(
            carrier_projection.temporally_centered_weight_only().clone(),
            batch_size,
            "decoded VAE carrier with temporally-centered weight-only output projection",
        )?;
        let carrier_bias_only = self.pcm_batch_from_channel_major(
            carrier_projection.bias_only().clone(),
            batch_size,
            "decoded VAE carrier with bias-only output projection",
        )?;
        let carrier_projection = carrier_weight_only
            .into_iter()
            .zip(carrier_centered_weight_only)
            .zip(carrier_bias_only)
            .map(
                |((weight_only, temporally_centered_weight_only), bias_only)| {
                    VaeCarrierProjectionAttribution::new(
                        weight_only,
                        temporally_centered_weight_only,
                        bias_only,
                    )
                },
            )
            .collect::<Vec<_>>();
        let fine_detail = match output.render_fine_detail(self.vae.synth())? {
            Some(waveform) => self
                .pcm_batch_from_channel_major(
                    waveform,
                    batch_size,
                    "decoded VAE fine-detail stratum",
                )?
                .into_iter()
                .map(Some)
                .collect(),
            None => vec![None; batch_size],
        };
        let latent_skip = match attributed_output
            .render_latent_skip_attribution(self.vae.synth())?
        {
            Some(attribution) => {
                let without_skip = self.pcm_batch_from_channel_major(
                    attribution.fine_detail_without_latent_skip().clone(),
                    batch_size,
                    "decoded VAE fine-detail stratum without latent skip",
                )?;
                let effect = self.pcm_batch_from_channel_major(
                    attribution.effect().clone(),
                    batch_size,
                    "decoded VAE latent-skip effect",
                )?;
                let bounded = match (
                    attribution.bounded_maximum_gain(),
                    self.bounded_latent_skip_gain,
                ) {
                    (Some(maximum), Some(gain)) => {
                        let maximum = self.pcm_batch_from_bounded_counterfactual(
                            maximum,
                            batch_size,
                            "decoded VAE latent-skip",
                        )?;
                        let projection_decomposition =
                            match attribution.bounded_projection_decomposition() {
                                Some(decomposition) => {
                                    let weight_only = self.pcm_batch_from_bounded_counterfactual(
                                        decomposition.weight_only(),
                                        batch_size,
                                        "decoded VAE weight-only latent-skip",
                                    )?;
                                    let temporally_centered_weight_only = self
                                    .pcm_batch_from_bounded_counterfactual(
                                        decomposition.temporally_centered_weight_only(),
                                        batch_size,
                                        "decoded VAE temporally-centered weight-only latent-skip",
                                    )?;
                                    let bias_only = self.pcm_batch_from_bounded_counterfactual(
                                        decomposition.bias_only(),
                                        batch_size,
                                        "decoded VAE bias-only latent-skip",
                                    )?;
                                    weight_only
                                        .into_iter()
                                        .zip(temporally_centered_weight_only)
                                        .zip(bias_only)
                                        .map(|((weight_only, centered_weight_only), bias_only)| {
                                            Some(VaeBoundedLatentSkipProjectionDecomposition::new(
                                                weight_only,
                                                centered_weight_only,
                                                bias_only,
                                            ))
                                        })
                                        .collect()
                                }
                                None => vec![None; batch_size],
                            };
                        maximum
                            .into_iter()
                            .zip(projection_decomposition)
                            .map(|(maximum, projection_decomposition)| {
                                Some(VaeBoundedLatentSkipAttribution::new(
                                    gain,
                                    maximum,
                                    projection_decomposition,
                                ))
                            })
                            .collect::<Vec<_>>()
                    }
                    (None, None) => vec![None; batch_size],
                    _ => unreachable!(
                        "decoder bounded-gain snapshot and attributed head kind must agree"
                    ),
                };
                without_skip
                    .into_iter()
                    .zip(effect)
                    .zip(bounded)
                    .map(|((without_skip, effect), bounded)| {
                        Some(VaeLatentSkipAttribution::new(without_skip, effect, bounded))
                    })
                    .collect()
            }
            None => vec![None; batch_size],
        };
        let input_film = match attributed_output.render_input_film_attribution(self.vae.synth())? {
            Some(attribution) => {
                let without_input_film = self.pcm_batch_from_channel_major(
                    attribution.waveform_without_input_film().clone(),
                    batch_size,
                    "decoded VAE waveform without input FiLM",
                )?;
                let total_effect = self.pcm_batch_from_channel_major(
                    attribution.total_effect().clone(),
                    batch_size,
                    "decoded VAE input FiLM total effect",
                )?;
                let with_zero_conditioning = self.pcm_batch_from_channel_major(
                    attribution.waveform_with_zero_conditioning().clone(),
                    batch_size,
                    "decoded VAE waveform with zero-conditioned input FiLM",
                )?;
                let zero_conditioning_effect = self.pcm_batch_from_channel_major(
                    attribution.zero_conditioning_effect().clone(),
                    batch_size,
                    "decoded VAE input FiLM zero-conditioning effect",
                )?;
                let feature_effect = self.pcm_batch_from_channel_major(
                    attribution.feature_effect().clone(),
                    batch_size,
                    "decoded VAE input FiLM feature effect",
                )?;
                let modulation =
                    input_film_modulation_stats_batch(attribution.modulation(), batch_size)?;
                without_input_film
                    .into_iter()
                    .zip(with_zero_conditioning)
                    .zip(total_effect)
                    .zip(zero_conditioning_effect)
                    .zip(feature_effect)
                    .zip(modulation)
                    .map(
                        |(
                            ((((without, with_zero), total), zero_conditioning), feature),
                            modulation,
                        )| {
                            Some(VaeDecoderInputFilmAttribution::new(
                                without,
                                with_zero,
                                total,
                                zero_conditioning,
                                feature,
                                modulation,
                            ))
                        },
                    )
                    .collect()
            }
            None => vec![None; batch_size],
        };
        let body_film = match attributed_output.render_body_film_attribution(self.vae.synth())? {
            Some(attribution) => {
                let without_body_film = self.pcm_batch_from_channel_major(
                    attribution.waveform_without_body_film().clone(),
                    batch_size,
                    "decoded VAE waveform without body FiLM",
                )?;
                let total_effect = self.pcm_batch_from_channel_major(
                    attribution.total_effect().clone(),
                    batch_size,
                    "decoded VAE body FiLM total effect",
                )?;
                let with_zero_conditioning = self.pcm_batch_from_channel_major(
                    attribution.waveform_with_zero_conditioning().clone(),
                    batch_size,
                    "decoded VAE waveform with zero-conditioned body FiLM",
                )?;
                let zero_conditioning_effect = self.pcm_batch_from_channel_major(
                    attribution.zero_conditioning_effect().clone(),
                    batch_size,
                    "decoded VAE body FiLM zero-conditioning effect",
                )?;
                let feature_effect = self.pcm_batch_from_channel_major(
                    attribution.feature_effect().clone(),
                    batch_size,
                    "decoded VAE body FiLM feature effect",
                )?;
                let modulation =
                    body_film_modulation_stats_batch(attribution.modulation(), batch_size)?;
                without_body_film
                    .into_iter()
                    .zip(with_zero_conditioning)
                    .zip(total_effect)
                    .zip(zero_conditioning_effect)
                    .zip(feature_effect)
                    .zip(modulation)
                    .map(
                        |(
                            ((((without, with_zero), total), zero_conditioning), feature),
                            modulation,
                        )| {
                            Some(VaeDecoderBodyFilmAttribution::new(
                                without,
                                with_zero,
                                total,
                                zero_conditioning,
                                feature,
                                modulation,
                            ))
                        },
                    )
                    .collect()
            }
            None => vec![None; batch_size],
        };
        let energy_envelope = energy_envelope_stats_batch(output.energy_envelope(), batch_size)?;
        let waveform = self.pcm_batch_from_channel_major(
            attributed_output
                .into_output()
                .into_waveform(self.vae.synth())?,
            batch_size,
            "decoded VAE waveform",
        )?;

        Ok(waveform
            .into_iter()
            .zip(carrier)
            .zip(carrier_projection)
            .zip(fine_detail)
            .zip(latent_skip)
            .zip(input_film)
            .zip(body_film)
            .zip(energy_envelope)
            .map(
                |(
                    (
                        (
                            ((((waveform, carrier), carrier_projection), fine_detail), latent_skip),
                            input_film,
                        ),
                        body_film,
                    ),
                    energy_envelope,
                )| {
                    VaeDecodeAttribution::from(VaeDecodeAttributionParts {
                        waveform,
                        carrier,
                        carrier_projection,
                        fine_detail,
                        latent_skip,
                        input_film,
                        body_film,
                        energy_envelope,
                    })
                },
            )
            .collect())
    }
}
