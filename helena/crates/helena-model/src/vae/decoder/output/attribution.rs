use burn::prelude::*;
use helena::Result;

use crate::noiseband::NoiseBandSynth;

use super::super::conditioning::{DecoderBodyFilmModulation, DecoderInputFilmModulation};
use super::{
    BoundedMaximumGainFineDetail, CarrierProjectionOutputs, DecoderEnergyEnvelopeOutput,
    DecoderFineDetailOutput, DecoderOutput, LatentSkipFineDetail, render_carrier_amplitudes,
    render_fine_detail_output,
};

/// Full decoder output plus the counterfactual needed to isolate a latent skip.
///
/// This value is produced only by [`super::super::Decoder::forward_attributed`]. Ordinary
/// training forwards do not retain or render the ablated branch.
pub struct DecoderAttributedOutput {
    output: DecoderOutput,
    latent_skip: Option<LatentSkipFineDetail>,
    carrier_projection: CarrierProjectionOutputs,
    input_film: Option<InputFilmOutputs>,
    body_film: Option<BodyFilmOutputs>,
}

/// Decoder output retaining only the post-bound latent-skip ablation.
///
/// This is the training-side counterpart to [`DecoderAttributedOutput`]. It
/// deliberately omits the two forced-gain evaluation branches.
pub struct DecoderLatentSkipAblationOutput {
    output: DecoderOutput,
    without_latent_skip: Option<DecoderFineDetailOutput>,
}

impl DecoderLatentSkipAblationOutput {
    pub(in crate::vae::decoder) fn new(
        output: DecoderOutput,
        latent_skip: Option<LatentSkipFineDetail>,
    ) -> Self {
        Self {
            output,
            without_latent_skip: latent_skip.map(|skip| skip.without),
        }
    }

    /// Render the fine-detail stratum with the latent skip removed.
    pub fn render_fine_detail_without_latent_skip(
        &self,
        synth: &NoiseBandSynth,
    ) -> Result<Option<Tensor<3>>> {
        let Some(without) = &self.without_latent_skip else {
            return Ok(None);
        };
        self.output.validate_synth(synth)?;
        render_fine_detail_output(synth, without, &self.output.energy_envelope)
    }

    /// Consume into the ordinary decoder output.
    pub fn into_output(self) -> DecoderOutput {
        self.output
    }
}

impl DecoderAttributedOutput {
    pub(in crate::vae::decoder) fn new(
        output: DecoderOutput,
        latent_skip: Option<LatentSkipFineDetail>,
        carrier_projection: CarrierProjectionOutputs,
    ) -> Self {
        Self {
            output,
            latent_skip,
            carrier_projection,
            input_film: None,
            body_film: None,
        }
    }

    pub(in crate::vae::decoder) fn with_input_film(mut self, input_film: InputFilmOutputs) -> Self {
        self.input_film = Some(input_film);
        self
    }

    pub(in crate::vae::decoder) fn with_body_film(mut self, body_film: BodyFilmOutputs) -> Self {
        self.body_film = Some(body_film);
        self
    }

    /// Borrow the ordinary decoder output.
    pub fn output(&self) -> &DecoderOutput {
        &self.output
    }

    /// Render carrier counterfactuals for the final shared projection.
    ///
    /// Each counterfactual keeps the trained amplitude activation, carrier gain,
    /// noise synth, and output-energy envelope. The three reads are diagnostic
    /// functions, not an additive decomposition when activation is nonlinear.
    pub fn render_carrier_projection_attribution(
        &self,
        synth: &NoiseBandSynth,
    ) -> Result<DecoderCarrierProjectionAttribution> {
        self.output.validate_synth(synth)?;
        let render = |amplitudes: &Tensor<3>| {
            render_carrier_amplitudes(
                synth,
                amplitudes.clone(),
                self.output.noise_band_gain,
                &self.output.energy_envelope,
            )
        };
        Ok(DecoderCarrierProjectionAttribution {
            weight_only: render(&self.carrier_projection.weight_only)?,
            temporally_centered_weight_only: render(
                &self.carrier_projection.temporally_centered_weight_only,
            )?,
            bias_only: render(&self.carrier_projection.bias_only)?,
        })
    }

    /// Render the post-bound latent-skip ablation and exact skip effect.
    ///
    /// Both tensors include the output-energy envelope. Their sum reconstructs the
    /// combined fine-detail stratum within floating-point roundoff, including
    /// nonlinear interaction at the residual bound. Returns `None` when the
    /// configured head has no latent skip.
    pub fn render_latent_skip_attribution(
        &self,
        synth: &NoiseBandSynth,
    ) -> Result<Option<DecoderLatentSkipAttribution>> {
        let Some(latent_skip) = &self.latent_skip else {
            return Ok(None);
        };
        let combined = self
            .output
            .render_fine_detail(synth)?
            .expect("latent-skip attribution requires a fine-detail stratum");
        let Some(without_skip) =
            render_fine_detail_output(synth, &latent_skip.without, &self.output.energy_envelope)?
        else {
            return Ok(None);
        };
        let effect = combined - without_skip.clone();
        let render = |maximum: &BoundedMaximumGainFineDetail| {
            render_bounded_latent_skip_counterfactual(
                synth,
                maximum,
                &self.output.energy_envelope,
                &without_skip,
            )
        };
        let bounded = if let Some(forced) = &latent_skip.forced_gain {
            let maximum_gain = render(&forced.maximum)?;
            let projection_decomposition = if let Some(parts) = &forced.projection_decomposition {
                Some(DecoderBoundedLatentSkipProjectionDecomposition {
                    weight_only: render(&parts.weight_only)?,
                    temporally_centered_weight_only: render(
                        &parts.temporally_centered_weight_only,
                    )?,
                    bias_only: render(&parts.bias_only)?,
                })
            } else {
                None
            };
            Some(DecoderBoundedLatentSkipAttribution {
                maximum_gain,
                projection_decomposition,
            })
        } else {
            None
        };
        Ok(Some(DecoderLatentSkipAttribution {
            fine_detail_without_latent_skip: without_skip,
            effect,
            bounded,
        }))
    }

    /// Render the decoder-input FiLM ablation and zero-conditioning
    /// counterfactual.
    ///
    /// The three waveform effects telescope exactly: the total FiLM effect is
    /// the zero-conditioning effect plus the feature-dependent effect. Returns
    /// `None` when the decoder has no input FiLM projection.
    pub fn render_input_film_attribution(
        &self,
        synth: &NoiseBandSynth,
    ) -> Result<Option<DecoderInputFilmAttribution>> {
        let Some(input_film) = &self.input_film else {
            return Ok(None);
        };
        let waveform = render_output_waveform(&self.output, synth)?;
        let without_input_film = render_output_waveform(&input_film.without_input_film, synth)?;
        let with_zero_conditioning =
            render_output_waveform(&input_film.with_zero_conditioning, synth)?;
        Ok(Some(DecoderInputFilmAttribution {
            total_effect: waveform.clone() - without_input_film.clone(),
            feature_effect: waveform - with_zero_conditioning.clone(),
            zero_conditioning_effect: with_zero_conditioning.clone() - without_input_film.clone(),
            waveform_with_zero_conditioning: with_zero_conditioning,
            waveform_without_input_film: without_input_film,
            modulation: input_film.modulation.clone(),
        }))
    }

    /// Render post-upsampling body FiLM ablation and zero-conditioning
    /// counterfactuals.
    pub fn render_body_film_attribution(
        &self,
        synth: &NoiseBandSynth,
    ) -> Result<Option<DecoderBodyFilmAttribution>> {
        let Some(body_film) = &self.body_film else {
            return Ok(None);
        };
        let waveform = render_output_waveform(&self.output, synth)?;
        let without_body_film = render_output_waveform(&body_film.without_body_film, synth)?;
        let with_zero_conditioning =
            render_output_waveform(&body_film.with_zero_conditioning, synth)?;
        Ok(Some(DecoderBodyFilmAttribution {
            total_effect: waveform.clone() - without_body_film.clone(),
            feature_effect: waveform - with_zero_conditioning.clone(),
            zero_conditioning_effect: with_zero_conditioning.clone() - without_body_film.clone(),
            waveform_with_zero_conditioning: with_zero_conditioning,
            waveform_without_body_film: without_body_film,
            modulation: body_film.modulation.clone(),
        }))
    }

    /// Consume into the ordinary decoder output.
    pub fn into_output(self) -> DecoderOutput {
        self.output
    }
}

/// Waveform and body-feature attribution for post-upsampling FiLM.
pub struct DecoderBodyFilmAttribution {
    waveform_without_body_film: Tensor<3>,
    waveform_with_zero_conditioning: Tensor<3>,
    total_effect: Tensor<3>,
    zero_conditioning_effect: Tensor<3>,
    feature_effect: Tensor<3>,
    modulation: DecoderBodyFilmModulation,
}

impl DecoderBodyFilmAttribution {
    /// Decoded waveform with body FiLM replaced by the identity transform.
    pub fn waveform_without_body_film(&self) -> &Tensor<3> {
        &self.waveform_without_body_film
    }

    /// Decoded waveform with zero-valued features applied through body FiLM.
    pub fn waveform_with_zero_conditioning(&self) -> &Tensor<3> {
        &self.waveform_with_zero_conditioning
    }

    /// Exact waveform change from the trained FiLM transform.
    pub fn total_effect(&self) -> &Tensor<3> {
        &self.total_effect
    }

    /// Waveform change caused by the FiLM response to zero-valued features.
    pub fn zero_conditioning_effect(&self) -> &Tensor<3> {
        &self.zero_conditioning_effect
    }

    /// Exact waveform change from the provided features beyond the
    /// zero-conditioning response.
    pub fn feature_effect(&self) -> &Tensor<3> {
        &self.feature_effect
    }

    /// Bounded scale and shift values at the decoder body/head boundary.
    pub fn modulation(&self) -> &DecoderBodyFilmModulation {
        &self.modulation
    }
}

/// Waveform and latent-space attribution for decoder-input FiLM.
pub struct DecoderInputFilmAttribution {
    waveform_without_input_film: Tensor<3>,
    waveform_with_zero_conditioning: Tensor<3>,
    total_effect: Tensor<3>,
    zero_conditioning_effect: Tensor<3>,
    feature_effect: Tensor<3>,
    modulation: DecoderInputFilmModulation,
}

/// Carrier waveforms produced by isolating the final shared projection's
/// trained weights and bias.
pub struct DecoderCarrierProjectionAttribution {
    weight_only: Tensor<3>,
    temporally_centered_weight_only: Tensor<3>,
    bias_only: Tensor<3>,
}

impl DecoderCarrierProjectionAttribution {
    /// Carrier with the final projection bias excluded.
    pub fn weight_only(&self) -> &Tensor<3> {
        &self.weight_only
    }

    /// Carrier from weight-only logits after centering each body channel in time.
    pub fn temporally_centered_weight_only(&self) -> &Tensor<3> {
        &self.temporally_centered_weight_only
    }

    /// Carrier from the final projection bias with its weights excluded.
    pub fn bias_only(&self) -> &Tensor<3> {
        &self.bias_only
    }
}

impl DecoderInputFilmAttribution {
    /// Decoded waveform with FiLM replaced by the identity transform.
    pub fn waveform_without_input_film(&self) -> &Tensor<3> {
        &self.waveform_without_input_film
    }

    /// Decoded waveform with zero-valued features applied through input FiLM.
    pub fn waveform_with_zero_conditioning(&self) -> &Tensor<3> {
        &self.waveform_with_zero_conditioning
    }

    /// Exact waveform change from the trained FiLM transform.
    pub fn total_effect(&self) -> &Tensor<3> {
        &self.total_effect
    }

    /// Waveform change caused by the FiLM response to zero-valued features.
    pub fn zero_conditioning_effect(&self) -> &Tensor<3> {
        &self.zero_conditioning_effect
    }

    /// Exact waveform change from the provided features beyond the
    /// zero-conditioning response.
    pub fn feature_effect(&self) -> &Tensor<3> {
        &self.feature_effect
    }

    /// Bounded scale and shift values at the decoder latent boundary.
    pub fn modulation(&self) -> &DecoderInputFilmModulation {
        &self.modulation
    }
}

/// Waveform-level contribution of a decoder latent skip.
pub struct DecoderLatentSkipAttribution {
    fine_detail_without_latent_skip: Tensor<3>,
    effect: Tensor<3>,
    bounded: Option<DecoderBoundedLatentSkipAttribution>,
}

struct DecoderBoundedLatentSkipAttribution {
    maximum_gain: DecoderBoundedLatentSkipCounterfactual,
    projection_decomposition: Option<DecoderBoundedLatentSkipProjectionDecomposition>,
}

pub(in crate::vae::decoder) struct InputFilmOutputs {
    without_input_film: DecoderOutput,
    with_zero_conditioning: DecoderOutput,
    modulation: DecoderInputFilmModulation,
}

pub(in crate::vae::decoder) struct BodyFilmOutputs {
    without_body_film: DecoderOutput,
    with_zero_conditioning: DecoderOutput,
    modulation: DecoderBodyFilmModulation,
}

impl BodyFilmOutputs {
    pub(in crate::vae::decoder) fn new(
        without_body_film: DecoderOutput,
        with_zero_conditioning: DecoderOutput,
        modulation: DecoderBodyFilmModulation,
    ) -> Self {
        Self {
            without_body_film,
            with_zero_conditioning,
            modulation,
        }
    }
}

impl InputFilmOutputs {
    pub(in crate::vae::decoder) fn new(
        without_input_film: DecoderOutput,
        with_zero_conditioning: DecoderOutput,
        modulation: DecoderInputFilmModulation,
    ) -> Self {
        Self {
            without_input_film,
            with_zero_conditioning,
            modulation,
        }
    }
}

impl DecoderLatentSkipAttribution {
    /// Fine-detail waveform with the latent projection set to zero.
    pub fn fine_detail_without_latent_skip(&self) -> &Tensor<3> {
        &self.fine_detail_without_latent_skip
    }

    /// Exact additive change from enabling the latent projection.
    pub fn effect(&self) -> &Tensor<3> {
        &self.effect
    }

    /// Effects produced by forcing the bounded projection to each configured
    /// maximum gain, or `None` for an unrestricted latent skip.
    pub fn bounded_maximum_gain(&self) -> Option<&DecoderBoundedLatentSkipCounterfactual> {
        self.bounded.as_ref().map(|bounded| &bounded.maximum_gain)
    }

    /// Two-sided effects from the projection's weight-only and bias-only logits.
    pub fn bounded_projection_decomposition(
        &self,
    ) -> Option<&DecoderBoundedLatentSkipProjectionDecomposition> {
        self.bounded.as_ref()?.projection_decomposition.as_ref()
    }
}

/// Waveform effects from the bounded projection at both configured gain limits.
pub struct DecoderBoundedLatentSkipCounterfactual {
    positive_maximum_effect: Tensor<3>,
    negative_maximum_effect: Tensor<3>,
}

impl DecoderBoundedLatentSkipCounterfactual {
    /// Post-bound effect at the configured positive maximum gain.
    pub fn positive_maximum_effect(&self) -> &Tensor<3> {
        &self.positive_maximum_effect
    }

    /// Post-bound effect at the configured negative maximum gain.
    pub fn negative_maximum_effect(&self) -> &Tensor<3> {
        &self.negative_maximum_effect
    }
}

/// Same-checkpoint counterfactuals for the two projection parameter components.
pub struct DecoderBoundedLatentSkipProjectionDecomposition {
    weight_only: DecoderBoundedLatentSkipCounterfactual,
    temporally_centered_weight_only: DecoderBoundedLatentSkipCounterfactual,
    bias_only: DecoderBoundedLatentSkipCounterfactual,
}

impl DecoderBoundedLatentSkipProjectionDecomposition {
    /// Effects from the trained projection weights with its bias excluded.
    pub fn weight_only(&self) -> &DecoderBoundedLatentSkipCounterfactual {
        &self.weight_only
    }

    /// Effects from projection weights after centering each latent sequence in time.
    pub fn temporally_centered_weight_only(&self) -> &DecoderBoundedLatentSkipCounterfactual {
        &self.temporally_centered_weight_only
    }

    /// Effects from the trained projection bias with its weights excluded.
    pub fn bias_only(&self) -> &DecoderBoundedLatentSkipCounterfactual {
        &self.bias_only
    }
}

fn render_bounded_latent_skip_counterfactual(
    synth: &NoiseBandSynth,
    maximum: &BoundedMaximumGainFineDetail,
    energy_envelope: &DecoderEnergyEnvelopeOutput,
    without_skip: &Tensor<3>,
) -> Result<DecoderBoundedLatentSkipCounterfactual> {
    let positive = render_fine_detail_output(synth, &maximum.positive, energy_envelope)?
        .expect("bounded maximum-gain attribution requires a fine-detail stratum");
    let negative = render_fine_detail_output(synth, &maximum.negative, energy_envelope)?
        .expect("bounded maximum-gain attribution requires a fine-detail stratum");
    Ok(DecoderBoundedLatentSkipCounterfactual {
        positive_maximum_effect: positive - without_skip.clone(),
        negative_maximum_effect: negative - without_skip.clone(),
    })
}

fn render_output_waveform(output: &DecoderOutput, synth: &NoiseBandSynth) -> Result<Tensor<3>> {
    let carrier = output.render_carrier(synth)?;
    Ok(match output.render_fine_detail(synth)? {
        Some(fine_detail) => carrier + fine_detail,
        None => carrier,
    })
}
