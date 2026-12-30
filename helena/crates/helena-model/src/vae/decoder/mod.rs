use burn::prelude::*;
use helena::Result;

use crate::causal::{CausalConv1d, CausalStack, CausalStackCache, CausalWeightNormalization};

mod config;

pub use config::{
    DecoderAmplitudeActivation, DecoderBoundedLatentSkipGain, DecoderCarrierConfig,
    DecoderCarrierLevel, DecoderConfig, DecoderEnergyEnvelopeConfig, DecoderFineDetailConfig,
    DecoderFineDetailHead, DecoderLatentSkipGain, DecoderStageConfig,
};
mod conditioning;

use conditioning::{DecoderBodyFilm, DecoderInputFilm};
pub use conditioning::{DecoderBodyFilmModulation, DecoderInput, DecoderInputFilmModulation};
mod output;

use output::{BodyFilmOutputs, CarrierProjectionOutputs, InputFilmOutputs};
pub use output::{
    DecoderAttributedOutput, DecoderBodyFilmAttribution, DecoderBoundedLatentSkipCounterfactual,
    DecoderBoundedLatentSkipProjectionDecomposition, DecoderCarrierProjectionAttribution,
    DecoderEnergyEnvelopeOutput, DecoderFineDetailOutput, DecoderInputFilmAttribution,
    DecoderLatentSkipAblationOutput, DecoderLatentSkipAttribution, DecoderOutput,
};
mod head;

pub use head::FineDetailMlp;
use head::{BoundedLatentSkip, LatentSkipRetention};
#[cfg(test)]
pub(super) use head::{
    bounded_latent_skip_mix, phase_expand_frames, repeat_frames, test_shape_and_level_amplitudes,
};

/// A causal, streaming-equivalent RAVE-lineage decoder: latent to per-band
/// amplitudes at the amplitude-frame rate.
///
/// `input projection → [sub-pixel upsample → residual stack] × stages → amplitude
/// head`, all held in one [`CausalStack`]. It is the *learned* half of the decoder;
/// the fixed [`NoiseBandSynth`](crate::noiseband::NoiseBandSynth) (`SYNTH-4b`) is its
/// output stage, turning the predicted amplitudes into the waveform via `Σ_b a_b · n_b`.
/// Every layer is a streaming-equivalent [`causal`](crate::causal) primitive, so the
/// block-wise [`forward_streaming`](Self::forward_streaming) amplitudes are a
/// bit-exact slice of the full-sequence [`forward`](Self::forward) amplitudes.
///
/// # No streaming block-length constraint
///
/// Unlike the [`Encoder`](super::Encoder), the decoder imposes *no* constraint on
/// the streaming block length: every stage *upsamples*, so each input frame fans out
/// to exactly `ratio` outputs and a block never splits a resampling period. Its
/// [`CausalStack`] block modulus is therefore `1`. Any latent block length streams
/// correctly. (The noise-synthesis output stage is itself full-sequence - its
/// one-amplitude-frame lookahead, [`DecoderConfig::noiseband_lookahead_frames`],
/// crosses block boundaries; the streamable contract here is over the amplitudes,
/// the learned part.)
///
/// Learnable weights live in the [`Module`](burn::module::Module); the per-stream
/// rolling memory lives in a separate [`DecoderCache`], so one decoder drives many
/// independent streams and the cache never reaches a checkpoint.
#[derive(Module, Debug)]
pub struct Decoder {
    stack: CausalStack,
    input_film: Option<DecoderInputFilm>,
    body_film: Option<DecoderBodyFilm>,
    /// Dedicated pointwise fine-detail network. Stateless across time, so it needs
    /// no streaming cache.
    fine_detail_head: Option<FineDetailMlp>,
    /// Unrestricted or zero-projection latent skip. Frame repetition is stateless.
    fine_detail_latent_skip: Option<CausalConv1d>,
    /// Bounded direct projection and its learned scalar gate. Repetition or
    /// channel-to-time expansion is stateless across time.
    fine_detail_bounded_latent_skip: Option<BoundedLatentSkip>,
    #[module(skip)]
    fine_detail_head_kind: DecoderFineDetailHead,
    #[module(skip)]
    amplitude_activation: DecoderAmplitudeActivation,
    #[module(skip)]
    carrier: DecoderCarrierConfig,
    #[module(skip)]
    fine_detail: DecoderFineDetailConfig,
    #[module(skip)]
    energy_envelope: DecoderEnergyEnvelopeConfig,
    noise_band_gain: f64,
    latent_dim: usize,
    residual_latent_dim: Option<usize>,
    bands: usize,
    total_upsample: usize,
    head_channels: usize,
    shared_head_channels: usize,
    #[module(skip)]
    weight_normalization: CausalWeightNormalization,
}

struct PreparedDecoderInput {
    latent: Tensor<3>,
    latent_skip: Option<Tensor<3>>,
    body_conditioning: Option<Tensor<3>>,
}

impl Decoder {
    fn validate_full_input(&self, input: &DecoderInput) -> Result<()> {
        self.validate_branches(input)?;
        self.stack
            .validate_placement(&input.latent.device(), input.latent.dtype())
    }

    // Streaming validates the stack against its cache. Check every side branch
    // before a FiLM projection or the first update to that cache.
    fn validate_branches(&self, input: &DecoderInput) -> Result<()> {
        DecoderInput::validate_parts(
            &input.latent,
            input.residual_latent.as_ref(),
            input.conditioning.as_ref(),
        )?;
        let device = input.latent.device();
        let dtype = input.latent.dtype();
        self.weight_normalization.validate_precision(dtype)?;
        crate::validate_module_placement(&self.input_film, &device, dtype)?;
        crate::validate_module_placement(&self.body_film, &device, dtype)?;
        crate::validate_module_placement(&self.fine_detail_head, &device, dtype)?;
        crate::validate_module_placement(&self.fine_detail_latent_skip, &device, dtype)?;
        crate::validate_module_placement(&self.fine_detail_bounded_latent_skip, &device, dtype)
    }

    fn prepare_input(&self, input: DecoderInput) -> Result<PreparedDecoderInput> {
        let (latent, latent_skip) = self.prepare_latents(input.latent, input.residual_latent)?;
        let (latent, body_conditioning) =
            match (&self.input_film, &self.body_film, input.conditioning) {
                (None, None, None) => (latent, None),
                (None, None, Some(_)) => {
                    return Err(helena::Error::validation(
                        "unconditioned decoder does not accept FiLM conditioning",
                    ));
                }
                (Some(_), None, None) => {
                    return Err(helena::Error::validation(
                        "frame_energy_film decoder requires frame-rate conditioning",
                    ));
                }
                (Some(film), None, Some(conditioning)) => (film.apply(latent, conditioning)?, None),
                (None, Some(_), None) => {
                    return Err(helena::Error::validation(
                        "frame_energy_body_film decoder requires frame-rate conditioning",
                    ));
                }
                (None, Some(_), Some(conditioning)) => (latent, Some(conditioning)),
                (Some(_), Some(_), _) => {
                    return Err(helena::Error::validation(
                        "decoder cannot combine input and body FiLM",
                    ));
                }
            };
        Ok(PreparedDecoderInput {
            latent,
            latent_skip,
            body_conditioning,
        })
    }

    fn prepare_latents(
        &self,
        latent: Tensor<3>,
        residual_latent: Option<Tensor<3>>,
    ) -> Result<(Tensor<3>, Option<Tensor<3>>)> {
        let [batch, latent_dim, frames] = latent.dims();
        if latent_dim != self.latent_dim {
            return Err(helena::Error::shape(
                vec![batch, self.latent_dim, frames],
                vec![batch, latent_dim, frames],
            ));
        }
        let latent_skip = match (self.residual_latent_dim, residual_latent) {
            (None, None) => self
                .fine_detail_head_kind
                .uses_latent_skip()
                .then(|| latent.clone()),
            (None, Some(_)) => {
                return Err(helena::Error::validation(
                    "shared-latent decoder does not accept a residual-only latent",
                ));
            }
            (Some(_), None) => {
                return Err(helena::Error::validation(
                    "residual-split decoder requires a residual-only latent",
                ));
            }
            (Some(expected_dim), Some(residual)) => {
                let [residual_batch, residual_dim, residual_frames] = residual.dims();
                if residual_batch != batch
                    || residual_dim != expected_dim
                    || residual_frames != frames
                {
                    return Err(helena::Error::shape(
                        vec![batch, expected_dim, frames],
                        vec![residual_batch, residual_dim, residual_frames],
                    ));
                }
                Some(residual)
            }
        };
        Ok((latent, latent_skip))
    }

    /// Width consumed by the input projection. The VAE composition pins whether
    /// this is the posterior alone or the legacy posterior-plus-feature layout.
    pub fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Width of the residual-only latent accepted by this decoder.
    pub fn residual_latent_dim(&self) -> Option<usize> {
        self.residual_latent_dim
    }

    pub(super) fn input_film_feature_dim(&self) -> Option<usize> {
        self.input_film.as_ref().map(DecoderInputFilm::feature_dim)
    }

    pub(super) fn body_film_feature_dim(&self) -> Option<usize> {
        self.body_film.as_ref().map(DecoderBodyFilm::feature_dim)
    }

    /// Per-band amplitude width; the head's output channel count and the bands of
    /// the [`NoiseBandSynth`](crate::noiseband::NoiseBandSynth) it must feed.
    pub fn bands(&self) -> usize {
        self.bands
    }

    /// Total temporal upsampling from the latent rate to the amplitude-frame rate.
    pub fn total_upsample(&self) -> usize {
        self.total_upsample
    }

    /// Activation applied to the head's amplitude logits.
    pub fn amplitude_activation(&self) -> DecoderAmplitudeActivation {
        self.amplitude_activation
    }

    /// Carrier amplitude representation selected by the validated config.
    pub fn carrier(&self) -> DecoderCarrierConfig {
        self.carrier
    }

    /// Optional deterministic fine-detail branch.
    pub fn fine_detail(&self) -> DecoderFineDetailConfig {
        self.fine_detail
    }

    /// Whether a dedicated pointwise network sits on the fine-detail branch.
    pub fn has_dedicated_fine_detail_head(&self) -> bool {
        self.fine_detail_head.is_some()
    }

    /// Fine-detail head architecture selected by the validated config.
    pub fn fine_detail_head(&self) -> &DecoderFineDetailHead {
        &self.fine_detail_head_kind
    }

    /// Optional latent-conditioned output-energy envelope.
    pub fn energy_envelope(&self) -> DecoderEnergyEnvelopeConfig {
        self.energy_envelope
    }

    /// Mix gain applied to the fixed noise-band carrier before the fine-detail
    /// residual is added; `0.0` bypasses the carrier (raw-waveform decoder).
    pub fn noise_band_gain(&self) -> f64 {
        self.noise_band_gain
    }

    /// Total projected output width, including factorized carrier level rows and any
    /// fine-detail or energy branch rows.
    pub fn head_channels(&self) -> usize {
        self.head_channels
    }

    /// Channels emitted by the carrier-owned shared projection. This equals
    /// [`head_channels`](Self::head_channels) unless a body-feature head owns the
    /// fine-detail projection.
    pub fn shared_head_channels(&self) -> usize {
        self.shared_head_channels
    }

    /// Weight reparameterization used by every causal conv in this decoder.
    pub fn weight_normalization(&self) -> CausalWeightNormalization {
        self.weight_normalization
    }

    /// Learned gain of the bounded latent-skip head, when configured.
    ///
    /// The paired value retains its configured maximum and rejects a non-finite
    /// learned parameter at the evaluation boundary.
    pub fn bounded_latent_skip_gain(&self) -> Result<Option<DecoderBoundedLatentSkipGain>> {
        self.fine_detail_bounded_latent_skip
            .as_ref()
            .map(BoundedLatentSkip::gain)
            .transpose()
    }

    #[cfg(test)]
    pub(super) fn bounded_latent_skip_raw_gain(&self) -> Option<Tensor<1>> {
        self.fine_detail_bounded_latent_skip
            .as_ref()
            .map(BoundedLatentSkip::raw_gain)
    }

    #[cfg(test)]
    pub(super) fn bounded_latent_skip_projection_weight(&self) -> Option<Tensor<3>> {
        self.fine_detail_bounded_latent_skip
            .as_ref()
            .map(BoundedLatentSkip::projection_raw_weight)
    }

    #[cfg(test)]
    pub(super) fn bounded_latent_skip_projection_has_bias(&self) -> Option<bool> {
        self.fine_detail_bounded_latent_skip
            .as_ref()
            .map(BoundedLatentSkip::projection_has_bias)
    }

    #[cfg(test)]
    pub(super) fn set_bounded_latent_skip_raw_gain(&mut self, raw_gain: f64) {
        let skip = self
            .fine_detail_bounded_latent_skip
            .as_mut()
            .expect("bounded latent-skip head owns a learned gain");
        skip.set_raw_gain(raw_gain);
    }

    /// Full-sequence forward (training). Maps a latent `[batch, latent_dim,
    /// latent_frames]` to amplitude channels `[batch, bands, latent_frames *
    /// total_upsample]`, where `bands` is the synth's total channel-band width. Each
    /// output frame depends only on latent frames within its causal window.
    ///
    /// This latent-only shorthand is valid for shared-layout decoders. A
    /// residual-split VAE must construct [`DecoderInput`] through
    /// [`super::Vae::decoder_input`] or [`super::VaeConfig::decoder_input`].
    pub fn forward(&self, z: Tensor<3>) -> Result<DecoderOutput> {
        self.forward_input(DecoderInput::latent_only(z))
    }

    /// Full-sequence forward through the decoder's explicit input contract.
    pub fn forward_input(&self, input: DecoderInput) -> Result<DecoderOutput> {
        self.validate_full_input(&input)?;
        let input = self.prepare_input(input)?;
        self.forward_prepared(input.latent, input.latent_skip, input.body_conditioning)
    }

    fn forward_prepared(
        &self,
        z: Tensor<3>,
        latent_skip: Option<Tensor<3>>,
        body_conditioning: Option<Tensor<3>>,
    ) -> Result<DecoderOutput> {
        if let (Some(film), Some(conditioning)) = (&self.body_film, body_conditioning) {
            let body = self
                .stack
                .forward_to_last(z.clone())
                .expect("validated decoder stack contains the shared output projection");
            let body = film.apply(body, conditioning)?;
            let shared_logits = self
                .stack
                .forward_last(body.clone())
                .expect("validated decoder stack contains the shared output projection");
            return Ok(self.split_head(
                self.fine_detail_head_kind
                    .uses_body_features()
                    .then_some(body),
                latent_skip,
                shared_logits,
            ));
        }
        if self.fine_detail_head_kind.uses_body_features() {
            let (body, shared_logits) = self
                .stack
                .forward_with_input_to_last(z)
                .expect("validated decoder stack contains the shared output projection");
            Ok(self.split_head(Some(body), None, shared_logits))
        } else if self.fine_detail_head_kind.uses_latent_skip() {
            let shared_logits = self.stack.forward_prevalidated(z);
            Ok(self.split_head(None, latent_skip, shared_logits))
        } else {
            Ok(self.split_head(None, None, self.stack.forward_prevalidated(z)))
        }
    }

    /// Full-sequence forward retaining the post-bound counterfactual for a
    /// configured latent-skip fine-detail head.
    ///
    /// Use this for evaluation. [`forward`](Self::forward) does not retain the
    /// ablated branch in the training graph.
    /// This latent-only shorthand has the same shared-layout restriction as
    /// [`forward`](Self::forward).
    pub fn forward_attributed(&self, z: Tensor<3>) -> Result<DecoderAttributedOutput> {
        self.forward_attributed_input(DecoderInput::latent_only(z))
    }

    /// Attributed forward through the decoder's explicit input contract.
    pub fn forward_attributed_input(&self, input: DecoderInput) -> Result<DecoderAttributedOutput> {
        self.validate_full_input(&input)?;
        let (latent, latent_skip) = self.prepare_latents(input.latent, input.residual_latent)?;
        match (&self.input_film, &self.body_film, input.conditioning) {
            (None, None, None) => Ok(self.forward_prepared_attributed(latent, latent_skip)),
            (None, None, Some(_)) => Err(helena::Error::validation(
                "unconditioned decoder does not accept FiLM conditioning",
            )),
            (Some(_), None, None) => Err(helena::Error::validation(
                "frame_energy_film decoder requires frame-rate conditioning",
            )),
            (Some(film), None, Some(conditioning)) => {
                let applied = film.apply_attributed(latent, conditioning)?;
                let without_input_film =
                    self.forward_prepared(applied.without_film, latent_skip.clone(), None)?;
                let with_zero_conditioning = self.forward_prepared(
                    applied.with_zero_conditioning,
                    latent_skip.clone(),
                    None,
                )?;
                Ok(self
                    .forward_prepared_attributed(applied.modulated, latent_skip)
                    .with_input_film(InputFilmOutputs::new(
                        without_input_film,
                        with_zero_conditioning,
                        applied.modulation,
                    )))
            }
            (None, Some(_), None) => Err(helena::Error::validation(
                "frame_energy_body_film decoder requires frame-rate conditioning",
            )),
            (None, Some(film), Some(conditioning)) => {
                let body = self
                    .stack
                    .forward_to_last(latent)
                    .expect("validated decoder stack contains the shared output projection");
                let applied = film.apply_attributed(body, conditioning)?;
                let without_body_film = self.output_from_body(
                    applied.without_film,
                    latent_skip.clone(),
                    LatentSkipRetention::None,
                );
                let with_zero_conditioning = self.output_from_body(
                    applied.with_zero_conditioning,
                    latent_skip.clone(),
                    LatentSkipRetention::None,
                );
                Ok(self
                    .attributed_output_from_body(applied.modulated, latent_skip)
                    .with_body_film(BodyFilmOutputs::new(
                        without_body_film,
                        with_zero_conditioning,
                        applied.modulation,
                    )))
            }
            (Some(_), Some(_), _) => Err(helena::Error::validation(
                "decoder cannot combine input and body FiLM",
            )),
        }
    }

    fn output_from_body(
        &self,
        body: Tensor<3>,
        latent_skip: Option<Tensor<3>>,
        retention: LatentSkipRetention,
    ) -> DecoderOutput {
        let shared_logits = self
            .stack
            .forward_last(body.clone())
            .expect("validated decoder stack contains the shared output projection");
        self.split_head_inner(
            self.fine_detail_head_kind
                .uses_body_features()
                .then_some(body),
            latent_skip,
            shared_logits,
            retention,
        )
        .0
    }

    fn attributed_output_from_body(
        &self,
        body: Tensor<3>,
        latent_skip: Option<Tensor<3>>,
    ) -> DecoderAttributedOutput {
        let shared_logits = self
            .stack
            .forward_last(body.clone())
            .expect("validated decoder stack contains the shared output projection");
        let carrier_projection = self.carrier_projection_outputs(&body, &shared_logits);
        let (output, latent_skip) = self.split_head_inner(
            self.fine_detail_head_kind
                .uses_body_features()
                .then_some(body),
            latent_skip,
            shared_logits,
            LatentSkipRetention::Attribution,
        );
        DecoderAttributedOutput::new(output, latent_skip, carrier_projection)
    }

    fn forward_prepared_attributed(
        &self,
        z: Tensor<3>,
        latent_skip: Option<Tensor<3>>,
    ) -> DecoderAttributedOutput {
        let (body, shared_logits) = self
            .stack
            .forward_with_input_to_last(z)
            .expect("validated decoder stack contains the shared output projection");
        let carrier_projection = self.carrier_projection_outputs(&body, &shared_logits);
        let (output, latent_skip) = self.split_head_inner(
            self.fine_detail_head_kind
                .uses_body_features()
                .then_some(body),
            latent_skip,
            shared_logits,
            LatentSkipRetention::Attribution,
        );
        DecoderAttributedOutput::new(output, latent_skip, carrier_projection)
    }

    fn carrier_projection_outputs(
        &self,
        body: &Tensor<3>,
        shared_logits: &Tensor<3>,
    ) -> CarrierProjectionOutputs {
        let frames = body.dims()[2];
        let temporal_mean = body.clone().mean_dim(2).repeat_dim(2, frames);
        let weight_only_logits = self
            .stack
            .forward_last_without_bias(body.clone())
            .expect("validated decoder stack ends in the shared output convolution");
        let centered_weight_only_logits = self
            .stack
            .forward_last_without_bias(body.clone() - temporal_mean)
            .expect("validated decoder stack ends in the shared output convolution");
        let bias_only_logits = shared_logits.clone() - weight_only_logits.clone();
        let amplitudes = |logits: Tensor<3>| self.carrier_amplitudes(&logits).0;
        CarrierProjectionOutputs::new(
            amplitudes(weight_only_logits),
            amplitudes(centered_weight_only_logits),
            amplitudes(bias_only_logits),
        )
    }

    /// Full-sequence forward retaining only the latent-skip ablation needed by
    /// correction training.
    ///
    /// This latent-only shorthand has the same shared-layout restriction as
    /// [`forward`](Self::forward).
    pub fn forward_with_latent_skip_ablation(
        &self,
        z: Tensor<3>,
    ) -> Result<DecoderLatentSkipAblationOutput> {
        self.forward_with_latent_skip_ablation_input(DecoderInput::latent_only(z))
    }

    /// Training ablation forward through the decoder's explicit input contract.
    pub fn forward_with_latent_skip_ablation_input(
        &self,
        input: DecoderInput,
    ) -> Result<DecoderLatentSkipAblationOutput> {
        self.validate_full_input(&input)?;
        let PreparedDecoderInput {
            latent: z,
            latent_skip,
            body_conditioning,
        } = self.prepare_input(input)?;
        if let (Some(film), Some(conditioning)) = (&self.body_film, body_conditioning) {
            let body = self
                .stack
                .forward_to_last(z.clone())
                .expect("validated decoder stack contains the shared output projection");
            let body = film.apply(body, conditioning)?;
            let shared_logits = self
                .stack
                .forward_last(body.clone())
                .expect("validated decoder stack contains the shared output projection");
            return Ok(self.split_head_with_ablation(
                self.fine_detail_head_kind
                    .uses_body_features()
                    .then_some(body),
                latent_skip,
                shared_logits,
            ));
        }
        if self.fine_detail_head_kind.uses_latent_skip() {
            let shared_logits = self.stack.forward_prevalidated(z);
            Ok(self.split_head_with_ablation(None, latent_skip, shared_logits))
        } else if self.fine_detail_head_kind.uses_body_features() {
            let (body, shared_logits) = self
                .stack
                .forward_with_input_to_last(z)
                .expect("validated decoder stack contains the shared output projection");
            Ok(self.split_head_with_ablation(Some(body), None, shared_logits))
        } else {
            Ok(self.split_head_with_ablation(None, None, self.stack.forward_prevalidated(z)))
        }
    }

    /// Check the float tensor shapes for one batch-one, unconditioned carrier
    /// streaming block of `latent_frames` latent frames.
    ///
    /// Each tensor must fit the host byte extent with the active float dtype.
    /// The stack checks cache and activation shapes through the shared logits,
    /// which bound the carrier's slices, reshapes, and reductions. This check
    /// assumes the caller has admitted the unconditioned, carrier-only path.
    /// Backend allocation limits apply independently.
    pub fn carrier_streaming_block_is_addressable(&self, latent_frames: usize) -> bool {
        self.stack.streaming_block_is_addressable(latent_frames)
    }

    /// Mint a zeroed cache for `batch` independent streams, branded to this decoder.
    /// A fresh cache reproduces the full-sequence forward's zero left-pad at every
    /// layer, so the first streamed block matches [`forward`](Self::forward) on that
    /// block.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> DecoderCache {
        DecoderCache(self.stack.empty_cache(batch, device))
    }

    /// Streaming forward (inference). Concatenating the amplitudes over any block
    /// decomposition of the latent reproduces [`forward`](Self::forward) on the whole
    /// latent. The input block length is unconstrained (every stage upsamples, so the
    /// stack's block modulus is `1`).
    ///
    /// Returns [`helena::Error::Validation`] - never a panic - if `cache` was not minted by
    /// this decoder (a topologically identical twin included), which the underlying
    /// [`CausalStack`] rejects at the trust boundary.
    /// This latent-only shorthand has the same shared-layout restriction as
    /// [`forward`](Self::forward).
    pub fn forward_streaming(
        &self,
        cache: &mut DecoderCache,
        z: Tensor<3>,
    ) -> Result<DecoderOutput> {
        self.forward_streaming_input(cache, DecoderInput::latent_only(z))
    }

    /// Streaming forward through the decoder's explicit input contract.
    pub fn forward_streaming_input(
        &self,
        cache: &mut DecoderCache,
        input: DecoderInput,
    ) -> Result<DecoderOutput> {
        self.validate_branches(&input)?;
        let PreparedDecoderInput {
            latent: z,
            latent_skip,
            body_conditioning,
        } = self.prepare_input(input)?;
        if let (Some(film), Some(conditioning)) = (&self.body_film, body_conditioning) {
            film.validate_decoder_input(&z, &conditioning)?;
            let (body, shared_logits) = self
                .stack
                .forward_streaming_map_input_to_last(&mut cache.0, z, |body| {
                    film.apply_prevalidated(body, conditioning)
                })?
                .expect("validated decoder stack contains the shared output projection");
            return Ok(self.split_head(
                self.fine_detail_head_kind
                    .uses_body_features()
                    .then_some(body),
                latent_skip,
                shared_logits,
            ));
        }
        if self.fine_detail_head_kind.uses_body_features() {
            let (body, shared_logits) = self
                .stack
                .forward_streaming_with_input_to_last(&mut cache.0, z)?
                .expect("validated decoder stack contains the shared output projection");
            Ok(self.split_head(Some(body), None, shared_logits))
        } else if self.fine_detail_head_kind.uses_latent_skip() {
            let shared_logits = self.stack.forward_streaming(&mut cache.0, z)?;
            Ok(self.split_head(None, latent_skip, shared_logits))
        } else {
            Ok(self.split_head(None, None, self.stack.forward_streaming(&mut cache.0, z)?))
        }
    }
}

/// Per-stream rolling memory for [`Decoder::forward_streaming`], the decoder's
/// [`CausalStack`] cache. Branded to the decoder instance that minted it and kept
/// out of the [`Module`](burn::module::Module), so one decoder drives many
/// independent streams and the cache never reaches a checkpoint.
#[derive(Debug, Clone)]
pub struct DecoderCache(CausalStackCache);

impl DecoderCache {
    /// Reset every layer's cache to a fresh-stream (zeroed) state, so the next block
    /// behaves as a stream start. Idempotent.
    pub fn reset(&mut self) {
        self.0.reset();
    }
}
