use burn::prelude::*;
use helena::{Error, Result};

use crate::causal::CausalWeightNormalization;
use crate::noiseband::{NoiseBandSynth, NoiseBandSynthConfig};

use super::{
    Decoder, DecoderCarrierConfig, DecoderConfig, DecoderEnergyEnvelopeConfig,
    DecoderFineDetailConfig, DecoderFineDetailHead, DecoderInput, Encoder, EncoderConfig,
    EncoderLatentLayout, Posterior, VaeConditioningConfig, add_parameter_elements,
    validate_parameter_elements,
};

/// The cross-boundary composition invariants a rate-consistent [`Vae`] pipeline
/// must satisfy, over already-resolved dimensions so the two constructors share one
/// definition: [`VaeConfig::validate`] fills it from the sub-configs (build time),
/// [`Vae::from_parts`] from the built networks' accessors (reload time). Single-sourcing
/// the predicate is what stops those two paths from drifting to different notions of a
/// valid composition. Named fields (not positional args) make a wiring mistake a
/// compile-site error rather than a silent transposition of two `usize`s.
struct Composition {
    encoder_in_channels: usize,
    encoder_latent_dim: usize,
    encoder_latent_layout: EncoderLatentLayout,
    decoder_latent_dim: usize,
    decoder_residual_latent_dim: Option<usize>,
    decoder_bands: usize,
    decoder_carrier: DecoderCarrierConfig,
    synth_channels: usize,
    synth_bands: usize,
    synth_sample_rate: u32,
    decoder_total_upsample: usize,
    synth_hop: usize,
    encoder_total_stride: usize,
    conditioning: VaeConditioningConfig,
    decoder_input_film_feature_dim: Option<usize>,
    decoder_body_film_feature_dim: Option<usize>,
    encoder_weight_normalization: CausalWeightNormalization,
    decoder_weight_normalization: CausalWeightNormalization,
    decoder_fine_detail: DecoderFineDetailConfig,
    decoder_fine_detail_head: DecoderFineDetailHead,
    decoder_energy_envelope: DecoderEnergyEnvelopeConfig,
}

impl Composition {
    /// Check the invariants, returning the first violation as a typed
    /// [`Error::Validation`]. See [`VaeConfig::validate`] for what each one guarantees.
    fn check(&self) -> Result<()> {
        if self.encoder_in_channels != self.synth_channels {
            return Err(Error::validation(format!(
                "encoder in_channels {} must equal synth channels {} so the VAE \
                 reconstructs the same channel count it encodes",
                self.encoder_in_channels, self.synth_channels,
            )));
        }
        let decoder_latent_dim = self
            .encoder_latent_layout
            .decoder_dim(self.encoder_latent_dim)?;
        let decoder_input_dim = self
            .conditioning
            .decoder_input_dim(decoder_latent_dim)
            .ok_or_else(|| Error::validation("VAE decoder input width overflows usize"))?;
        if decoder_input_dim != self.decoder_latent_dim {
            let representation = match self.conditioning {
                VaeConditioningConfig::Disabled => "latent-only",
                VaeConditioningConfig::FrameEnergy { .. } => "concatenated frame_energy",
                VaeConditioningConfig::FrameEnergyFilm { .. } => "separate frame_energy_film",
                VaeConditioningConfig::FrameEnergyBodyFilm { .. } => {
                    "separate frame_energy_body_film"
                }
            };
            return Err(Error::validation(format!(
                "decoder latent_dim {} must equal resolved decoder input width {} for \
                 {representation} conditioning (encoder latent_dim {}, feature_dim {})",
                self.decoder_latent_dim,
                decoder_input_dim,
                self.encoder_latent_dim,
                self.conditioning.feature_dim(),
            )));
        }
        let expected_residual_dim = self.encoder_latent_layout.residual_dim();
        if self.decoder_residual_latent_dim != expected_residual_dim {
            return Err(Error::validation(format!(
                "decoder residual latent width {:?} must equal encoder residual latent width {:?}",
                self.decoder_residual_latent_dim, expected_residual_dim,
            )));
        }
        if expected_residual_dim.is_some() && !self.decoder_fine_detail_head.uses_latent_skip() {
            return Err(Error::validation(
                "residual_split encoder layout requires a decoder fine-detail latent-skip head",
            ));
        }
        let expected_film_feature_dim = self.conditioning.decoder_film_feature_dim();
        if self.decoder_input_film_feature_dim != expected_film_feature_dim {
            return Err(Error::validation(format!(
                "decoder input FiLM feature width {:?} must equal conditioning feature width {:?}",
                self.decoder_input_film_feature_dim, expected_film_feature_dim,
            )));
        }
        let expected_body_film_feature_dim = self.conditioning.decoder_body_film_feature_dim();
        if self.decoder_body_film_feature_dim != expected_body_film_feature_dim {
            return Err(Error::validation(format!(
                "decoder body FiLM feature width {:?} must equal conditioning feature width {:?}",
                self.decoder_body_film_feature_dim, expected_body_film_feature_dim,
            )));
        }
        match self.conditioning {
            VaeConditioningConfig::Disabled => {}
            VaeConditioningConfig::FrameEnergy { channels }
            | VaeConditioningConfig::FrameEnergyFilm { channels }
            | VaeConditioningConfig::FrameEnergyBodyFilm { channels } => {
                if channels != self.synth_channels {
                    return Err(Error::validation(format!(
                        "frame_energy conditioning channels {channels} must equal synth \
                         channels {} so every output channel has one energy feature",
                        self.synth_channels
                    )));
                }
            }
        }
        if self.encoder_weight_normalization != self.decoder_weight_normalization {
            return Err(Error::validation(format!(
                "encoder weight_normalization {:?} must equal decoder \
                 weight_normalization {:?} so the VAE has one causal-conv \
                 parameterization policy",
                self.encoder_weight_normalization, self.decoder_weight_normalization,
            )));
        }
        let synth_amplitude_channels = self
            .synth_channels
            .checked_mul(self.synth_bands)
            .ok_or_else(|| Error::validation("synth channels * bands overflows usize"))?;
        if self.decoder_bands != synth_amplitude_channels {
            return Err(Error::validation(format!(
                "decoder bands {} must equal synth amplitude channels {} (channels {} * \
                 bands {}) so the amplitude head feeds every channel-band row",
                self.decoder_bands, synth_amplitude_channels, self.synth_channels, self.synth_bands,
            )));
        }
        if let DecoderCarrierConfig::ShapeAndLevel { channels, .. } = self.decoder_carrier
            && channels != self.synth_channels
        {
            return Err(Error::validation(format!(
                "shape_and_level carrier channels {channels} must equal synth channels {} so each output channel owns one bounded level",
                self.synth_channels
            )));
        }
        // Sub-validation bounds `total_upsample <= MAX_TOTAL_RESAMPLE` and `hop <=
        // MAX_HOP`, so the product cannot overflow; `checked_mul` keeps that explicit
        // and fails closed regardless.
        let recon_stride = self.decoder_total_upsample.checked_mul(self.synth_hop);
        if recon_stride != Some(self.encoder_total_stride) {
            return Err(Error::validation(format!(
                "round-trip rate mismatch: decoder total_upsample {} · synth hop {} must \
                 equal encoder total_stride {} so a reconstruction regains the input length",
                self.decoder_total_upsample, self.synth_hop, self.encoder_total_stride,
            )));
        }
        match self.decoder_fine_detail {
            DecoderFineDetailConfig::Disabled => {}
            DecoderFineDetailConfig::DirectWaveform {
                channels,
                samples_per_frame,
                ..
            } => {
                if channels != self.synth_channels {
                    return Err(Error::validation(format!(
                        "direct waveform fine_detail channels {channels} must equal synth \
                         channels {} so the residual adds to every reconstructed channel",
                        self.synth_channels
                    )));
                }
                if samples_per_frame != self.synth_hop {
                    return Err(Error::validation(format!(
                        "direct waveform fine_detail samples_per_frame {samples_per_frame} \
                         must equal synth hop {} so the residual and noise synth have the \
                         same sample length",
                        self.synth_hop
                    )));
                }
            }
            DecoderFineDetailConfig::HarmonicSource {
                channels,
                partials,
                samples_per_frame,
                fundamental_hz,
                stretch,
                ..
            } => {
                if channels != self.synth_channels {
                    return Err(Error::validation(format!(
                        "harmonic source fine_detail channels {channels} must equal synth \
                         channels {} so the residual adds to every reconstructed channel",
                        self.synth_channels
                    )));
                }
                DecoderFineDetailConfig::validate_harmonic_rate(
                    partials,
                    samples_per_frame,
                    fundamental_hz,
                    stretch,
                    self.synth_hop,
                    self.synth_sample_rate,
                )?;
            }
        }
        match self.decoder_energy_envelope {
            DecoderEnergyEnvelopeConfig::Disabled => {}
            DecoderEnergyEnvelopeConfig::PerChannel { channels, .. } => {
                if channels != self.synth_channels {
                    return Err(Error::validation(format!(
                        "energy_envelope per_channel channels {channels} must equal synth \
                         channels {} so the latent-conditioned gain scales every output channel",
                        self.synth_channels
                    )));
                }
            }
        }
        Ok(())
    }
}

/// Configuration for a [`Vae`]: the three sub-configs whose pipeline it wires.
///
/// Each sub-config validates its own internal caps; [`validate`](Self::validate) adds
/// only the *composition* invariants (channel count, decoder input width, shared
/// causal-conv parameterization policy, amplitude width, and the round-trip rate match) that
/// no sub-config can check in isolation. Config-driven so the whole backbone serializes
/// and hashes as one artifact (provenance, PRD NFR-010).
#[derive(Config, Debug)]
pub struct VaeConfig {
    /// Waveform to latent-posterior encoder.
    pub encoder: EncoderConfig,
    /// Latent to per-band-amplitude decoder.
    pub decoder: DecoderConfig,
    /// The fixed filtered-noise output stage turning amplitudes into a waveform.
    pub synth: NoiseBandSynthConfig,
    /// Optional frame-rate decoder conditioning.
    #[config(default = "VaeConditioningConfig::Disabled")]
    pub conditioning: VaeConditioningConfig,
}

impl VaeConfig {
    pub(super) fn try_init_decoder(&self, device: &Device) -> Result<Decoder> {
        self.decoder.try_init_with_contract(
            self.encoder.latent_layout.residual_dim(),
            self.conditioning.decoder_film_feature_dim(),
            self.conditioning.decoder_body_film_feature_dim(),
            device,
        )
    }

    pub(super) fn parameter_elements(&self) -> Result<usize> {
        let mut total = self.encoder.parameter_elements()?;
        add_parameter_elements(
            &mut total,
            Some(self.decoder.parameter_elements(
                self.encoder.latent_layout.residual_dim(),
                self.conditioning.decoder_film_feature_dim(),
                self.conditioning.decoder_body_film_feature_dim(),
            )?),
            "VAE",
        )?;
        Ok(total)
    }

    /// Route a full posterior tensor through its semantic partition and optional
    /// frame conditioning.
    pub fn decoder_input(
        &self,
        latent: Tensor<3>,
        conditioning: Option<Tensor<3>>,
    ) -> Result<DecoderInput> {
        let [batch, actual_dim, frames] = latent.dims();
        if actual_dim != self.encoder.latent_dim {
            return Err(Error::shape(
                vec![batch, self.encoder.latent_dim, frames],
                vec![batch, actual_dim, frames],
            ));
        }
        let (latent, residual_latent) = self.encoder.latent_layout.split(latent)?;
        self.conditioning
            .decoder_input(latent, residual_latent, conditioning)
    }

    /// Check every sub-config *and* the composition invariants, as a typed
    /// [`Error::Validation`], so a config-driven caller fails closed at the trust
    /// boundary before any tensor is allocated (the synth's noise table can be large).
    ///
    /// The composition invariants, none checkable by a sub-config alone:
    ///
    /// 1. *Channel count* - the synth reconstructs exactly `synth.channels`, so the
    ///    encoder input must have the same channel count.
    /// 2. *Decoder input width* - concatenative conditioning extends the posterior
    ///    width; FiLM keeps the stochastic latent width unchanged.
    /// 3. *Weight parameterization* - the encoder and decoder use one causal-conv
    ///    weight normalization policy, so raw and normalized checkpoint layouts do not mix.
    /// 4. *Amplitude width* - the decoder's amplitude head feeds every channel-band
    ///    row of the synth (`decoder.bands == synth.channels * synth.bands`).
    /// 5. *Carrier factorization* - a shape-and-level carrier owns one bounded
    ///    level for every synth output channel.
    /// 6. *Round-trip rate match* - one latent frame decodes to `total_upsample`
    ///    amplitude frames, each synthesized to `hop` samples, so a reconstruction
    ///    regains the input length exactly iff `total_upsample · hop ==
    ///    encoder.total_stride` (the encoder's total decimation).
    /// 7. *Fine detail renderability* - optional residual branches must share the
    ///    synth channel count and hop, and harmonic branches must stay below Nyquist.
    /// 8. *Energy-envelope renderability* - optional per-channel output-energy
    ///    envelopes must share the synth channel count.
    pub fn validate(&self) -> Result<()> {
        self.encoder.validate()?;
        self.decoder.validate()?;
        self.synth.validate()?;
        self.conditioning.validate()?;
        if let Some(feature_dim) = self.conditioning.decoder_body_film_feature_dim() {
            self.decoder.validate_body_film(feature_dim)?;
        }
        Composition {
            encoder_in_channels: self.encoder.in_channels,
            encoder_latent_dim: self.encoder.latent_dim,
            encoder_latent_layout: self.encoder.latent_layout,
            decoder_latent_dim: self.decoder.latent_dim,
            decoder_residual_latent_dim: self.encoder.latent_layout.residual_dim(),
            decoder_bands: self.decoder.bands,
            decoder_carrier: self.decoder.carrier,
            synth_channels: self.synth.channels,
            synth_bands: self.synth.bands,
            synth_sample_rate: self.synth.sample_rate,
            decoder_total_upsample: self.decoder.total_upsample(),
            synth_hop: self.synth.hop,
            encoder_total_stride: self.encoder.total_stride(),
            conditioning: self.conditioning,
            decoder_input_film_feature_dim: self.conditioning.decoder_film_feature_dim(),
            decoder_body_film_feature_dim: self.conditioning.decoder_body_film_feature_dim(),
            encoder_weight_normalization: self.encoder.weight_normalization,
            decoder_weight_normalization: self.decoder.weight_normalization,
            decoder_fine_detail: self.decoder.fine_detail,
            decoder_fine_detail_head: self.decoder.fine_detail_head.clone(),
            decoder_energy_envelope: self.decoder.energy_envelope,
        }
        .check()?;

        validate_parameter_elements("VAE", self.parameter_elements()?)
    }

    /// Validate and build the VAE on `device` (no panic path).
    ///
    /// Returns [`Error::Validation`] if [`validate`](Self::validate) rejects the
    /// config (any sub-config cap or a composition invariant); a validated config
    /// is the only thing this builds. `validate` runs first so a composition
    /// mismatch is caught before any tensor is allocated (the synth's noise table
    /// can be large).
    pub fn try_init(&self, device: &Device) -> Result<Vae> {
        self.validate()?;
        Ok(Vae {
            encoder: self.encoder.try_init(device)?,
            decoder: self.try_init_decoder(device)?,
            synth: self.synth.try_init(device)?,
            conditioning: self.conditioning,
        })
    }
}

/// The causal continuous-latent VAE: the encode→decode→synthesize loop closed into a
/// working autoencoder, the culmination of the `SYNTH~1` backbone.
///
/// Composes the three streaming-equivalent halves: the [`Encoder`] (waveform → latent
/// [`Posterior`]), the [`Decoder`] (latent → per-band amplitudes), and the fixed
/// [`NoiseBandSynth`] (amplitudes → waveform). Deliberately a plain struct, *not* a
/// [`Module`](burn::module::Module): the encoder and decoder are the learned,
/// checkpointable sub-networks, while the synth is a gradient-free backend
/// reconstructed from its config and seed (like `helena-train`'s MR-STFT loss), so it
/// neither trains nor checkpoints and has no place in a module tree. A downstream
/// trainer takes the learned sub-networks *by value* via [`into_parts`](Self::into_parts)
/// to run optimizer steps and checkpoint them (Burn's optimizer consumes and returns the
/// module); the shared accessors are for read-only inference use.
///
/// [`VaeConfig::validate`] pins the composition invariants (channel count, latent
/// decoder input width, shared causal-conv parameterization policy, amplitude width,
/// round-trip rate match), so a constructed `Vae` is a rate-consistent pipeline: a full-sequence
/// [`forward`](Self::forward)
/// reconstruction has the same channel count and sample length as its input waveform.
pub struct Vae {
    encoder: Encoder,
    decoder: Decoder,
    synth: NoiseBandSynth,
    conditioning: VaeConditioningConfig,
}

impl Vae {
    /// The learned encoder half (waveform → posterior).
    pub fn encoder(&self) -> &Encoder {
        &self.encoder
    }

    /// The learned decoder half (latent → per-band amplitudes).
    pub fn decoder(&self) -> &Decoder {
        &self.decoder
    }

    /// The fixed filtered-noise output stage (amplitudes → waveform).
    pub fn synth(&self) -> &NoiseBandSynth {
        &self.synth
    }

    /// Decoder conditioning contract for this VAE.
    pub fn conditioning(&self) -> VaeConditioningConfig {
        self.conditioning
    }

    /// Route a full posterior tensor into the decoder's body, residual, and
    /// conditioning inputs.
    pub fn decoder_input(
        &self,
        latent: Tensor<3>,
        conditioning: Option<Tensor<3>>,
    ) -> Result<DecoderInput> {
        crate::validate_tensor_placement(
            &latent,
            &self.synth.device(),
            self.synth.dtype(),
            "VAE latent",
        )?;
        let (latent, residual_latent) = self.encoder.split_latent(latent)?;
        self.conditioning
            .decoder_input(latent, residual_latent, conditioning)
    }

    /// Consume the VAE into its owned parts: the learned [`Encoder`] and [`Decoder`]
    /// and the reconstructed [`NoiseBandSynth`].
    ///
    /// [`VaeConfig::try_init`] builds the composite; this is the inverse hand-off to a
    /// training loop. A trainer must *own* the sub-networks to step an optimizer over
    /// them (Burn's `Optimizer::step` takes the module by value) and to serialize their
    /// records for a checkpoint, which the read-only accessors cannot provide. The synth
    /// carries no trainable weights and is rebuilt from config, but travels with the pair
    /// so the destructure is lossless.
    pub fn into_parts(self) -> (Encoder, Decoder, NoiseBandSynth) {
        (self.encoder, self.decoder, self.synth)
    }

    /// Reassemble a VAE from owned parts, the fallible inverse of
    /// [`into_parts`](Self::into_parts).
    ///
    /// Re-checks the same composition invariants [`VaeConfig::validate`] pins, now
    /// over the built networks rather than a config, so a `Vae` reassembled from
    /// separately reloaded encoder/decoder records is a rate-consistent pipeline exactly
    /// as one from [`VaeConfig::try_init`]; a mismatched trio fails closed with
    /// [`Error::Validation`] instead of silently producing a pipeline whose reconstruction
    /// cannot regain its input length. This is the reload path's final step (`SYNTH-5c`):
    /// load the two learned networks' weights into config-built skeletons, rebuild the
    /// gradient-free synth from its config and seed, and reassemble here. The synth carries
    /// no learned weights, so it is trusted to match; only the cross-network invariants
    /// need re-checking.
    pub fn from_parts(encoder: Encoder, decoder: Decoder, synth: NoiseBandSynth) -> Result<Self> {
        Self::from_conditioned_parts(encoder, decoder, synth, VaeConditioningConfig::Disabled)
    }

    /// Reassemble a VAE from owned parts and an explicit decoder-conditioning contract.
    pub fn from_conditioned_parts(
        encoder: Encoder,
        decoder: Decoder,
        synth: NoiseBandSynth,
        conditioning: VaeConditioningConfig,
    ) -> Result<Self> {
        conditioning.validate()?;
        Composition {
            encoder_in_channels: encoder.in_channels(),
            encoder_latent_dim: encoder.latent_dim(),
            encoder_latent_layout: encoder.latent_layout(),
            decoder_latent_dim: decoder.latent_dim(),
            decoder_residual_latent_dim: decoder.residual_latent_dim(),
            decoder_bands: decoder.bands(),
            decoder_carrier: decoder.carrier(),
            synth_channels: synth.channels(),
            synth_bands: synth.bands(),
            synth_sample_rate: synth.sample_rate(),
            decoder_total_upsample: decoder.total_upsample(),
            synth_hop: synth.hop(),
            encoder_total_stride: encoder.total_stride(),
            conditioning,
            decoder_input_film_feature_dim: decoder.input_film_feature_dim(),
            decoder_body_film_feature_dim: decoder.body_film_feature_dim(),
            encoder_weight_normalization: encoder.weight_normalization(),
            decoder_weight_normalization: decoder.weight_normalization(),
            decoder_fine_detail: decoder.fine_detail(),
            decoder_fine_detail_head: decoder.fine_detail_head().clone(),
            decoder_energy_envelope: decoder.energy_envelope(),
        }
        .check()?;
        encoder
            .weight_normalization()
            .validate_precision(synth.dtype())?;
        let params = super::VaeParams::from_parts(encoder, decoder);
        validate_parameter_elements("VAE", crate::weights::weight_elements(&params)?)?;
        let (encoder, decoder) = params.into_parts();
        let device = synth.device();
        crate::validate_module_placement(&encoder, &device, synth.dtype())?;
        crate::validate_module_placement(&decoder, &device, synth.dtype())?;
        Ok(Self {
            encoder,
            decoder,
            synth,
            conditioning,
        })
    }

    /// Encode a waveform `[batch, in_channels, time]` to its latent posterior at the
    /// compressed rate. The waveform must match the VAE's device, autodiff mode and dtype.
    pub fn encode(&self, waveform: Tensor<3>) -> Result<Posterior> {
        crate::validate_tensor_placement(
            &waveform,
            &self.synth.device(),
            self.synth.dtype(),
            "VAE waveform",
        )?;
        self.encoder.forward(waveform)
    }

    /// Decode a latent `[batch, latent_dim, frames]` to a waveform
    /// `[batch, channels, samples]` (full-sequence): the decoder's per-channel,
    /// per-band amplitudes through the fixed synth.
    pub fn decode(&self, z: Tensor<3>) -> Result<Tensor<3>> {
        self.decode_conditioned(z, None)
    }

    /// Decode a latent with explicit frame-rate conditioning.
    pub fn decode_conditioned(
        &self,
        z: Tensor<3>,
        conditioning: Option<Tensor<3>>,
    ) -> Result<Tensor<3>> {
        let decoder_input = self.decoder_input(z, conditioning)?;
        self.decoder
            .forward_input(decoder_input)?
            .into_waveform(&self.synth)
    }

    /// Training forward: encode, draw the reparameterized latent (`z = µ + σ·ε`), and
    /// decode it back to a waveform. Returns the reconstruction
    /// `[batch, channels, samples]` and the [`Posterior`], the two quantities the
    /// reconstruction + KL objective (`SYNTH-5`) scores. By the round-trip rate match
    /// the reconstruction has the same sample length as the input when the input length
    /// is a multiple of the encoder's total stride.
    ///
    /// Inference instead calls [`decode`](Self::decode) on the posterior's `mean`, which
    /// is deterministic and RNG-free.
    pub fn forward(&self, waveform: Tensor<3>) -> Result<(Tensor<3>, Posterior)> {
        self.forward_conditioned(waveform, None)
    }

    /// Training forward with explicit frame-rate conditioning.
    pub fn forward_conditioned(
        &self,
        waveform: Tensor<3>,
        conditioning: Option<Tensor<3>>,
    ) -> Result<(Tensor<3>, Posterior)> {
        if let Some(features) = &conditioning {
            crate::validate_tensor_placement(
                features,
                &self.synth.device(),
                self.synth.dtype(),
                "VAE conditioning",
            )?;
        }
        let posterior = self.encode(waveform)?;
        let reconstruction = self.decode_conditioned(posterior.sample()?, conditioning)?;
        Ok((reconstruction, posterior))
    }
}
