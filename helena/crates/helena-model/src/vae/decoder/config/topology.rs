use burn::prelude::*;
use helena::{CausalLayer, CausalPlan, Error, Frames, Result};

use crate::causal::{CausalConv1dConfig, CausalConvUp1dConfig, CausalStack, StackLayer};

use super::super::super::resblock::CausalResBlockConfig;
use super::super::super::{
    MAX_DILATIONS_PER_STAGE, MAX_STAGES, MAX_TOTAL_RESAMPLE, add_parameter_elements,
    validate_parameter_elements,
};
use super::super::conditioning::{body_film_projection_config, input_film_projection_config};
use super::super::{BoundedLatentSkip, Decoder, DecoderBodyFilm, DecoderInputFilm, FineDetailMlp};
use super::{DecoderConfig, DecoderStageConfig};

impl DecoderConfig {
    pub(in crate::vae) fn parameter_elements(
        &self,
        residual_latent_dim: Option<usize>,
        input_film_feature_dim: Option<usize>,
        body_film_feature_dim: Option<usize>,
    ) -> Result<usize> {
        let mut total = 0;
        add_parameter_elements(
            &mut total,
            self.input_config().parameter_elements(),
            "decoder",
        )?;
        let mut width = self.base_channels;
        for stage in &self.stages {
            add_parameter_elements(
                &mut total,
                self.upsample_config(width, stage).parameter_elements(),
                "decoder",
            )?;
            width = stage.out_channels;
            for &dilation in &self.dilations {
                add_parameter_elements(
                    &mut total,
                    self.residual_config(width, dilation).parameter_elements(),
                    "decoder",
                )?;
            }
        }
        add_parameter_elements(
            &mut total,
            self.head_config(width).parameter_elements(),
            "decoder",
        )?;
        for config in self.fine_detail_head_configs() {
            add_parameter_elements(&mut total, config.parameter_elements(), "decoder")?;
        }
        let latent_skip_dim = residual_latent_dim.unwrap_or(self.latent_dim);
        if let Some(config) = self.fine_detail_latent_skip_config(latent_skip_dim)? {
            add_parameter_elements(&mut total, config.parameter_elements(), "decoder")?;
            if self.fine_detail_head.bounded_latent_skip_gain().is_some() {
                add_parameter_elements(&mut total, Some(1), "decoder")?;
            }
        }
        if let Some(feature_dim) = input_film_feature_dim {
            add_parameter_elements(
                &mut total,
                input_film_projection_config(feature_dim, self.latent_dim)?.parameter_elements(),
                "decoder",
            )?;
        }
        if let Some(feature_dim) = body_film_feature_dim {
            add_parameter_elements(
                &mut total,
                body_film_projection_config(feature_dim, self.body_channels())?
                    .parameter_elements(),
                "decoder",
            )?;
        }
        Ok(total)
    }

    fn body_channels(&self) -> usize {
        self.stages
            .last()
            .map_or(self.base_channels, |stage| stage.out_channels)
    }

    pub(in crate::vae) fn validate_body_film(&self, feature_dim: usize) -> Result<()> {
        body_film_projection_config(feature_dim, self.body_channels())?
            .validate_zero_initialization()
    }

    /// Total temporal upsampling from the latent rate to the amplitude-frame rate:
    /// the product of the per-stage ratios, *saturating* so a pathological
    /// unvalidated config yields `usize::MAX` instead of wrapping. A validated config
    /// is bounded by `MAX_TOTAL_RESAMPLE`, so the value is exact there.
    pub fn total_upsample(&self) -> usize {
        self.stages
            .iter()
            .map(|s| s.ratio)
            .fold(1, usize::saturating_mul)
    }

    /// Amplitude frames a `latent_frames`-frame input produces: `latent_frames *
    /// total_upsample`. Every input frame fans out to exactly that many, so unlike
    /// the encoder there is no rounding and no streaming block-length constraint.
    ///
    /// Both factors are saturating, so the result is exact for any realistic frame
    /// count and saturates to `usize::MAX` (never wraps) on a pathological input.
    pub fn frames_out(&self, latent_frames: usize) -> usize {
        latent_frames.saturating_mul(self.total_upsample())
    }

    /// The future context the *noise-band output stage* needs to synthesize the
    /// audio for one amplitude frame, expressed in amplitude frames.
    ///
    /// This is the Wave-3-relevant finding of the refoundation: the
    /// [`NoiseBandSynth`](crate::noiseband::NoiseBandSynth) amplitude upsampler
    /// interpolates each output sample `f · hop + j` as
    /// `(1 − j/hop)·a[f] + (j/hop)·a[f+1]` - it reaches *forward* to the **next**
    /// amplitude frame `a[f+1]` (the final frame is held), so the synthesis stage is
    /// **not strictly causal**: it carries a **one-amplitude-frame lookahead**. The
    /// learned decoder convolutions are all causal (their [`plan`](Self::plan) has
    /// zero lookahead); this lookahead lives entirely in the fixed synth's
    /// interpolation. A future streaming `Vae` PCM path must budget this one
    /// amplitude frame (and carry the tiled-noise phase) at its
    /// [`StreamSpec`](helena::StreamSpec) - hence recording it here as a total fact,
    /// not a comment.
    pub const fn noiseband_lookahead_frames(&self) -> Frames {
        Frames(1)
    }

    /// `Some(product)` if the per-stage ratios multiply within `MAX_TOTAL_RESAMPLE`,
    /// else `None`. Checked so a pathological schedule fails closed instead of
    /// wrapping; [`validate`](Self::validate) maps the `None` to a typed error.
    fn checked_total_upsample(&self) -> Option<usize> {
        self.stages
            .iter()
            .try_fold(1usize, |acc, s| acc.checked_mul(s.ratio))
            .filter(|&p| p <= MAX_TOTAL_RESAMPLE)
    }

    fn input_config(&self) -> CausalConv1dConfig {
        CausalConv1dConfig::new(self.latent_dim, self.base_channels, self.kernel_size)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    fn upsample_config(&self, in_width: usize, stage: &DecoderStageConfig) -> CausalConvUp1dConfig {
        CausalConvUp1dConfig::new(in_width, stage.out_channels, self.kernel_size, stage.ratio)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    fn residual_config(&self, width: usize, dilation: usize) -> CausalResBlockConfig {
        CausalResBlockConfig::new(width)
            .with_kernel_size(self.kernel_size)
            .with_dilation(dilation)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    /// Total projected head width: carrier logits plus optional fine-detail and
    /// energy rows. A factorized carrier includes one level row per output channel;
    /// a body-feature head owns its fine-detail projection outside this total.
    pub fn head_channels(&self) -> usize {
        self.carrier
            .head_channels(self.bands)
            .saturating_add(self.fine_detail.head_channels())
            .saturating_add(self.energy_envelope.head_channels())
    }

    /// Channels emitted by the shared output projection. A body-feature head owns
    /// its fine-detail projection, so those channels are absent here.
    fn shared_head_channels(&self) -> usize {
        let detail = if self.fine_detail_head.uses_body_features() {
            0
        } else {
            self.fine_detail.head_channels()
        };
        self.carrier
            .head_channels(self.bands)
            .saturating_add(detail)
            .saturating_add(self.energy_envelope.head_channels())
    }

    fn checked_head_channels(&self) -> Option<usize> {
        self.carrier
            .checked_head_channels(self.bands)
            .and_then(|carrier| {
                let detail = self.fine_detail.checked_head_channels()?;
                let energy = self.energy_envelope.checked_head_channels()?;
                carrier.checked_add(detail)?.checked_add(energy)
            })
    }

    fn checked_shared_head_channels(&self) -> Option<usize> {
        let detail = if self.fine_detail_head.uses_body_features() {
            0
        } else {
            self.fine_detail.checked_head_channels()?
        };
        let energy = self.energy_envelope.checked_head_channels()?;
        self.carrier
            .checked_head_channels(self.bands)?
            .checked_add(detail)?
            .checked_add(energy)
    }

    /// The pointwise output head. Carrier-owned logits come first, followed by the
    /// configured shared fine-detail and energy branches.
    fn head_config(&self, in_width: usize) -> CausalConv1dConfig {
        CausalConv1dConfig::new(in_width, self.shared_head_channels(), 1)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    /// Pointwise layers of the dedicated fine-detail network. `Mlp` maps the shared
    /// fine-detail slice in and out; `BodyMlp` maps the final decoder body width to
    /// the fine-detail width. Empty for `Shared` or a disabled branch.
    fn fine_detail_head_configs(&self) -> Vec<CausalConv1dConfig> {
        let hidden = self.fine_detail_head.hidden();
        let slice_width = self.fine_detail.head_channels();
        if hidden.is_empty() || slice_width == 0 {
            return Vec::new();
        }
        let mut widths = Vec::with_capacity(hidden.len() + 2);
        let input_width = if self.fine_detail_head.uses_body_features() {
            self.body_channels()
        } else {
            slice_width
        };
        widths.push(input_width);
        widths.extend_from_slice(hidden);
        widths.push(slice_width);
        widths
            .windows(2)
            .map(|pair| {
                CausalConv1dConfig::new(pair[0], pair[1], 1)
                    .with_bias(self.bias)
                    .with_weight_normalization(self.weight_normalization)
            })
            .collect()
    }

    fn fine_detail_latent_skip_config(
        &self,
        latent_skip_dim: usize,
    ) -> Result<Option<CausalConv1dConfig>> {
        if !self.fine_detail_head.uses_latent_skip() {
            return Ok(None);
        }
        let mut output_channels = self.fine_detail.checked_head_channels().ok_or_else(|| {
            Error::validation("fine-detail latent-skip projection width overflows usize")
        })?;
        if self.fine_detail_head.uses_phase_expanded_latent_skip() {
            let factor = self.checked_total_upsample().ok_or_else(|| {
                Error::validation(format!(
                    "total upsample (product of stage ratios) must be <= {MAX_TOTAL_RESAMPLE}"
                ))
            })?;
            output_channels = output_channels.checked_mul(factor).ok_or_else(|| {
                Error::validation("phase-expanded latent-skip projection width overflows usize")
            })?;
        }
        Ok(Some(
            CausalConv1dConfig::new(latent_skip_dim, output_channels, 1)
                .with_bias(self.fine_detail_head.latent_skip_projection_bias(self.bias))
                .with_weight_normalization(self.weight_normalization),
        ))
    }

    /// Build the dedicated fine-detail refiner, or `None` for a shared head. Validated
    /// upstream; a validated config is the only thing this builds.
    fn build_fine_detail_head(&self, device: &Device) -> Result<Option<FineDetailMlp>> {
        let configs = self.fine_detail_head_configs();
        if configs.is_empty() {
            return Ok(None);
        }
        let layers = configs
            .into_iter()
            .map(|config| config.try_init(device))
            .collect::<Result<Vec<_>>>()?;
        Ok(Some(FineDetailMlp::new(layers)))
    }

    /// The [`CausalPlan`] describing the *learned* decoder's temporal geometry
    /// (latent → amplitude frames), so its latency is checkable before a weight
    /// exists (A4). Every decoder layer - input projection, sub-pixel upsamplers,
    /// residual units, pointwise head - is causal, so the plan's
    /// [`lookahead`](helena::CausalPlan::lookahead) is zero: the decoder network
    /// looks only backward. The *output-stage* lookahead lives in the fixed synth,
    /// recorded separately by [`noiseband_lookahead_frames`](Self::noiseband_lookahead_frames).
    ///
    /// Returns [`Error::Validation`] if the config does not
    /// [`validate`](Self::validate) or a geometry field exceeds `u32`.
    pub fn plan(&self) -> Result<CausalPlan> {
        self.validate()?;
        let mut layers: Vec<CausalLayer> = Vec::new();
        layers.push(self.input_config().plan_layer()?);
        let mut width = self.base_channels;
        for stage in &self.stages {
            layers.push(self.upsample_config(width, stage).plan_layer()?);
            width = stage.out_channels;
            for &dilation in &self.dilations {
                layers.extend(self.residual_config(width, dilation).plan_layers()?);
            }
        }
        layers.push(self.head_config(width).plan_layer()?);
        CausalPlan::new(layers).map_err(Error::from)
    }

    /// Check the construction invariants as a typed [`Error::Validation`], so a
    /// config-driven caller fails closed at the trust boundary rather than tripping
    /// a panic deep in construction.
    ///
    /// Per-convolution caps (channels/kernel/dilation/stride/left-context, plus the
    /// upsampler's fanned-out width) are delegated to the underlying
    /// [`causal`](crate::causal) configs, reusing their ceilings; this adds only the
    /// structural caps a stacked decoder introduces (stage count, total upsampling).
    pub fn validate(&self) -> Result<()> {
        if self.latent_dim == 0 || self.base_channels == 0 || self.bands == 0 {
            return Err(Error::validation(
                "latent_dim, base_channels, and bands must be positive",
            ));
        }
        self.fine_detail.validate()?;
        self.energy_envelope.validate()?;
        self.fine_detail_head.validate()?;
        self.carrier
            .validate(self.bands, self.amplitude_activation)?;
        if !self.fine_detail_head.is_shared() && self.fine_detail.is_disabled() {
            return Err(Error::validation(
                "fine_detail_head mlp needs a non-disabled fine_detail branch to refine",
            ));
        }
        // Delegate the pointwise convs' channel caps to the causal-conv config, the
        // same ceilings the head uses.
        for config in self.fine_detail_head_configs() {
            config.validate()?;
        }
        if let Some(config) = self.fine_detail_latent_skip_config(self.latent_dim)? {
            if self.fine_detail_head.uses_identity_latent_skip() {
                config.validate_zero_initialization()?;
            } else {
                config.validate()?;
            }
        }
        if !self.noise_band_gain.is_finite()
            || self.noise_band_gain < 0.0
            || self.noise_band_gain > 1.0
        {
            return Err(Error::validation(
                "noise_band_gain must be finite and in [0, 1]",
            ));
        }
        // Range-checked above, so `<= 0.0` is exactly the bypass case.
        if self.noise_band_gain <= 0.0 && self.fine_detail.is_disabled() {
            return Err(Error::validation(
                "noise_band_gain == 0 bypasses the noise carrier, so it needs a non-disabled fine_detail branch to synthesize the waveform",
            ));
        }
        if self.stages.is_empty() {
            return Err(Error::validation(
                "stages must be non-empty (the decoder upsamples from the latent rate)",
            ));
        }
        if self.stages.len() > MAX_STAGES {
            return Err(Error::validation(format!(
                "stage count must be <= {MAX_STAGES}"
            )));
        }
        if self.dilations.is_empty() {
            return Err(Error::validation(
                "dilations must be non-empty (each stage needs at least one residual unit)",
            ));
        }
        if self.dilations.len() > MAX_DILATIONS_PER_STAGE {
            return Err(Error::validation(format!(
                "dilation count must be <= {MAX_DILATIONS_PER_STAGE}"
            )));
        }
        if self.checked_total_upsample().is_none() {
            return Err(Error::validation(format!(
                "total upsample (product of stage ratios) must be <= {MAX_TOTAL_RESAMPLE}"
            )));
        }
        if self.checked_head_channels().is_none() || self.checked_shared_head_channels().is_none() {
            return Err(Error::validation(
                "decoder output head width overflows usize",
            ));
        }
        self.input_config().validate()?;
        let mut width = self.base_channels;
        for stage in &self.stages {
            self.upsample_config(width, stage).validate()?;
            width = stage.out_channels;
            for &dilation in &self.dilations {
                self.residual_config(width, dilation).validate()?;
            }
        }
        self.head_config(width).validate()?;
        validate_parameter_elements("decoder", self.parameter_elements(None, None, None)?)?;
        Ok(())
    }

    /// Validate and initialize the decoder on `device` (no panic path).
    ///
    /// Returns [`Error::Validation`] if [`validate`](Self::validate) rejects the
    /// config; a validated config is the only thing this builds. The decoder is a
    /// single [`CausalStack`] - input projection, then each stage's sub-pixel
    /// upsample and residual units, then the pointwise output head - so streaming is
    /// count-correct by construction.
    pub fn try_init(&self, device: &Device) -> Result<Decoder> {
        self.try_init_with_contract(None, None, None, device)
    }

    pub(in crate::vae) fn try_init_with_contract(
        &self,
        residual_latent_dim: Option<usize>,
        input_film_feature_dim: Option<usize>,
        body_film_feature_dim: Option<usize>,
        device: &Device,
    ) -> Result<Decoder> {
        self.validate()?;
        if residual_latent_dim.is_some() && !self.fine_detail_head.uses_latent_skip() {
            return Err(Error::validation(
                "a residual-only latent requires a fine-detail latent-skip head",
            ));
        }
        if input_film_feature_dim.is_some() && body_film_feature_dim.is_some() {
            return Err(Error::validation(
                "decoder cannot combine input and body FiLM",
            ));
        }
        let latent_skip_dim = residual_latent_dim.unwrap_or(self.latent_dim);
        let latent_skip_config = self.fine_detail_latent_skip_config(latent_skip_dim)?;
        if let Some(config) = &latent_skip_config {
            if self.fine_detail_head.uses_identity_latent_skip() {
                config.validate_zero_initialization()?;
            } else {
                config.validate()?;
            }
        }

        let mut layers: Vec<StackLayer> = Vec::new();
        layers.push(StackLayer::Conv(self.input_config().try_init(device)?));
        let mut width = self.base_channels;
        for stage in &self.stages {
            layers.push(StackLayer::Up(
                self.upsample_config(width, stage).try_init(device)?,
            ));
            width = stage.out_channels;
            for &dilation in &self.dilations {
                layers.push(StackLayer::ResBlock(
                    self.residual_config(width, dilation).try_init(device)?,
                ));
            }
        }
        layers.push(StackLayer::Conv(self.head_config(width).try_init(device)?));

        // Built after the shared stack, preserving the default decoder's parameter
        // order and every existing dedicated head's layout.
        let fine_detail_head = self.build_fine_detail_head(device)?;
        // Built after the existing head so every prior variant keeps its parameter
        // initialization order and checkpoint layout.
        let (fine_detail_latent_skip, fine_detail_bounded_latent_skip) = match latent_skip_config {
            None => (None, None),
            Some(config) => match self.fine_detail_head.bounded_latent_skip_gain() {
                Some(max_gain) => (
                    None,
                    Some(BoundedLatentSkip::new(
                        config.try_init(device)?,
                        max_gain,
                        device,
                    )),
                ),
                None if self.fine_detail_head.uses_identity_latent_skip() => {
                    (Some(config.try_init_zeroed(device)?), None)
                }
                None => (Some(config.try_init(device)?), None),
            },
        };

        Ok(Decoder {
            stack: CausalStack::new(layers),
            input_film: input_film_feature_dim
                .map(|feature_dim| DecoderInputFilm::try_new(feature_dim, self.latent_dim, device))
                .transpose()?,
            body_film: body_film_feature_dim
                .map(|feature_dim| {
                    DecoderBodyFilm::try_new(
                        feature_dim,
                        self.body_channels(),
                        self.total_upsample(),
                        device,
                    )
                })
                .transpose()?,
            fine_detail_head,
            fine_detail_latent_skip,
            fine_detail_bounded_latent_skip,
            amplitude_activation: self.amplitude_activation,
            carrier: self.carrier,
            fine_detail: self.fine_detail,
            energy_envelope: self.energy_envelope,
            noise_band_gain: self.noise_band_gain,
            latent_dim: self.latent_dim,
            residual_latent_dim,
            bands: self.bands,
            total_upsample: self.total_upsample(),
            head_channels: self.head_channels(),
            shared_head_channels: self.shared_head_channels(),
            fine_detail_head_kind: self.fine_detail_head.clone(),
            weight_normalization: self.weight_normalization,
        })
    }
}
