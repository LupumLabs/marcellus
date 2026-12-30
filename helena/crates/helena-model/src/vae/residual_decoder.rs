use std::num::NonZeroU32;

use burn::prelude::*;
use helena::{CausalLayer, CausalPlan, Error, Result};
use serde::{Deserialize, Serialize};

use crate::causal::{
    CausalConv1dConfig, CausalConvUp1dConfig, CausalStack, CausalStackCache,
    CausalWeightNormalization, StackLayer,
};

use super::waveform::bounded_phase_shuffle;
use super::{CausalResBlockConfig, MAX_STAGES, MAX_TOTAL_RESAMPLE};

const MAX_RESIDUAL_ABS: f64 = 1.0;
const MAX_RESIDUAL_DILATIONS_PER_RATE: usize = 16;
const MAX_RESIDUAL_STACK_LAYERS: usize = 128;

/// Maximum absolute sample emitted by a causal residual decoder.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "f64", into = "f64")]
pub struct ResidualMaximumAmplitude(f64);

impl ResidualMaximumAmplitude {
    /// Validate a normalized-audio residual bound in `(0, 1]`.
    pub fn new(value: f64) -> Result<Self> {
        if !value.is_finite() || value <= 0.0 || value > MAX_RESIDUAL_ABS {
            return Err(Error::validation(format!(
                "residual decoder max_abs must be finite and in (0, {MAX_RESIDUAL_ABS}]"
            )));
        }
        Ok(Self(value))
    }

    /// Configured absolute sample bound.
    pub const fn get(self) -> f64 {
        self.0
    }
}

impl TryFrom<f64> for ResidualMaximumAmplitude {
    type Error = Error;

    fn try_from(value: f64) -> Result<Self> {
        Self::new(value)
    }
}

impl From<ResidualMaximumAmplitude> for f64 {
    fn from(value: ResidualMaximumAmplitude) -> Self {
        value.get()
    }
}

/// One residual-decoder upsampling stage.
#[derive(Config, Debug, PartialEq)]
pub struct CausalResidualDecoderStageConfig {
    /// Width after the sub-pixel upsampler.
    pub out_channels: usize,
    /// Temporal upsampling factor.
    pub ratio: usize,
}

/// Topology of an independently owned latent-to-waveform residual decoder.
///
/// The module has no carrier parameters or shared decoder features. Its final
/// pointwise projection is always raw and zero-initialized, making a fresh decoder
/// an exact additive no-op while the causal body may use weight normalization.
#[derive(Config, Debug, PartialEq)]
#[non_exhaustive]
pub struct CausalResidualDecoderConfig {
    /// Input latent width.
    pub latent_dim: usize,
    /// Upsampling stages from latent rate to residual-frame rate.
    pub stages: Vec<CausalResidualDecoderStageConfig>,
    /// Output waveform channels.
    pub channels: usize,
    /// Polyphase waveform samples emitted per final residual frame.
    pub samples_per_frame: usize,
    /// Absolute waveform bound after `tanh`.
    pub max_abs: ResidualMaximumAmplitude,
    /// Latent-rate projection width.
    #[config(default = 32)]
    pub base_channels: usize,
    /// Dilations applied before the first upsampler.
    #[config(default = "vec![1]")]
    pub latent_dilations: Vec<usize>,
    /// Dilations repeated after every upsampler.
    #[config(default = "vec![1, 2, 4]")]
    pub stage_dilations: Vec<usize>,
    /// Temporal kernel for the input projection, upsamplers, and residual blocks.
    #[config(default = 3)]
    pub kernel_size: usize,
    /// Bias policy for the body. The zero-initialized output projection follows it.
    #[config(default = false)]
    pub bias: bool,
    /// Streaming-safe body weight reparameterization. The zero output projection
    /// remains raw so exact no-op initialization is well-defined.
    #[config(default = "CausalWeightNormalization::None")]
    pub weight_normalization: CausalWeightNormalization,
}

impl CausalResidualDecoderConfig {
    /// Total latent-to-residual-frame upsampling, saturating before validation.
    pub fn total_upsample(&self) -> usize {
        self.stages
            .iter()
            .map(|stage| stage.ratio)
            .fold(1usize, usize::saturating_mul)
    }

    /// Output waveform samples for `latent_frames`, saturating before validation.
    pub fn samples_out(&self, latent_frames: usize) -> usize {
        latent_frames
            .saturating_mul(self.total_upsample())
            .saturating_mul(self.samples_per_frame)
    }

    fn checked_total_upsample(&self) -> Option<usize> {
        self.stages
            .iter()
            .try_fold(1usize, |acc, stage| acc.checked_mul(stage.ratio))
            .filter(|&factor| factor <= MAX_TOTAL_RESAMPLE)
    }

    fn checked_output_rows(&self) -> Option<usize> {
        self.channels.checked_mul(self.samples_per_frame)
    }

    fn checked_stack_layers(&self) -> Option<usize> {
        self.stages
            .len()
            .checked_mul(self.stage_dilations.len())?
            .checked_add(self.latent_dilations.len())?
            .checked_add(self.stages.len())?
            .checked_add(2)
            .filter(|&layers| layers <= MAX_RESIDUAL_STACK_LAYERS)
    }

    fn input_config(&self) -> CausalConv1dConfig {
        CausalConv1dConfig::new(self.latent_dim, self.base_channels, self.kernel_size)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    fn upsample_config(
        &self,
        in_channels: usize,
        stage: &CausalResidualDecoderStageConfig,
    ) -> CausalConvUp1dConfig {
        CausalConvUp1dConfig::new(
            in_channels,
            stage.out_channels,
            self.kernel_size,
            stage.ratio,
        )
        .with_bias(self.bias)
        .with_weight_normalization(self.weight_normalization)
    }

    fn residual_config(&self, channels: usize, dilation: usize) -> CausalResBlockConfig {
        CausalResBlockConfig::new(channels)
            .with_kernel_size(self.kernel_size)
            .with_dilation(dilation)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    fn output_config(&self, in_channels: usize) -> Result<CausalConv1dConfig> {
        Ok(CausalConv1dConfig::new(
            in_channels,
            self.checked_output_rows().ok_or_else(|| {
                Error::validation("residual decoder output width overflows usize")
            })?,
            1,
        )
        .with_bias(self.bias))
    }

    /// Validate resource bounds and topology before allocation.
    pub fn validate(&self) -> Result<()> {
        if self.latent_dim == 0
            || self.base_channels == 0
            || self.channels == 0
            || self.samples_per_frame == 0
        {
            return Err(Error::validation(
                "residual decoder latent_dim, base_channels, channels, and samples_per_frame must be positive",
            ));
        }
        if self.stages.is_empty() || self.stages.len() > MAX_STAGES {
            return Err(Error::validation(format!(
                "residual decoder stage count must be in 1..={MAX_STAGES}"
            )));
        }
        if self.latent_dilations.is_empty() || self.stage_dilations.is_empty() {
            return Err(Error::validation(
                "residual decoder latent_dilations and stage_dilations must be non-empty",
            ));
        }
        if self.latent_dilations.len() > MAX_RESIDUAL_DILATIONS_PER_RATE
            || self.stage_dilations.len() > MAX_RESIDUAL_DILATIONS_PER_RATE
        {
            return Err(Error::validation(format!(
                "residual decoder dilation count per rate must be <= {MAX_RESIDUAL_DILATIONS_PER_RATE}"
            )));
        }
        if self.checked_stack_layers().is_none() {
            return Err(Error::validation(format!(
                "residual decoder stack must contain <= {MAX_RESIDUAL_STACK_LAYERS} layers"
            )));
        }
        if self.checked_total_upsample().is_none() {
            return Err(Error::validation(format!(
                "residual decoder total upsample must be <= {MAX_TOTAL_RESAMPLE}"
            )));
        }

        self.input_config().validate()?;
        for &dilation in &self.latent_dilations {
            self.residual_config(self.base_channels, dilation)
                .validate()?;
        }
        let mut width = self.base_channels;
        for stage in &self.stages {
            self.upsample_config(width, stage).validate()?;
            width = stage.out_channels;
            for &dilation in &self.stage_dilations {
                self.residual_config(width, dilation).validate()?;
            }
        }
        self.output_config(width)?.validate_zero_initialization()?;
        Ok(())
    }

    pub(super) fn parameter_elements(&self) -> Result<usize> {
        let mut total = 0;
        let mut add = |count| super::add_parameter_elements(&mut total, count, "residual decoder");
        let mut width = self.base_channels;
        add(self.input_config().parameter_elements())?;
        for &dilation in &self.latent_dilations {
            add(self.residual_config(width, dilation).parameter_elements())?;
        }
        for stage in &self.stages {
            add(self.upsample_config(width, stage).parameter_elements())?;
            width = stage.out_channels;
            for &dilation in &self.stage_dilations {
                add(self.residual_config(width, dilation).parameter_elements())?;
            }
        }
        add(self.output_config(width)?.parameter_elements())?;
        Ok(total)
    }

    /// Validate topology and keyed F32 storage before normalization initializes a kernel.
    pub fn validate_checkpoint_capacity(&self) -> Result<()> {
        self.checkpoint_bytes().map(drop)
    }

    pub(super) fn checkpoint_bytes(&self) -> Result<usize> {
        self.validate()?;
        // The validated stack bounds these counts. Each residual block contributes
        // two kernels, each subpixel stage one. Only the final projection is always raw.
        let blocks = self.latent_dilations.len() + self.stages.len() * self.stage_dilations.len();
        let body = 1 + self.stages.len() + 2 * blocks;
        let normalized = self.weight_normalization == CausalWeightNormalization::PerOutputChannel;
        let ranks = (0..=body).flat_map(|index| {
            let gain = index < body && normalized;
            [Some(3), self.bias.then_some(1), gain.then_some(1)]
                .into_iter()
                .flatten()
        });
        crate::weights::checked_weight_bytes(self.parameter_elements()?, ranks)
    }

    /// Describe the learned causal topology before weights exist.
    pub fn plan(&self) -> Result<CausalPlan> {
        self.validate()?;
        let mut layers = Vec::<CausalLayer>::new();
        layers.push(self.input_config().plan_layer()?);
        for &dilation in &self.latent_dilations {
            layers.extend(
                self.residual_config(self.base_channels, dilation)
                    .plan_layers()?,
            );
        }
        let mut width = self.base_channels;
        for stage in &self.stages {
            layers.push(self.upsample_config(width, stage).plan_layer()?);
            width = stage.out_channels;
            for &dilation in &self.stage_dilations {
                layers.extend(self.residual_config(width, dilation).plan_layers()?);
            }
        }
        layers.push(self.output_config(width)?.plan_layer()?);
        let phase_factor = u32::try_from(self.samples_per_frame)
            .ok()
            .and_then(NonZeroU32::new)
            .ok_or_else(|| {
                Error::validation("residual decoder samples_per_frame must fit nonzero u32")
            })?;
        layers.push(CausalLayer::Upsample {
            factor: phase_factor,
            kernel: NonZeroU32::MIN,
        });
        CausalPlan::new(layers).map_err(Error::from)
    }

    /// Initialize a validated residual decoder.
    pub fn try_init(&self, device: &Device) -> Result<CausalResidualDecoder> {
        self.try_init_with_output(device, true)
    }

    fn try_init_with_output(
        &self,
        device: &Device,
        zero_output: bool,
    ) -> Result<CausalResidualDecoder> {
        self.validate()?;
        crate::causal::validate_weight_capacity(
            "residual decoder",
            Some(self.parameter_elements()?),
            self.weight_normalization,
            device.settings().float_dtype,
        )?
        .commit(device)?;
        let mut layers = Vec::<StackLayer>::new();
        layers.push(StackLayer::Conv(self.input_config().try_init(device)?));
        for &dilation in &self.latent_dilations {
            layers.push(StackLayer::ResBlock(
                self.residual_config(self.base_channels, dilation)
                    .try_init(device)?,
            ));
        }
        let mut width = self.base_channels;
        for stage in &self.stages {
            layers.push(StackLayer::Up(
                self.upsample_config(width, stage).try_init(device)?,
            ));
            width = stage.out_channels;
            for &dilation in &self.stage_dilations {
                layers.push(StackLayer::ResBlock(
                    self.residual_config(width, dilation).try_init(device)?,
                ));
            }
        }
        let output_config = self.output_config(width)?;
        let output = if zero_output {
            output_config.try_init_zeroed(device)?
        } else {
            output_config.try_init(device)?
        };
        layers.push(StackLayer::Conv(output));
        Ok(CausalResidualDecoder {
            stack: CausalStack::new(layers),
            config: self.clone(),
            total_upsample: self.total_upsample(),
        })
    }

    #[cfg(test)]
    pub(crate) fn try_init_active_output(&self, device: &Device) -> Result<CausalResidualDecoder> {
        self.try_init_with_output(device, false)
    }
}

/// Independently owned causal decoder from latent frames to bounded waveform residual.
#[derive(Module, Debug)]
pub struct CausalResidualDecoder {
    stack: CausalStack,
    #[module(skip)]
    config: CausalResidualDecoderConfig,
    total_upsample: usize,
}

/// Same-checkpoint decomposition of a residual decoder's final projection.
///
/// `residual = bias_only + weight_conditioned_effect` exactly. The effect is
/// measured after the bounded output activation, where projection weights and
/// bias are not independently additive.
pub struct CausalResidualAttribution {
    residual: Tensor<3>,
    bias_only: Tensor<3>,
    weight_conditioned_effect: Tensor<3>,
}

impl CausalResidualAttribution {
    /// Full bounded residual waveform.
    pub const fn residual(&self) -> &Tensor<3> {
        &self.residual
    }

    /// Bounded waveform emitted by the final projection bias alone.
    pub const fn bias_only(&self) -> &Tensor<3> {
        &self.bias_only
    }

    /// Exact post-activation change introduced by the latent-conditioned body.
    pub const fn weight_conditioned_effect(&self) -> &Tensor<3> {
        &self.weight_conditioned_effect
    }

    /// Consume the attribution into its three waveform tensors.
    pub fn into_parts(self) -> (Tensor<3>, Tensor<3>, Tensor<3>) {
        (
            self.residual,
            self.bias_only,
            self.weight_conditioned_effect,
        )
    }
}

impl CausalResidualDecoder {
    fn validate_input(&self, latent: &Tensor<3>) -> Result<()> {
        let [batch, actual_width, frames] = latent.dims();
        if actual_width != self.config.latent_dim {
            return Err(Error::shape(
                vec![self.config.latent_dim],
                vec![actual_width],
            ));
        }
        if batch == 0 || frames == 0 {
            return Err(Error::validation(
                "residual decoder input must contain at least one batch item and one latent frame",
            ));
        }
        Ok(())
    }

    fn waveform(&self, logits: Tensor<3>) -> Tensor<3> {
        bounded_phase_shuffle(
            logits,
            self.config.channels,
            self.config.samples_per_frame,
            self.config.max_abs.get(),
        )
    }

    /// Exact validated configuration that constructed this decoder.
    pub const fn config(&self) -> &CausalResidualDecoderConfig {
        &self.config
    }

    /// Total latent-to-residual-frame upsampling.
    pub const fn total_upsample(&self) -> usize {
        self.total_upsample
    }

    /// Full-sequence residual waveform `[batch, channels, samples]`.
    pub fn forward(&self, latent: Tensor<3>) -> Result<Tensor<3>> {
        self.validate_input(&latent)?;
        self.stack
            .validate_placement(&latent.device(), latent.dtype())?;
        Ok(self.waveform(self.stack.forward_prevalidated(latent)))
    }

    /// Decode and attribute the final projection without mutating model state.
    pub fn forward_attributed(&self, latent: Tensor<3>) -> Result<CausalResidualAttribution> {
        self.validate_input(&latent)?;
        self.stack
            .validate_placement(&latent.device(), latent.dtype())?;
        let body = self
            .stack
            .forward_to_last(latent)
            .expect("a validated residual decoder has an output layer");
        let zeros = body.zeros_like();
        let residual = self.waveform(
            self.stack
                .forward_last(body)
                .expect("a validated residual decoder has an output layer"),
        );
        let bias_only = self.waveform(
            self.stack
                .forward_last(zeros)
                .expect("a validated residual decoder has an output layer"),
        );
        let weight_conditioned_effect = residual.clone() - bias_only.clone();
        Ok(CausalResidualAttribution {
            residual,
            bias_only,
            weight_conditioned_effect,
        })
    }

    /// Mint a branded cache for `batch` independent streams.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> CausalResidualDecoderCache {
        CausalResidualDecoderCache {
            stack: self.stack.empty_cache(batch, device),
            batch,
        }
    }

    /// Streaming residual waveform. Any positive latent block length is valid.
    pub fn forward_streaming(
        &self,
        cache: &mut CausalResidualDecoderCache,
        latent: Tensor<3>,
    ) -> Result<Tensor<3>> {
        self.validate_input(&latent)?;
        let actual_batch = latent.dims()[0];
        if actual_batch != cache.batch {
            return Err(Error::shape(vec![cache.batch], vec![actual_batch]));
        }
        Ok(self.waveform(self.stack.forward_streaming(&mut cache.stack, latent)?))
    }
}

/// Per-stream state for [`CausalResidualDecoder`].
#[derive(Debug, Clone)]
pub struct CausalResidualDecoderCache {
    stack: CausalStackCache,
    batch: usize,
}

impl CausalResidualDecoderCache {
    /// Reset to stream start. Idempotent.
    pub fn reset(&mut self) {
        self.stack.reset();
    }
}
