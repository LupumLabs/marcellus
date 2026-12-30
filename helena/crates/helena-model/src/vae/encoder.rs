use burn::prelude::*;
use burn::tensor::Distribution;
use helena::{CausalLayer, CausalPlan, Error, Result};
use serde::{Deserialize, Serialize};

use crate::causal::{
    CausalConv1dConfig, CausalStack, CausalStackCache, CausalWeightNormalization, StackLayer,
};

use super::resblock::CausalResBlockConfig;
use super::{
    MAX_DILATIONS_PER_STAGE, MAX_STAGES, MAX_TOTAL_RESAMPLE, add_parameter_elements,
    validate_parameter_elements,
};

/// Semantic partition of the encoder posterior.
///
/// `Shared` preserves the original contract: every posterior coordinate enters
/// the decoder body and any latent-skip head. `ResidualSplit` reserves the final
/// `residual_dim` coordinates for the fine-detail latent skip; the decoder body
/// receives only the leading coordinates. The total posterior width remains
/// [`EncoderConfig::latent_dim`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum EncoderLatentLayout {
    /// One posterior shared by every decoder path.
    #[default]
    Shared,
    /// A decoder-body prefix followed by a residual-only suffix.
    ResidualSplit {
        /// Width reserved for the fine-detail residual path.
        residual_dim: usize,
    },
}

impl EncoderLatentLayout {
    /// Validate the partition against its total posterior width.
    pub fn validate(self, latent_dim: usize) -> Result<()> {
        match self {
            Self::Shared => Ok(()),
            Self::ResidualSplit { residual_dim }
                if residual_dim > 0 && residual_dim < latent_dim =>
            {
                Ok(())
            }
            Self::ResidualSplit { residual_dim } => Err(Error::validation(format!(
                "residual_split residual_dim {residual_dim} must be positive and smaller than encoder latent_dim {latent_dim}"
            ))),
        }
    }

    /// Width routed through the decoder body before optional conditioning.
    pub fn decoder_dim(self, latent_dim: usize) -> Result<usize> {
        self.validate(latent_dim)?;
        Ok(match self {
            Self::Shared => latent_dim,
            Self::ResidualSplit { residual_dim } => latent_dim - residual_dim,
        })
    }

    /// Width routed only to the fine-detail latent skip.
    pub const fn residual_dim(self) -> Option<usize> {
        match self {
            Self::Shared => None,
            Self::ResidualSplit { residual_dim } => Some(residual_dim),
        }
    }

    pub(super) fn split(self, latent: Tensor<3>) -> Result<(Tensor<3>, Option<Tensor<3>>)> {
        let [_, actual_dim, _] = latent.dims();
        let decoder_dim = self.decoder_dim(actual_dim)?;
        Ok(match self {
            Self::Shared => (latent, None),
            Self::ResidualSplit { residual_dim } => {
                let decoder = latent.clone().narrow(1, 0, decoder_dim);
                let residual = latent.narrow(1, decoder_dim, residual_dim);
                (decoder, Some(residual))
            }
        })
    }
}

/// One stage of the config-driven encoder topology: a residual stack followed by
/// a strided downsample.
///
/// Self-contained (output width + decimation ratio) so the schedule needs no
/// length-coupled parallel vectors. The stage's *input* width is the previous
/// stage's output, or `base_channels` for the first stage; only the output width
/// and the ratio vary per stage, so those are all this carries.
#[derive(Config, Debug)]
pub struct EncoderStageConfig {
    /// Channel width after this stage's downsample.
    pub out_channels: usize,
    /// Temporal decimation factor of this stage (the RAVE "ratio").
    pub ratio: usize,
    /// Kernel taps of this stage's strided downsample. Defaults to the original
    /// shared residual kernel; wider kernels can make input coverage explicit.
    #[config(default = 3)]
    pub downsample_kernel_size: usize,
}

/// Configuration for a causal [`Encoder`].
///
/// Drives the whole topology: input channel width, stem width, the per-stage
/// schedule (count, ratio, and widths via [`EncoderStageConfig`]), the
/// residual-stack dilation pattern repeated within every stage, and the posterior
/// latent width. `latent_dim` and `stages` are the load-bearing choices and so are
/// the [`new`](Self::new) arguments; the rest default to a RAVE-lineage shape.
/// Use `new` and `with_*` setters outside this crate; the struct is non-exhaustive
/// so additive config fields do not become downstream source breaks. Direct
/// cross-crate struct literals are intentionally not the construction contract
/// for this unpublished model crate.
#[derive(Config, Debug)]
#[non_exhaustive]
pub struct EncoderConfig {
    /// Posterior latent width: the control-surface dimensionality (RAVE nominal
    /// ~128; the informative subspace is exposed post-hoc, `SYNTH-7`).
    pub latent_dim: usize,
    /// Semantic routing of the posterior coordinates.
    #[config(default = "EncoderLatentLayout::Shared")]
    pub latent_layout: EncoderLatentLayout,
    /// Downsampling stages, finest first. `stages.len()` is the stage count and
    /// the product of the ratios is the total decimation to the latent rate.
    pub stages: Vec<EncoderStageConfig>,
    /// Input channel width: `1` for mono, `2` for stereo, or a later analysis-band
    /// layout when PQMF lands.
    #[config(default = 1)]
    pub in_channels: usize,
    /// Stem width: the input-projection target and the width stage 0's residual
    /// units run at.
    #[config(default = 64)]
    pub base_channels: usize,
    /// Dilations of the residual units within every stage (RAVE's `1, 3, 9`, which
    /// widens the receptive field cheaply). Its length is the residual-units-per-
    /// stage count, required non-empty so each stage carries at least one unit.
    #[config(default = "vec![1, 3, 9]")]
    pub dilations: Vec<usize>,
    /// Temporal kernel of the input projection and residual convs. Each stage owns
    /// its strided downsample kernel separately.
    #[config(default = 3)]
    pub kernel_size: usize,
    /// Whether the convolutions carry bias terms, applied uniformly to every conv
    /// (input projection, residual units, downsamples, and the posterior head) so
    /// `false` leaves no silently-biased layer.
    #[config(default = true)]
    pub bias: bool,
    /// Streaming-safe weight reparameterization applied uniformly to every causal conv.
    #[config(default = "CausalWeightNormalization::None")]
    pub weight_normalization: CausalWeightNormalization,
}

impl EncoderConfig {
    fn posterior_channels(&self) -> Result<usize> {
        self.latent_dim
            .checked_mul(2)
            .ok_or_else(|| Error::validation("encoder posterior width overflows usize"))
    }

    pub(super) fn parameter_elements(&self) -> Result<usize> {
        let posterior_channels = self.posterior_channels()?;
        let mut total = 0;
        add_parameter_elements(
            &mut total,
            self.input_config().parameter_elements(),
            "encoder",
        )?;
        let mut width = self.base_channels;
        for stage in &self.stages {
            for &dilation in &self.dilations {
                add_parameter_elements(
                    &mut total,
                    self.residual_config(width, dilation).parameter_elements(),
                    "encoder",
                )?;
            }
            add_parameter_elements(
                &mut total,
                self.downsample_config(width, stage).parameter_elements(),
                "encoder",
            )?;
            width = stage.out_channels;
        }
        add_parameter_elements(
            &mut total,
            self.head_config(width, posterior_channels)
                .parameter_elements(),
            "encoder",
        )?;
        Ok(total)
    }

    /// Total temporal decimation from the waveform to the latent rate: the product
    /// of the per-stage ratios, *saturating* so a pathological unvalidated config
    /// yields `usize::MAX` instead of wrapping. A validated config is bounded by
    /// `MAX_TOTAL_RESAMPLE`, so the value is exact there.
    pub fn total_stride(&self) -> usize {
        self.stages
            .iter()
            .map(|s| s.ratio)
            .fold(1, usize::saturating_mul)
    }

    /// Latent frames a `time`-sample input produces: `time.div_ceil(total)`. The
    /// nested per-stage `div_ceil`s collapse to one division by the total stride.
    /// Streaming reproduces this exactly when `time` is a multiple of that stride.
    pub fn frames_out(&self, time: usize) -> usize {
        time.div_ceil(self.total_stride())
    }

    /// Largest full-sequence activation tensor implied by `input_frames`.
    ///
    /// This accounts for each convolution's explicit causal left padding at its
    /// actual temporal rate, every residual intermediate, each downsample output,
    /// and the doubled posterior head. It is a pre-allocation trust-boundary check,
    /// independent of learned parameter count.
    pub fn maximum_activation_elements(&self, input_frames: usize) -> Result<usize> {
        self.validate()?;
        if input_frames == 0 {
            return Err(Error::validation(
                "encoder activation accounting needs at least one input frame",
            ));
        }

        let mut maximum = activation_elements(input_frames, self.in_channels)?;
        maximum = maximum.max(padded_activation_elements(
            input_frames,
            self.in_channels,
            self.input_config().left_context(),
        )?);
        maximum = maximum.max(activation_elements(input_frames, self.base_channels)?);

        let mut frames = input_frames;
        let mut width = self.base_channels;
        for stage in &self.stages {
            for &dilation in &self.dilations {
                let residual = self.residual_config(width, dilation);
                maximum = maximum.max(padded_activation_elements(
                    frames,
                    width,
                    residual.left_context(),
                )?);
                maximum = maximum.max(activation_elements(frames, width)?);
            }
            let downsample = self.downsample_config(width, stage);
            maximum = maximum.max(padded_activation_elements(
                frames,
                width,
                downsample.left_context(),
            )?);
            frames = frames.div_ceil(stage.ratio);
            width = stage.out_channels;
            maximum = maximum.max(activation_elements(frames, width)?);
        }
        maximum = maximum.max(activation_elements(frames, self.posterior_channels()?)?);
        Ok(maximum)
    }

    /// Full-sequence convolution multiply-accumulates implied by `input_frames`.
    ///
    /// The count follows the encoder at each downsampled temporal rate and covers
    /// the stem, both convolutions in every residual unit, downsamplers, and the
    /// posterior head. Callers can reject hostile but allocation-safe topologies
    /// before initializing a backend.
    pub fn multiply_accumulates(&self, input_frames: usize) -> Result<u64> {
        self.validate()?;
        if input_frames == 0 {
            return Err(Error::validation(
                "encoder work accounting needs at least one input frame",
            ));
        }

        let mut total = convolution_macs(
            input_frames,
            self.in_channels,
            self.base_channels,
            self.kernel_size,
        )?;
        let mut frames = input_frames;
        let mut width = self.base_channels;
        for stage in &self.stages {
            for _ in &self.dilations {
                add_macs(
                    &mut total,
                    convolution_macs(frames, width, width, self.kernel_size)?,
                )?;
                add_macs(&mut total, convolution_macs(frames, width, width, 1)?)?;
            }
            frames = frames.div_ceil(stage.ratio);
            add_macs(
                &mut total,
                convolution_macs(
                    frames,
                    width,
                    stage.out_channels,
                    stage.downsample_kernel_size,
                )?,
            )?;
            width = stage.out_channels;
        }
        add_macs(
            &mut total,
            convolution_macs(frames, width, self.posterior_channels()?, 1)?,
        )?;
        Ok(total)
    }

    /// `Some(product)` if the per-stage ratios multiply within `MAX_TOTAL_RESAMPLE`,
    /// else `None`. Checked so a pathological schedule fails closed instead of
    /// wrapping; [`validate`](Self::validate) maps the `None` to a typed error.
    fn checked_total_stride(&self) -> Option<usize> {
        self.stages
            .iter()
            .try_fold(1usize, |acc, s| acc.checked_mul(s.ratio))
            .filter(|&p| p <= MAX_TOTAL_RESAMPLE)
    }

    fn input_config(&self) -> CausalConv1dConfig {
        CausalConv1dConfig::new(self.in_channels, self.base_channels, self.kernel_size)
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

    fn downsample_config(&self, in_width: usize, stage: &EncoderStageConfig) -> CausalConv1dConfig {
        CausalConv1dConfig::new(in_width, stage.out_channels, stage.downsample_kernel_size)
            .with_stride(stage.ratio)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    /// The posterior head: a *pointwise* causal conv projecting the final stage's
    /// features to the `2 * latent_dim` posterior parameters (mean then
    /// log-variance). Pointwise (kernel 1) so the head adds no left-context;
    /// temporal mixing is the residual stacks' job. A wider head is a one-field
    /// refinement deferred to the training objective (`SYNTH-5`).
    fn head_config(&self, in_width: usize, posterior_channels: usize) -> CausalConv1dConfig {
        CausalConv1dConfig::new(in_width, posterior_channels, 1)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    /// The [`CausalPlan`] describing this encoder's temporal geometry, so its
    /// latency and total stride are checkable *before a weight exists* (A4). The
    /// residual units and the pointwise head add no stride (they are stride-1
    /// convs), so the plan carries only the input projection and each stage's
    /// residual units and strided downsample, in forward order. The total stride
    /// of the plan therefore equals [`total_stride`](Self::total_stride).
    ///
    /// Returns [`Error::Validation`] if the config does not
    /// [`validate`](Self::validate) or a geometry field exceeds `u32`.
    pub fn plan(&self) -> Result<CausalPlan> {
        self.validate()?;
        let mut layers: Vec<CausalLayer> = Vec::new();
        layers.push(self.input_config().plan_layer()?);
        let mut width = self.base_channels;
        for stage in &self.stages {
            for &dilation in &self.dilations {
                layers.extend(self.residual_config(width, dilation).plan_layers()?);
            }
            layers.push(self.downsample_config(width, stage).plan_layer()?);
            width = stage.out_channels;
        }
        layers.push(
            self.head_config(width, self.posterior_channels()?)
                .plan_layer()?,
        );
        CausalPlan::new(layers).map_err(Error::from)
    }

    /// Check the construction invariants as a typed [`Error::Validation`], so a
    /// config-driven caller fails closed at the trust boundary rather than tripping
    /// a panic deep in construction.
    ///
    /// Per-convolution caps (channels/kernel/dilation/stride/left-context) are
    /// delegated to the underlying [`causal`](crate::causal) configs, including each
    /// stage's downsample kernel. This adds only the structural caps a stacked encoder
    /// introduces (stage count, total decimation, posterior width).
    pub fn validate(&self) -> Result<()> {
        if self.latent_dim == 0 {
            return Err(Error::validation("latent_dim must be positive"));
        }
        self.latent_layout.validate(self.latent_dim)?;
        if self.in_channels == 0 || self.base_channels == 0 {
            return Err(Error::validation(
                "in_channels and base_channels must be positive",
            ));
        }
        if self.stages.is_empty() {
            return Err(Error::validation(
                "stages must be non-empty (the encoder compresses to a latent rate)",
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
        if self.checked_total_stride().is_none() {
            return Err(Error::validation(format!(
                "total stride (product of stage ratios) must be <= {MAX_TOTAL_RESAMPLE}"
            )));
        }
        let posterior_channels = self.posterior_channels()?;
        self.input_config().validate()?;
        let mut width = self.base_channels;
        for stage in &self.stages {
            for &dilation in &self.dilations {
                self.residual_config(width, dilation).validate()?;
            }
            self.downsample_config(width, stage).validate()?;
            width = stage.out_channels;
        }
        self.head_config(width, posterior_channels).validate()?;
        validate_parameter_elements("encoder", self.parameter_elements()?)?;
        Ok(())
    }

    /// Validate and initialize the encoder on `device` (no panic path).
    ///
    /// Returns [`Error::Validation`] if [`validate`](Self::validate) rejects the
    /// config; a validated config is the only thing this builds. The encoder is a
    /// single [`CausalStack`]: input projection, then each stage's residual units
    /// and strided downsample, then the pointwise posterior head. Streaming is
    /// count-correct by construction (the old hand-zipped stage/cache vectors and
    /// their count asserts are gone).
    pub fn try_init(&self, device: &Device) -> Result<Encoder> {
        self.validate()?;
        let posterior_channels = self.posterior_channels()?;

        let mut layers: Vec<StackLayer> = Vec::new();
        layers.push(StackLayer::Conv(self.input_config().try_init(device)?));
        let mut width = self.base_channels;
        for stage in &self.stages {
            for &dilation in &self.dilations {
                layers.push(StackLayer::ResBlock(
                    self.residual_config(width, dilation).try_init(device)?,
                ));
            }
            layers.push(StackLayer::Conv(
                self.downsample_config(width, stage).try_init(device)?,
            ));
            width = stage.out_channels;
        }
        layers.push(StackLayer::Conv(
            self.head_config(width, posterior_channels)
                .try_init(device)?,
        ));

        Ok(Encoder {
            stack: CausalStack::new(layers),
            in_channels: self.in_channels,
            latent_dim: self.latent_dim,
            latent_layout: self.latent_layout,
            total_stride: self.total_stride(),
            weight_normalization: self.weight_normalization,
        })
    }
}

fn activation_elements(frames: usize, channels: usize) -> Result<usize> {
    frames
        .checked_mul(channels)
        .ok_or_else(|| Error::validation("encoder activation element count overflows usize"))
}

fn padded_activation_elements(frames: usize, channels: usize, context: usize) -> Result<usize> {
    frames
        .checked_add(context)
        .ok_or_else(|| Error::validation("encoder padded frame count overflows usize"))
        .and_then(|frames| activation_elements(frames, channels))
}

fn convolution_macs(
    frames: usize,
    channels_in: usize,
    channels_out: usize,
    kernel: usize,
) -> Result<u64> {
    [frames, channels_in, channels_out, kernel]
        .into_iter()
        .try_fold(1u64, |total, value| {
            let value = u64::try_from(value)
                .map_err(|_| Error::validation("encoder work count does not fit u64"))?;
            total
                .checked_mul(value)
                .ok_or_else(|| Error::validation("encoder work count overflows u64"))
        })
}

fn add_macs(total: &mut u64, value: u64) -> Result<()> {
    *total = total
        .checked_add(value)
        .ok_or_else(|| Error::validation("encoder work total overflows u64"))?;
    Ok(())
}

/// The encoder's diagonal-Gaussian posterior over the latent, at the compressed
/// rate. `mean` and `logvar` are each `[batch, latent_dim, frames]`.
/// Sampling and KL require all three axes to be nonempty.
///
/// [`sample`](Self::sample) draws the reparameterized latent `z = µ + σ·ε` the VAE
/// trains through (`SYNTH-4d`); inference skips it and reads `mean` directly, so the
/// deterministic path carries no RNG. [`kl_divergence`](Self::kl_divergence) is the
/// analytic KL to the standard-normal prior, per latent dimension; the objective
/// (`SYNTH-5`) sums and weights it, and the active-rank diagnostic (`SYNTH-7`) reads
/// the per-dimension signal directly. `logvar` is the *log* variance, the numerically
/// stable parameterization every consumer expects.
#[derive(Debug, Clone)]
pub struct Posterior {
    /// Posterior mean `µ`, `[batch, latent_dim, frames]`.
    pub mean: Tensor<3>,
    /// Posterior log-variance `log σ²`, `[batch, latent_dim, frames]`.
    pub logvar: Tensor<3>,
}

impl Posterior {
    fn validate_pair(&self) -> Result<()> {
        if self.mean.dims() != self.logvar.dims() {
            return Err(Error::shape(
                self.mean.dims().to_vec(),
                self.logvar.dims().to_vec(),
            ));
        }
        if self.mean.dims().contains(&0) {
            return Err(Error::validation(format!(
                "posterior requires nonempty batch, latent and frame axes, got {:?}",
                self.mean.dims()
            )));
        }
        crate::validate_tensor_placement(
            &self.logvar,
            &self.mean.device(),
            self.mean.dtype(),
            "posterior log variance",
        )
    }

    /// The reparameterized latent sample `z = µ + σ·ε`, with `σ = exp(½·logvar)` and
    /// `ε ~ N(0, 1)` drawn on the posterior's device.
    ///
    /// The VAE training path: the affine map keeps `z` differentiable in `µ` and
    /// `logvar` while isolating the randomness in the constant `ε` (the
    /// reparameterization trick), so reconstruction gradients reach the encoder.
    /// Inference does not sample; it reads `mean` directly, which is deterministic and
    /// RNG-free, so a streamed reconstruction never depends on the backend's RNG state.
    pub fn sample(&self) -> Result<Tensor<3>> {
        self.validate_pair()?;
        let std = self.logvar.clone().mul_scalar(0.5).exp();
        let eps = self.mean.random_like(Distribution::Normal(0.0, 1.0));
        Ok(self.mean.clone() + std.mul(eps))
    }

    /// The analytic KL divergence to the standard-normal prior, *per latent dimension*:
    /// `[latent_dim]`, averaged over the batch and time frames.
    ///
    /// For a diagonal Gaussian `N(µ, σ²)` against `N(0, I)` the divergence is closed
    /// form, `½·(µ² + σ² − 1 − log σ²)` per element (`σ² = exp(logvar)`), so it needs no
    /// sampling and its gradient flows analytically to both `µ` and `logvar`. Averaging
    /// over the batch and frames but *not* the latent axis keeps the term batch- and
    /// length-invariant, commensurable with the per-frame reconstruction loss, while
    /// preserving the per-dimension contributions the train-wide / expose-narrow
    /// active-rank analysis (`SYNTH-7`) reads directly. The reconstruction + KL objective
    /// (`SYNTH-5`) sums this over the latent axis for its scalar regularizer and weights
    /// it by β; holding the sum and the weight outside is what leaves the per-dimension
    /// signal intact here.
    pub fn kl_divergence(&self) -> Result<Tensor<1>> {
        self.validate_pair()?;
        let [_, latent_dim, _] = self.mean.dims();
        let mean_sq = self.mean.clone().mul(self.mean.clone());
        let var = self.logvar.clone().exp();
        let per_element = mean_sq
            .add(var)
            .sub_scalar(1.0)
            .sub(self.logvar.clone())
            .mul_scalar(0.5);
        // Mean over batch (0) and frames (2); the latent axis (1) survives.
        Ok(per_element.mean_dim(0).mean_dim(2).reshape([latent_dim]))
    }
}

/// A causal, streaming-equivalent RAVE-lineage encoder: waveform to latent
/// posterior at the compressed rate.
///
/// `input projection → [residual stack → strided downsample] × stages → posterior
/// head`, all held in one [`CausalStack`]. Every layer is one of the
/// streaming-equivalent [`causal`](crate::causal) primitives, so the encoder as a
/// whole is streaming-equivalent: its block-wise
/// [`forward_streaming`](Self::forward_streaming) posterior is a bit-exact slice of
/// the full-sequence [`forward`](Self::forward) posterior, the property the
/// train-on-clips / run-on-blocks equivalence rests on.
///
/// # Streaming contract
///
/// [`forward_streaming`](Self::forward_streaming) requires each input block to be a
/// multiple of [`total_stride`](Self::total_stride) (the product of the per-stage
/// ratios), which the underlying [`CausalStack`] enforces as its block modulus. One
/// block then consumes a whole number of stride periods at every scale, so each
/// stage's strided downsample stays on its global stride grid and no sub-stride
/// phase is carried across blocks. A cache from a different encoder instance (a
/// topologically identical twin included) is rejected with an
/// [`Error::Validation`], not a panic.
///
/// Learnable weights live in the [`Module`](burn::module::Module); the per-stream
/// rolling memory lives in a separate [`EncoderCache`], so one encoder drives many
/// independent streams and the cache never reaches a checkpoint.
#[derive(Module, Debug)]
pub struct Encoder {
    stack: CausalStack,
    in_channels: usize,
    latent_dim: usize,
    #[module(skip)]
    latent_layout: EncoderLatentLayout,
    total_stride: usize,
    #[module(skip)]
    weight_normalization: CausalWeightNormalization,
}

impl Encoder {
    /// Waveform input channel count. The [`Vae`](super::Vae) composition requires this
    /// to match the synth output channels; [`Vae::from_parts`](super::Vae::from_parts)
    /// re-checks it on reload.
    pub fn in_channels(&self) -> usize {
        self.in_channels
    }

    /// Posterior latent width.
    pub fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Semantic routing of posterior coordinates into decoder paths.
    pub fn latent_layout(&self) -> EncoderLatentLayout {
        self.latent_layout
    }

    pub(super) fn split_latent(&self, latent: Tensor<3>) -> Result<(Tensor<3>, Option<Tensor<3>>)> {
        let [batch, actual_dim, frames] = latent.dims();
        if actual_dim != self.latent_dim {
            return Err(Error::shape(
                vec![batch, self.latent_dim, frames],
                vec![batch, actual_dim, frames],
            ));
        }
        self.latent_layout.split(latent)
    }

    /// Total temporal decimation from the waveform to the latent rate, and the
    /// streaming block-length modulus.
    pub fn total_stride(&self) -> usize {
        self.total_stride
    }

    /// Weight reparameterization used by every causal conv in this encoder.
    pub fn weight_normalization(&self) -> CausalWeightNormalization {
        self.weight_normalization
    }

    /// Full-sequence forward (training). Maps `[batch, in_channels, time]` to a
    /// posterior at `time.div_ceil(total_stride)` frames; each output frame depends
    /// only on inputs at or before its receptive window. Streaming reproduces this
    /// exactly when `time` is a multiple of [`total_stride`](Self::total_stride).
    ///
    /// Reject incompatible waveform or parameter placement before the first convolution.
    pub fn forward(&self, x: Tensor<3>) -> Result<Posterior> {
        Ok(self.split(self.stack.forward(x)?))
    }

    /// Mint a zeroed cache for `batch` independent streams, branded to this encoder.
    /// A fresh cache reproduces the full-sequence forward's zero left-pad at every
    /// layer, so the first streamed block matches [`forward`](Self::forward) on that
    /// block.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> EncoderCache {
        EncoderCache(self.stack.empty_cache(batch, device))
    }

    /// Streaming forward (inference). Concatenating the posteriors over any block
    /// decomposition of a signal into multiples of
    /// [`total_stride`](Self::total_stride) reproduces [`forward`](Self::forward) on
    /// the whole signal.
    ///
    /// Returns [`Error::Validation`], never a panic, if the block length is not a
    /// multiple of the total stride (which would split a stride period and desync a
    /// downsample's stride grid) or if `cache` was not minted by this encoder (a
    /// topologically identical twin included). The [`CausalStack`] performs both
    /// checks at the trust boundary.
    pub fn forward_streaming(&self, cache: &mut EncoderCache, x: Tensor<3>) -> Result<Posterior> {
        Ok(self.split(self.stack.forward_streaming(&mut cache.0, x)?))
    }

    /// Split the head's `2 * latent_dim` channels into the posterior's mean and
    /// log-variance. A pure channel-axis slice (it commutes with the time-axis
    /// concatenation over streamed blocks), so it preserves streaming-equivalence.
    fn split(&self, head: Tensor<3>) -> Posterior {
        let mean = head.clone().narrow(1, 0, self.latent_dim);
        let logvar = head.narrow(1, self.latent_dim, self.latent_dim);
        Posterior { mean, logvar }
    }
}

/// Per-stream rolling memory for [`Encoder::forward_streaming`], the encoder's
/// [`CausalStack`] cache. Branded to the encoder instance that minted it and kept
/// out of the [`Module`](burn::module::Module), so one encoder drives many
/// independent streams and the cache never reaches a checkpoint.
#[derive(Debug, Clone)]
pub struct EncoderCache(CausalStackCache);

impl EncoderCache {
    /// Reset every layer's cache to a fresh-stream (zeroed) state, so the next
    /// block behaves as a stream start. Idempotent.
    pub fn reset(&mut self) {
        self.0.reset();
    }
}
