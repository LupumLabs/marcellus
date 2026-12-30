use helena::{Error, Result};
use serde::{Deserialize, Serialize};

/// Bounds preventing malformed configs from driving unbounded allocations or degenerate norms.
pub const MAX_PRIOR_LATENT_DIM: usize = 256;
pub const MAX_PRIOR_BLOCK_FRAMES: usize = 64;
pub const MAX_PRIOR_HISTORY_BLOCKS: usize = 64;
/// Minimum backbone width so LayerNorm cannot collapse every feature to zero.
pub const MIN_PRIOR_MODEL_CHANNELS: usize = 2;
pub const MAX_PRIOR_MODEL_CHANNELS: usize = 512;
pub const MAX_PRIOR_HEADS: usize = 16;
pub const MAX_PRIOR_MLP_CHANNELS: usize = 2_048;
pub const MAX_PRIOR_LOCAL_CHANNELS: usize = 256;
pub const MAX_PRIOR_NOISE_DIM: usize = 256;
pub const MAX_PRIOR_PARAMETER_ELEMENTS: usize = 32 << 20;
/// Bounds for the DiagonalGaussian head log-std output to prevent variance collapse or blowup.
pub const MIN_PRIOR_LOG_STD: f32 = -6.0;
pub const MAX_PRIOR_LOG_STD: f32 = 2.0;

/// Conditional distribution head paired with the shared bounded-history backbone.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "TemporalPriorHeadRepr", into = "TemporalPriorHeadRepr")]
pub enum TemporalPriorHead {
    /// Deterministic conditional location diagnostic (Huber / L1 loss).
    DeterministicHuber,
    /// Diagonal Gaussian negative log-likelihood baseline (`mean` + clamped `log_std`).
    DiagonalGaussian,
    /// One-shot stochastic generator conditioned on an owned `N(0, I)` draw,
    /// trained with a multi-sample negative-type Euclidean energy-distance score.
    EnergyDistance { noise_dim: usize },
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
enum TemporalPriorHeadRepr {
    DeterministicHuber {},
    DiagonalGaussian {},
    EnergyDistance { noise_dim: usize },
}

impl From<TemporalPriorHead> for TemporalPriorHeadRepr {
    fn from(value: TemporalPriorHead) -> Self {
        match value {
            TemporalPriorHead::DeterministicHuber => Self::DeterministicHuber {},
            TemporalPriorHead::DiagonalGaussian => Self::DiagonalGaussian {},
            TemporalPriorHead::EnergyDistance { noise_dim } => Self::EnergyDistance { noise_dim },
        }
    }
}

impl TryFrom<TemporalPriorHeadRepr> for TemporalPriorHead {
    type Error = String;

    fn try_from(value: TemporalPriorHeadRepr) -> std::result::Result<Self, Self::Error> {
        Ok(match value {
            TemporalPriorHeadRepr::DeterministicHuber {} => Self::DeterministicHuber,
            TemporalPriorHeadRepr::DiagonalGaussian {} => Self::DiagonalGaussian,
            TemporalPriorHeadRepr::EnergyDistance { noise_dim } => {
                Self::EnergyDistance { noise_dim }
            }
        })
    }
}

impl TemporalPriorHead {
    /// Noise dimension drawn from the owned RNG per block proposal, or `0` for
    /// deterministic location prediction.
    pub const fn noise_dim(self, block_elements: usize) -> usize {
        match self {
            Self::DeterministicHuber => 0,
            Self::DiagonalGaussian => block_elements,
            Self::EnergyDistance { noise_dim } => noise_dim,
        }
    }

    /// Stable machine label for reports and artifacts.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DeterministicHuber => "deterministic_huber",
            Self::DiagonalGaussian => "diagonal_gaussian",
            Self::EnergyDistance { .. } => "energy_distance",
        }
    }
}

/// Configuration for [`super::TemporalPrior`].
///
/// Dimensions remain validated runtime values rather than type-level constants
/// so the public boundary stays decoupled from any specific codec latent width.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[non_exhaustive]
pub struct TemporalPriorConfig {
    /// Continuous VAE latent width per frame (e.g. `16`).
    pub latent_dim: usize,
    /// Frames per autoregressive block `B` (e.g. `12` for an 8.00 ms clock at 1,500 Hz).
    pub block_frames: usize,
    /// Fixed committed-block attention window `K` with exact FIFO eviction.
    pub history_blocks: usize,
    /// Local within-block causal convolution channel width (`kernel_size = 3`).
    pub local_channels: usize,
    /// Shared attention backbone width. Must be divisible by `heads`.
    pub model_channels: usize,
    /// Number of causal multi-head attention heads.
    pub heads: usize,
    /// Hidden width for the backbone FFN and conditional prediction head.
    pub mlp_channels: usize,
    /// Conditional distribution head.
    pub head: TemporalPriorHead,
    /// Optional finite positive per-scalar magnitude ceiling enforced on block acceptance.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        serialize_with = "serialize_optional_max_abs_latent",
        deserialize_with = "deserialize_present_max_abs_latent"
    )]
    pub max_abs_latent: Option<f32>,
}

fn serialize_optional_max_abs_latent<S>(
    value: &Option<f32>,
    serializer: S,
) -> std::result::Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    match value {
        None => serializer.serialize_none(),
        Some(v) if v.is_finite() && *v > 0.0 => serializer.serialize_f32(*v),
        Some(v) => Err(serde::ser::Error::custom(format!(
            "temporal prior max_abs_latent ({v}) must be finite and positive"
        ))),
    }
}

fn deserialize_present_max_abs_latent<'de, D>(
    deserializer: D,
) -> std::result::Result<Option<f32>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    // Deserializing `f32` directly ensures explicit `"max_abs_latent": null`
    // fails closed rather than silently removing a configured ceiling.
    let v = <f32 as serde::Deserialize>::deserialize(deserializer)?;
    if !v.is_finite() || v <= 0.0 {
        return Err(serde::de::Error::custom(format!(
            "temporal prior max_abs_latent ({v}) must be finite and positive"
        )));
    }
    Ok(Some(v))
}

impl TemporalPriorConfig {
    /// Construct a default config for the given codec latent width, block
    /// length, history capacity, and head; call [`validate`](Self::validate) or
    /// [`super::TemporalPrior::try_init`] to enforce bounds.
    pub fn new(
        latent_dim: usize,
        block_frames: usize,
        history_blocks: usize,
        head: TemporalPriorHead,
    ) -> Self {
        Self {
            latent_dim,
            block_frames,
            history_blocks,
            local_channels: 32,
            model_channels: 128,
            heads: 4,
            mlp_channels: 256,
            head,
            max_abs_latent: None,
        }
    }

    pub fn with_local_channels(mut self, local_channels: usize) -> Self {
        self.local_channels = local_channels;
        self
    }

    pub fn with_model_channels(mut self, model_channels: usize) -> Self {
        self.model_channels = model_channels;
        self
    }

    pub fn with_heads(mut self, heads: usize) -> Self {
        self.heads = heads;
        self
    }

    pub fn with_mlp_channels(mut self, mlp_channels: usize) -> Self {
        self.mlp_channels = mlp_channels;
        self
    }

    pub fn with_max_abs_latent(mut self, max_abs_latent: Option<f32>) -> Self {
        self.max_abs_latent = max_abs_latent;
        self
    }

    /// Total scalars in one `[block_frames, latent_dim]` latent block.
    pub fn block_elements(&self) -> Result<usize> {
        self.block_frames
            .checked_mul(self.latent_dim)
            .ok_or_else(|| Error::validation("temporal prior block_frames * latent_dim overflow"))
    }

    /// Fail-closed preflight of sequence-forward workspace products (`attention`,
    /// `local_conv`, `mlp`, and `head` sample expansion) before allocating model
    /// weights or input batches. Does not apply the quadratic pairwise energy-loss
    /// ceiling so forward-only sampling remains unconstrained by loss workspaces.
    pub fn validate_sequence_workload(
        &self,
        batch: usize,
        num_blocks: usize,
        samples: usize,
    ) -> Result<()> {
        self.validate()?;
        if batch == 0 || num_blocks == 0 || samples == 0 {
            return Err(Error::validation(
                "temporal prior workload requires positive batch, block, and sample counts",
            ));
        }
        match self.head {
            TemporalPriorHead::EnergyDistance { .. } => {
                if samples > super::MAX_PRIOR_ENERGY_SAMPLES {
                    return Err(Error::validation(format!(
                        "energy distance sample count ({samples}) exceeds ceiling {}",
                        super::MAX_PRIOR_ENERGY_SAMPLES
                    )));
                }
            }
            TemporalPriorHead::DeterministicHuber | TemporalPriorHead::DiagonalGaussian => {
                if samples != 1 {
                    return Err(Error::validation(format!(
                        "{} head requires samples == 1, got {samples}",
                        self.head.as_str()
                    )));
                }
            }
        }
        let block_elems = self.block_elements()?;
        let out_mult = match self.head {
            TemporalPriorHead::DiagonalGaussian => 2usize,
            TemporalPriorHead::DeterministicHuber | TemporalPriorHead::EnergyDistance { .. } => 1,
        };
        let head_in_w = match self.head {
            TemporalPriorHead::EnergyDistance { noise_dim } => self
                .model_channels
                .checked_add(noise_dim)
                .ok_or_else(|| Error::validation("temporal prior head width overflow"))?,
            TemporalPriorHead::DeterministicHuber | TemporalPriorHead::DiagonalGaussian => {
                self.model_channels
            }
        };
        // `local_conv` has fixed `kernel_size = 3` (`left_context = 2`).
        let padded_conv_frames = self
            .block_frames
            .checked_add(2)
            .ok_or_else(|| Error::validation("temporal prior local conv padding overflow"))?;
        let checked = |dims: &[usize]| -> Result<usize> {
            dims.iter().try_fold(1usize, |acc, &d| {
                acc.checked_mul(d).ok_or_else(|| {
                    Error::validation("temporal prior workload element count overflow")
                })
            })
        };
        let checks = [
            checked(&[batch, self.heads, num_blocks, num_blocks])?,
            checked(&[
                batch,
                num_blocks.saturating_sub(1),
                padded_conv_frames,
                self.latent_dim,
            ])?,
            checked(&[batch, num_blocks, self.block_frames, self.local_channels])?,
            checked(&[batch, num_blocks, self.mlp_channels])?,
            checked(&[batch, samples, num_blocks, head_in_w])?,
            checked(&[batch, samples, num_blocks, self.mlp_channels])?,
            checked(&[batch, samples, num_blocks, block_elems, out_mult])?,
        ];
        if let Some(&over) = checks
            .iter()
            .find(|&&v| v > super::MAX_PRIOR_WORKLOAD_ELEMENTS)
        {
            return Err(Error::validation(format!(
                "temporal prior workload ({over} elements) exceeds ceiling {}",
                super::MAX_PRIOR_WORKLOAD_ELEMENTS
            )));
        }
        Ok(())
    }

    /// Fail-closed preflight of both forward and training/evaluation loss
    /// workspace products, including the quadratic pairwise energy-distance
    /// workspace when `self.head` is [`TemporalPriorHead::EnergyDistance`].
    pub fn validate_training_workload(
        &self,
        batch: usize,
        num_blocks: usize,
        samples: usize,
    ) -> Result<()> {
        self.validate_sequence_workload(batch, num_blocks, samples)?;
        if matches!(self.head, TemporalPriorHead::EnergyDistance { .. }) {
            if samples < 2 {
                return Err(Error::validation(format!(
                    "energy distance loss requires at least 2 samples, got {samples}"
                )));
            }
            let pairwise = [
                batch,
                num_blocks,
                samples,
                samples,
                self.block_frames,
                self.latent_dim,
            ]
            .iter()
            .try_fold(1usize, |acc, &d| {
                acc.checked_mul(d)
                    .ok_or_else(|| Error::validation("energy distance pairwise workspace overflow"))
            })?;
            if pairwise > super::MAX_PRIOR_WORKLOAD_ELEMENTS {
                return Err(Error::validation(format!(
                    "energy distance pairwise workspace ({pairwise} elements) exceeds ceiling {}",
                    super::MAX_PRIOR_WORKLOAD_ELEMENTS
                )));
            }
        }
        Ok(())
    }

    /// Fail-closed structural and resource-bound validation.
    pub fn validate(&self) -> Result<()> {
        if !(1..=MAX_PRIOR_LATENT_DIM).contains(&self.latent_dim) {
            return Err(Error::validation(format!(
                "temporal prior latent_dim ({}) must be in 1..={MAX_PRIOR_LATENT_DIM}",
                self.latent_dim
            )));
        }
        if !(1..=MAX_PRIOR_BLOCK_FRAMES).contains(&self.block_frames) {
            return Err(Error::validation(format!(
                "temporal prior block_frames ({}) must be in 1..={MAX_PRIOR_BLOCK_FRAMES}",
                self.block_frames
            )));
        }
        if !(1..=MAX_PRIOR_HISTORY_BLOCKS).contains(&self.history_blocks) {
            return Err(Error::validation(format!(
                "temporal prior history_blocks ({}) must be in 1..={MAX_PRIOR_HISTORY_BLOCKS}",
                self.history_blocks
            )));
        }
        if !(1..=MAX_PRIOR_LOCAL_CHANNELS).contains(&self.local_channels) {
            return Err(Error::validation(format!(
                "temporal prior local_channels ({}) must be in 1..={MAX_PRIOR_LOCAL_CHANNELS}",
                self.local_channels
            )));
        }
        if !(MIN_PRIOR_MODEL_CHANNELS..=MAX_PRIOR_MODEL_CHANNELS).contains(&self.model_channels) {
            return Err(Error::validation(format!(
                "temporal prior model_channels ({}) must be in {MIN_PRIOR_MODEL_CHANNELS}..={MAX_PRIOR_MODEL_CHANNELS}",
                self.model_channels
            )));
        }
        if !(1..=MAX_PRIOR_HEADS).contains(&self.heads) {
            return Err(Error::validation(format!(
                "temporal prior heads ({}) must be in 1..={MAX_PRIOR_HEADS}",
                self.heads
            )));
        }
        if !self.model_channels.is_multiple_of(self.heads) {
            return Err(Error::validation(format!(
                "temporal prior model_channels ({}) must be divisible by heads ({})",
                self.model_channels, self.heads
            )));
        }
        if !(1..=MAX_PRIOR_MLP_CHANNELS).contains(&self.mlp_channels) {
            return Err(Error::validation(format!(
                "temporal prior mlp_channels ({}) must be in 1..={MAX_PRIOR_MLP_CHANNELS}",
                self.mlp_channels
            )));
        }
        if let TemporalPriorHead::EnergyDistance { noise_dim } = self.head
            && !(1..=MAX_PRIOR_NOISE_DIM).contains(&noise_dim)
        {
            return Err(Error::validation(format!(
                "temporal prior energy_distance noise_dim ({noise_dim}) must be in 1..={MAX_PRIOR_NOISE_DIM}"
            )));
        }
        if let Some(bound) = self.max_abs_latent
            && (!bound.is_finite() || bound <= 0.0)
        {
            return Err(Error::validation(format!(
                "temporal prior max_abs_latent ({bound}) must be finite and positive"
            )));
        }
        let params = self.parameter_elements()?;
        if params > MAX_PRIOR_PARAMETER_ELEMENTS {
            return Err(Error::validation(format!(
                "temporal prior parameter count ({params}) exceeds ceiling {MAX_PRIOR_PARAMETER_ELEMENTS}"
            )));
        }
        Ok(())
    }

    /// Exact learned `f32` parameter count for bounded checkpoint reload verification.
    pub fn parameter_elements(&self) -> Result<usize> {
        let block_elems = self.block_elements()?;
        let local_flat = self
            .block_frames
            .checked_mul(self.local_channels)
            .ok_or_else(|| Error::validation("temporal prior local feature width overflow"))?;
        let linear = |i: usize, o: usize| -> Result<usize> {
            i.checked_mul(o)
                .and_then(|w| w.checked_add(o))
                .ok_or_else(|| Error::validation("temporal prior linear parameter count overflow"))
        };
        let layer_norm = |c: usize| -> Result<usize> {
            c.checked_mul(2)
                .ok_or_else(|| Error::validation("temporal prior norm parameter count overflow"))
        };
        // Within-block CausalConv1d(latent_dim -> local_channels, k=3, bias=true).
        let local_conv = self
            .local_channels
            .checked_mul(self.latent_dim)
            .and_then(|v| v.checked_mul(3))
            .and_then(|v| v.checked_add(self.local_channels))
            .ok_or_else(|| Error::validation("temporal prior local conv overflow"))?;
        let head_in_width = match self.head {
            TemporalPriorHead::EnergyDistance { noise_dim } => self
                .model_channels
                .checked_add(noise_dim)
                .ok_or_else(|| Error::validation("temporal prior head width overflow"))?,
            TemporalPriorHead::DeterministicHuber | TemporalPriorHead::DiagonalGaussian => {
                self.model_channels
            }
        };
        let head_out_width = match self.head {
            TemporalPriorHead::DiagonalGaussian => block_elems
                .checked_mul(2)
                .ok_or_else(|| Error::validation("temporal prior gaussian head width overflow"))?,
            TemporalPriorHead::DeterministicHuber | TemporalPriorHead::EnergyDistance { .. } => {
                block_elems
            }
        };
        let terms = [
            local_conv,
            linear(local_flat, self.model_channels)?,
            self.model_channels,                               // start_embed
            self.heads,                                        // raw_age_slope
            layer_norm(self.model_channels)?,                  // query_norm
            layer_norm(self.model_channels)?,                  // kv_norm
            linear(self.model_channels, self.model_channels)?, // to_q
            self.model_channels
                .checked_mul(self.model_channels)
                .ok_or_else(|| Error::validation("temporal prior key projection overflow"))?, // to_k (no bias)
            linear(self.model_channels, self.model_channels)?, // to_v
            linear(self.model_channels, self.model_channels)?, // to_out
            layer_norm(self.model_channels)?,                  // mlp_norm
            linear(self.model_channels, self.mlp_channels)?,   // mlp_in
            linear(self.mlp_channels, self.model_channels)?,   // mlp_out
            layer_norm(self.model_channels)?,                  // head_norm
            linear(head_in_width, self.mlp_channels)?,         // head_in
            linear(self.mlp_channels, head_out_width)?,        // head_out
        ];
        terms.into_iter().try_fold(0usize, |acc, n| {
            acc.checked_add(n)
                .ok_or_else(|| Error::validation("temporal prior total parameter count overflow"))
        })
    }
}
