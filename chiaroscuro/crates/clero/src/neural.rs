use std::collections::BTreeMap;

use burn_core as burn;
use burn_core::module::{Module, Param};
use burn_core::prelude::Backend;
use burn_core::tensor::activation::{gelu, relu, sigmoid, silu, softmax};
use burn_core::tensor::{DType, IndexingUpdateOp, Int, Tensor, TensorData};
use burn_nn::{LayerNorm, LayerNormConfig, Linear};
use scuro::{Currency, FirmAccountingArchetype, FirmId, KnowledgeTime, NormalizationProfileId};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::{
    CrossSectionMetadata, FUSED_LATENT_DIM, LATENT_SIGNAL_SLOTS, LatentIntrinsicState,
    LatentStateDigest, PeerGroupId, SixHeadPanelEncoding,
};

/// Number of encoder heads matching the Graham and Dodd decomposition.
pub const ENCODER_HEAD_COUNT: usize = 6;

/// Maximum firms encoded in one bounded neural batch.
pub const MAX_NEURAL_BATCH_FIRMS: usize = 4_096;

/// Minimum per-head embedding width admitted by [`SixHeadNeuralEncoderConfig`].
///
/// Layer normalization removes both mean and scale (two degrees of freedom), so
/// widths below 3 collapse representations onto at most two discrete sign points.
pub const MIN_HEAD_DIM: usize = 3;

/// Maximum per-head embedding width admitted by [`SixHeadNeuralEncoderConfig`].
pub const MAX_HEAD_DIM: usize = 256;

/// Minimum fused latent vector width admitted by [`SixHeadNeuralEncoderConfig`].
///
/// Layer normalization removes both mean and scale (two degrees of freedom), so
/// widths below 3 collapse representations onto at most two discrete sign points.
pub const MIN_LATENT_DIM: usize = 3;

/// Maximum fused latent vector width admitted by [`SixHeadNeuralEncoderConfig`].
pub const MAX_LATENT_DIM: usize = 256;

/// Minimum residual fusion depth admitted by [`SixHeadNeuralEncoderConfig`].
pub const MIN_FUSION_DEPTH: usize = 1;

/// Maximum residual fusion depth admitted by [`SixHeadNeuralEncoderConfig`].
pub const MAX_FUSION_DEPTH: usize = 6;

/// Minimum attention heads for optional cross-sectional peer self-attention.
pub const MIN_PEER_ATTENTION_HEADS: usize = 1;

/// Maximum attention heads for optional cross-sectional peer self-attention.
pub const MAX_PEER_ATTENTION_HEADS: usize = 16;

/// Maximum scalar attention-score elements (`num_heads * group_size^2`)
/// permitted within any single peer group during cross-sectional self-attention.
///
/// Bounded to 1,048,576 elements (4 MiB in f32, 8 MiB in f64) so peer attention
/// cannot trigger runaway quadratic allocations.
pub const MAX_PEER_ATTENTION_SCORE_ELEMENTS: usize = 1_048_576;

/// Slot counts per head in [`LatentIntrinsicState::slots`].
pub const STRUCTURE_SLOT_COUNT: usize = 6;
pub const FLOW_SLOT_COUNT: usize = 6;
pub const NEAR_HORIZON_SLOT_COUNT: usize = 4;
pub const CYCLE_SLOT_COUNT: usize = 4;
pub const CROSS_SECTION_SLOT_COUNT: usize = 3;
pub const REGIME_SLOT_COUNT: usize = 2;

const HEAD_SLOT_RANGES: [(usize, usize); ENCODER_HEAD_COUNT] = [
    (0, STRUCTURE_SLOT_COUNT),
    (STRUCTURE_SLOT_COUNT, STRUCTURE_SLOT_COUNT + FLOW_SLOT_COUNT),
    (
        STRUCTURE_SLOT_COUNT + FLOW_SLOT_COUNT,
        STRUCTURE_SLOT_COUNT + FLOW_SLOT_COUNT + NEAR_HORIZON_SLOT_COUNT,
    ),
    (
        STRUCTURE_SLOT_COUNT + FLOW_SLOT_COUNT + NEAR_HORIZON_SLOT_COUNT,
        STRUCTURE_SLOT_COUNT + FLOW_SLOT_COUNT + NEAR_HORIZON_SLOT_COUNT + CYCLE_SLOT_COUNT,
    ),
    (
        STRUCTURE_SLOT_COUNT + FLOW_SLOT_COUNT + NEAR_HORIZON_SLOT_COUNT + CYCLE_SLOT_COUNT,
        STRUCTURE_SLOT_COUNT
            + FLOW_SLOT_COUNT
            + NEAR_HORIZON_SLOT_COUNT
            + CYCLE_SLOT_COUNT
            + CROSS_SECTION_SLOT_COUNT,
    ),
    (
        STRUCTURE_SLOT_COUNT
            + FLOW_SLOT_COUNT
            + NEAR_HORIZON_SLOT_COUNT
            + CYCLE_SLOT_COUNT
            + CROSS_SECTION_SLOT_COUNT,
        LATENT_SIGNAL_SLOTS,
    ),
];

const _: () = {
    assert!(
        STRUCTURE_SLOT_COUNT
            + FLOW_SLOT_COUNT
            + NEAR_HORIZON_SLOT_COUNT
            + CYCLE_SLOT_COUNT
            + CROSS_SECTION_SLOT_COUNT
            + REGIME_SLOT_COUNT
            == LATENT_SIGNAL_SLOTS
    );
    assert!(LATENT_SIGNAL_SLOTS * 2 == FUSED_LATENT_DIM);
};

/// Smooth or piecewise-linear activation function selectable across `clero`
/// and `claro` neural blocks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ActivationKind {
    Gelu,
    Silu,
    Relu,
}

impl ActivationKind {
    /// Apply the selected elementwise activation to a Burn tensor.
    #[must_use]
    pub fn apply<B: Backend, const D: usize>(self, x: Tensor<B, D>) -> Tensor<B, D> {
        match self {
            Self::Gelu => gelu(x),
            Self::Silu => silu(x),
            Self::Relu => relu(x),
        }
    }
}

/// Canonical identifier for each of the six Graham and Dodd encoder heads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[repr(usize)]
pub enum EncoderHead {
    Structure = 0,
    Flow = 1,
    NearHorizon = 2,
    Cycle = 3,
    CrossSection = 4,
    Regime = 5,
}

impl EncoderHead {
    #[must_use]
    pub const fn index(self) -> usize {
        self as usize
    }
}

/// Explicit per-head enablement mask supporting one-line ablation studies.
///
/// At least one head must remain enabled. Disabled heads receive exact zero
/// representation, exact zero gate weight, and exact zero autodiff gradients.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct HeadMask([bool; ENCODER_HEAD_COUNT]);

impl<'de> Deserialize<'de> for HeadMask {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = <[bool; ENCODER_HEAD_COUNT]>::deserialize(deserializer)?;
        Self::try_new(raw).map_err(D::Error::custom)
    }
}

impl HeadMask {
    /// All six Graham and Dodd heads enabled.
    pub const ALL: Self = Self([true; ENCODER_HEAD_COUNT]);

    /// Construct a validated head mask requiring at least one enabled head.
    ///
    /// # Errors
    /// Returns [`InvalidNeuralEncoderConfig::EmptyHeadMask`] when all six flags
    /// are `false`.
    pub const fn try_new(
        enabled: [bool; ENCODER_HEAD_COUNT],
    ) -> Result<Self, InvalidNeuralEncoderConfig> {
        let mut any = false;
        let mut i = 0;
        while i < ENCODER_HEAD_COUNT {
            if enabled[i] {
                any = true;
            }
            i += 1;
        }
        if !any {
            return Err(InvalidNeuralEncoderConfig::EmptyHeadMask);
        }
        Ok(Self(enabled))
    }

    /// Return a new mask with `head` disabled, rejecting the all-disabled state.
    ///
    /// # Errors
    /// Returns [`InvalidNeuralEncoderConfig::EmptyHeadMask`] if disabling
    /// `head` would leave zero enabled heads.
    pub const fn without(mut self, head: EncoderHead) -> Result<Self, InvalidNeuralEncoderConfig> {
        self.0[head.index()] = false;
        Self::try_new(self.0)
    }

    #[must_use]
    pub const fn is_enabled(self, head: EncoderHead) -> bool {
        self.0[head.index()]
    }

    #[must_use]
    pub const fn as_array(self) -> [bool; ENCODER_HEAD_COUNT] {
        self.0
    }
}

#[allow(clippy::trivially_copy_pass_by_ref)]
const fn is_false(flag: &bool) -> bool {
    !*flag
}

/// Configuration for optional cutoff-pure, permutation-equivariant
/// multi-head self-attention across same-peer-group firms.
///
/// `isolate_by_archetype` defaults to `false` to preserve bit-for-bit
/// compatibility with existing v1 checkpoints and serialized configs; opt in via
/// [`Self::with_archetype_isolation`] to partition peer-group attention by
/// cutoff-evidenced [`FirmAccountingArchetype`] when an archetype guard is
/// attached to [`CrossSectionMetadata`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct PeerAttentionConfig {
    num_heads: usize,
    #[serde(default, skip_serializing_if = "is_false")]
    isolate_by_archetype: bool,
}

impl<'de> Deserialize<'de> for PeerAttentionConfig {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawPeerAttentionConfig {
            num_heads: usize,
            #[serde(default)]
            isolate_by_archetype: bool,
        }
        let raw = RawPeerAttentionConfig::deserialize(deserializer)?;
        let cfg = Self::try_new(raw.num_heads).map_err(D::Error::custom)?;
        Ok(if raw.isolate_by_archetype {
            cfg.with_archetype_isolation()
        } else {
            cfg
        })
    }
}

impl PeerAttentionConfig {
    /// Validate the number of peer attention heads with legacy unpartitioned
    /// peer-group attention (`isolate_by_archetype = false`).
    ///
    /// # Errors
    /// Returns [`InvalidNeuralEncoderConfig::InvalidPeerAttentionHeads`] if
    /// `num_heads` lies outside `MIN_PEER_ATTENTION_HEADS..=MAX_PEER_ATTENTION_HEADS`.
    pub const fn try_new(num_heads: usize) -> Result<Self, InvalidNeuralEncoderConfig> {
        if num_heads < MIN_PEER_ATTENTION_HEADS || num_heads > MAX_PEER_ATTENTION_HEADS {
            return Err(InvalidNeuralEncoderConfig::InvalidPeerAttentionHeads {
                min: MIN_PEER_ATTENTION_HEADS,
                max: MAX_PEER_ATTENTION_HEADS,
            });
        }
        Ok(Self {
            num_heads,
            isolate_by_archetype: false,
        })
    }

    /// Opt in to partitioning peer-group self-attention by cutoff-evidenced
    /// [`FirmAccountingArchetype`] whenever [`CrossSectionMetadata`] carries
    /// an archetype guard.
    #[must_use]
    pub const fn with_archetype_isolation(mut self) -> Self {
        self.isolate_by_archetype = true;
        self
    }

    #[must_use]
    pub const fn num_heads(self) -> usize {
        self.num_heads
    }

    #[must_use]
    pub const fn isolate_by_archetype(self) -> bool {
        self.isolate_by_archetype
    }
}

/// Named-field specification for [`SixHeadNeuralEncoderConfig`].
///
/// Eliminates positional-argument ambiguity while requiring callers to choose
/// every architectural dimension and option explicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SixHeadNeuralEncoderSpec {
    pub head_dim: usize,
    pub latent_dim: usize,
    pub fusion_depth: usize,
    pub activation: ActivationKind,
    pub head_mask: HeadMask,
    pub peer_attention: Option<PeerAttentionConfig>,
}

/// Validated architectural configuration for [`SixHeadNeuralEncoder`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct SixHeadNeuralEncoderConfig {
    head_dim: usize,
    latent_dim: usize,
    fusion_depth: usize,
    activation: ActivationKind,
    head_mask: HeadMask,
    peer_attention: Option<PeerAttentionConfig>,
}

impl<'de> Deserialize<'de> for SixHeadNeuralEncoderConfig {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = SixHeadNeuralEncoderSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

impl SixHeadNeuralEncoderConfig {
    /// Validate an explicit [`SixHeadNeuralEncoderSpec`].
    ///
    /// # Errors
    /// Returns [`InvalidNeuralEncoderConfig`] when widths, fusion depth, head
    /// mask, or peer-attention head divisibility violate configured invariants.
    pub const fn try_new(
        spec: SixHeadNeuralEncoderSpec,
    ) -> Result<Self, InvalidNeuralEncoderConfig> {
        if spec.head_dim < MIN_HEAD_DIM || spec.head_dim > MAX_HEAD_DIM {
            return Err(InvalidNeuralEncoderConfig::InvalidHeadDim {
                min: MIN_HEAD_DIM,
                max: MAX_HEAD_DIM,
            });
        }
        if spec.latent_dim < MIN_LATENT_DIM || spec.latent_dim > MAX_LATENT_DIM {
            return Err(InvalidNeuralEncoderConfig::InvalidLatentDim {
                min: MIN_LATENT_DIM,
                max: MAX_LATENT_DIM,
            });
        }
        if spec.fusion_depth < MIN_FUSION_DEPTH || spec.fusion_depth > MAX_FUSION_DEPTH {
            return Err(InvalidNeuralEncoderConfig::InvalidFusionDepth {
                min: MIN_FUSION_DEPTH,
                max: MAX_FUSION_DEPTH,
            });
        }
        if let Some(attn) = spec.peer_attention
            && !spec.latent_dim.is_multiple_of(attn.num_heads)
        {
            return Err(
                InvalidNeuralEncoderConfig::LatentDimNotDivisibleByAttentionHeads {
                    latent_dim: spec.latent_dim,
                    num_heads: attn.num_heads,
                },
            );
        }
        Ok(Self {
            head_dim: spec.head_dim,
            latent_dim: spec.latent_dim,
            fusion_depth: spec.fusion_depth,
            activation: spec.activation,
            head_mask: spec.head_mask,
            peer_attention: spec.peer_attention,
        })
    }

    /// Explicit standard single-block GELU six-head encoder configuration
    /// without peer attention (all six heads enabled, `fusion_depth = 1`).
    ///
    /// # Errors
    /// Returns [`InvalidNeuralEncoderConfig`] when `head_dim` or `latent_dim`
    /// lies outside its `[MIN_*, MAX_*]` bounds.
    pub const fn standard(
        head_dim: usize,
        latent_dim: usize,
    ) -> Result<Self, InvalidNeuralEncoderConfig> {
        Self::try_new(SixHeadNeuralEncoderSpec {
            head_dim,
            latent_dim,
            fusion_depth: 1,
            activation: ActivationKind::Gelu,
            head_mask: HeadMask::ALL,
            peer_attention: None,
        })
    }

    #[must_use]
    pub const fn head_dim(self) -> usize {
        self.head_dim
    }

    #[must_use]
    pub const fn latent_dim(self) -> usize {
        self.latent_dim
    }

    #[must_use]
    pub const fn fusion_depth(self) -> usize {
        self.fusion_depth
    }

    #[must_use]
    pub const fn activation(self) -> ActivationKind {
        self.activation
    }

    #[must_use]
    pub const fn head_mask(self) -> HeadMask {
        self.head_mask
    }

    #[must_use]
    pub const fn peer_attention(self) -> Option<PeerAttentionConfig> {
        self.peer_attention
    }

    /// Initialize a backend-generic [`SixHeadNeuralEncoder`] on `device` with
    /// numerical weights and biases derived solely from `seed` (independent of
    /// Burn's global backend RNG), so equal seeds reproduce identical parameter
    /// values and forward outputs across threads.
    ///
    /// Parameter identifiers (`ParamId`) are allocated fresh per instance by
    /// Burn so independently initialized encoders sharing a seed remain
    /// distinguishable when composed in a parent module or optimizer.
    #[must_use]
    pub fn init<B: Backend>(&self, seed: u64, device: &B::Device) -> SixHeadNeuralEncoder<B> {
        let mut rng = DeterministicInitRng::new(seed);
        let h = self.head_dim;
        let z = self.latent_dim;
        let act = self.activation;
        let mut fusion_blocks = Vec::with_capacity(self.fusion_depth);
        for _ in 0..self.fusion_depth {
            fusion_blocks.push(ResidualFusionBlock::new(z, act, &mut rng, device));
        }
        let peer_attention = self.peer_attention.map(|cfg| {
            PeerSelfAttentionBlock::new(
                z,
                cfg.num_heads,
                cfg.isolate_by_archetype,
                &mut rng,
                device,
            )
        });

        SixHeadNeuralEncoder {
            structure_head: HeadProjectionBlock::new(
                STRUCTURE_SLOT_COUNT * 2,
                h,
                act,
                &mut rng,
                device,
            ),
            flow_head: HeadProjectionBlock::new(FLOW_SLOT_COUNT * 2, h, act, &mut rng, device),
            near_horizon_head: HeadProjectionBlock::new(
                NEAR_HORIZON_SLOT_COUNT * 2,
                h,
                act,
                &mut rng,
                device,
            ),
            cycle_head: HeadProjectionBlock::new(CYCLE_SLOT_COUNT * 2, h, act, &mut rng, device),
            cross_section_head: HeadProjectionBlock::new(
                CROSS_SECTION_SLOT_COUNT * 2,
                h,
                act,
                &mut rng,
                device,
            ),
            regime_head: HeadProjectionBlock::new(REGIME_SLOT_COUNT * 2, h, act, &mut rng, device),
            structure_gate: deterministic_linear(h, 1, &mut rng, device),
            flow_gate: deterministic_linear(h, 1, &mut rng, device),
            near_horizon_gate: deterministic_linear(h, 1, &mut rng, device),
            cycle_gate: deterministic_linear(h, 1, &mut rng, device),
            cross_section_gate: deterministic_linear(h, 1, &mut rng, device),
            regime_gate: deterministic_linear(h, 1, &mut rng, device),
            fusion_in: deterministic_linear(ENCODER_HEAD_COUNT * h, z, &mut rng, device),
            fusion_blocks,
            fusion_norm_out: LayerNormConfig::new(z).init(device),
            peer_attention,
            head_mask: self.head_mask,
        }
    }
}

/// Why a [`SixHeadNeuralEncoderConfig`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidNeuralEncoderConfig {
    #[error("head_dim must lie in {min}..={max}")]
    InvalidHeadDim { min: usize, max: usize },
    #[error("latent_dim must lie in {min}..={max}")]
    InvalidLatentDim { min: usize, max: usize },
    #[error("fusion_depth must lie in {min}..={max}")]
    InvalidFusionDepth { min: usize, max: usize },
    #[error("at least one encoder head must be enabled in head_mask")]
    EmptyHeadMask,
    #[error("peer attention num_heads must lie in {min}..={max}")]
    InvalidPeerAttentionHeads { min: usize, max: usize },
    #[error(
        "latent_dim ({latent_dim}) must be divisible by peer attention num_heads ({num_heads})"
    )]
    LatentDimNotDivisibleByAttentionHeads { latent_dim: usize, num_heads: usize },
}

/// Why encoding a batch of [`LatentIntrinsicState`] values failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum NeuralEncodeError {
    #[error("neural encoder batch must contain at least one firm")]
    EmptyBatch,
    #[error("neural encoder batch exceeds the limit of {limit} firms")]
    BatchTooLarge { limit: usize },
    #[error("all states in one neural batch must share cutoff, profile_id, and currency")]
    IncoherentBatch,
    #[error("neural encoder batch contains duplicate firm identities")]
    DuplicateFirm,
    #[error(
        "peer attention group of {group_size} firms with {num_heads} heads exceeds score budget of {max_score_elements} elements"
    )]
    PeerAttentionBudgetExceeded {
        group_size: usize,
        num_heads: usize,
        max_score_elements: usize,
    },
    #[error("latent slot value could not be represented as a finite f32 scalar")]
    NonFiniteScalar,
    #[error("loaded encoder module parameters have inconsistent or out-of-bounds shapes or dtypes")]
    InvalidModuleParameters,
}

struct DeterministicInitRng(u64);

impl DeterministicInitRng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    const fn mix64(mut z: u64) -> u64 {
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        Self::mix64(self.0)
    }

    fn next_signed_unit_f32(&mut self, bound: f64) -> f32 {
        let mantissa = self.next_u64() >> 11;
        #[allow(clippy::cast_precision_loss)]
        let unit = (mantissa as f64) / ((1_u64 << 53) as f64);
        #[allow(clippy::cast_possible_truncation)]
        let value = ((2.0 * unit - 1.0) * bound) as f32;
        value
    }
}

fn deterministic_linear<B: Backend>(
    d_input: usize,
    d_output: usize,
    rng: &mut DeterministicInitRng,
    device: &B::Device,
) -> Linear<B> {
    #[allow(clippy::cast_precision_loss)]
    let bound = (1.0_f64 / (d_input as f64)).sqrt();
    let mut weight_data = Vec::with_capacity(d_input * d_output);
    for _ in 0..(d_input * d_output) {
        weight_data.push(rng.next_signed_unit_f32(bound));
    }
    let mut bias_data = Vec::with_capacity(d_output);
    for _ in 0..d_output {
        bias_data.push(rng.next_signed_unit_f32(bound));
    }
    let weight =
        Tensor::<B, 2>::from_data(TensorData::new(weight_data, [d_input, d_output]), device);
    let bias = Tensor::<B, 1>::from_data(TensorData::new(bias_data, [d_output]), device);
    Linear {
        weight: Param::from_tensor(weight),
        bias: Some(Param::from_tensor(bias)),
    }
}

#[derive(Module, Debug)]
struct HeadProjectionBlock<B: Backend> {
    in_proj: Linear<B>,
    norm: LayerNorm<B>,
    out_proj: Linear<B>,
    #[module(skip)]
    activation: ActivationKind,
}

impl<B: Backend> HeadProjectionBlock<B> {
    fn new(
        in_dim: usize,
        out_dim: usize,
        activation: ActivationKind,
        rng: &mut DeterministicInitRng,
        device: &B::Device,
    ) -> Self {
        Self {
            in_proj: deterministic_linear(in_dim, out_dim, rng, device),
            norm: LayerNormConfig::new(out_dim).init(device),
            out_proj: deterministic_linear(out_dim, out_dim, rng, device),
            activation,
        }
    }

    fn validate(&self, expected_in: usize, expected_h: usize, expected_dtype: DType) -> bool {
        linear_matches(&self.in_proj, expected_in, expected_h, expected_dtype)
            && layer_norm_matches(&self.norm, expected_h, expected_dtype)
            && linear_matches(&self.out_proj, expected_h, expected_h, expected_dtype)
    }

    /// Project head coordinates and zero out completely unobserved or ablated
    /// heads so absent heads cannot inject learned bias into fusion.
    fn forward(&self, input: Tensor<B, 2>, head_present_mask: Tensor<B, 2>) -> Tensor<B, 2> {
        let hidden = self
            .activation
            .apply(self.norm.forward(self.in_proj.forward(input)));
        self.out_proj.forward(hidden) * head_present_mask
    }
}

#[derive(Module, Debug)]
struct ResidualFusionBlock<B: Backend> {
    norm: LayerNorm<B>,
    in_proj: Linear<B>,
    out_proj: Linear<B>,
    #[module(skip)]
    activation: ActivationKind,
}

impl<B: Backend> ResidualFusionBlock<B> {
    fn new(
        dim: usize,
        activation: ActivationKind,
        rng: &mut DeterministicInitRng,
        device: &B::Device,
    ) -> Self {
        Self {
            norm: LayerNormConfig::new(dim).init(device),
            in_proj: deterministic_linear(dim, dim, rng, device),
            out_proj: deterministic_linear(dim, dim, rng, device),
            activation,
        }
    }

    fn validate(&self, dim: usize, expected_dtype: DType) -> bool {
        layer_norm_matches(&self.norm, dim, expected_dtype)
            && linear_matches(&self.in_proj, dim, dim, expected_dtype)
            && linear_matches(&self.out_proj, dim, dim, expected_dtype)
    }

    fn forward(&self, x: Tensor<B, 2>) -> Tensor<B, 2> {
        let h = self
            .activation
            .apply(self.in_proj.forward(self.norm.forward(x.clone())));
        x + self.out_proj.forward(h)
    }
}

#[derive(Module, Debug)]
struct PeerSelfAttentionBlock<B: Backend> {
    norm: LayerNorm<B>,
    q_proj: Linear<B>,
    k_proj: Linear<B>,
    v_proj: Linear<B>,
    o_proj: Linear<B>,
    #[module(skip)]
    num_heads: usize,
    #[module(skip)]
    isolate_by_archetype: bool,
}

impl<B: Backend> PeerSelfAttentionBlock<B> {
    fn new(
        latent_dim: usize,
        num_heads: usize,
        isolate_by_archetype: bool,
        rng: &mut DeterministicInitRng,
        device: &B::Device,
    ) -> Self {
        Self {
            norm: LayerNormConfig::new(latent_dim).init(device),
            q_proj: deterministic_linear(latent_dim, latent_dim, rng, device),
            k_proj: deterministic_linear(latent_dim, latent_dim, rng, device),
            v_proj: deterministic_linear(latent_dim, latent_dim, rng, device),
            o_proj: deterministic_linear(latent_dim, latent_dim, rng, device),
            num_heads,
            isolate_by_archetype,
        }
    }

    fn validate(&self, latent_dim: usize, expected_dtype: DType) -> bool {
        (MIN_PEER_ATTENTION_HEADS..=MAX_PEER_ATTENTION_HEADS).contains(&self.num_heads)
            && latent_dim.is_multiple_of(self.num_heads)
            && layer_norm_matches(&self.norm, latent_dim, expected_dtype)
            && linear_matches(&self.q_proj, latent_dim, latent_dim, expected_dtype)
            && linear_matches(&self.k_proj, latent_dim, latent_dim, expected_dtype)
            && linear_matches(&self.v_proj, latent_dim, latent_dim, expected_dtype)
            && linear_matches(&self.o_proj, latent_dim, latent_dim, expected_dtype)
    }

    /// Permutation-equivariant multi-head self-attention computed strictly
    /// within one same-peer-group subset of observed firms, returning the
    /// residual update of shape `[group_size, latent_dim]`.
    ///
    /// Because firms outside the group never enter this tensor or matrix
    /// multiplication, cross-group isolation is exact regardless of weight
    /// magnitudes and requires no finite penalty mask.
    fn forward_group_residual(&self, group_input: Tensor<B, 2>) -> Tensor<B, 2> {
        let [group_size, latent_dim] = group_input.dims();
        let head_dim = latent_dim / self.num_heads;
        #[allow(clippy::cast_precision_loss)]
        let inv_sqrt_dk = 1.0_f32 / (head_dim as f32).sqrt();

        let normed = self.norm.forward(group_input);
        let queries = self
            .q_proj
            .forward(normed.clone())
            .reshape([group_size, self.num_heads, head_dim])
            .swap_dims(0, 1);
        let keys = self
            .k_proj
            .forward(normed.clone())
            .reshape([group_size, self.num_heads, head_dim])
            .swap_dims(0, 1);
        let values = self
            .v_proj
            .forward(normed)
            .reshape([group_size, self.num_heads, head_dim])
            .swap_dims(0, 1);

        let scores = queries.matmul(keys.swap_dims(1, 2)).mul_scalar(inv_sqrt_dk);
        let weights = softmax(scores, 2);
        let context = weights
            .matmul(values)
            .swap_dims(0, 1)
            .reshape([group_size, latent_dim]);

        self.o_proj.forward(context)
    }
}

fn linear_matches<B: Backend>(layer: &Linear<B>, d_in: usize, d_out: usize, dtype: DType) -> bool {
    layer.weight.dims() == [d_in, d_out]
        && layer.weight.dtype() == dtype
        && layer
            .bias
            .as_ref()
            .is_some_and(|b| b.dims() == [d_out] && b.dtype() == dtype)
}

fn layer_norm_matches<B: Backend>(layer: &LayerNorm<B>, dim: usize, dtype: DType) -> bool {
    layer.gamma.dims() == [dim]
        && layer.gamma.dtype() == dtype
        && layer
            .beta
            .as_ref()
            .is_some_and(|b| b.dims() == [dim] && b.dtype() == dtype)
}

/// Backend-generic Burn six-head causal neural encoder over
/// [`LatentIntrinsicState`].
///
/// Consumes only cutoff-anchored, finite, explicitly masked
/// [`LatentIntrinsicState`] vectors (never raw panels or future observations).
/// Each of the six Graham and Dodd heads maintains its own projection block
/// and learned relevance gate; completely absent or ablated heads are masked
/// to exact zero prior to residual fusion and optional cutoff-pure group-local
/// peer self-attention. Forward execution is deterministic with zero ambient
/// RNG.
///
/// Structural choices (`ActivationKind`, `HeadMask`, and peer attention head
/// count) are carried on [`SixHeadNeuralEncoderConfig`] rather than serialized
/// inside Burn module records. Always restore a checkpoint record into an
/// encoder initialized from its matching [`SixHeadNeuralEncoderConfig`].
#[derive(Module, Debug)]
pub struct SixHeadNeuralEncoder<B: Backend> {
    structure_head: HeadProjectionBlock<B>,
    flow_head: HeadProjectionBlock<B>,
    near_horizon_head: HeadProjectionBlock<B>,
    cycle_head: HeadProjectionBlock<B>,
    cross_section_head: HeadProjectionBlock<B>,
    regime_head: HeadProjectionBlock<B>,
    structure_gate: Linear<B>,
    flow_gate: Linear<B>,
    near_horizon_gate: Linear<B>,
    cycle_gate: Linear<B>,
    cross_section_gate: Linear<B>,
    regime_gate: Linear<B>,
    fusion_in: Linear<B>,
    fusion_blocks: Vec<ResidualFusionBlock<B>>,
    fusion_norm_out: LayerNorm<B>,
    peer_attention: Option<PeerSelfAttentionBlock<B>>,
    #[module(skip)]
    head_mask: HeadMask,
}

impl<B: Backend> SixHeadNeuralEncoder<B> {
    /// Per-head embedding width, derived directly from the active parameter shape
    /// so it stays exact even after loading a Burn module record.
    #[must_use]
    pub fn head_dim(&self) -> usize {
        self.structure_head.out_proj.weight.dims()[1]
    }

    /// Fused latent vector width, derived directly from the active parameter shape
    /// so it stays exact even after loading a Burn module record.
    #[must_use]
    pub fn latent_dim(&self) -> usize {
        self.fusion_in.weight.dims()[1]
    }

    /// Number of residual fusion blocks in the active module.
    #[must_use]
    pub fn fusion_depth(&self) -> usize {
        self.fusion_blocks.len()
    }

    /// Active per-head ablation mask.
    #[must_use]
    pub const fn head_mask(&self) -> HeadMask {
        self.head_mask
    }

    /// Whether optional cross-sectional peer self-attention is enabled.
    #[must_use]
    pub const fn has_peer_attention(&self) -> bool {
        self.peer_attention.is_some()
    }

    /// Validate that every parameter tensor in this encoder has mutually
    /// consistent shapes and a single uniform dtype within configured bounds.
    ///
    /// # Errors
    /// Returns [`NeuralEncodeError::InvalidModuleParameters`] when any layer
    /// violates shape, bound, or dtype coherence after record loading.
    pub fn validate_parameters(&self) -> Result<(), NeuralEncodeError> {
        let h = self.head_dim();
        let z = self.latent_dim();
        let depth = self.fusion_blocks.len();
        let dtype = self.structure_head.in_proj.weight.dtype();

        let valid = (MIN_HEAD_DIM..=MAX_HEAD_DIM).contains(&h)
            && (MIN_LATENT_DIM..=MAX_LATENT_DIM).contains(&z)
            && (MIN_FUSION_DEPTH..=MAX_FUSION_DEPTH).contains(&depth)
            && self
                .structure_head
                .validate(STRUCTURE_SLOT_COUNT * 2, h, dtype)
            && self.flow_head.validate(FLOW_SLOT_COUNT * 2, h, dtype)
            && self
                .near_horizon_head
                .validate(NEAR_HORIZON_SLOT_COUNT * 2, h, dtype)
            && self.cycle_head.validate(CYCLE_SLOT_COUNT * 2, h, dtype)
            && self
                .cross_section_head
                .validate(CROSS_SECTION_SLOT_COUNT * 2, h, dtype)
            && self.regime_head.validate(REGIME_SLOT_COUNT * 2, h, dtype)
            && linear_matches(&self.structure_gate, h, 1, dtype)
            && linear_matches(&self.flow_gate, h, 1, dtype)
            && linear_matches(&self.near_horizon_gate, h, 1, dtype)
            && linear_matches(&self.cycle_gate, h, 1, dtype)
            && linear_matches(&self.cross_section_gate, h, 1, dtype)
            && linear_matches(&self.regime_gate, h, 1, dtype)
            && linear_matches(&self.fusion_in, ENCODER_HEAD_COUNT * h, z, dtype)
            && self.fusion_blocks.iter().all(|b| b.validate(z, dtype))
            && layer_norm_matches(&self.fusion_norm_out, z, dtype)
            && self
                .peer_attention
                .as_ref()
                .is_none_or(|attn| attn.validate(z, dtype));

        if !valid {
            return Err(NeuralEncodeError::InvalidModuleParameters);
        }
        Ok(())
    }

    /// Fallibly load a Burn module record while checking block counts,
    /// peer-attention presence, and parameter shapes/dtypes before mutating.
    ///
    /// # Errors
    /// Returns [`NeuralEncodeError::InvalidModuleParameters`] when the record's
    /// fusion depth, peer-attention presence, or tensor shapes/dtypes disagree
    /// with this encoder's architecture.
    pub fn try_load_record(
        self,
        record: SixHeadNeuralEncoderRecord<B>,
    ) -> Result<Self, NeuralEncodeError> {
        if record.fusion_blocks.len() != self.fusion_blocks.len()
            || record.peer_attention.is_some() != self.peer_attention.is_some()
        {
            return Err(NeuralEncodeError::InvalidModuleParameters);
        }
        let expected_head = self.head_dim();
        let expected_latent = self.latent_dim();
        let expected_depth = self.fusion_blocks.len();
        let expected_peer = self.peer_attention.is_some();
        let expected_dtype = self.structure_head.in_proj.weight.dtype();
        let loaded = self.load_record(record);
        loaded.validate_parameters()?;
        if loaded.head_dim() != expected_head
            || loaded.latent_dim() != expected_latent
            || loaded.fusion_depth() != expected_depth
            || loaded.has_peer_attention() != expected_peer
            || loaded.structure_head.in_proj.weight.dtype() != expected_dtype
        {
            return Err(NeuralEncodeError::InvalidModuleParameters);
        }
        Ok(loaded)
    }

    /// Encode all firms from one cutoff-anchored [`SixHeadPanelEncoding`]
    /// without peer-group attention coupling.
    ///
    /// # Errors
    /// Returns [`NeuralEncodeError`] when parameters are invalid, the panel
    /// contains zero firms or exceeds [`MAX_NEURAL_BATCH_FIRMS`], or scalar
    /// finiteness fails.
    pub fn encode_panel(
        &self,
        encoded: &SixHeadPanelEncoding,
        device: &B::Device,
    ) -> Result<EncodedLatentBatch<B>, NeuralEncodeError> {
        self.encode_states_internal(encoded.latent_states(), None, device)
    }

    /// Encode all firms from one cutoff-anchored [`SixHeadPanelEncoding`],
    /// resolving peer groups and archetype partitions strictly at
    /// `encoded.cutoff()` from `metadata` for optional cutoff-pure group-local
    /// peer self-attention.
    ///
    /// # Errors
    /// Returns [`NeuralEncodeError`] on invalid module parameters, empty or
    /// oversized panels, exceeded peer-attention score budgets, or non-finite
    /// latent coordinates.
    pub fn encode_panel_with_peers(
        &self,
        encoded: &SixHeadPanelEncoding,
        metadata: &CrossSectionMetadata,
        device: &B::Device,
    ) -> Result<EncodedLatentBatch<B>, NeuralEncodeError> {
        self.encode_states_internal(encoded.latent_states(), Some(metadata), device)
    }

    /// Encode a coherent slice of cutoff-anchored [`LatentIntrinsicState`]
    /// values into a differentiable Burn latent batch `z` without peer
    /// attention coupling.
    ///
    /// # Errors
    /// Returns [`NeuralEncodeError`] if parameters are invalid, `states` is
    /// empty, exceeds [`MAX_NEURAL_BATCH_FIRMS`], mixes cutoffs/profiles/
    /// currencies, contains duplicate firms, or overflows finite `f32`.
    pub fn encode_states(
        &self,
        states: &[LatentIntrinsicState],
        device: &B::Device,
    ) -> Result<EncodedLatentBatch<B>, NeuralEncodeError> {
        self.encode_states_internal(states, None, device)
    }

    /// Encode a coherent slice of cutoff-anchored [`LatentIntrinsicState`]
    /// values with cutoff-evidenced [`CrossSectionMetadata`] for optional
    /// group-local peer self-attention.
    ///
    /// Peer-group memberships and archetype partitions are resolved strictly
    /// at the validated batch cutoff via [`CrossSectionMetadata::peer_group_at`]
    /// and [`CrossSectionMetadata::archetype_at`], preventing future
    /// reclassifications from leaking into historical encodings and ensuring
    /// exact parity with [`Self::encode_panel_with_peers`].
    ///
    /// # Errors
    /// Returns [`NeuralEncodeError`] if parameters are invalid, batch checks
    /// fail, a peer group exceeds [`MAX_PEER_ATTENTION_SCORE_ELEMENTS`], or
    /// coordinates overflow finite `f32`.
    pub fn encode_states_with_peers(
        &self,
        states: &[LatentIntrinsicState],
        metadata: &CrossSectionMetadata,
        device: &B::Device,
    ) -> Result<EncodedLatentBatch<B>, NeuralEncodeError> {
        self.encode_states_internal(states, Some(metadata), device)
    }

    #[allow(clippy::too_many_lines)]
    fn encode_states_internal(
        &self,
        states: &[LatentIntrinsicState],
        metadata: Option<&CrossSectionMetadata>,
        device: &B::Device,
    ) -> Result<EncodedLatentBatch<B>, NeuralEncodeError> {
        self.validate_parameters()?;

        let packed = pack_head_inputs(states, self.head_mask)?;
        let batch_size = packed.firms.len();
        let dtype = self.structure_head.in_proj.weight.dtype();

        // Partition observed firms into disjoint cutoff-evidenced peer groups
        // and verify attention memory budgets before allocating any tensors.
        let peer_group_indices = match (&self.peer_attention, metadata) {
            (Some(attn), Some(meta)) => {
                let groups = partition_peer_groups(
                    &packed.firms,
                    packed.cutoff,
                    meta,
                    attn.isolate_by_archetype,
                    &packed.any_observed_buf,
                );
                validate_peer_attention_budget(&groups, attn.num_heads)?;
                Some(groups)
            }
            _ => None,
        };

        let [s_buf, f_buf, n_buf, c_buf, x_buf, r_buf] = packed.head_buffers;
        let presence = Tensor::<B, 2>::from_data(
            TensorData::new(packed.presence_buf, [batch_size, ENCODER_HEAD_COUNT]),
            (device, dtype),
        );
        let any_observed = Tensor::<B, 2>::from_data(
            TensorData::new(packed.any_observed_buf, [batch_size, 1]),
            (device, dtype),
        );

        let h_s = self.structure_head.forward(
            Tensor::from_data(
                TensorData::new(s_buf, [batch_size, STRUCTURE_SLOT_COUNT * 2]),
                (device, dtype),
            ),
            presence.clone().slice([0..batch_size, 0..1]),
        );
        let h_f = self.flow_head.forward(
            Tensor::from_data(
                TensorData::new(f_buf, [batch_size, FLOW_SLOT_COUNT * 2]),
                (device, dtype),
            ),
            presence.clone().slice([0..batch_size, 1..2]),
        );
        let h_n = self.near_horizon_head.forward(
            Tensor::from_data(
                TensorData::new(n_buf, [batch_size, NEAR_HORIZON_SLOT_COUNT * 2]),
                (device, dtype),
            ),
            presence.clone().slice([0..batch_size, 2..3]),
        );
        let h_c = self.cycle_head.forward(
            Tensor::from_data(
                TensorData::new(c_buf, [batch_size, CYCLE_SLOT_COUNT * 2]),
                (device, dtype),
            ),
            presence.clone().slice([0..batch_size, 3..4]),
        );
        let h_x = self.cross_section_head.forward(
            Tensor::from_data(
                TensorData::new(x_buf, [batch_size, CROSS_SECTION_SLOT_COUNT * 2]),
                (device, dtype),
            ),
            presence.clone().slice([0..batch_size, 4..5]),
        );
        let h_r = self.regime_head.forward(
            Tensor::from_data(
                TensorData::new(r_buf, [batch_size, REGIME_SLOT_COUNT * 2]),
                (device, dtype),
            ),
            presence.clone().slice([0..batch_size, 5..6]),
        );

        // Smooth masked cross-head gating: sigmoid(logit) * head_presence / (sum + eps).
        // Absent or ablated heads receive exact 0.0 weight; all-absent rows stay finite.
        let gate_logits = Tensor::cat(
            vec![
                self.structure_gate.forward(h_s.clone()),
                self.flow_gate.forward(h_f.clone()),
                self.near_horizon_gate.forward(h_n.clone()),
                self.cycle_gate.forward(h_c.clone()),
                self.cross_section_gate.forward(h_x.clone()),
                self.regime_gate.forward(h_r.clone()),
            ],
            1,
        );
        let unnorm_gates = sigmoid(gate_logits) * presence;
        let gate_denom = unnorm_gates.clone().sum_dim(1) + 1e-6_f32;
        let head_gates = unnorm_gates / gate_denom;

        let modulated = Tensor::cat(
            vec![
                h_s * (head_gates.clone().slice([0..batch_size, 0..1]) + 1.0_f32),
                h_f * (head_gates.clone().slice([0..batch_size, 1..2]) + 1.0_f32),
                h_n * (head_gates.clone().slice([0..batch_size, 2..3]) + 1.0_f32),
                h_c * (head_gates.clone().slice([0..batch_size, 3..4]) + 1.0_f32),
                h_x * (head_gates.clone().slice([0..batch_size, 4..5]) + 1.0_f32),
                h_r * (head_gates.clone().slice([0..batch_size, 5..6]) + 1.0_f32),
            ],
            1,
        );

        let mut fused = self.fusion_in.forward(modulated);
        for block in &self.fusion_blocks {
            fused = block.forward(fused);
        }
        let mut latent_z = self.fusion_norm_out.forward(fused) * any_observed;

        if let (Some(attn), Some(groups)) = (&self.peer_attention, peer_group_indices)
            && !groups.is_empty()
        {
            let base = latent_z.clone();
            for indices in groups.values() {
                let idx_i64: Vec<i64> = indices
                    .iter()
                    .map(|&idx| i64::try_from(idx).expect("batch size fits in i64"))
                    .collect();
                let idx_tensor = Tensor::<B, 1, Int>::from_data(
                    TensorData::new(idx_i64, [indices.len()]),
                    device,
                );
                let group_x = base.clone().select(0, idx_tensor.clone());
                let residual = attn.forward_group_residual(group_x);
                latent_z = latent_z.select_assign(0, idx_tensor, residual, IndexingUpdateOp::Add);
            }
        }

        Ok(EncodedLatentBatch {
            cutoff: packed.cutoff,
            profile_id: packed.profile_id,
            currency: packed.currency,
            firms: packed.firms.into_boxed_slice(),
            source_digests: packed.source_digests.into_boxed_slice(),
            latent_z,
            head_gates,
        })
    }
}

fn partition_peer_groups<'a>(
    firms: &[FirmId],
    cutoff: KnowledgeTime,
    metadata: &'a CrossSectionMetadata,
    isolate_by_archetype: bool,
    any_observed: &[f32],
) -> BTreeMap<(&'a PeerGroupId, Option<FirmAccountingArchetype>), Vec<usize>> {
    let apply_archetype_partition = isolate_by_archetype && metadata.archetype_guard().is_some();
    let mut groups: BTreeMap<(&'a PeerGroupId, Option<FirmAccountingArchetype>), Vec<usize>> =
        BTreeMap::new();
    for (idx, firm) in firms.iter().enumerate() {
        if any_observed[idx] > 0.0
            && let Some(group) = metadata.peer_group_at(firm, cutoff)
        {
            let arch_key = if apply_archetype_partition {
                match metadata.archetype_at(firm, cutoff.utc_date(), cutoff) {
                    Some(arch) => Some(arch),
                    None if metadata
                        .archetype_guard()
                        .is_some_and(|(_, policy)| policy.permits_industrial_floors(None)) =>
                    {
                        Some(FirmAccountingArchetype::IndustrialCommercial)
                    }
                    None => continue,
                }
            } else {
                None
            };
            groups.entry((group, arch_key)).or_default().push(idx);
        }
    }
    groups
}

fn validate_peer_attention_budget<K>(
    groups: &BTreeMap<K, Vec<usize>>,
    num_heads: usize,
) -> Result<(), NeuralEncodeError> {
    for indices in groups.values() {
        let group_size = indices.len();
        let score_elements = num_heads
            .checked_mul(group_size)
            .and_then(|v| v.checked_mul(group_size));
        if score_elements.is_none_or(|elems| elems > MAX_PEER_ATTENTION_SCORE_ELEMENTS) {
            return Err(NeuralEncodeError::PeerAttentionBudgetExceeded {
                group_size,
                num_heads,
                max_score_elements: MAX_PEER_ATTENTION_SCORE_ELEMENTS,
            });
        }
    }
    Ok(())
}

struct PackedHeadInputs {
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    firms: Vec<FirmId>,
    source_digests: Vec<LatentStateDigest>,
    head_buffers: [Vec<f32>; ENCODER_HEAD_COUNT],
    presence_buf: Vec<f32>,
    any_observed_buf: Vec<f32>,
}

fn pack_head_inputs(
    states: &[LatentIntrinsicState],
    head_mask: HeadMask,
) -> Result<PackedHeadInputs, NeuralEncodeError> {
    let Some(first) = states.first() else {
        return Err(NeuralEncodeError::EmptyBatch);
    };
    let batch_size = states.len();
    if batch_size > MAX_NEURAL_BATCH_FIRMS {
        return Err(NeuralEncodeError::BatchTooLarge {
            limit: MAX_NEURAL_BATCH_FIRMS,
        });
    }

    let cutoff = first.cutoff();
    let profile_id = first.profile_id();
    let currency = first.currency();
    let enabled = head_mask.as_array();

    let mut firms = Vec::with_capacity(batch_size);
    let mut seen_firms = std::collections::BTreeSet::new();
    let mut source_digests = Vec::with_capacity(batch_size);
    let mut head_buffers: [Vec<f32>; ENCODER_HEAD_COUNT] = [
        Vec::with_capacity(batch_size * STRUCTURE_SLOT_COUNT * 2),
        Vec::with_capacity(batch_size * FLOW_SLOT_COUNT * 2),
        Vec::with_capacity(batch_size * NEAR_HORIZON_SLOT_COUNT * 2),
        Vec::with_capacity(batch_size * CYCLE_SLOT_COUNT * 2),
        Vec::with_capacity(batch_size * CROSS_SECTION_SLOT_COUNT * 2),
        Vec::with_capacity(batch_size * REGIME_SLOT_COUNT * 2),
    ];
    let mut presence_buf = Vec::with_capacity(batch_size * ENCODER_HEAD_COUNT);
    let mut any_observed_buf = Vec::with_capacity(batch_size);

    for state in states {
        if state.cutoff() != cutoff
            || state.profile_id() != profile_id
            || state.currency() != currency
        {
            return Err(NeuralEncodeError::IncoherentBatch);
        }
        if !seen_firms.insert(state.firm()) {
            return Err(NeuralEncodeError::DuplicateFirm);
        }
        firms.push(state.firm().clone());
        source_digests.push(state.digest());

        let slots = state.slots();
        let mut row_any_observed = false;
        for (head_idx, &(slot_start, slot_end)) in HEAD_SLOT_RANGES.iter().enumerate() {
            let head_enabled = enabled[head_idx];
            let mut head_observed = false;
            for slot in &slots[slot_start..slot_end] {
                #[allow(clippy::cast_possible_truncation)]
                let val = slot.value().get() as f32;
                if !val.is_finite() {
                    return Err(NeuralEncodeError::NonFiniteScalar);
                }
                if head_enabled && slot.is_observed() {
                    head_observed = true;
                    head_buffers[head_idx].push(val);
                    head_buffers[head_idx].push(1.0_f32);
                } else {
                    head_buffers[head_idx].push(0.0_f32);
                    head_buffers[head_idx].push(0.0_f32);
                }
            }
            if head_observed {
                row_any_observed = true;
            }
            presence_buf.push(if head_observed { 1.0_f32 } else { 0.0_f32 });
        }
        any_observed_buf.push(if row_any_observed { 1.0_f32 } else { 0.0_f32 });
    }

    Ok(PackedHeadInputs {
        cutoff,
        profile_id,
        currency,
        firms,
        source_digests,
        head_buffers,
        presence_buf,
        any_observed_buf,
    })
}

/// Differentiable, provenance-preserving output of [`SixHeadNeuralEncoder`].
///
/// Retains the panel's causal cutoff, normalization profile, currency, ordered
/// firm identities, and SHA-256 [`LatentStateDigest`] provenance alongside the
/// fused latent tensor `z` and interpretable per-head relevance gates.
#[derive(Debug, Clone)]
pub struct EncodedLatentBatch<B: Backend> {
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    firms: Box<[FirmId]>,
    source_digests: Box<[LatentStateDigest]>,
    latent_z: Tensor<B, 2>,
    head_gates: Tensor<B, 2>,
}

impl<B: Backend> EncodedLatentBatch<B> {
    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn profile_id(&self) -> NormalizationProfileId {
        self.profile_id
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn firms(&self) -> &[FirmId] {
        &self.firms
    }

    #[must_use]
    pub fn source_digests(&self) -> &[LatentStateDigest] {
        &self.source_digests
    }

    /// Fused latent representation `z` of shape `[batch_size, latent_dim]`.
    #[must_use]
    pub const fn latent_z(&self) -> &Tensor<B, 2> {
        &self.latent_z
    }

    /// Consume the batch and return the fused latent tensor `z`.
    #[must_use]
    pub fn into_latent_z(self) -> Tensor<B, 2> {
        self.latent_z
    }

    /// Per-head relevance gates of shape `[batch_size, 6]`, ordered
    /// `[structure, flow, near_horizon, cycle, cross_section, regime]`.
    #[must_use]
    pub const fn head_gates(&self) -> &Tensor<B, 2> {
        &self.head_gates
    }

    /// Row index for `firm`, if present in this batch.
    #[must_use]
    pub fn firm_index(&self, firm: &FirmId) -> Option<usize> {
        self.firms.iter().position(|candidate| candidate == firm)
    }

    /// Single-row latent slice `[1, latent_dim]` for `firm`, if present.
    #[must_use]
    pub fn firm_latent_z(&self, firm: &FirmId) -> Option<Tensor<B, 2>> {
        let idx = self.firm_index(firm)?;
        let latent_dim = self.latent_z.dims()[1];
        Some(self.latent_z.clone().slice([idx..idx + 1, 0..latent_dim]))
    }

    /// Single-row head relevance gates `[1, 6]` for `firm`, if present.
    #[must_use]
    pub fn firm_head_gates(&self, firm: &FirmId) -> Option<Tensor<B, 2>> {
        let idx = self.firm_index(firm)?;
        Some(
            self.head_gates
                .clone()
                .slice([idx..idx + 1, 0..ENCODER_HEAD_COUNT]),
        )
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use burn_autodiff::Autodiff;
    use burn_core::module::ParamId;
    use burn_ndarray::{NdArray, NdArrayDevice};
    use scuro::{
        AnalyticalPolarity, BalanceSheetSection, CanonicalFundamentalMetric, CivilDate, Currency,
        CurrencyResolutionCoordinate, CurrencyResolutionEvidence, CurrencyResolutionRevision,
        CurrencyResolutionStream, CurrencyResolutions, EconomicTime, EconomicTimeCoordinate,
        EconomicTimeEvidence, EconomicTimeRevision, EconomicTimeStream, EconomicTimes,
        EconomicValidity, EntityBindingEvidence, EntityBindingId, EntityBindingRevision,
        EntityBindingStream, EntityBindings, FirmId, IncomeStatementSection,
        InitialUsdNormalizationProfile, KnowledgeTime, MetricDisposition, MetricDispositionEntry,
        MetricDispositionKey, MetricDispositions, MetricMapping, MetricMeasurement,
        MetricTemporalShape, MonetaryTranslation, MonetaryUnitFamily, Month,
        NormalizationProfileVersion, NormalizedPanel, PanelCollisionPolicies, PeriodRatePolicyId,
        VendorDatasetId, VendorDecimal, VendorEntityKey, VendorFundamentalsHistory,
        VendorFundamentalsSelection, VendorId, VendorMetric, VendorMetricId, VendorMetricRole,
        VendorMetricSchemaId, VendorNumericContext, VendorNumericGrammar, VendorObservation,
        VendorPeriod, VendorPeriodId, VendorPeriodicity, VendorSource, VendorStatement,
        VendorStatementSection, VendorValueKind,
    };

    use super::*;
    use crate::{
        CrossSectionMetadata, FeaturePanel, PeerHomogeneity, PeerHomogeneityRevision,
        SixHeadEncoder,
    };

    type CpuBackend = NdArray<f32>;
    type DiffBackend = Autodiff<CpuBackend>;

    fn kt(s: &str) -> KnowledgeTime {
        s.parse().unwrap()
    }

    fn date(y: u16, m: u8, d: u8) -> CivilDate {
        CivilDate::new(y, Month::new(m).unwrap(), d).unwrap()
    }

    type MetricRow<'a> = (CanonicalFundamentalMetric, u16, &'a str);

    struct ParamIdCollector(Vec<ParamId>);

    impl<B: Backend> burn_core::module::ModuleVisitor<B> for ParamIdCollector {
        fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<B, D>>) {
            self.0.push(param.id);
        }
    }

    struct CastToF64Mapper;

    impl burn_core::module::ModuleMapper<CpuBackend> for CastToF64Mapper {
        fn map_float<const D: usize>(
            &mut self,
            param: Param<Tensor<CpuBackend, D>>,
        ) -> Param<Tensor<CpuBackend, D>> {
            let (id, tensor, mapper) = param.consume();
            let cast = tensor.cast(burn_core::tensor::FloatDType::F64);
            Param::from_mapped_value(id, cast, mapper)
        }
    }

    fn two_year_full_entries() -> Vec<MetricRow<'static>> {
        use CanonicalFundamentalMetric as M;
        vec![
            (M::CashAssets, 2024, "$400"),
            (M::Receivables, 2024, "$200"),
            (M::Inventories, 2024, "$200"),
            (M::OtherCurrentAssets, 2024, "$0"),
            (M::NetFixedAssets, 2024, "$1000"),
            (M::IntangibleAssets, 2024, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2024, "$200"),
            (M::ShortTermDebt, 2024, "$0"),
            (M::LongTermDebt, 2024, "$100"),
            (M::OtherNonCurrentLiabilities, 2024, "$0"),
            (M::PriorEquityClaims, 2024, "$0"),
            (M::CommonBookEquity, 2024, "$1500"),
            (M::CashAssets, 2025, "$500"),
            (M::Receivables, 2025, "$220"),
            (M::Inventories, 2025, "$200"),
            (M::OtherCurrentAssets, 2025, "$0"),
            (M::NetFixedAssets, 2025, "$1080"),
            (M::IntangibleAssets, 2025, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
            (M::LongTermDebt, 2025, "$100"),
            (M::OtherNonCurrentLiabilities, 2025, "$0"),
            (M::PriorEquityClaims, 2025, "$0"),
            (M::CommonBookEquity, 2025, "$1700"),
            (M::Revenue, 2024, "$2000"),
            (M::OperatingIncome, 2024, "$300"),
            (M::FixedInterestExpense, 2024, "$5"),
            (M::LeaseEquivalentCharges, 2024, "$0"),
            (M::PreferredDividendsPaid, 2024, "$0"),
            (M::NetIncome, 2024, "$240"),
            (M::Revenue, 2025, "$2200"),
            (M::OperatingIncome, 2025, "$352"),
            (M::FixedInterestExpense, 2025, "$5"),
            (M::LeaseEquivalentCharges, 2025, "$0"),
            (M::PreferredDividendsPaid, 2025, "$0"),
            (M::NetIncome, 2025, "$280"),
        ]
    }

    #[allow(clippy::too_many_lines)]
    fn build_simple_panel(
        cutoff: KnowledgeTime,
        filed: KnowledgeTime,
        entries: &[MetricRow<'_>],
        extra_post_cutoff: Option<(KnowledgeTime, &[MetricRow<'_>])>,
    ) -> NormalizedPanel {
        build_simple_panel_with_version(cutoff, filed, "neural-test-v1", entries, extra_post_cutoff)
    }

    #[allow(clippy::too_many_lines)]
    fn build_simple_panel_with_version(
        cutoff: KnowledgeTime,
        filed: KnowledgeTime,
        profile_version: &str,
        entries: &[MetricRow<'_>],
        extra_post_cutoff: Option<(KnowledgeTime, &[MetricRow<'_>])>,
    ) -> NormalizedPanel {
        build_multi_firm_panel_with_version(
            cutoff,
            filed,
            profile_version,
            &[("firm-neural", "ent-neural", entries)],
            extra_post_cutoff.map(|(future_kt, rows)| ("ent-neural", future_kt, rows)),
        )
    }

    #[allow(clippy::too_many_lines)]
    fn build_multi_firm_panel(
        cutoff: KnowledgeTime,
        filed: KnowledgeTime,
        firms: &[(&str, &str, &[MetricRow<'_>])],
        extra_post_cutoff: Option<(&str, KnowledgeTime, &[MetricRow<'_>])>,
    ) -> NormalizedPanel {
        build_multi_firm_panel_with_version(
            cutoff,
            filed,
            "neural-test-v1",
            firms,
            extra_post_cutoff,
        )
    }

    #[allow(clippy::too_many_lines)]
    fn build_multi_firm_panel_with_version(
        cutoff: KnowledgeTime,
        filed: KnowledgeTime,
        profile_version: &str,
        firms: &[(&str, &str, &[MetricRow<'_>])],
        extra_post_cutoff: Option<(&str, KnowledgeTime, &[MetricRow<'_>])>,
    ) -> NormalizedPanel {
        let build_stmt =
            |entity_key: &str,
             dataset: &str,
             obs_at: KnowledgeTime,
             title: &str,
             section: VendorStatementSection,
             rows: &[(CanonicalFundamentalMetric, u16, &str)]| {
                let mut years: Vec<u16> = rows.iter().map(|(_, y, _)| *y).collect();
                years.sort_unstable();
                years.dedup();
                let periods: Vec<_> = years
                    .iter()
                    .map(|&y| {
                        VendorPeriod::annual(
                            VendorPeriodId::new(&format!("fy-{y}")).unwrap(),
                            date(y, 12, 31),
                        )
                    })
                    .collect();
                let mut by_metric: BTreeMap<CanonicalFundamentalMetric, Vec<(u16, &str)>> =
                    BTreeMap::new();
                for &(m, y, v) in rows {
                    by_metric.entry(m).or_default().push((y, v));
                }
                let mut metrics = Vec::new();
                let mut observations = Vec::new();
                for (metric, vals) in by_metric {
                    let vm_id = VendorMetricId::new(metric.as_str()).unwrap();
                    metrics.push(
                        VendorMetric::primary(
                            vm_id.clone(),
                            metric.as_str(),
                            title,
                            section,
                            VendorValueKind::Amount,
                        )
                        .unwrap(),
                    );
                    for &y in &years {
                        let pid = VendorPeriodId::new(&format!("fy-{y}")).unwrap();
                        let raw = vals.iter().find(|(yr, _)| *yr == y).unwrap().1;
                        observations.push(VendorObservation::numeric(
                            vm_id.clone(),
                            pid,
                            VendorDecimal::parse(
                                raw,
                                VendorNumericGrammar::ChiaroV1,
                                VendorNumericContext::Lexeme,
                            )
                            .unwrap(),
                        ));
                    }
                }
                VendorStatement::try_new(
                    VendorSource::new(
                        VendorId::new("chiaro").unwrap(),
                        VendorEntityKey::new(entity_key).unwrap(),
                        VendorDatasetId::new(dataset).unwrap(),
                        obs_at,
                    ),
                    VendorMetricSchemaId::new("neural-v1").unwrap(),
                    title,
                    VendorPeriodicity::Annual,
                    metrics,
                    periods,
                    observations,
                )
                .unwrap()
            };

        let mut all_stmts = Vec::new();
        let mut histories = Vec::new();
        let mut bindings = Vec::new();
        for &(firm_id, entity_key, entries) in firms {
            let bs_rows: Vec<_> = entries
                .iter()
                .copied()
                .filter(|(m, _, _)| m.temporal_shape() == MetricTemporalShape::Instant)
                .collect();
            let is_rows: Vec<_> = entries
                .iter()
                .copied()
                .filter(|(m, _, _)| m.temporal_shape() == MetricTemporalShape::Duration)
                .collect();
            let mut firm_stmts = Vec::new();
            if !bs_rows.is_empty() {
                firm_stmts.push(build_stmt(
                    entity_key,
                    "bs-v1",
                    filed,
                    "Balance Sheet",
                    VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
                    &bs_rows,
                ));
            }
            if !is_rows.is_empty() {
                firm_stmts.push(build_stmt(
                    entity_key,
                    "is-v1",
                    filed,
                    "Income Statement",
                    VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
                    &is_rows,
                ));
            }
            if let Some((target_entity, future_kt, future_rows)) = extra_post_cutoff
                && target_entity == entity_key
            {
                firm_stmts.push(build_stmt(
                    entity_key,
                    "bs-v2-restated",
                    future_kt,
                    "Balance Sheet",
                    VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
                    future_rows,
                ));
            }
            all_stmts.extend(firm_stmts.iter().cloned());
            histories.push(VendorFundamentalsHistory::try_new(firm_stmts).unwrap());
            bindings.push(
                EntityBindingStream::try_new(
                    VendorId::new("chiaro").unwrap(),
                    VendorEntityKey::new(entity_key).unwrap(),
                    EntityBindingId::new("primary").unwrap(),
                    [EntityBindingRevision::bind(
                        kt("2020-01-01T00:00:00Z"),
                        EntityBindingEvidence::new("reg:v1").unwrap(),
                        FirmId::new(firm_id).unwrap(),
                        EconomicValidity::unbounded(),
                    )],
                )
                .unwrap(),
            );
        }

        let mut dispositions: BTreeMap<MetricDispositionKey, MetricDispositionEntry> =
            BTreeMap::new();
        let mut times = Vec::new();
        let mut currencies = Vec::new();
        for stmt in &all_stmts {
            for bound in stmt.bound_observations() {
                let metric = CanonicalFundamentalMetric::from_canonical_str(
                    bound.observation().metric().as_str(),
                )
                .unwrap();
                let key = MetricDispositionKey::new(
                    stmt.source().vendor().clone(),
                    stmt.metric_schema().clone(),
                    stmt.kind(),
                    bound.observation().metric().clone(),
                );
                let translation = match metric.temporal_shape() {
                    MetricTemporalShape::Instant => MonetaryTranslation::InstantClosing,
                    MetricTemporalShape::Duration => MonetaryTranslation::Duration {
                        rate_policy: PeriodRatePolicyId::new("annual-mean-v1").unwrap(),
                    },
                };
                dispositions.entry(key.clone()).or_insert_with(|| {
                    MetricDispositionEntry::new(
                        key,
                        MetricDisposition::Map(
                            MetricMapping::try_new(
                                metric.analytical_metric_id(),
                                VendorMetricRole::Primary {
                                    value_kind: VendorValueKind::Amount,
                                },
                                MetricMeasurement::Monetary {
                                    unit: MonetaryUnitFamily::Amount,
                                    translation,
                                },
                                AnalyticalPolarity::Preserve,
                            )
                            .unwrap(),
                        ),
                    )
                });
                let year = bound.period().period_end().unwrap().year();
                let econ_time = match metric.temporal_shape() {
                    MetricTemporalShape::Instant => EconomicTime::instant(date(year, 12, 31)),
                    MetricTemporalShape::Duration => {
                        EconomicTime::duration(date(year, 1, 1), date(year, 12, 31)).unwrap()
                    }
                };
                times.push(
                    EconomicTimeStream::try_new(
                        EconomicTimeCoordinate::for_observation(bound),
                        [EconomicTimeRevision::set(
                            stmt.source().observed_at(),
                            EconomicTimeEvidence::new("cal:v1").unwrap(),
                            econ_time,
                        )],
                    )
                    .unwrap(),
                );
                currencies.push(
                    CurrencyResolutionStream::try_new(
                        CurrencyResolutionCoordinate::for_observation(bound).unwrap(),
                        [CurrencyResolutionRevision::resolve(
                            stmt.source().observed_at(),
                            CurrencyResolutionEvidence::new("fx:usd").unwrap(),
                            Currency::USD,
                            EconomicValidity::unbounded(),
                        )],
                    )
                    .unwrap(),
                );
            }
        }

        let profile = InitialUsdNormalizationProfile::try_new(
            NormalizationProfileVersion::new(profile_version).unwrap(),
            EntityBindings::try_new(bindings).unwrap(),
            MetricDispositions::try_new(dispositions.into_values()).unwrap(),
            EconomicTimes::try_new(times).unwrap(),
            CurrencyResolutions::try_new(currencies).unwrap(),
            PanelCollisionPolicies::default(),
        )
        .unwrap();

        let views: Vec<_> = histories
            .iter()
            .map(|h| match h.latest_known_at(cutoff) {
                VendorFundamentalsSelection::Available(v) => v,
                VendorFundamentalsSelection::Unavailable { .. } => panic!("view must exist"),
            })
            .collect();
        let view_refs: Vec<_> = views.iter().collect();
        NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), view_refs).unwrap()
    }

    #[test]
    fn config_validates_bounds_head_mask_peer_attention_and_serde() {
        assert_eq!(
            SixHeadNeuralEncoderConfig::standard(0, 16),
            Err(InvalidNeuralEncoderConfig::InvalidHeadDim {
                min: MIN_HEAD_DIM,
                max: MAX_HEAD_DIM,
            })
        );
        assert_eq!(
            SixHeadNeuralEncoderConfig::standard(2, 16),
            Err(InvalidNeuralEncoderConfig::InvalidHeadDim {
                min: MIN_HEAD_DIM,
                max: MAX_HEAD_DIM,
            })
        );
        assert_eq!(
            SixHeadNeuralEncoderConfig::standard(16, 2),
            Err(InvalidNeuralEncoderConfig::InvalidLatentDim {
                min: MIN_LATENT_DIM,
                max: MAX_LATENT_DIM,
            })
        );
        assert_eq!(
            HeadMask::try_new([false; ENCODER_HEAD_COUNT]),
            Err(InvalidNeuralEncoderConfig::EmptyHeadMask)
        );
        assert_eq!(
            PeerAttentionConfig::try_new(0),
            Err(InvalidNeuralEncoderConfig::InvalidPeerAttentionHeads {
                min: MIN_PEER_ATTENTION_HEADS,
                max: MAX_PEER_ATTENTION_HEADS,
            })
        );
        assert_eq!(
            SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
                head_dim: 8,
                latent_dim: 10,
                fusion_depth: 2,
                activation: ActivationKind::Silu,
                head_mask: HeadMask::ALL,
                peer_attention: Some(PeerAttentionConfig::try_new(4).unwrap()),
            }),
            Err(
                InvalidNeuralEncoderConfig::LatentDimNotDivisibleByAttentionHeads {
                    latent_dim: 10,
                    num_heads: 4,
                }
            )
        );

        let cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
            head_dim: 8,
            latent_dim: 12,
            fusion_depth: 3,
            activation: ActivationKind::Silu,
            head_mask: HeadMask::ALL.without(EncoderHead::CrossSection).unwrap(),
            peer_attention: Some(PeerAttentionConfig::try_new(4).unwrap()),
        })
        .unwrap();
        let json = serde_json::to_string(&cfg).unwrap();
        assert_eq!(
            serde_json::from_str::<SixHeadNeuralEncoderConfig>(&json).unwrap(),
            cfg
        );
        for bad in [
            r#"{"head_dim":2,"latent_dim":12,"fusion_depth":1,"activation":"gelu","head_mask":[true,true,true,true,true,true],"peer_attention":null}"#,
            r#"{"head_dim":8,"latent_dim":12,"fusion_depth":0,"activation":"gelu","head_mask":[true,true,true,true,true,true],"peer_attention":null}"#,
            r#"{"head_dim":8,"latent_dim":12,"fusion_depth":1,"activation":"gelu","head_mask":[false,false,false,false,false,false],"peer_attention":null}"#,
            r#"{"head_dim":8,"latent_dim":12,"fusion_depth":1,"activation":"gelu","head_mask":[true,true,true,true,true,true],"peer_attention":null,"extra":1}"#,
        ] {
            assert!(serde_json::from_str::<SixHeadNeuralEncoderConfig>(bad).is_err());
        }
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn encoder_validates_batch_coherence_and_masks_unobserved_and_ablated_heads() {
        use CanonicalFundamentalMetric as M;
        let device = NdArrayDevice::Cpu;
        let cfg = SixHeadNeuralEncoderConfig::standard(8, 16).unwrap();
        let model = cfg.init::<CpuBackend>(42, &device);

        assert_eq!(
            model.encode_states(&[], &device).unwrap_err(),
            NeuralEncodeError::EmptyBatch
        );

        let cutoff1 = kt("2026-03-01T00:00:00Z");
        let cutoff2 = kt("2026-04-01T00:00:00Z");
        let filed = kt("2026-02-15T00:00:00Z");
        let bs_only = [
            (M::CashAssets, 2025, "$500"),
            (M::Receivables, 2025, "$200"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
        ];
        let p1 = build_simple_panel(cutoff1, filed, &bs_only, None);
        let p2 = build_simple_panel(cutoff2, filed, &bs_only, None);
        let enc1 =
            SixHeadEncoder::encode(&FeaturePanel::extract(&p1), &CrossSectionMetadata::new());
        let enc2 =
            SixHeadEncoder::encode(&FeaturePanel::extract(&p2), &CrossSectionMetadata::new());

        assert_eq!(
            model
                .encode_states(
                    &[
                        enc1.latent_states()[0].clone(),
                        enc2.latent_states()[0].clone()
                    ],
                    &device,
                )
                .unwrap_err(),
            NeuralEncodeError::IncoherentBatch
        );
        assert_eq!(
            model
                .encode_states(
                    &[
                        enc1.latent_states()[0].clone(),
                        enc1.latent_states()[0].clone()
                    ],
                    &device,
                )
                .unwrap_err(),
            NeuralEncodeError::DuplicateFirm
        );

        let batch = model.encode_panel(&enc1, &device).unwrap();
        let gates: Vec<f32> = batch.head_gates().to_data().to_vec().unwrap();
        assert!(gates[0] > 0.0);
        assert_eq!(gates[1], 0.0);
        assert_eq!(gates[2], 0.0);
        assert_eq!(gates[3], 0.0);
        assert_eq!(gates[4], 0.0);
        assert!(gates[5] > 0.0);

        // HeadMask ablation disables an observed head (Flow) with exact zero gate and zero grad.
        let full_panel = build_simple_panel(cutoff1, filed, &two_year_full_entries(), None);
        let full_enc = SixHeadEncoder::encode(
            &FeaturePanel::extract(&full_panel),
            &CrossSectionMetadata::new(),
        );
        let ablated_cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
            head_dim: 8,
            latent_dim: 12,
            fusion_depth: 2,
            activation: ActivationKind::Relu,
            head_mask: HeadMask::ALL.without(EncoderHead::Flow).unwrap(),
            peer_attention: None,
        })
        .unwrap();
        let ablated = ablated_cfg.init::<DiffBackend>(19, &device);
        let ablated_batch = ablated.encode_panel(&full_enc, &device).unwrap();
        let ablated_gates: Vec<f32> = ablated_batch.head_gates().to_data().to_vec().unwrap();
        assert_eq!(ablated_gates[EncoderHead::Flow.index()], 0.0);
        assert!(ablated_gates[EncoderHead::Structure.index()] > 0.0);

        let loss = ablated_batch.into_latent_z().powf_scalar(2.0).mean();
        let grads = loss.backward();
        if let Some(flow_grad) = ablated.flow_head.out_proj.weight.grad(&grads) {
            let vals: Vec<f32> = flow_grad.to_data().to_vec().unwrap();
            assert!(vals.iter().all(|&g| g == 0.0));
        }

        // Unobserved heads on a partial balance-sheet-only panel also receive exact zero grads.
        let partial_diff = cfg.init::<DiffBackend>(42, &device);
        let partial_batch = partial_diff.encode_panel(&enc1, &device).unwrap();
        let partial_grads = partial_batch
            .into_latent_z()
            .powf_scalar(2.0)
            .mean()
            .backward();
        for grad in [
            partial_diff.flow_head.out_proj.weight.grad(&partial_grads),
            partial_diff
                .near_horizon_head
                .out_proj
                .weight
                .grad(&partial_grads),
            partial_diff.cycle_head.out_proj.weight.grad(&partial_grads),
            partial_diff
                .cross_section_head
                .out_proj
                .weight
                .grad(&partial_grads),
        ]
        .into_iter()
        .flatten()
        {
            let vals: Vec<f32> = grad.to_data().to_vec().unwrap();
            assert!(vals.iter().all(|&g| g == 0.0));
        }
    }

    #[test]
    fn peer_group_id_validates_strictly_and_mixed_profiles_fail_closed() {
        assert!(PeerGroupId::try_new("sic:5331").is_ok());
        for bad in ["", "sic 5331", "sic\t5331", "sic:é", &"a".repeat(65)] {
            assert!(
                PeerGroupId::try_new(bad).is_err(),
                "expected err for {bad:?}"
            );
        }
        let valid = PeerGroupId::try_new("gics:201060").unwrap();
        let json = serde_json::to_string(&valid).unwrap();
        assert_eq!(serde_json::from_str::<PeerGroupId>(&json).unwrap(), valid);
        assert!(serde_json::from_str::<PeerGroupId>(r#""bad id""#).is_err());

        // Restore mixed-normalization-profile coherence check on encode_states.
        let cutoff = kt("2026-03-01T00:00:00Z");
        let filed = kt("2026-02-15T00:00:00Z");
        let panel_a = build_simple_panel_with_version(
            cutoff,
            filed,
            "profile-v1",
            &two_year_full_entries(),
            None,
        );
        let panel_b = build_simple_panel_with_version(
            cutoff,
            filed,
            "profile-v2",
            &two_year_full_entries(),
            None,
        );
        let enc_a = SixHeadEncoder::encode(
            &FeaturePanel::extract(&panel_a),
            &CrossSectionMetadata::new(),
        );
        let enc_b = SixHeadEncoder::encode(
            &FeaturePanel::extract(&panel_b),
            &CrossSectionMetadata::new(),
        );
        let device = NdArrayDevice::Cpu;
        let model = SixHeadNeuralEncoderConfig::standard(6, 12)
            .unwrap()
            .init::<CpuBackend>(5, &device);
        assert_eq!(
            model
                .encode_states(
                    &[
                        enc_a.latent_states()[0].clone(),
                        enc_b.latent_states()[0].clone(),
                    ],
                    &device,
                )
                .unwrap_err(),
            NeuralEncodeError::IncoherentBatch
        );
    }

    #[test]
    fn neural_encoder_satisfies_determinism_causal_leakage_law_and_autodiff_gradients() {
        use CanonicalFundamentalMetric as M;
        let cutoff = kt("2026-03-01T00:00:00Z");
        let filed = kt("2026-02-15T00:00:00Z");
        let post_cutoff = kt("2026-08-01T00:00:00Z");

        let base_entries = two_year_full_entries();
        let restated = [(M::CashAssets, 2025, "$1")];

        let clean_panel = build_simple_panel(cutoff, filed, &base_entries, None);
        let mutated_panel =
            build_simple_panel(cutoff, filed, &base_entries, Some((post_cutoff, &restated)));

        let mut meta = CrossSectionMetadata::new();
        meta.insert(
            FirmId::new("firm-neural").unwrap(),
            PeerHomogeneityRevision::try_new(filed, "sic:5331", PeerHomogeneity::Homogeneous)
                .unwrap(),
        )
        .unwrap();

        let enc_clean = SixHeadEncoder::encode(&FeaturePanel::extract(&clean_panel), &meta);
        let enc_mutated = SixHeadEncoder::encode(&FeaturePanel::extract(&mutated_panel), &meta);

        let device = NdArrayDevice::Cpu;
        let cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
            head_dim: 8,
            latent_dim: 12,
            fusion_depth: 2,
            activation: ActivationKind::Silu,
            head_mask: HeadMask::ALL,
            peer_attention: None,
        })
        .unwrap();

        let model_a = cfg.init::<CpuBackend>(1337, &device);
        let model_b = cfg.init::<CpuBackend>(1337, &device);

        let mut ids_a = ParamIdCollector(Vec::new());
        let mut ids_b = ParamIdCollector(Vec::new());
        model_a.visit(&mut ids_a);
        model_b.visit(&mut ids_b);
        let set_a: std::collections::BTreeSet<ParamId> = ids_a.0.iter().copied().collect();
        let set_b: std::collections::BTreeSet<ParamId> = ids_b.0.iter().copied().collect();
        assert_eq!(set_a.len(), ids_a.0.len());
        assert_eq!(set_b.len(), ids_b.0.len());
        assert!(set_a.is_disjoint(&set_b));

        let out_clean_a = model_a.encode_panel(&enc_clean, &device).unwrap();
        let out_clean_b = model_b.encode_panel(&enc_clean, &device).unwrap();
        let out_mutated = model_a.encode_panel(&enc_mutated, &device).unwrap();

        let gates_clean: Vec<f32> = out_clean_a.head_gates().to_data().to_vec().unwrap();
        assert!(gates_clean.iter().all(|&g| g > 0.0));

        let z_a: Vec<f32> = out_clean_a.latent_z().to_data().to_vec().unwrap();
        let z_b: Vec<f32> = out_clean_b.latent_z().to_data().to_vec().unwrap();
        let z_mut: Vec<f32> = out_mutated.latent_z().to_data().to_vec().unwrap();
        assert_eq!(z_a, z_b);
        assert_eq!(z_a, z_mut);
        assert_eq!(out_clean_a.source_digests(), out_mutated.source_digests());

        let diff_model = cfg.init::<DiffBackend>(1337, &device);
        let diff_batch = diff_model.encode_panel(&enc_clean, &device).unwrap();
        let coord_weights = Tensor::<DiffBackend, 2>::from_data(
            TensorData::new(
                (1..=12_u8).map(|i| f32::from(i) * 0.1_f32).collect(),
                [1, 12],
            ),
            &device,
        );
        let loss = (diff_batch.into_latent_z() * coord_weights).sum();
        let grads = loss.backward();
        assert_all_head_and_gate_gradients_nonzero(&diff_model, &grads);
    }

    fn assert_all_head_and_gate_gradients_nonzero(
        diff_model: &SixHeadNeuralEncoder<DiffBackend>,
        grads: &<DiffBackend as burn_core::tensor::backend::AutodiffBackend>::Gradients,
    ) {
        for (name, grad) in [
            (
                "structure_head",
                diff_model.structure_head.out_proj.weight.grad(grads),
            ),
            (
                "flow_head",
                diff_model.flow_head.out_proj.weight.grad(grads),
            ),
            (
                "near_horizon_head",
                diff_model.near_horizon_head.out_proj.weight.grad(grads),
            ),
            (
                "cycle_head",
                diff_model.cycle_head.out_proj.weight.grad(grads),
            ),
            (
                "cross_section_head",
                diff_model.cross_section_head.out_proj.weight.grad(grads),
            ),
            (
                "regime_head",
                diff_model.regime_head.out_proj.weight.grad(grads),
            ),
            (
                "structure_gate",
                diff_model.structure_gate.weight.grad(grads),
            ),
            ("flow_gate", diff_model.flow_gate.weight.grad(grads)),
            (
                "near_horizon_gate",
                diff_model.near_horizon_gate.weight.grad(grads),
            ),
            ("cycle_gate", diff_model.cycle_gate.weight.grad(grads)),
            (
                "cross_section_gate",
                diff_model.cross_section_gate.weight.grad(grads),
            ),
            ("regime_gate", diff_model.regime_gate.weight.grad(grads)),
            ("fusion_in", diff_model.fusion_in.weight.grad(grads)),
            (
                "fusion_block_0",
                diff_model.fusion_blocks[0].out_proj.weight.grad(grads),
            ),
        ] {
            let tensor = grad.unwrap_or_else(|| panic!("{name} gradient must exist"));
            let vals: Vec<f32> = tensor.to_data().to_vec().unwrap();
            assert!(vals.iter().all(|g| g.is_finite()), "{name} grad non-finite");
            assert!(
                vals.iter().any(|g| g.abs() > 0.0),
                "{name} grad unexpectedly zero"
            );
        }
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn peer_attention_is_group_isolated_cutoff_pure_permutation_equivariant_and_differentiable() {
        use CanonicalFundamentalMetric as M;
        let cutoff = kt("2026-03-01T00:00:00Z");
        let filed = kt("2026-02-15T00:00:00Z");
        let post_cutoff = kt("2026-09-01T00:00:00Z");

        let retail_a = [
            (M::CashAssets, 2025, "$500"),
            (M::Receivables, 2025, "$200"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
        ];
        let retail_b = [
            (M::CashAssets, 2025, "$150"),
            (M::Receivables, 2025, "$420"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$260"),
            (M::ShortTermDebt, 2025, "$80"),
        ];
        let rail_c_1 = [
            (M::CashAssets, 2025, "$900"),
            (M::Receivables, 2025, "$100"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$150"),
            (M::ShortTermDebt, 2025, "$50"),
        ];
        let rail_c_2 = [
            (M::CashAssets, 2025, "$10"),
            (M::Receivables, 2025, "$950"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$600"),
            (M::ShortTermDebt, 2025, "$300"),
        ];
        let solo_d = [
            (M::CashAssets, 2025, "$300"),
            (M::Receivables, 2025, "$300"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$250"),
            (M::ShortTermDebt, 2025, "$40"),
        ];

        let panel_1 = build_multi_firm_panel(
            cutoff,
            filed,
            &[
                ("firm-a", "ent-a", &retail_a),
                ("firm-b", "ent-b", &retail_b),
                ("firm-c", "ent-c", &rail_c_1),
                ("firm-d", "ent-d", &solo_d),
            ],
            None,
        );
        let panel_2 = build_multi_firm_panel(
            cutoff,
            filed,
            &[
                ("firm-a", "ent-a", &retail_a),
                ("firm-b", "ent-b", &retail_b),
                ("firm-c", "ent-c", &rail_c_2),
                ("firm-d", "ent-d", &solo_d),
            ],
            None,
        );

        let retail_grp = PeerGroupId::try_new("sic:5331").unwrap();
        let rail_grp = PeerGroupId::try_new("sic:4011").unwrap();
        let mut meta_clean = CrossSectionMetadata::new();
        for (firm, grp) in [
            ("firm-a", Some(retail_grp.clone())),
            ("firm-b", Some(retail_grp.clone())),
            ("firm-c", Some(rail_grp.clone())),
            ("firm-d", None),
        ] {
            let mut rev =
                PeerHomogeneityRevision::try_new(filed, "cls:v1", PeerHomogeneity::Homogeneous)
                    .unwrap();
            if let Some(g) = grp {
                rev = rev.with_peer_group(g);
            }
            meta_clean.insert(FirmId::new(firm).unwrap(), rev).unwrap();
        }
        // Post-cutoff reclassification of firm-a to rail must NOT leak into cutoff encoding.
        let mut meta_reclassified = meta_clean.clone();
        meta_reclassified
            .insert(
                FirmId::new("firm-a").unwrap(),
                PeerHomogeneityRevision::try_new(
                    post_cutoff,
                    "cls:v2",
                    PeerHomogeneity::Homogeneous,
                )
                .unwrap()
                .with_peer_group(rail_grp),
            )
            .unwrap();

        let enc_1 = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_1), &meta_clean);
        let enc_2 = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_2), &meta_clean);

        let device = NdArrayDevice::Cpu;
        let cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
            head_dim: 6,
            latent_dim: 12,
            fusion_depth: 1,
            activation: ActivationKind::Gelu,
            head_mask: HeadMask::ALL,
            peer_attention: Some(PeerAttentionConfig::try_new(3).unwrap()),
        })
        .unwrap();
        let model = cfg.init::<CpuBackend>(73, &device);

        let out_1 = model
            .encode_panel_with_peers(&enc_1, &meta_clean, &device)
            .unwrap();
        let out_reclassified = model
            .encode_panel_with_peers(&enc_1, &meta_reclassified, &device)
            .unwrap();
        let out_2 = model
            .encode_panel_with_peers(&enc_2, &meta_clean, &device)
            .unwrap();
        let out_no_peers = model.encode_panel(&enc_1, &device).unwrap();

        let id_a = FirmId::new("firm-a").unwrap();
        let id_d = FirmId::new("firm-d").unwrap();

        let za_1: Vec<f32> = out_1
            .firm_latent_z(&id_a)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        let za_reclass: Vec<f32> = out_reclassified
            .firm_latent_z(&id_a)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        let za_2: Vec<f32> = out_2
            .firm_latent_z(&id_a)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        let za_no_peers: Vec<f32> = out_no_peers
            .firm_latent_z(&id_a)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        let solo_1: Vec<f32> = out_1
            .firm_latent_z(&id_d)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        let solo_no_peers: Vec<f32> = out_no_peers
            .firm_latent_z(&id_d)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();

        // 1. Cutoff-pure peer groups: post-cutoff reclassification changes nothing.
        assert_eq!(za_1, za_reclass);
        // 2. Same-group peers genuinely refine firm-a relative to uncoupled encoding.
        assert_ne!(za_1, za_no_peers);
        // 3. Cross-group isolation: mutating rail firm-c leaves retail firm-a bit-identical.
        assert_eq!(za_1, za_2);
        // 4. Ungrouped firm-d receives exact zero peer residual (bit-identical to no-peers).
        assert_eq!(solo_1, solo_no_peers);

        // 5. Permutation equivariance and cutoff purity via public encode_states_with_peers.
        let mut rev_states = enc_1.latent_states().to_vec();
        rev_states.reverse();
        let out_rev = model
            .encode_states_with_peers(&rev_states, &meta_clean, &device)
            .unwrap();
        let out_rev_reclass = model
            .encode_states_with_peers(&rev_states, &meta_reclassified, &device)
            .unwrap();
        let za_rev: Vec<f32> = out_rev
            .firm_latent_z(&id_a)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        let za_rev_reclass: Vec<f32> = out_rev_reclass
            .firm_latent_z(&id_a)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        assert_eq!(za_rev, za_rev_reclass);
        for (&x, &y) in za_1.iter().zip(za_rev.iter()) {
            assert!((x - y).abs() < 1e-5, "permutation mismatch: {x} vs {y}");
        }

        // 5b. Empty metadata bypasses peer attention cleanly with exact zero residual.
        let out_empty_meta = model
            .encode_panel_with_peers(&enc_1, &CrossSectionMetadata::new(), &device)
            .unwrap();
        let z_empty_meta: Vec<f32> = out_empty_meta.latent_z().to_data().to_vec().unwrap();
        let z_no_peers_all: Vec<f32> = out_no_peers.latent_z().to_data().to_vec().unwrap();
        assert_eq!(z_empty_meta, z_no_peers_all);

        // 5c. Extreme projection weights (1e12 scale) still keep cross-group isolation exact.
        let mut extreme_rec = model.clone().into_record();
        let extreme_attn = extreme_rec.peer_attention.as_mut().unwrap();
        extreme_attn.q_proj.weight =
            Param::from_tensor(extreme_attn.q_proj.weight.val().mul_scalar(1e6_f32));
        extreme_attn.k_proj.weight =
            Param::from_tensor(extreme_attn.k_proj.weight.val().mul_scalar(1e6_f32));
        let extreme_model = cfg.init::<CpuBackend>(73, &device).load_record(extreme_rec);
        let ext_1: Vec<f32> = extreme_model
            .encode_panel_with_peers(&enc_1, &meta_clean, &device)
            .unwrap()
            .firm_latent_z(&id_a)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        let ext_2: Vec<f32> = extreme_model
            .encode_panel_with_peers(&enc_2, &meta_clean, &device)
            .unwrap()
            .firm_latent_z(&id_a)
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        assert_eq!(ext_1, ext_2);

        // 5d. Nonstandard config checkpoint round-trip preserves exact outputs.
        let nonstd_cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
            head_dim: 6,
            latent_dim: 12,
            fusion_depth: 3,
            activation: ActivationKind::Silu,
            head_mask: HeadMask::ALL.without(EncoderHead::CrossSection).unwrap(),
            peer_attention: Some(PeerAttentionConfig::try_new(3).unwrap()),
        })
        .unwrap();
        let nonstd_a = nonstd_cfg.init::<CpuBackend>(99, &device);
        let expected_nonstd: Vec<f32> = nonstd_a
            .encode_panel_with_peers(&enc_1, &meta_clean, &device)
            .unwrap()
            .latent_z()
            .to_data()
            .to_vec()
            .unwrap();
        let nonstd_restored = nonstd_cfg
            .init::<CpuBackend>(1, &device)
            .load_record(nonstd_a.into_record());
        let restored_nonstd: Vec<f32> = nonstd_restored
            .encode_panel_with_peers(&enc_1, &meta_clean, &device)
            .unwrap()
            .latent_z()
            .to_data()
            .to_vec()
            .unwrap();
        assert_eq!(expected_nonstd, restored_nonstd);

        // 6. Autodiff gradients flow cleanly through peer attention projections.
        let diff_model = cfg.init::<DiffBackend>(73, &device);
        let diff_batch = diff_model
            .encode_panel_with_peers(&enc_1, &meta_clean, &device)
            .unwrap();
        let loss = diff_batch.into_latent_z().powf_scalar(2.0).mean();
        let grads = loss.backward();
        let attn = diff_model.peer_attention.as_ref().unwrap();
        for (name, grad) in [
            ("q_proj", attn.q_proj.weight.grad(&grads)),
            ("k_proj", attn.k_proj.weight.grad(&grads)),
            ("v_proj", attn.v_proj.weight.grad(&grads)),
            ("o_proj", attn.o_proj.weight.grad(&grads)),
        ] {
            let vals: Vec<f32> = grad
                .unwrap_or_else(|| panic!("{name} gradient missing"))
                .to_data()
                .to_vec()
                .unwrap();
            assert!(vals.iter().all(|g| g.is_finite()));
            assert!(vals.iter().any(|g| g.abs() > 0.0));
        }

        // 7. Uniformly F64-cast encoder on F32-default NdArray backend succeeds cleanly.
        let mut f64_mapper = CastToF64Mapper;
        let model_f64 = model.map(&mut f64_mapper);
        let out_f64 = model_f64
            .encode_panel_with_peers(&enc_1, &meta_clean, &device)
            .unwrap();
        assert_eq!(out_f64.latent_z().dtype(), DType::F64);
    }

    #[test]
    fn peer_attention_budget_rejects_oversized_peer_group_before_allocation() {
        let cutoff = kt("2026-03-01T00:00:00Z");
        let filed = kt("2026-02-15T00:00:00Z");
        let giant_group = PeerGroupId::try_new("sic:giant").unwrap();
        let mut groups = BTreeMap::new();
        // 257 firms * 257 * 16 heads = 1,056,784 > MAX_PEER_ATTENTION_SCORE_ELEMENTS (1,048,576).
        let indices: Vec<usize> = (0..257).collect();
        groups.insert(&giant_group, indices);
        assert_eq!(
            validate_peer_attention_budget(&groups, MAX_PEER_ATTENTION_HEADS),
            Err(NeuralEncodeError::PeerAttentionBudgetExceeded {
                group_size: 257,
                num_heads: MAX_PEER_ATTENTION_HEADS,
                max_score_elements: MAX_PEER_ATTENTION_SCORE_ELEMENTS,
            })
        );
        // 256 firms * 256 * 16 heads = 1,048,576 sits exactly on the allowed boundary.
        let mut exact_groups = BTreeMap::new();
        exact_groups.insert(&giant_group, (0..256).collect());
        assert_eq!(
            validate_peer_attention_budget(&exact_groups, MAX_PEER_ATTENTION_HEADS),
            Ok(())
        );
        // Verify end-to-end public rejection with 257 distinct firms sharing one group.
        let tiny_rows = [(CanonicalFundamentalMetric::CashAssets, 2025, "$100")];
        let firm_names: Vec<(String, String)> = (0..257)
            .map(|idx| {
                (
                    format!("firm-budget-{idx:03}"),
                    format!("ent-budget-{idx:03}"),
                )
            })
            .collect();
        let firm_specs: Vec<(&str, &str, &[MetricRow<'_>])> = firm_names
            .iter()
            .map(|(f, e)| (f.as_str(), e.as_str(), tiny_rows.as_slice()))
            .collect();
        let giant_panel = build_multi_firm_panel(cutoff, filed, &firm_specs, None);
        let mut meta = CrossSectionMetadata::new();
        for (firm_name, _) in &firm_names {
            meta.insert(
                FirmId::new(firm_name).unwrap(),
                PeerHomogeneityRevision::try_new(filed, "cls:v1", PeerHomogeneity::Homogeneous)
                    .unwrap()
                    .with_peer_group(giant_group.clone()),
            )
            .unwrap();
        }
        let giant_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&giant_panel), &meta);
        let device = NdArrayDevice::Cpu;
        let cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
            head_dim: 4,
            latent_dim: 16,
            fusion_depth: 1,
            activation: ActivationKind::Gelu,
            head_mask: HeadMask::ALL,
            peer_attention: Some(PeerAttentionConfig::try_new(MAX_PEER_ATTENTION_HEADS).unwrap()),
        })
        .unwrap();
        let model = cfg.init::<CpuBackend>(3, &device);
        assert_eq!(
            model
                .encode_panel_with_peers(&giant_enc, &meta, &device)
                .unwrap_err(),
            NeuralEncodeError::PeerAttentionBudgetExceeded {
                group_size: 257,
                num_heads: MAX_PEER_ATTENTION_HEADS,
                max_score_elements: MAX_PEER_ATTENTION_SCORE_ELEMENTS,
            }
        );
    }

    #[test]
    fn minimum_width_is_input_sensitive_and_record_load_validates_and_updates_dimensions() {
        use CanonicalFundamentalMetric as M;
        let cutoff = kt("2026-03-01T00:00:00Z");
        let filed = kt("2026-02-15T00:00:00Z");

        let alpha_rows = [
            (M::CashAssets, 2025, "$500"),
            (M::Receivables, 2025, "$200"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
        ];
        let beta_rows = [
            (M::CashAssets, 2025, "$50"),
            (M::Receivables, 2025, "$800"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$300"),
            (M::ShortTermDebt, 2025, "$400"),
        ];
        let panel = build_multi_firm_panel(
            cutoff,
            filed,
            &[
                ("firm-alpha", "ent-alpha", &alpha_rows),
                ("firm-beta", "ent-beta", &beta_rows),
            ],
            None,
        );
        let enc =
            SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());

        let device = NdArrayDevice::Cpu;
        let min_model = SixHeadNeuralEncoderConfig::standard(MIN_HEAD_DIM, MIN_LATENT_DIM)
            .unwrap()
            .init::<CpuBackend>(7, &device);
        let min_batch = min_model.encode_panel(&enc, &device).unwrap();
        let z_alpha: Vec<f32> = min_batch
            .firm_latent_z(&FirmId::new("firm-alpha").unwrap())
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        let z_beta: Vec<f32> = min_batch
            .firm_latent_z(&FirmId::new("firm-beta").unwrap())
            .unwrap()
            .to_data()
            .to_vec()
            .unwrap();
        assert_ne!(z_alpha, z_beta);

        let small = SixHeadNeuralEncoderConfig::standard(8, 12)
            .unwrap()
            .init::<CpuBackend>(11, &device);
        let large = SixHeadNeuralEncoderConfig::standard(16, 32)
            .unwrap()
            .init::<CpuBackend>(22, &device);
        let expected_z: Vec<f32> = small
            .encode_panel(&enc, &device)
            .unwrap()
            .latent_z()
            .to_data()
            .to_vec()
            .unwrap();

        let loaded = large.load_record(small.into_record());
        assert_eq!(loaded.head_dim(), 8);
        assert_eq!(loaded.latent_dim(), 12);
        let loaded_z: Vec<f32> = loaded
            .encode_panel(&enc, &device)
            .unwrap()
            .latent_z()
            .to_data()
            .to_vec()
            .unwrap();
        assert_eq!(loaded_z, expected_z);

        // Malformed record (wrong fusion_in column width vs fusion_norm_out) fails closed.
        let mut bad_rec = loaded.clone().into_record();
        bad_rec.fusion_in.weight = Param::from_tensor(Tensor::<CpuBackend, 2>::zeros(
            [ENCODER_HEAD_COUNT * 8, 9],
            &device,
        ));
        let malformed = loaded.load_record(bad_rec);
        assert_eq!(
            malformed.encode_panel(&enc, &device).unwrap_err(),
            NeuralEncodeError::InvalidModuleParameters
        );
    }

    #[derive(Module, Debug)]
    struct ComposedEncoders<B: Backend> {
        left: SixHeadNeuralEncoder<B>,
        right: SixHeadNeuralEncoder<B>,
    }

    #[test]
    fn same_seed_composed_encoders_preserve_independent_gradients() {
        let cutoff = kt("2026-03-01T00:00:00Z");
        let filed = kt("2026-02-15T00:00:00Z");
        let entries = two_year_full_entries();
        let panel = build_simple_panel(cutoff, filed, &entries, None);
        let enc =
            SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());

        let device = NdArrayDevice::Cpu;
        let cfg = SixHeadNeuralEncoderConfig::standard(8, 12).unwrap();
        let composed = ComposedEncoders {
            left: cfg.init::<DiffBackend>(2026, &device),
            right: cfg.init::<DiffBackend>(2026, &device),
        };

        let right_out = composed.right.encode_panel(&enc, &device).unwrap();
        let loss = right_out.into_latent_z().powf_scalar(2.0).mean();
        let grads = loss.backward();

        let right_grad: Vec<f32> = composed
            .right
            .fusion_in
            .weight
            .grad(&grads)
            .expect("right encoder must receive gradients")
            .to_data()
            .to_vec()
            .unwrap();
        assert!(right_grad.iter().all(|g| g.is_finite()));
        assert!(right_grad.iter().any(|g| g.abs() > 0.0));
        assert!(composed.left.fusion_in.weight.grad(&grads).is_none());
    }
}
