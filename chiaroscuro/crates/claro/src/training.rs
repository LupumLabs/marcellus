use std::collections::{BTreeMap, BTreeSet};

use burn_core as burn;
use burn_core::module::{AutodiffModule, Module, ModuleMapper, ModuleVisitor, Param};
use burn_core::prelude::Backend;
use burn_core::tensor::backend::AutodiffBackend;
use burn_core::tensor::{Bool, Int, Tensor, TensorData};
use burn_optim::grad_clipping::GradientClippingConfig;
use burn_optim::{AdamWConfig, GradientsAccumulator, GradientsParams, Optimizer};
use clero::{
    ActivationKind, CrossSectionMetadata, FeaturePanel, LatentIntrinsicState,
    MAX_NEURAL_BATCH_FIRMS, NeuralEncodeError, SixHeadEncoder, SixHeadNeuralEncoder,
    SixHeadNeuralEncoderConfig, WalkForwardFold, WalkForwardSchedule,
};
use scuro::{
    CanonicalFundamentalMetric, CivilDate, Currency, Decimal, EconomicPeriod, EconomicTime,
    FirmAccountingArchetype, FirmArchetypeRegistry, FirmId, KnowledgeTime, Money, NonNegativeMoney,
    NormalizationProfileId, NormalizedPanel, UnknownArchetypePolicy, VendorPeriodicity,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use sha2::{Digest, Sha256};

use crate::neural::{
    decimal_to_f64, extract_state_features, extract_state_features_from_trailing, read_tensor_f64,
};
use crate::panel_extract::{
    EndOrderedPeriod, MetricMap, all_provenance_at_or_after, effective_observed_at,
    is_annual_duration, matches_canonical_schema, resolve_operating_income, resolve_period_cadence,
};
use crate::{
    FREE_DRIVER_COUNT, FirmFundamentalState, FirmFundamentalStateInput, FreeDriverIndex,
    HydratedFirmAnchor, NeuralTransitionDecoder, NeuralTransitionDecoderConfig,
    NeuralTransitionError, STATE_FEATURE_DIM,
};

/// Maximum supervised transition examples admitted in one fold split.
pub const MAX_TRAINING_EXAMPLES: usize = 4_096;

/// Maximum optimization epochs admitted by [`WalkForwardTrainingConfig`].
pub const MAX_TRAINING_EPOCHS: usize = 500;

/// Maximum contiguous annual transition steps admitted in one
/// [`CausalTransitionExample`] sequence.
pub const MAX_SEQUENCE_HORIZON: usize = 16;

/// Maximum aggregate encoded peer-cohort rows admitted across all cohorts in
/// one fold split when peer self-attention is enabled.
pub const MAX_FOLD_PEER_COHORT_ROWS: usize = 32_768;

/// Maximum serialized weight payload size admitted by [`WorldModelCheckpoint`]
/// (64 MiB).
pub const MAX_CHECKPOINT_BYTES: usize = 64 * 1024 * 1024;

const CHECKPOINT_WEIGHTS_MAGIC: &[u8; 12] = b"CLARO_WM_V1\0";
const CHECKPOINT_DIGEST_DOMAIN: &[u8] = b"chiaroscuro.claro.world_model_checkpoint.v1\0";
const MAX_CHECKPOINT_TENSORS: usize = 1_024;
const MAX_CHECKPOINT_PATH_BYTES: usize = 256;
const BOUNDED_BYTES_INITIAL_CAP: usize = 64 * 1024;

// Interior logit clamping avoids +/-inf targets at boundary observations
// while keeping target logits strictly finite across custom driver bounds.
const LOGIT_EPS: f64 = 1e-4;
const HALF_LOG_TAU_F64: f64 = 0.918_938_533_204_672_7;
const HALF_LOG_TAU_F32: f32 = 0.918_938_5;
const NORMAL_Z_80: f64 = 1.281_551_565_544_600_4;
const NORMAL_Z_90: f64 = 1.644_853_626_951_472_2;

/// Joint configuration pairing [`SixHeadNeuralEncoderConfig`] and
/// [`NeuralTransitionDecoderConfig`] while enforcing exact latent-width
/// compatibility at construction and deserialization.
#[derive(Debug, Clone, Copy, PartialEq, Serialize)]
pub struct FundamentalWorldModelConfig {
    encoder: SixHeadNeuralEncoderConfig,
    decoder: NeuralTransitionDecoderConfig,
}

impl<'de> Deserialize<'de> for FundamentalWorldModelConfig {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawConfig {
            encoder: SixHeadNeuralEncoderConfig,
            decoder: NeuralTransitionDecoderConfig,
        }
        let raw = RawConfig::deserialize(deserializer)?;
        Self::try_new(raw.encoder, raw.decoder).map_err(D::Error::custom)
    }
}

impl FundamentalWorldModelConfig {
    /// Pair an encoder and decoder configuration, rejecting mismatched latent
    /// widths.
    ///
    /// # Errors
    /// Returns [`InvalidWorldModelConfig::LatentDimensionMismatch`] when
    /// `encoder.latent_dim() != decoder.latent_dim()`.
    pub const fn try_new(
        encoder: SixHeadNeuralEncoderConfig,
        decoder: NeuralTransitionDecoderConfig,
    ) -> Result<Self, InvalidWorldModelConfig> {
        if encoder.latent_dim() != decoder.latent_dim() {
            return Err(InvalidWorldModelConfig::LatentDimensionMismatch {
                encoder_latent_dim: encoder.latent_dim(),
                decoder_latent_dim: decoder.latent_dim(),
            });
        }
        Ok(Self { encoder, decoder })
    }

    #[must_use]
    pub const fn encoder(self) -> SixHeadNeuralEncoderConfig {
        self.encoder
    }

    #[must_use]
    pub const fn decoder(self) -> NeuralTransitionDecoderConfig {
        self.decoder
    }

    /// Initialize the joint [`FundamentalWorldModel`] on `device` with
    /// numerical weights derived solely from `encoder_seed` and `decoder_seed`.
    #[must_use]
    pub fn init<B: Backend>(
        &self,
        encoder_seed: u64,
        decoder_seed: u64,
        device: &B::Device,
    ) -> FundamentalWorldModel<B> {
        FundamentalWorldModel {
            weights: WorldModelWeights {
                encoder: self.encoder.init(encoder_seed, device),
                decoder: self.decoder.init(decoder_seed, device),
            },
            config: *self,
            trained_through: None,
        }
    }
}

/// Why a [`FundamentalWorldModelConfig`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWorldModelConfig {
    #[error(
        "encoder latent_dim ({encoder_latent_dim}) does not match decoder latent_dim ({decoder_latent_dim})"
    )]
    LatentDimensionMismatch {
        encoder_latent_dim: usize,
        decoder_latent_dim: usize,
    },
}

#[derive(Module, Debug)]
struct WorldModelWeights<B: Backend> {
    encoder: SixHeadNeuralEncoder<B>,
    decoder: NeuralTransitionDecoder<B>,
}

/// Joint end-to-end world model composing [`SixHeadNeuralEncoder`] and
/// [`NeuralTransitionDecoder`] together with its validated
/// [`FundamentalWorldModelConfig`] and temporal `trained_through` provenance.
///
/// The underlying Burn module weights are encapsulated privately so callers
/// cannot bypass temporal provenance via raw Burn `Module::load_record`
/// mutation. Models produced by [`WalkForwardTrainer`] retain `trained_through`
/// (`fold.train_cutoff()`) so [`Self::evaluate_firm_panel`] refuses historical
/// panels preceding the model's training cutoff as well as untrained models.
/// Persist and restore trained models atomically through
/// [`Self::to_checkpoint`] and [`WorldModelCheckpoint::restore`].
#[derive(Debug, Clone)]
pub struct FundamentalWorldModel<B: Backend> {
    weights: WorldModelWeights<B>,
    config: FundamentalWorldModelConfig,
    trained_through: Option<KnowledgeTime>,
}

impl<B: Backend> FundamentalWorldModel<B> {
    #[must_use]
    pub const fn encoder(&self) -> &SixHeadNeuralEncoder<B> {
        &self.weights.encoder
    }

    #[must_use]
    pub const fn decoder(&self) -> &NeuralTransitionDecoder<B> {
        &self.weights.decoder
    }

    /// Validated architectural configuration backing this world model.
    #[must_use]
    pub const fn config(&self) -> FundamentalWorldModelConfig {
        self.config
    }

    /// Latest knowledge-time cutoff whose outcomes informed this model's
    /// weights, if trained by [`WalkForwardTrainer`] or restored from a
    /// trained [`WorldModelCheckpoint`].
    #[must_use]
    pub const fn trained_through(&self) -> Option<KnowledgeTime> {
        self.trained_through
    }

    #[must_use]
    pub fn into_parts(self) -> (SixHeadNeuralEncoder<B>, NeuralTransitionDecoder<B>) {
        (self.weights.encoder, self.weights.decoder)
    }

    /// Serialize this model's validated configuration, temporal
    /// training-cutoff provenance, and finite double-precision parameter
    /// weights into a backend-independent, integrity-bound, serde-persistable
    /// [`WorldModelCheckpoint`].
    ///
    /// Weights are serialized in a self-describing, Burn-independent binary
    /// format storing exact module paths, shapes, and finite IEEE-754 `f64`
    /// coordinates bound to `config` and `trained_through` via SHA-256 so both
    /// `f32` and `f64` backends round-trip without precision loss and malformed
    /// inputs fail closed without invoking Burn's panicking record
    /// deserializers.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError::InvalidModuleParameters`] if parameter
    /// validation fails, any parameter is non-finite, or the serialized payload
    /// exceeds [`MAX_CHECKPOINT_BYTES`].
    pub fn to_checkpoint(&self) -> Result<WorldModelCheckpoint, NeuralTransitionError> {
        self.validate_compatibility()?;
        let weights_blob = encode_weights_blob(&self.weights)?;
        let integrity_sha256 =
            compute_checkpoint_digest(&self.config, self.trained_through, &weights_blob);
        Ok(WorldModelCheckpoint {
            config: self.config,
            trained_through: self.trained_through,
            weights_blob,
            integrity_sha256,
        })
    }

    /// Verify that both encoder and decoder parameters are valid and share a
    /// matching latent width.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError`] if encoder or decoder parameters are
    /// invalid or encoder/decoder latent widths disagree.
    pub fn validate_compatibility(&self) -> Result<(), NeuralTransitionError> {
        self.weights
            .encoder
            .validate_parameters()
            .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
        self.weights.decoder.validate_parameters()?;
        let enc_z = self.weights.encoder.latent_dim();
        let dec_z = self.weights.decoder.latent_dim();
        if enc_z != dec_z {
            return Err(NeuralTransitionError::LatentDimensionMismatch {
                expected: dec_z,
                actual: enc_z,
            });
        }
        Ok(())
    }
}

fn serialize_checkpoint_bytes<S>(bytes: &[u8], serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_bytes(bytes)
}

fn deserialize_bounded_bytes<'de, D>(deserializer: D, max_bytes: usize) -> Result<Vec<u8>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedBytesVisitor {
        max_bytes: usize,
    }

    impl<'de> Visitor<'de> for BoundedBytesVisitor {
        type Value = Vec<u8>;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                formatter,
                "a non-empty byte sequence of at most {} bytes",
                self.max_bytes
            )
        }

        fn visit_bytes<E>(self, v: &[u8]) -> Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            if v.is_empty() || v.len() > self.max_bytes {
                return Err(E::custom(
                    "checkpoint weights_blob must be non-empty and within MAX_CHECKPOINT_BYTES",
                ));
            }
            Ok(v.to_vec())
        }

        fn visit_byte_buf<E>(self, v: Vec<u8>) -> Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            if v.is_empty() || v.len() > self.max_bytes {
                return Err(E::custom(
                    "checkpoint weights_blob must be non-empty and within MAX_CHECKPOINT_BYTES",
                ));
            }
            Ok(v)
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let initial_cap = seq
                .size_hint()
                .unwrap_or(0)
                .min(BOUNDED_BYTES_INITIAL_CAP)
                .min(self.max_bytes);
            let mut buf = Vec::with_capacity(initial_cap);
            while let Some(byte) = seq.next_element::<u8>()? {
                if buf.len() == self.max_bytes {
                    return Err(A::Error::custom(
                        "checkpoint weights_blob exceeds MAX_CHECKPOINT_BYTES",
                    ));
                }
                buf.push(byte);
            }
            if buf.is_empty() {
                return Err(A::Error::custom(
                    "checkpoint weights_blob must be non-empty",
                ));
            }
            Ok(buf)
        }
    }

    deserializer.deserialize_bytes(BoundedBytesVisitor { max_bytes })
}

fn deserialize_checkpoint_bytes<'de, D>(deserializer: D) -> Result<Vec<u8>, D::Error>
where
    D: Deserializer<'de>,
{
    deserialize_bounded_bytes(deserializer, MAX_CHECKPOINT_BYTES)
}

#[derive(Debug, Clone)]
struct DecodedWeightTensor {
    path: String,
    dims: Vec<usize>,
    values: Vec<f64>,
}

struct WeightBlobCollector {
    path_stack: Vec<String>,
    tensors: Vec<DecodedWeightTensor>,
    failed: bool,
}

impl WeightBlobCollector {
    fn new() -> Self {
        Self {
            path_stack: Vec::new(),
            tensors: Vec::new(),
            failed: false,
        }
    }

    fn current_path(&self) -> String {
        self.path_stack.join(".")
    }
}

impl<B: Backend> ModuleVisitor<B> for WeightBlobCollector {
    fn enter_module(&mut self, name: &str, _container_type: &str) {
        self.path_stack.push(name.to_owned());
    }

    fn exit_module(&mut self, _name: &str, _container_type: &str) {
        self.path_stack.pop();
    }

    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<B, D>>) {
        if self.failed {
            return;
        }
        if D == 0 || D > 2 {
            self.failed = true;
            return;
        }
        let tensor = param.val();
        let dims = tensor.dims().to_vec();
        let Ok(values) = read_tensor_f64(&tensor) else {
            self.failed = true;
            return;
        };
        let expected_len = dims.iter().try_fold(1_usize, |acc, &d| acc.checked_mul(d));
        if expected_len != Some(values.len()) || !values.iter().all(|v| v.is_finite()) {
            self.failed = true;
            return;
        }
        let path = self.current_path();
        if path.len() > MAX_CHECKPOINT_PATH_BYTES {
            self.failed = true;
            return;
        }
        self.tensors
            .push(DecodedWeightTensor { path, dims, values });
    }

    fn visit_int<const D: usize>(&mut self, _param: &Param<Tensor<B, D, Int>>) {
        self.failed = true;
    }

    fn visit_bool<const D: usize>(&mut self, _param: &Param<Tensor<B, D, Bool>>) {
        self.failed = true;
    }
}

fn encode_weights_blob<B: Backend>(
    weights: &WorldModelWeights<B>,
) -> Result<Vec<u8>, NeuralTransitionError> {
    let mut collector = WeightBlobCollector::new();
    weights.visit(&mut collector);
    if collector.failed
        || collector.tensors.is_empty()
        || collector.tensors.len() > MAX_CHECKPOINT_TENSORS
    {
        return Err(NeuralTransitionError::InvalidModuleParameters);
    }

    let tensor_count = u32::try_from(collector.tensors.len())
        .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
    let mut blob = Vec::new();
    blob.extend_from_slice(CHECKPOINT_WEIGHTS_MAGIC);
    blob.extend_from_slice(&tensor_count.to_le_bytes());

    for t in &collector.tensors {
        let path_bytes = t.path.as_bytes();
        let path_len = u16::try_from(path_bytes.len())
            .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
        let rank = u8::try_from(t.dims.len())
            .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
        blob.extend_from_slice(&path_len.to_le_bytes());
        blob.extend_from_slice(path_bytes);
        blob.push(rank);
        for &d in &t.dims {
            let d64 =
                u64::try_from(d).map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
            blob.extend_from_slice(&d64.to_le_bytes());
        }
        for &v in &t.values {
            blob.extend_from_slice(&v.to_le_bytes());
        }
        if blob.len() > MAX_CHECKPOINT_BYTES {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
    }
    Ok(blob)
}

fn read_exact<'a>(cursor: &mut &'a [u8], len: usize) -> Result<&'a [u8], NeuralTransitionError> {
    if cursor.len() < len {
        return Err(NeuralTransitionError::InvalidModuleParameters);
    }
    let (head, tail) = cursor.split_at(len);
    *cursor = tail;
    Ok(head)
}

fn decode_weights_blob(blob: &[u8]) -> Result<Vec<DecodedWeightTensor>, NeuralTransitionError> {
    if blob.is_empty() || blob.len() > MAX_CHECKPOINT_BYTES {
        return Err(NeuralTransitionError::InvalidModuleParameters);
    }
    let mut cursor = blob;
    let magic = read_exact(&mut cursor, CHECKPOINT_WEIGHTS_MAGIC.len())?;
    if magic != CHECKPOINT_WEIGHTS_MAGIC {
        return Err(NeuralTransitionError::InvalidModuleParameters);
    }
    let count_bytes: [u8; 4] = read_exact(&mut cursor, 4)?
        .try_into()
        .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
    let tensor_count = u32::from_le_bytes(count_bytes) as usize;
    if tensor_count == 0 || tensor_count > MAX_CHECKPOINT_TENSORS {
        return Err(NeuralTransitionError::InvalidModuleParameters);
    }

    let mut tensors = Vec::with_capacity(tensor_count.min(256));
    for _ in 0..tensor_count {
        let path_len_bytes: [u8; 2] = read_exact(&mut cursor, 2)?
            .try_into()
            .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
        let path_len = usize::from(u16::from_le_bytes(path_len_bytes));
        if path_len > MAX_CHECKPOINT_PATH_BYTES {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
        let path_bytes = read_exact(&mut cursor, path_len)?;
        let path = std::str::from_utf8(path_bytes)
            .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?
            .to_owned();

        let rank = usize::from(read_exact(&mut cursor, 1)?[0]);
        if rank != 1 && rank != 2 {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
        let mut dims = Vec::with_capacity(rank);
        let mut elem_count = 1_usize;
        for _ in 0..rank {
            let dim_bytes: [u8; 8] = read_exact(&mut cursor, 8)?
                .try_into()
                .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
            let dim = usize::try_from(u64::from_le_bytes(dim_bytes))
                .map_err(|_| NeuralTransitionError::InvalidModuleParameters)?;
            if dim == 0 {
                return Err(NeuralTransitionError::InvalidModuleParameters);
            }
            elem_count = elem_count
                .checked_mul(dim)
                .ok_or(NeuralTransitionError::InvalidModuleParameters)?;
            dims.push(dim);
        }

        let value_bytes_len = elem_count
            .checked_mul(8)
            .ok_or(NeuralTransitionError::InvalidModuleParameters)?;
        let value_bytes = read_exact(&mut cursor, value_bytes_len)?;
        let (chunks, rem) = value_bytes.as_chunks::<8>();
        if !rem.is_empty() {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
        let mut values = Vec::with_capacity(elem_count);
        for &arr in chunks {
            let val = f64::from_le_bytes(arr);
            if !val.is_finite() {
                return Err(NeuralTransitionError::InvalidModuleParameters);
            }
            values.push(val);
        }

        tensors.push(DecodedWeightTensor { path, dims, values });
    }

    if !cursor.is_empty() {
        return Err(NeuralTransitionError::InvalidModuleParameters);
    }
    Ok(tensors)
}

struct WeightBlobLoader<'a, B: Backend> {
    path_stack: Vec<String>,
    tensors: Vec<DecodedWeightTensor>,
    cursor: usize,
    device: &'a B::Device,
    failed: bool,
}

impl<'a, B: Backend> WeightBlobLoader<'a, B> {
    fn new(tensors: Vec<DecodedWeightTensor>, device: &'a B::Device) -> Self {
        Self {
            path_stack: Vec::new(),
            tensors,
            cursor: 0,
            device,
            failed: false,
        }
    }

    fn current_path(&self) -> String {
        self.path_stack.join(".")
    }
}

impl<B: Backend> ModuleMapper<B> for WeightBlobLoader<'_, B> {
    fn enter_module(&mut self, name: &str, _container_type: &str) {
        self.path_stack.push(name.to_owned());
    }

    fn exit_module(&mut self, _name: &str, _container_type: &str) {
        self.path_stack.pop();
    }

    fn map_float<const D: usize>(&mut self, param: Param<Tensor<B, D>>) -> Param<Tensor<B, D>> {
        if self.failed {
            return param;
        }
        let Some(expected) = self.tensors.get(self.cursor) else {
            self.failed = true;
            return param;
        };
        self.cursor += 1;

        let (id, tensor, mapper) = param.consume();
        let dims = tensor.dims();
        let dtype = tensor.dtype();
        let require_grad = tensor.is_require_grad();
        if expected.path != self.current_path() || expected.dims.as_slice() != dims.as_slice() {
            self.failed = true;
            return Param::from_mapped_value(id, tensor, mapper);
        }
        let mut loaded = Tensor::<B, D>::from_data(
            TensorData::new(expected.values.clone(), dims),
            (self.device, dtype),
        );
        // Verify destination-dtype finiteness after narrowing (e.g. f64::MAX -> f32::INFINITY).
        let Ok(cast_back) = read_tensor_f64(&loaded) else {
            self.failed = true;
            return Param::from_mapped_value(id, tensor, mapper);
        };
        if cast_back.len() != expected.values.len() || !cast_back.iter().all(|v| v.is_finite()) {
            self.failed = true;
            return Param::from_mapped_value(id, tensor, mapper);
        }
        if require_grad {
            loaded = loaded.require_grad();
        }
        Param::from_mapped_value(id, loaded, mapper)
    }

    fn map_int<const D: usize>(
        &mut self,
        param: Param<Tensor<B, D, Int>>,
    ) -> Param<Tensor<B, D, Int>> {
        self.failed = true;
        param
    }

    fn map_bool<const D: usize>(
        &mut self,
        param: Param<Tensor<B, D, Bool>>,
    ) -> Param<Tensor<B, D, Bool>> {
        self.failed = true;
        param
    }
}

const fn encode_activation_tag(act: ActivationKind) -> u8 {
    match act {
        ActivationKind::Gelu => 1,
        ActivationKind::Silu => 2,
        ActivationKind::Relu => 3,
    }
}

fn compute_checkpoint_digest(
    config: &FundamentalWorldModelConfig,
    trained_through: Option<KnowledgeTime>,
    weights_blob: &[u8],
) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(CHECKPOINT_DIGEST_DOMAIN);

    let enc = config.encoder();
    hasher.update((enc.head_dim() as u64).to_le_bytes());
    hasher.update((enc.latent_dim() as u64).to_le_bytes());
    hasher.update((enc.fusion_depth() as u64).to_le_bytes());
    hasher.update([encode_activation_tag(enc.activation())]);
    for enabled in enc.head_mask().as_array() {
        hasher.update([u8::from(enabled)]);
    }
    match enc.peer_attention() {
        None => hasher.update([0_u8]),
        Some(attn) => {
            // Tag 1 preserves bit-for-bit digest compatibility for legacy
            // checkpoints; tag 2 binds opt-in archetype-isolated peer attention.
            let tag = if attn.isolate_by_archetype() {
                2_u8
            } else {
                1_u8
            };
            hasher.update([tag]);
            hasher.update((attn.num_heads() as u64).to_le_bytes());
        }
    }

    let dec = config.decoder();
    hasher.update((dec.latent_dim() as u64).to_le_bytes());
    hasher.update((dec.hidden_dim() as u64).to_le_bytes());
    hasher.update((dec.depth() as u64).to_le_bytes());
    hasher.update([encode_activation_tag(dec.activation())]);
    for (lo, hi) in dec.driver_bounds().as_array() {
        hasher.update(lo.to_bits().to_le_bytes());
        hasher.update(hi.to_bits().to_le_bytes());
    }
    hasher.update(dec.min_logit_scale().to_bits().to_le_bytes());
    hasher.update(dec.max_logit_scale().to_bits().to_le_bytes());

    match trained_through {
        None => hasher.update([0_u8]),
        Some(kt) => {
            hasher.update([1_u8]);
            let s = kt.to_string();
            hasher.update((s.len() as u64).to_le_bytes());
            hasher.update(s.as_bytes());
        }
    }

    hasher.update((weights_blob.len() as u64).to_le_bytes());
    hasher.update(weights_blob);

    hasher.finalize().into()
}

/// Atomic, backend-independent, integrity-bound, serde-persistable checkpoint
/// pairing a validated [`FundamentalWorldModelConfig`], optional
/// `trained_through` knowledge-time cutoff, finite double-precision parameter
/// bytes, and a domain-separated SHA-256 integrity digest binding all three.
///
/// The integrity digest detects accidental corruption, cutoff/config drift, or
/// cross-fold weight substitution across serialized boundaries (it is an
/// integrity check rather than a keyed cryptographic signature against an
/// adversary who also recomputes the digest).
///
/// Deserialization bounds `weights_blob` to [`MAX_CHECKPOINT_BYTES`] inside
/// sequence and byte-slice visitors, then verifies both the SHA-256 digest and
/// the binary tensor framing before returning a valid checkpoint. Because
/// generic format deserializers such as `serde_json::from_reader` may buffer
/// arbitrary strings, object keys, or whitespace before invoking field
/// visitors, untrusted streams should always enter through
/// [`Self::from_bounded_reader`].
#[derive(Clone, PartialEq, Serialize)]
pub struct WorldModelCheckpoint {
    config: FundamentalWorldModelConfig,
    trained_through: Option<KnowledgeTime>,
    #[serde(serialize_with = "serialize_checkpoint_bytes")]
    weights_blob: Vec<u8>,
    integrity_sha256: [u8; 32],
}

impl<'de> Deserialize<'de> for WorldModelCheckpoint {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawCheckpoint {
            config: FundamentalWorldModelConfig,
            trained_through: Option<KnowledgeTime>,
            #[serde(deserialize_with = "deserialize_checkpoint_bytes")]
            weights_blob: Vec<u8>,
            integrity_sha256: [u8; 32],
        }
        let raw = RawCheckpoint::deserialize(deserializer)?;
        let expected_digest =
            compute_checkpoint_digest(&raw.config, raw.trained_through, &raw.weights_blob);
        if raw.integrity_sha256 != expected_digest {
            return Err(D::Error::custom(
                "checkpoint integrity_sha256 does not match config, trained_through, and weights_blob",
            ));
        }
        decode_weights_blob(&raw.weights_blob).map_err(|_| {
            D::Error::custom("checkpoint weights_blob failed structural or finiteness validation")
        })?;
        Ok(Self {
            config: raw.config,
            trained_through: raw.trained_through,
            weights_blob: raw.weights_blob,
            integrity_sha256: raw.integrity_sha256,
        })
    }
}

impl std::fmt::Debug for WorldModelCheckpoint {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorldModelCheckpoint")
            .field("config", &self.config)
            .field("trained_through", &self.trained_through)
            .field("weights_byte_len", &self.weights_blob.len())
            .field("integrity_sha256", &self.integrity_sha256)
            .finish()
    }
}

/// Why [`WorldModelCheckpoint::from_bounded_reader`] failed.
#[derive(Debug, thiserror::Error)]
pub enum CheckpointReadError<E> {
    #[error("checkpoint input exceeds the configured limit of {limit} bytes")]
    InputTooLarge { limit: usize },
    #[error("failed to read checkpoint input: {0}")]
    Io(#[from] std::io::Error),
    #[error("failed to decode checkpoint: {0}")]
    Decode(E),
}

impl WorldModelCheckpoint {
    /// Read a bounded checkpoint payload of at most `max_input_bytes` from
    /// `reader` (consuming up to `max_input_bytes + 1` bytes to detect
    /// oversized streams) and decode it into a [`WorldModelCheckpoint`] via
    /// `decode`, rejecting oversized streams before any deserializer (such as
    /// `serde_json`) can buffer unbounded string, key, or whitespace payloads.
    ///
    /// Callers sharing one underlying `Read` stream across multiple framed
    /// messages should frame message lengths externally because oversized
    /// detection may consume one probe byte past `max_input_bytes`.
    ///
    /// # Errors
    /// Returns [`CheckpointReadError::InputTooLarge`] when `max_input_bytes`
    /// is zero or `reader` yields more than `max_input_bytes` bytes,
    /// [`CheckpointReadError::Io`] on underlying read errors, or
    /// [`CheckpointReadError::Decode`] when `decode` rejects the bounded slice.
    pub fn from_bounded_reader<R, F, E>(
        mut reader: R,
        max_input_bytes: usize,
        decode: F,
    ) -> Result<Self, CheckpointReadError<E>>
    where
        R: std::io::Read,
        F: FnOnce(&[u8]) -> Result<Self, E>,
    {
        if max_input_bytes == 0 {
            return Err(CheckpointReadError::InputTooLarge { limit: 0 });
        }
        let mut buf = Vec::with_capacity(max_input_bytes.min(BOUNDED_BYTES_INITIAL_CAP));
        let mut chunk = [0_u8; 8 * 1024];
        loop {
            let remaining_plus_one = (max_input_bytes - buf.len()).saturating_add(1);
            let to_read = chunk.len().min(remaining_plus_one);
            let n = reader.read(&mut chunk[..to_read])?;
            if n == 0 {
                break;
            }
            if buf.len().saturating_add(n) > max_input_bytes {
                return Err(CheckpointReadError::InputTooLarge {
                    limit: max_input_bytes,
                });
            }
            buf.extend_from_slice(&chunk[..n]);
        }
        decode(&buf).map_err(CheckpointReadError::Decode)
    }

    #[must_use]
    pub const fn config(&self) -> FundamentalWorldModelConfig {
        self.config
    }

    #[must_use]
    pub const fn trained_through(&self) -> Option<KnowledgeTime> {
        self.trained_through
    }

    /// Serialized weight payload size in bytes.
    #[must_use]
    pub fn weights_byte_len(&self) -> usize {
        self.weights_blob.len()
    }

    /// Domain-separated SHA-256 digest binding `config`, `trained_through`,
    /// and the serialized parameter payload.
    #[must_use]
    pub const fn integrity_sha256(&self) -> [u8; 32] {
        self.integrity_sha256
    }

    /// Atomically restore a validated [`FundamentalWorldModel`] on `device`
    /// with its exact configuration and `trained_through` temporal provenance.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError`] if the integrity digest mismatches,
    /// binary tensor framing or finiteness fails, parameter paths or shapes
    /// disagree with `self.config`, or
    /// [`FundamentalWorldModel::validate_compatibility`] fails.
    pub fn restore<B: Backend>(
        &self,
        device: &B::Device,
    ) -> Result<FundamentalWorldModel<B>, NeuralTransitionError> {
        let expected_digest =
            compute_checkpoint_digest(&self.config, self.trained_through, &self.weights_blob);
        if self.integrity_sha256 != expected_digest {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
        let tensors = decode_weights_blob(&self.weights_blob)?;
        let expected_count = tensors.len();
        let base = self.config.init::<B>(0, 0, device);
        let mut loader = WeightBlobLoader::new(tensors, device);
        let weights = base.weights.map(&mut loader);
        if loader.failed || loader.cursor != expected_count {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
        let model = FundamentalWorldModel {
            weights,
            config: self.config,
            trained_through: self.trained_through,
        };
        model.validate_compatibility()?;
        Ok(model)
    }
}

/// Supervised loss objective optimized by [`WalkForwardTrainer`].
///
/// During optimization, realized targets are clipped to the decoder's active
/// [`crate::DriverBounds`] (and interior-clamped for [`Self::GaussianNll`]) so
/// every gradient remains finite inside the decoder's configured support.
/// Out-of-sample [`EvaluationDiagnostics`] always measure point errors
/// (`rmse`, `mae`), interval coverages (`coverage_80`, `coverage_90`), and
/// `out_of_support_count` against the **raw unclamped** realized observations.
///
/// Only [`Self::GaussianNll`] calibrates both the decoder's location head
/// (`loc_head`) and heteroscedastic dispersion head (`log_scale_head`).
/// [`Self::Huber`] and [`Self::Mse`] optimize point forecasts on
/// `median_drivers()` and leave `log_scale_head` untrained.
#[derive(Debug, Clone, Copy, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TrainingObjective {
    /// Masked heteroscedastic Gaussian negative log-likelihood in logit space.
    GaussianNll,
    /// Masked Huber loss on span-normalized median driver errors (`delta > 0`).
    Huber { delta: f32 },
    /// Masked mean squared error on span-normalized median driver errors.
    Mse,
}

impl<'de> Deserialize<'de> for TrainingObjective {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
        enum RawObjective {
            GaussianNll {},
            Huber { delta: f32 },
            Mse {},
        }
        let objective = match RawObjective::deserialize(deserializer)? {
            RawObjective::GaussianNll {} => Self::GaussianNll,
            RawObjective::Huber { delta } => Self::Huber { delta },
            RawObjective::Mse {} => Self::Mse,
        };
        objective.validate().map_err(D::Error::custom)?;
        Ok(objective)
    }
}

impl TrainingObjective {
    /// Validate objective-specific hyperparameters.
    ///
    /// # Errors
    /// Returns [`InvalidTrainingConfig::InvalidHuberDelta`] if `Huber { delta }`
    /// is non-finite or non-positive.
    pub const fn validate(self) -> Result<(), InvalidTrainingConfig> {
        if let Self::Huber { delta } = self
            && (!delta.is_finite() || delta <= 0.0)
        {
            return Err(InvalidTrainingConfig::InvalidHuberDelta);
        }
        Ok(())
    }
}

/// Named-field specification for [`WalkForwardTrainingConfig`].
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WalkForwardTrainingSpec {
    pub epochs: usize,
    pub learning_rate: f64,
    pub weight_decay: f32,
    pub grad_clip_norm: Option<f32>,
    pub objective: TrainingObjective,
    pub encoder_seed: u64,
    pub decoder_seed: u64,
}

/// Explicit caller-supplied optimization hyperparameters for walk-forward
/// training. No defaults are embedded.
#[derive(Debug, Clone, Copy, PartialEq, Serialize)]
pub struct WalkForwardTrainingConfig {
    epochs: usize,
    learning_rate: f64,
    weight_decay: f32,
    grad_clip_norm: Option<f32>,
    objective: TrainingObjective,
    encoder_seed: u64,
    decoder_seed: u64,
}

impl<'de> Deserialize<'de> for WalkForwardTrainingConfig {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = WalkForwardTrainingSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

impl WalkForwardTrainingConfig {
    /// Validate explicit walk-forward training hyperparameters.
    ///
    /// # Errors
    /// Returns [`InvalidTrainingConfig`] if epochs, learning rate, weight
    /// decay, gradient clip norm, or objective parameters are invalid.
    pub fn try_new(spec: WalkForwardTrainingSpec) -> Result<Self, InvalidTrainingConfig> {
        if spec.epochs == 0 || spec.epochs > MAX_TRAINING_EPOCHS {
            return Err(InvalidTrainingConfig::InvalidEpochs {
                limit: MAX_TRAINING_EPOCHS,
            });
        }
        if !spec.learning_rate.is_finite() || spec.learning_rate <= 0.0 || spec.learning_rate > 1.0
        {
            return Err(InvalidTrainingConfig::InvalidLearningRate);
        }
        if !spec.weight_decay.is_finite() || !(0.0..=1.0).contains(&spec.weight_decay) {
            return Err(InvalidTrainingConfig::InvalidWeightDecay);
        }
        if let Some(norm) = spec.grad_clip_norm
            && (!norm.is_finite() || norm <= 0.0)
        {
            return Err(InvalidTrainingConfig::InvalidGradClipNorm);
        }
        spec.objective.validate()?;
        Ok(Self {
            epochs: spec.epochs,
            learning_rate: spec.learning_rate,
            weight_decay: spec.weight_decay,
            grad_clip_norm: spec.grad_clip_norm,
            objective: spec.objective,
            encoder_seed: spec.encoder_seed,
            decoder_seed: spec.decoder_seed,
        })
    }

    #[must_use]
    pub const fn epochs(self) -> usize {
        self.epochs
    }

    #[must_use]
    pub const fn learning_rate(self) -> f64 {
        self.learning_rate
    }

    #[must_use]
    pub const fn weight_decay(self) -> f32 {
        self.weight_decay
    }

    #[must_use]
    pub const fn grad_clip_norm(self) -> Option<f32> {
        self.grad_clip_norm
    }

    #[must_use]
    pub const fn objective(self) -> TrainingObjective {
        self.objective
    }

    #[must_use]
    pub const fn encoder_seed(self) -> u64 {
        self.encoder_seed
    }

    #[must_use]
    pub const fn decoder_seed(self) -> u64 {
        self.decoder_seed
    }
}

/// Why a [`WalkForwardTrainingConfig`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidTrainingConfig {
    #[error("epochs must lie in 1..={limit}")]
    InvalidEpochs { limit: usize },
    #[error("learning_rate must be finite and lie in (0.0, 1.0]")]
    InvalidLearningRate,
    #[error("weight_decay must be finite and lie in [0.0, 1.0]")]
    InvalidWeightDecay,
    #[error("grad_clip_norm must be finite and strictly positive when provided")]
    InvalidGradClipNorm,
    #[error("Huber loss delta must be finite and strictly positive")]
    InvalidHuberDelta,
}

/// One causally validated annual transition step within a
/// [`CausalTransitionExample`].
#[derive(Debug, Clone, PartialEq)]
pub struct CausalTransitionStep {
    outcome_cutoff: KnowledgeTime,
    outcome_period: EconomicPeriod,
    state_features: [f32; STATE_FEATURE_DIM],
    target_drivers: [f32; FREE_DRIVER_COUNT],
    target_mask: [bool; FREE_DRIVER_COUNT],
    observed_driver_count: usize,
}

impl CausalTransitionStep {
    #[must_use]
    pub const fn outcome_cutoff(&self) -> KnowledgeTime {
        self.outcome_cutoff
    }

    #[must_use]
    pub const fn outcome_period(&self) -> EconomicPeriod {
        self.outcome_period
    }

    #[must_use]
    pub const fn state_features(&self) -> &[f32; STATE_FEATURE_DIM] {
        &self.state_features
    }

    #[must_use]
    pub const fn target_drivers(&self) -> &[f32; FREE_DRIVER_COUNT] {
        &self.target_drivers
    }

    #[must_use]
    pub const fn target_mask(&self) -> &[bool; FREE_DRIVER_COUNT] {
        &self.target_mask
    }

    #[must_use]
    pub const fn observed_driver_count(&self) -> usize {
        self.observed_driver_count
    }
}

/// One causally validated supervised transition example pairing a firm's
/// cutoff-anchored input state with `1..=MAX_SEQUENCE_HORIZON` contiguous
/// realized annual transitions.
///
/// For multi-step sequences (`horizon() > 1`), step `k >= 1` derives its
/// opening balance-sheet ratios, trailing operating margin, and trailing
/// revenue growth from the realized point-in-time accounting state observed in
/// `outcome_panels[k - 1]`, giving all eight autoregressive state features
/// genuine training gradients without peeking ahead. Missing target drivers are
/// explicitly masked out (`target_mask[i] == false`) rather than fabricated as
/// zero.
#[derive(Debug, Clone, PartialEq)]
pub struct CausalTransitionExample {
    input_state: LatentIntrinsicState,
    input_cutoff: KnowledgeTime,
    steps: Box<[CausalTransitionStep]>,
    total_observed_drivers: usize,
}

impl CausalTransitionExample {
    /// Extract a single-step (`horizon == 1`) supervised transition example
    /// from an input `LatentIntrinsicState`, its hydrated opening anchor, and
    /// one strictly later `outcome_panel`.
    ///
    /// # Errors
    /// Returns [`TrainingExampleError`] if identity, cutoff, profile, currency,
    /// baseline alignment, contiguity, or provenance checks fail.
    pub fn extract_from_panels(
        input_state: LatentIntrinsicState,
        input_anchor: &HydratedFirmAnchor,
        outcome_panel: &NormalizedPanel,
    ) -> Result<Self, TrainingExampleError> {
        Self::extract_sequence_from_panels(input_state, input_anchor, &[outcome_panel])
    }

    /// Extract a single-step (`horizon == 1`) supervised transition example
    /// while enforcing a bitemporal [`FirmArchetypeRegistry`] guard at both the
    /// opening anchor and outcome period.
    ///
    /// # Errors
    /// Returns [`TrainingExampleError`] if archetype, identity, cutoff,
    /// profile, currency, baseline alignment, contiguity, or provenance checks
    /// fail.
    pub fn extract_from_panels_guarded(
        input_state: LatentIntrinsicState,
        input_anchor: &HydratedFirmAnchor,
        outcome_panel: &NormalizedPanel,
        archetypes: &FirmArchetypeRegistry,
        unknown_policy: UnknownArchetypePolicy,
    ) -> Result<Self, TrainingExampleError> {
        Self::extract_sequence_from_panels_guarded(
            input_state,
            input_anchor,
            &[outcome_panel],
            archetypes,
            unknown_policy,
        )
    }

    /// Extract a `1..=MAX_SEQUENCE_HORIZON` multi-step contiguous annual
    /// supervised sequence while enforcing a bitemporal [`FirmArchetypeRegistry`]
    /// guard at the opening anchor and every outcome step before deriving
    /// industrial targets or intermediate [`FirmFundamentalState`] values.
    ///
    /// # Errors
    /// Returns [`TrainingExampleError`] if any opening or outcome period
    /// resolves to a non-industrial archetype (or an unknown archetype under
    /// [`UnknownArchetypePolicy::Reject`]), or any sequence invariant fails.
    pub fn extract_sequence_from_panels_guarded(
        input_state: LatentIntrinsicState,
        input_anchor: &HydratedFirmAnchor,
        outcome_panels: &[&NormalizedPanel],
        archetypes: &FirmArchetypeRegistry,
        unknown_policy: UnknownArchetypePolicy,
    ) -> Result<Self, TrainingExampleError> {
        Self::extract_sequence_from_panels_inner(
            input_state,
            input_anchor,
            outcome_panels,
            Some((archetypes, unknown_policy)),
        )
    }

    /// Extract a `1..=MAX_SEQUENCE_HORIZON` multi-step contiguous annual
    /// supervised sequence from strictly advancing point-in-time outcome
    /// panels.
    ///
    /// Each step `k` uses only realized annual flows and ending stocks that
    /// became known strictly after the preceding panel's cutoff and on or after
    /// the period end date. Intermediate states between steps require complete
    /// annual ending balance sheets and realized positive revenue + operating
    /// income (never fabricating zeros). Multi-sector callers should use
    /// [`Self::extract_sequence_from_panels_guarded`].
    ///
    /// # Errors
    /// Returns [`TrainingExampleError`] if `outcome_panels` is empty or exceeds
    /// [`MAX_SEQUENCE_HORIZON`], cutoffs fail to advance, any intermediate
    /// balance sheet or operating baseline is incomplete, or causal/provenance
    /// checks fail.
    pub fn extract_sequence_from_panels(
        input_state: LatentIntrinsicState,
        input_anchor: &HydratedFirmAnchor,
        outcome_panels: &[&NormalizedPanel],
    ) -> Result<Self, TrainingExampleError> {
        Self::extract_sequence_from_panels_inner(input_state, input_anchor, outcome_panels, None)
    }

    #[allow(clippy::too_many_lines)]
    fn extract_sequence_from_panels_inner(
        input_state: LatentIntrinsicState,
        input_anchor: &HydratedFirmAnchor,
        outcome_panels: &[&NormalizedPanel],
        archetype_guard: Option<(&FirmArchetypeRegistry, UnknownArchetypePolicy)>,
    ) -> Result<Self, TrainingExampleError> {
        if outcome_panels.is_empty() || outcome_panels.len() > MAX_SEQUENCE_HORIZON {
            return Err(TrainingExampleError::InvalidSequenceHorizon {
                max: MAX_SEQUENCE_HORIZON,
            });
        }

        let input_cutoff = input_state.cutoff();
        if input_state.firm() != input_anchor.state().firm() {
            return Err(TrainingExampleError::FirmMismatch);
        }
        if input_anchor.cutoff() != input_cutoff {
            return Err(TrainingExampleError::InputCutoffMismatch {
                state_cutoff: input_cutoff,
                anchor_cutoff: input_anchor.cutoff(),
            });
        }
        if input_anchor.profile_id() != input_state.profile_id() {
            return Err(TrainingExampleError::ProfileMismatch);
        }
        if input_anchor.state().currency() != input_state.currency() {
            return Err(TrainingExampleError::CurrencyMismatch {
                expected: input_state.currency(),
                actual: input_anchor.state().currency(),
            });
        }

        let (Some(mut baseline_period), Some(mut prev_rev), Some(initial_operating_margin)) = (
            input_anchor.latest_annual_period(),
            input_anchor.latest_revenue(),
            input_anchor.latest_operating_margin(),
        ) else {
            return Err(TrainingExampleError::MissingOperatingBaseline);
        };
        if input_anchor.state().as_of() != baseline_period.end() {
            return Err(TrainingExampleError::MisalignedBaselineStockDate {
                stock_as_of: input_anchor.state().as_of(),
                baseline_period_end: baseline_period.end(),
            });
        }
        if initial_operating_margin < Decimal::from(-5) || initial_operating_margin > Decimal::ONE {
            return Err(TrainingExampleError::InvalidInitialOperatingMargin);
        }

        let mut current_state = input_anchor.state().clone();
        let mut current_features =
            extract_state_features(&current_state, &[], prev_rev, initial_operating_margin)
                .map_err(|_| TrainingExampleError::NonFiniteFeature)?;
        let mut prev_cutoff = input_cutoff;
        let expected_currency = input_state.currency();
        let firm = input_state.firm().clone();
        if let Some((registry, unknown_policy)) = archetype_guard {
            enforce_training_archetype(
                registry,
                &firm,
                current_state.as_of(),
                input_cutoff,
                unknown_policy,
            )?;
        }

        let mut steps = Vec::with_capacity(outcome_panels.len());
        let mut total_observed_drivers = 0_usize;

        for (step_idx, &outcome_panel) in outcome_panels.iter().enumerate() {
            let outcome_cutoff = outcome_panel.as_of();
            if outcome_cutoff <= prev_cutoff {
                return Err(TrainingExampleError::NonAdvancingOutcomeCutoff {
                    input_cutoff: prev_cutoff,
                    outcome_cutoff,
                });
            }

            let (outcome_period, flows, end_stocks) = extract_next_annual_outcome(
                outcome_panel,
                &firm,
                expected_currency,
                prev_cutoff,
                baseline_period,
            )?;
            if let Some((registry, unknown_policy)) = archetype_guard {
                enforce_training_archetype(
                    registry,
                    &firm,
                    outcome_period.end(),
                    outcome_cutoff,
                    unknown_policy,
                )?;
            }

            let (target_drivers, target_mask, observed_driver_count) =
                compute_realized_drivers(&current_state, prev_rev, &flows, end_stocks.as_ref())?;
            if observed_driver_count == 0 {
                return Err(TrainingExampleError::NoObservedTargets);
            }

            steps.push(CausalTransitionStep {
                outcome_cutoff,
                outcome_period,
                state_features: current_features,
                target_drivers,
                target_mask,
                observed_driver_count,
            });
            total_observed_drivers += observed_driver_count;

            if step_idx + 1 < outcome_panels.len() {
                let Some(stocks) = end_stocks.as_ref() else {
                    return Err(TrainingExampleError::IncompleteIntermediateState);
                };
                let next_state = hydrate_intermediate_state(
                    &firm,
                    outcome_period.end(),
                    outcome_cutoff,
                    current_state.basis(),
                    current_state.outstanding_shares(),
                    stocks,
                )?;
                let Some(next_rev_money) = flows
                    .get(&CanonicalFundamentalMetric::Revenue)
                    .copied()
                    .and_then(|m| NonNegativeMoney::try_from(m).ok())
                else {
                    return Err(TrainingExampleError::IncompleteIntermediateState);
                };
                if next_rev_money.amount() <= Decimal::ZERO {
                    return Err(TrainingExampleError::IncompleteIntermediateState);
                }
                let Some(next_ebit) = resolve_operating_income(&flows) else {
                    return Err(TrainingExampleError::IncompleteIntermediateState);
                };
                let next_margin_dec = next_ebit
                    .amount()
                    .checked_div(next_rev_money.amount())
                    .ok_or(TrainingExampleError::NonFiniteFeature)?;
                if next_margin_dec < Decimal::from(-5) || next_margin_dec > Decimal::ONE {
                    return Err(TrainingExampleError::InvalidInitialOperatingMargin);
                }

                let rev_f64 = decimal_to_f64(next_rev_money.amount());
                let prev_rev_f64 = decimal_to_f64(prev_rev.amount());
                let trailing_margin = decimal_to_f64(next_ebit.amount()) / rev_f64;
                let trailing_growth = if prev_rev_f64 > 0.0 {
                    (rev_f64 - prev_rev_f64) / prev_rev_f64
                } else {
                    0.0
                };
                if !trailing_margin.is_finite() || !trailing_growth.is_finite() {
                    return Err(TrainingExampleError::NonFiniteFeature);
                }
                current_features = extract_state_features_from_trailing(
                    &next_state,
                    trailing_margin,
                    trailing_growth,
                )
                .map_err(|_| TrainingExampleError::NonFiniteFeature)?;
                current_state = next_state;
                prev_rev = next_rev_money;
                baseline_period = outcome_period;
                prev_cutoff = outcome_cutoff;
            }
        }

        Ok(Self {
            input_state,
            input_cutoff,
            steps: steps.into_boxed_slice(),
            total_observed_drivers,
        })
    }

    #[must_use]
    pub const fn input_state(&self) -> &LatentIntrinsicState {
        &self.input_state
    }

    #[must_use]
    pub const fn input_cutoff(&self) -> KnowledgeTime {
        self.input_cutoff
    }

    /// All contiguous realized transition steps in chronological order.
    #[must_use]
    pub fn steps(&self) -> &[CausalTransitionStep] {
        &self.steps
    }

    /// Number of contiguous annual transition steps (`1..=MAX_SEQUENCE_HORIZON`).
    #[must_use]
    pub fn horizon(&self) -> usize {
        self.steps.len()
    }

    /// Final step's outcome cutoff (bounding every step in this sequence).
    #[must_use]
    pub const fn outcome_cutoff(&self) -> KnowledgeTime {
        self.steps[self.steps.len() - 1].outcome_cutoff
    }

    /// Final step's realized annual economic period.
    #[must_use]
    pub const fn outcome_period(&self) -> EconomicPeriod {
        self.steps[self.steps.len() - 1].outcome_period
    }

    /// Opening (step 0) autoregressive state features.
    #[must_use]
    pub fn state_features(&self) -> &[f32; STATE_FEATURE_DIM] {
        &self.steps[0].state_features
    }

    /// First step's realized raw target drivers.
    #[must_use]
    pub fn target_drivers(&self) -> &[f32; FREE_DRIVER_COUNT] {
        &self.steps[0].target_drivers
    }

    /// First step's observed-target mask.
    #[must_use]
    pub fn target_mask(&self) -> &[bool; FREE_DRIVER_COUNT] {
        &self.steps[0].target_mask
    }

    /// Total number of observed target driver coordinates across all steps.
    #[must_use]
    pub const fn observed_driver_count(&self) -> usize {
        self.total_observed_drivers
    }
}

/// Why a [`CausalTransitionExample`] could not be extracted from panels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum TrainingExampleError {
    #[error("sequence horizon must lie in 1..={max}")]
    InvalidSequenceHorizon { max: usize },
    #[error("input latent state firm does not match hydrated anchor firm")]
    FirmMismatch,
    #[error("input state cutoff {state_cutoff} does not match anchor cutoff {anchor_cutoff}")]
    InputCutoffMismatch {
        state_cutoff: KnowledgeTime,
        anchor_cutoff: KnowledgeTime,
    },
    #[error("input latent state normalization profile does not match hydrated anchor profile")]
    ProfileMismatch,
    #[error("currency mismatch: expected {expected}, got {actual}")]
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    #[error(
        "outcome panel cutoff {outcome_cutoff} does not strictly follow previous cutoff {input_cutoff}"
    )]
    NonAdvancingOutcomeCutoff {
        input_cutoff: KnowledgeTime,
        outcome_cutoff: KnowledgeTime,
    },
    #[error("input anchor lacks an observed annual baseline period, revenue, or operating margin")]
    MissingOperatingBaseline,
    #[error(
        "input anchor balance-sheet date {stock_as_of} does not match annual baseline end {baseline_period_end}"
    )]
    MisalignedBaselineStockDate {
        stock_as_of: CivilDate,
        baseline_period_end: CivilDate,
    },
    #[error("operating margin baseline falls outside the admitted rollout domain [-5, 1]")]
    InvalidInitialOperatingMargin,
    #[error("outcome panel contains provenance observed after its own cutoff")]
    OutcomeProvenanceLeakage,
    #[error("outcome panel contains no fresh realized annual period after the baseline period")]
    MissingOutcomePeriod,
    #[error("outcome panel contains conflicting annual periods ending on the same date")]
    AmbiguousOutcomePeriod,
    #[error(
        "next realized annual period starting {actual_start} is not contiguous with baseline end {baseline_end}"
    )]
    NonContiguousOutcomePeriod {
        baseline_end: CivilDate,
        actual_start: CivilDate,
    },
    #[error(
        "intermediate annual step lacks complete non-negative ending stocks or positive revenue/EBIT baseline"
    )]
    IncompleteIntermediateState,
    #[error("outcome period has zero observable target drivers")]
    NoObservedTargets,
    #[error("firm archetype {archetype:?} does not admit industrial supervised targets")]
    NonIndustrialArchetype { archetype: FirmAccountingArchetype },
    #[error(
        "firm lacks a cutoff-knowable accounting archetype under strict unknown-archetype policy"
    )]
    UnknownArchetype,
    #[error("extracted feature or target could not be represented as a finite scalar")]
    NonFiniteFeature,
}

fn enforce_training_archetype(
    registry: &FirmArchetypeRegistry,
    firm: &FirmId,
    as_of: CivilDate,
    cutoff: KnowledgeTime,
    unknown_policy: UnknownArchetypePolicy,
) -> Result<(), TrainingExampleError> {
    match registry.archetype_at(firm, as_of, cutoff) {
        Some(archetype) if !archetype.supports_industrial_asset_floors() => {
            Err(TrainingExampleError::NonIndustrialArchetype { archetype })
        }
        None if matches!(unknown_policy, UnknownArchetypePolicy::Reject) => {
            Err(TrainingExampleError::UnknownArchetype)
        }
        Some(_) | None => Ok(()),
    }
}

fn hydrate_intermediate_state(
    firm: &FirmId,
    as_of: CivilDate,
    known_at: KnowledgeTime,
    basis: scuro::Basis,
    outstanding_shares: scuro::OutstandingShares,
    stocks: &MetricMap,
) -> Result<FirmFundamentalState, TrainingExampleError> {
    let require_nn =
        |metric: CanonicalFundamentalMetric| -> Result<NonNegativeMoney, TrainingExampleError> {
            let value = stocks
                .get(&metric)
                .copied()
                .ok_or(TrainingExampleError::IncompleteIntermediateState)?;
            NonNegativeMoney::try_from(value)
                .map_err(|_| TrainingExampleError::IncompleteIntermediateState)
        };

    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: firm.clone(),
        as_of,
        known_at,
        basis,
        cash_assets: require_nn(CanonicalFundamentalMetric::CashAssets)?,
        receivables: require_nn(CanonicalFundamentalMetric::Receivables)?,
        inventories: require_nn(CanonicalFundamentalMetric::Inventories)?,
        other_current_assets: require_nn(CanonicalFundamentalMetric::OtherCurrentAssets)?,
        net_fixed_assets: require_nn(CanonicalFundamentalMetric::NetFixedAssets)?,
        intangible_assets: require_nn(CanonicalFundamentalMetric::IntangibleAssets)?,
        trade_and_accrued_current_liabilities: require_nn(
            CanonicalFundamentalMetric::TradeAndAccruedCurrentLiabilities,
        )?,
        short_term_debt: require_nn(CanonicalFundamentalMetric::ShortTermDebt)?,
        long_term_debt: require_nn(CanonicalFundamentalMetric::LongTermDebt)?,
        other_non_current_liabilities: require_nn(
            CanonicalFundamentalMetric::OtherNonCurrentLiabilities,
        )?,
        prior_equity_claims: require_nn(CanonicalFundamentalMetric::PriorEquityClaims)?,
        outstanding_shares,
    })
    .map_err(|_| TrainingExampleError::IncompleteIntermediateState)
}

fn extract_next_annual_outcome(
    outcome_panel: &NormalizedPanel,
    firm: &FirmId,
    expected_currency: Currency,
    input_cutoff: KnowledgeTime,
    baseline_period: EconomicPeriod,
) -> Result<(EconomicPeriod, MetricMap, Option<MetricMap>), TrainingExampleError> {
    let outcome_cutoff = outcome_panel.as_of();
    let cutoff_date = outcome_cutoff.utc_date();
    let baseline_end = baseline_period.end();
    let expected_next_start = baseline_end
        .next_day()
        .ok_or(TrainingExampleError::MissingOutcomePeriod)?;

    let mut future_annuals: BTreeMap<EndOrderedPeriod, MetricMap> = BTreeMap::new();
    let mut annual_instants: BTreeMap<CivilDate, MetricMap> = BTreeMap::new();

    let observations = outcome_panel.observations().as_slice();
    let start = observations.partition_point(|obs| obs.coordinate().firm() < firm);
    for obs in &observations[start..] {
        let coord = obs.coordinate();
        if coord.firm() != firm {
            break;
        }
        if obs
            .provenance()
            .any(|prov| prov.observed_at() > outcome_cutoff)
        {
            return Err(TrainingExampleError::OutcomeProvenanceLeakage);
        }
        if obs.value().currency() != expected_currency {
            continue;
        }
        let Some(metric) = CanonicalFundamentalMetric::from_analytical_metric_id(coord.metric())
        else {
            continue;
        };
        if !metric.is_v1() {
            continue;
        }
        if !matches_canonical_schema(obs, metric) {
            continue;
        }
        let Some(cadence) = resolve_period_cadence(obs) else {
            continue;
        };
        // Only observations that became available strictly after `input_cutoff`
        // may contribute to supervised outcome labels (never already-known data).
        let Some(effective_obs_time) = effective_observed_at(obs) else {
            continue;
        };
        if effective_obs_time <= input_cutoff {
            continue;
        }

        match (coord.economic_time(), cadence) {
            (EconomicTime::Duration { period }, VendorPeriodicity::Annual)
                if is_annual_duration(period)
                    && period.start() > baseline_end
                    && period.end() <= cutoff_date
                    && all_provenance_at_or_after(obs, period.end()) =>
            {
                if metric.requires_non_negative() && obs.value().amount() < Decimal::ZERO {
                    continue;
                }
                future_annuals
                    .entry(EndOrderedPeriod::from_period(period))
                    .or_default()
                    .insert(metric, obs.value());
            }
            // Annual outcomes strictly use annual-cadence balance-sheet instants
            // captured on or after the balance-sheet date so pre-year-end estimates
            // or quarterly instants cannot become realized annual targets.
            (EconomicTime::Instant { date }, VendorPeriodicity::Annual)
                if date > baseline_end
                    && date <= cutoff_date
                    && all_provenance_at_or_after(obs, date) =>
            {
                if metric.requires_non_negative() && obs.value().amount() < Decimal::ZERO {
                    continue;
                }
                annual_instants
                    .entry(date)
                    .or_default()
                    .insert(metric, obs.value());
            }
            (EconomicTime::Instant { .. } | EconomicTime::Duration { .. }, _) => {}
        }
    }

    let mut iter = future_annuals.into_iter();
    let Some((next_key, flows)) = iter.next() else {
        return Err(TrainingExampleError::MissingOutcomePeriod);
    };
    if iter.any(|(other_key, _)| other_key.end == next_key.end) {
        return Err(TrainingExampleError::AmbiguousOutcomePeriod);
    }

    let period = next_key.period();
    if period.start() != expected_next_start {
        return Err(TrainingExampleError::NonContiguousOutcomePeriod {
            baseline_end,
            actual_start: period.start(),
        });
    }

    let end_stocks = annual_instants.remove(&period.end());
    Ok((period, flows, end_stocks))
}

struct RealizedDriversBuilder {
    values: [f32; FREE_DRIVER_COUNT],
    mask: [bool; FREE_DRIVER_COUNT],
    observed: usize,
}

impl RealizedDriversBuilder {
    const fn new() -> Self {
        Self {
            values: [0.0; FREE_DRIVER_COUNT],
            mask: [false; FREE_DRIVER_COUNT],
            observed: 0,
        }
    }

    fn record(&mut self, idx: FreeDriverIndex, raw: f64) -> Result<(), TrainingExampleError> {
        if !raw.is_finite() {
            return Err(TrainingExampleError::NonFiniteFeature);
        }
        #[allow(clippy::cast_possible_truncation)]
        let value = raw as f32;
        if !value.is_finite() {
            return Err(TrainingExampleError::NonFiniteFeature);
        }
        self.values[idx.index()] = value;
        self.mask[idx.index()] = true;
        self.observed += 1;
        Ok(())
    }

    fn record_ratio(
        &mut self,
        idx: FreeDriverIndex,
        numerator: Decimal,
        denominator: Decimal,
    ) -> Result<(), TrainingExampleError> {
        if denominator > Decimal::ZERO {
            self.record(idx, decimal_to_f64(numerator) / decimal_to_f64(denominator))?;
        }
        Ok(())
    }
}

fn compute_realized_drivers(
    opening_state: &FirmFundamentalState,
    initial_revenue: NonNegativeMoney,
    flows: &MetricMap,
    end_stocks: Option<&MetricMap>,
) -> Result<([f32; FREE_DRIVER_COUNT], [bool; FREE_DRIVER_COUNT], usize), TrainingExampleError> {
    use CanonicalFundamentalMetric as M;

    let amount = |m: M| flows.get(&m).copied().map(Money::amount);
    let mut builder = RealizedDriversBuilder::new();

    let out_rev = amount(M::Revenue);
    let prev_rev = initial_revenue.amount();
    if let Some(rev) = out_rev
        && prev_rev > Decimal::ZERO
    {
        builder.record(
            FreeDriverIndex::RevenueGrowth,
            decimal_to_f64(rev) / decimal_to_f64(prev_rev) - 1.0,
        )?;
    }

    let out_ebit = resolve_operating_income(flows).map(Money::amount);
    if let (Some(rev), Some(ebit)) = (out_rev, out_ebit) {
        builder.record_ratio(FreeDriverIndex::OperatingMargin, ebit, rev)?;
    }

    let out_dep = amount(M::DepreciationAndAmortizationPpe);
    if let Some(dep) = out_dep {
        builder.record_ratio(
            FreeDriverIndex::DepreciationRateOnPpe,
            dep,
            opening_state.net_fixed_assets().amount(),
        )?;
    }
    if let (Some(dep), Some(capex)) = (out_dep, amount(M::CapitalExpenditures)) {
        builder.record_ratio(FreeDriverIndex::CapexToDepreciationRatio, capex, dep)?;
    }

    let in_total_debt = opening_state
        .short_term_debt()
        .amount()
        .checked_add(opening_state.long_term_debt().amount())
        .ok_or(TrainingExampleError::NonFiniteFeature)?;
    let out_interest = amount(M::FixedInterestExpense);
    if let Some(interest) = out_interest {
        builder.record_ratio(
            FreeDriverIndex::EffectiveDebtInterestRate,
            interest,
            in_total_debt,
        )?;
    }

    let out_pref_div = amount(M::PreferredDividendsPaid);
    if let Some(pref_div) = out_pref_div {
        builder.record_ratio(
            FreeDriverIndex::PreferredDividendRate,
            pref_div,
            opening_state.prior_equity_claims().amount(),
        )?;
    }

    // Derive realized pre-tax income from the exact income-statement identity
    // (pre_tax = net_income + income_tax_expense), automatically accounting for
    // fixed interest, lease-equivalent charges, and non-operating cash items.
    let out_net_income = amount(M::NetIncome);
    if let (Some(net_inc), Some(tax)) = (out_net_income, amount(M::IncomeTaxExpense)) {
        let pre_tax = net_inc
            .checked_add(tax)
            .ok_or(TrainingExampleError::NonFiniteFeature)?;
        if tax >= Decimal::ZERO {
            builder.record_ratio(FreeDriverIndex::EffectiveTaxRate, tax, pre_tax)?;
        }
    }

    // Require an explicitly observed preferred dividend (including an evidenced $0)
    // so absent preferred dividends never fabricate zero in common earnings.
    if let (Some(net_inc), Some(pref_div), Some(common_div)) =
        (out_net_income, out_pref_div, amount(M::CommonDividendsPaid))
    {
        let common_earnings = net_inc
            .checked_sub(pref_div)
            .ok_or(TrainingExampleError::NonFiniteFeature)?;
        if common_div >= Decimal::ZERO {
            builder.record_ratio(
                FreeDriverIndex::CommonDividendPayoutRatio,
                common_div,
                common_earnings,
            )?;
        }
    }

    let in_st_debt = opening_state.short_term_debt().amount();
    if let Some(end_st) = end_stocks
        .and_then(|s| s.get(&M::ShortTermDebt).copied())
        .map(Money::amount)
        && in_st_debt > Decimal::ZERO
    {
        let paydown = in_st_debt
            .checked_sub(end_st)
            .ok_or(TrainingExampleError::NonFiniteFeature)?
            .max(Decimal::ZERO);
        builder.record_ratio(
            FreeDriverIndex::ShortTermDebtPaydownFraction,
            paydown,
            in_st_debt,
        )?;
    }

    Ok((builder.values, builder.mask, builder.observed))
}

/// Causally validated training and evaluation dataset bound to one
/// [`WalkForwardFold`].
///
/// Structural guarantees enforced at construction:
/// - Every step of every training example is known on or before
///   `fold.train_cutoff()` (`outcome_cutoff <= train_cutoff`), so training
///   never peeks across the purge gap.
/// - Every evaluation example begins on or after `fold.eval_cutoff()`
///   (`input_cutoff >= eval_cutoff >= train_cutoff + purge_gap`).
/// - Within any `(input_cutoff, profile_id, currency)` cohort, firm identities
///   are strictly unique.
#[derive(Debug, Clone)]
pub struct WalkForwardFoldTrainingSet {
    fold: WalkForwardFold,
    train_examples: Box<[CausalTransitionExample]>,
    eval_examples: Box<[CausalTransitionExample]>,
}

impl WalkForwardFoldTrainingSet {
    /// Validate and bind training and evaluation examples to `fold`.
    ///
    /// # Errors
    /// Returns [`WalkForwardTrainingError`] if either split is empty or exceeds
    /// [`MAX_TRAINING_EXAMPLES`], any training example step peeks past
    /// `fold.train_cutoff()`, any evaluation example precedes
    /// `fold.eval_cutoff()`, or a cohort contains duplicate firms.
    pub fn try_new(
        fold: WalkForwardFold,
        train_examples: Vec<CausalTransitionExample>,
        eval_examples: Vec<CausalTransitionExample>,
    ) -> Result<Self, WalkForwardTrainingError> {
        if train_examples.is_empty() {
            return Err(WalkForwardTrainingError::EmptyTrainSplit);
        }
        if eval_examples.is_empty() {
            return Err(WalkForwardTrainingError::EmptyEvalSplit);
        }
        if train_examples.len() > MAX_TRAINING_EXAMPLES
            || eval_examples.len() > MAX_TRAINING_EXAMPLES
        {
            return Err(WalkForwardTrainingError::TooManyExamples {
                limit: MAX_TRAINING_EXAMPLES,
            });
        }

        let train_cutoff = fold.train_cutoff();
        let train_cutoff_date = train_cutoff.utc_date();
        let mut train_seen = BTreeSet::new();
        for ex in &train_examples {
            for step in ex.steps() {
                if step.outcome_cutoff() > train_cutoff
                    || step.outcome_period().end() > train_cutoff_date
                {
                    return Err(WalkForwardTrainingError::TrainOutcomeExceedsCutoff {
                        train_cutoff,
                        outcome_cutoff: step.outcome_cutoff(),
                    });
                }
            }
            let key = (
                ex.input_cutoff(),
                ex.input_state().profile_id(),
                ex.input_state().currency(),
                ex.input_state().firm().clone(),
            );
            if !train_seen.insert(key) {
                return Err(WalkForwardTrainingError::DuplicateCohortFirm);
            }
        }

        let eval_cutoff = fold.eval_cutoff();
        let mut eval_seen = BTreeSet::new();
        for ex in &eval_examples {
            if ex.input_cutoff() < eval_cutoff {
                return Err(WalkForwardTrainingError::EvalInputPrecedesCutoff {
                    eval_cutoff,
                    input_cutoff: ex.input_cutoff(),
                });
            }
            let key = (
                ex.input_cutoff(),
                ex.input_state().profile_id(),
                ex.input_state().currency(),
                ex.input_state().firm().clone(),
            );
            if !eval_seen.insert(key) {
                return Err(WalkForwardTrainingError::DuplicateCohortFirm);
            }
        }

        Ok(Self {
            fold,
            train_examples: train_examples.into_boxed_slice(),
            eval_examples: eval_examples.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn fold(&self) -> WalkForwardFold {
        self.fold
    }

    #[must_use]
    pub fn train_examples(&self) -> &[CausalTransitionExample] {
        &self.train_examples
    }

    #[must_use]
    pub fn eval_examples(&self) -> &[CausalTransitionExample] {
        &self.eval_examples
    }
}

/// Out-of-sample calibration and point-accuracy diagnostics for one economic
/// driver on the evaluation split.
///
/// Point errors (`rmse`, `mae`), interval coverages (`coverage_80`,
/// `coverage_90`), and `out_of_support_count` are always evaluated against the
/// **raw unclamped** realized driver observations: any observation outside the
/// decoder's configured `(lo, hi)` economic support counts as a coverage miss
/// and increments `out_of_support_count`.
///
/// `mean_clipped_nll` reports the clipped logit-space Gaussian NLL surrogate
/// (identical to the [`TrainingObjective::GaussianNll`] target clamping policy)
/// so extreme out-of-support observations do not produce `inf` while remaining
/// explicitly separated from raw-space calibration metrics. Note that
/// `logit_scale` is only calibrated when trained with
/// [`TrainingObjective::GaussianNll`].
#[derive(Debug, Clone, Copy, PartialEq, Serialize)]
pub struct DriverDiagnostics {
    driver: FreeDriverIndex,
    observed_count: usize,
    out_of_support_count: usize,
    rmse: f64,
    mae: f64,
    mean_clipped_nll: f64,
    coverage_80: f64,
    coverage_90: f64,
}

impl DriverDiagnostics {
    #[must_use]
    pub const fn driver(self) -> FreeDriverIndex {
        self.driver
    }

    #[must_use]
    pub const fn observed_count(self) -> usize {
        self.observed_count
    }

    /// Number of observed realizations falling strictly outside the decoder's
    /// configured `(lo, hi)` support for this driver.
    #[must_use]
    pub const fn out_of_support_count(self) -> usize {
        self.out_of_support_count
    }

    #[must_use]
    pub const fn rmse(self) -> f64 {
        self.rmse
    }

    #[must_use]
    pub const fn mae(self) -> f64 {
        self.mae
    }

    /// Mean clipped logit-space Gaussian negative log-likelihood surrogate.
    #[must_use]
    pub const fn mean_clipped_nll(self) -> f64 {
        self.mean_clipped_nll
    }

    #[must_use]
    pub const fn coverage_80(self) -> f64 {
        self.coverage_80
    }

    #[must_use]
    pub const fn coverage_90(self) -> f64 {
        self.coverage_90
    }
}

/// Aggregate and per-driver out-of-sample teacher-forced conditional
/// calibration diagnostics computed on a fold's evaluation split without
/// gradient updates.
///
/// For multi-step evaluation sequences (`horizon > 1`), steps `k >= 1` are
/// conditioned on realized intermediate balance sheets and trailing operating
/// ratios (teacher forcing) rather than free-running rollout states.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct EvaluationDiagnostics {
    total_observed_drivers: usize,
    out_of_support_count: usize,
    mean_rmse: f64,
    mean_mae: f64,
    mean_clipped_nll: f64,
    coverage_80: f64,
    coverage_90: f64,
    per_driver: [Option<DriverDiagnostics>; FREE_DRIVER_COUNT],
}

impl EvaluationDiagnostics {
    #[must_use]
    pub const fn total_observed_drivers(&self) -> usize {
        self.total_observed_drivers
    }

    /// Total observed realizations across all drivers falling strictly outside
    /// the decoder's configured `(lo, hi)` support.
    #[must_use]
    pub const fn out_of_support_count(&self) -> usize {
        self.out_of_support_count
    }

    #[must_use]
    pub const fn mean_rmse(&self) -> f64 {
        self.mean_rmse
    }

    #[must_use]
    pub const fn mean_mae(&self) -> f64 {
        self.mean_mae
    }

    /// Mean clipped logit-space Gaussian negative log-likelihood surrogate.
    #[must_use]
    pub const fn mean_clipped_nll(&self) -> f64 {
        self.mean_clipped_nll
    }

    #[must_use]
    pub const fn coverage_80(&self) -> f64 {
        self.coverage_80
    }

    #[must_use]
    pub const fn coverage_90(&self) -> f64 {
        self.coverage_90
    }

    #[must_use]
    pub const fn per_driver(&self) -> &[Option<DriverDiagnostics>; FREE_DRIVER_COUNT] {
        &self.per_driver
    }

    #[must_use]
    pub const fn driver(&self, driver: FreeDriverIndex) -> Option<DriverDiagnostics> {
        self.per_driver[driver.index()]
    }
}

/// Cutoff-selected cross-sectional peer universe paired with cutoff-evidenced
/// [`CrossSectionMetadata`] for peer self-attention during walk-forward
/// training and evaluation.
///
/// Cohorts are registered via [`Self::insert_normalized_panel`], which runs
/// [`FeaturePanel::extract`] and [`SixHeadEncoder::encode`] internally against
/// `self.metadata()`. This context supplies the authoritative cutoff-evidenced
/// peer-group memberships for peer self-attention; supervised example checks
/// verify exact equality of the encoded [`LatentIntrinsicState`] (which covers
/// six-head features and peer-homogeneity metadata, not peer-group IDs).
///
/// Trust boundary: because `scuro::NormalizedPanel::try_new` admits
/// caller-selected source views, ensuring that each panel passed to
/// [`Self::insert_normalized_panel`] contains the complete point-in-time live
/// universe at `panel.as_of()` (including firms that later delist or stop
/// reporting) is the caller's responsibility. Passing a future-label-filtered
/// panel to both [`Self::insert_normalized_panel`] and supervised extraction
/// will silently exclude delisted peers from peer self-attention.
#[derive(Debug, Clone)]
pub struct PeerCohortContext {
    metadata: CrossSectionMetadata,
    cohorts: BTreeMap<CohortKey, Box<[LatentIntrinsicState]>>,
}

impl PeerCohortContext {
    /// Create an empty peer cohort context backed by cutoff-evidenced
    /// `metadata`.
    #[must_use]
    pub const fn new(metadata: CrossSectionMetadata) -> Self {
        Self {
            metadata,
            cohorts: BTreeMap::new(),
        }
    }

    /// Cutoff-evidenced peer-group classification history.
    #[must_use]
    pub const fn metadata(&self) -> &CrossSectionMetadata {
        &self.metadata
    }

    /// Register the complete cutoff-selected [`NormalizedPanel`] for one
    /// `(cutoff, profile_id, currency)` cohort by encoding all firms present at
    /// `panel.as_of()` against `self.metadata()`.
    ///
    /// # Errors
    /// Returns [`WalkForwardTrainingError`] if the panel yields zero firms,
    /// exceeds [`MAX_NEURAL_BATCH_FIRMS`], is incoherent, or conflicts with a
    /// previously registered cohort for the same `(cutoff, profile_id, currency)`.
    pub fn insert_normalized_panel(
        &mut self,
        panel: &NormalizedPanel,
    ) -> Result<(), WalkForwardTrainingError> {
        let feature_panel = FeaturePanel::extract(panel);
        let encoded = SixHeadEncoder::encode(&feature_panel, &self.metadata);
        let states = encoded.latent_states().to_vec();
        let Some(first) = states.first() else {
            return Err(WalkForwardTrainingError::Encode(
                NeuralEncodeError::EmptyBatch,
            ));
        };
        if states.len() > MAX_NEURAL_BATCH_FIRMS {
            return Err(WalkForwardTrainingError::Encode(
                NeuralEncodeError::BatchTooLarge {
                    limit: MAX_NEURAL_BATCH_FIRMS,
                },
            ));
        }
        let key = (first.cutoff(), first.profile_id(), first.currency());
        let mut seen = BTreeSet::new();
        for state in &states {
            if (state.cutoff(), state.profile_id(), state.currency()) != key {
                return Err(WalkForwardTrainingError::Encode(
                    NeuralEncodeError::IncoherentBatch,
                ));
            }
            if !seen.insert(state.firm()) {
                return Err(WalkForwardTrainingError::Encode(
                    NeuralEncodeError::DuplicateFirm,
                ));
            }
        }
        let boxed = states.into_boxed_slice();
        match self.cohorts.entry(key) {
            std::collections::btree_map::Entry::Vacant(slot) => {
                slot.insert(boxed);
                Ok(())
            }
            std::collections::btree_map::Entry::Occupied(existing) => {
                if existing.get() == &boxed {
                    Ok(())
                } else {
                    Err(WalkForwardTrainingError::ConflictingPeerCohort { cutoff: key.0 })
                }
            }
        }
    }

    fn cohort_states(&self, key: &CohortKey) -> Option<&[LatentIntrinsicState]> {
        self.cohorts.get(key).map(Box::as_ref)
    }
}

/// Out-of-sample result and trained inference-mode [`FundamentalWorldModel`]
/// produced for one [`WalkForwardFold`].
#[derive(Debug)]
pub struct WalkForwardFoldOutcome<B: Backend> {
    fold: WalkForwardFold,
    train_example_count: usize,
    eval_example_count: usize,
    epoch_train_losses: Box<[f64]>,
    final_train_loss: f64,
    eval_loss: f64,
    eval_diagnostics: EvaluationDiagnostics,
    trained_model: FundamentalWorldModel<B>,
}

impl<B: Backend> WalkForwardFoldOutcome<B> {
    #[must_use]
    pub const fn fold(&self) -> WalkForwardFold {
        self.fold
    }

    #[must_use]
    pub const fn train_example_count(&self) -> usize {
        self.train_example_count
    }

    #[must_use]
    pub const fn eval_example_count(&self) -> usize {
        self.eval_example_count
    }

    #[must_use]
    pub fn initial_train_loss(&self) -> f64 {
        self.epoch_train_losses[0]
    }

    /// Full per-epoch training loss history (length equals configured `epochs`).
    #[must_use]
    pub fn epoch_train_losses(&self) -> &[f64] {
        &self.epoch_train_losses
    }

    #[must_use]
    pub const fn final_train_loss(&self) -> f64 {
        self.final_train_loss
    }

    #[must_use]
    pub const fn eval_loss(&self) -> f64 {
        self.eval_loss
    }

    /// Per-driver and aggregate out-of-sample calibration diagnostics.
    #[must_use]
    pub const fn eval_diagnostics(&self) -> &EvaluationDiagnostics {
        &self.eval_diagnostics
    }

    #[must_use]
    pub const fn trained_model(&self) -> &FundamentalWorldModel<B> {
        &self.trained_model
    }

    #[must_use]
    pub fn into_trained_model(self) -> FundamentalWorldModel<B> {
        self.trained_model
    }
}

/// Why walk-forward fold binding or training failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum WalkForwardTrainingError {
    #[error("walk-forward training split must contain at least one example")]
    EmptyTrainSplit,
    #[error("walk-forward evaluation split must contain at least one example")]
    EmptyEvalSplit,
    #[error("walk-forward split exceeds the limit of {limit} examples")]
    TooManyExamples { limit: usize },
    #[error(
        "training example outcome cutoff {outcome_cutoff} exceeds fold train_cutoff {train_cutoff}"
    )]
    TrainOutcomeExceedsCutoff {
        train_cutoff: KnowledgeTime,
        outcome_cutoff: KnowledgeTime,
    },
    #[error(
        "evaluation example input cutoff {input_cutoff} precedes fold eval_cutoff {eval_cutoff}"
    )]
    EvalInputPrecedesCutoff {
        eval_cutoff: KnowledgeTime,
        input_cutoff: KnowledgeTime,
    },
    #[error("duplicate firm within the same (input_cutoff, profile_id, currency) cohort")]
    DuplicateCohortFirm,
    #[error(
        "walk-forward schedule fold count ({schedule}) does not match fold dataset count ({datasets})"
    )]
    ScheduleDatasetMismatch { schedule: usize, datasets: usize },
    #[error("dataset fold at index {index} does not match schedule fold")]
    ScheduleFoldMismatch { index: usize },
    #[error("neural encoder failed during walk-forward step: {0}")]
    Encode(#[from] NeuralEncodeError),
    #[error("neural decoder failed during walk-forward step: {0}")]
    Decode(#[from] NeuralTransitionError),
    #[error("tensor backend execution or dtype readback failed during training")]
    BackendExecution,
    #[error("training or evaluation produced a non-finite loss")]
    NonFiniteLoss,
    #[error(
        "walk-forward training requires a full cutoff-selected PeerCohortContext when encoder peer attention is enabled"
    )]
    UnsupportedPeerAttention,
    #[error("conflicting peer cohort registered for cutoff {cutoff}")]
    ConflictingPeerCohort { cutoff: KnowledgeTime },
    #[error("PeerCohortContext is missing the complete cutoff-selected panel for cutoff {cutoff}")]
    MissingPeerCohort { cutoff: KnowledgeTime },
    #[error(
        "supervised example input state is missing from or inconsistent with its registered PeerCohortContext"
    )]
    PeerCohortStateMismatch,
    #[error(
        "aggregate peer cohort rows ({actual}) across fold split exceeds limit of {limit} rows"
    )]
    FoldPeerBudgetExceeded { actual: usize, limit: usize },
}

/// Deterministic, causally purged walk-forward trainer for
/// [`FundamentalWorldModel`].
///
/// Trains the six-head encoder (including optional cutoff-pure group-local peer
/// self-attention) and probabilistic Logit-Normal transition decoder jointly
/// across single- or multi-step contiguous annual sequences under the
/// caller-selected [`TrainingObjective`], then emits per-driver and aggregate
/// out-of-sample [`EvaluationDiagnostics`].
pub struct WalkForwardTrainer;

impl WalkForwardTrainer {
    /// Train a fresh [`FundamentalWorldModel`] strictly on
    /// `dataset.train_examples()` and evaluate on `dataset.eval_examples()`
    /// without peer-attention metadata.
    ///
    /// # Errors
    /// Returns [`WalkForwardTrainingError::UnsupportedPeerAttention`] if the
    /// encoder configures peer attention (use
    /// [`Self::train_and_evaluate_fold_with_peers`]), or any other
    /// [`WalkForwardTrainingError`] if training or evaluation fails.
    pub fn train_and_evaluate_fold<B: AutodiffBackend>(
        model_config: &FundamentalWorldModelConfig,
        train_config: &WalkForwardTrainingConfig,
        dataset: &WalkForwardFoldTrainingSet,
        device: &B::Device,
    ) -> Result<WalkForwardFoldOutcome<B::InnerBackend>, WalkForwardTrainingError> {
        Self::train_and_evaluate_fold_with_peers::<B>(
            model_config,
            train_config,
            dataset,
            None,
            device,
        )
    }

    /// Train a fresh [`FundamentalWorldModel`] strictly on
    /// `dataset.train_examples()` and evaluate on `dataset.eval_examples()`,
    /// supplying a survivorship-safe [`PeerCohortContext`] containing every
    /// cohort's complete cutoff-selected input states and cutoff-evidenced
    /// [`CrossSectionMetadata`].
    ///
    /// # Errors
    /// Returns [`WalkForwardTrainingError`] if peer attention is enabled
    /// without `peer_context`, any training or evaluation cohort is missing
    /// from or inconsistent with `peer_context`, or encoding, decoding,
    /// backend readback, or loss/diagnostic computation fails.
    pub fn train_and_evaluate_fold_with_peers<B: AutodiffBackend>(
        model_config: &FundamentalWorldModelConfig,
        train_config: &WalkForwardTrainingConfig,
        dataset: &WalkForwardFoldTrainingSet,
        peer_context: Option<&PeerCohortContext>,
        device: &B::Device,
    ) -> Result<WalkForwardFoldOutcome<B::InnerBackend>, WalkForwardTrainingError> {
        if model_config.encoder().peer_attention().is_some() && peer_context.is_none() {
            return Err(WalkForwardTrainingError::UnsupportedPeerAttention);
        }
        let init_model: FundamentalWorldModel<B> = model_config.init(
            train_config.encoder_seed(),
            train_config.decoder_seed(),
            device,
        );
        init_model.validate_compatibility()?;
        let mut weights = init_model.weights;

        let mut adamw = AdamWConfig::new().with_weight_decay(train_config.weight_decay());
        if let Some(norm) = train_config.grad_clip_norm() {
            adamw = adamw.with_grad_clipping(Some(GradientClippingConfig::Norm(norm)));
        }
        let mut optim = adamw.init::<B, WorldModelWeights<B>>();

        let train_cohorts = group_cohorts(dataset.train_examples());
        let eval_cohorts = group_cohorts(dataset.eval_examples());
        let (train_plans, total_train_observed) = prepare_cohort_plans(
            &train_cohorts,
            peer_context,
            weights.encoder.has_peer_attention(),
        )?;
        let (eval_plans, total_eval_observed) = prepare_cohort_plans(
            &eval_cohorts,
            peer_context,
            weights.encoder.has_peer_attention(),
        )?;
        let peer_metadata = peer_context.map(PeerCohortContext::metadata);
        let objective = train_config.objective();

        let mut epoch_train_losses = Vec::with_capacity(train_config.epochs());

        for _epoch in 0..train_config.epochs() {
            // Accumulate gradients one cohort at a time so peak autodiff memory
            // stays O(1 cohort) even across multi-cohort full-panel peer splits.
            let mut accumulator = GradientsAccumulator::new();
            let mut epoch_loss_sum = 0.0_f64;
            for plan in &train_plans {
                let cohort_loss = compute_single_cohort_loss(
                    &weights,
                    plan,
                    peer_metadata,
                    objective,
                    total_train_observed,
                    device,
                )?;
                epoch_loss_sum += scalar_loss_to_f64(&cohort_loss)?;
                let grads = GradientsParams::from_grads(cohort_loss.backward(), &weights);
                accumulator.accumulate(&weights, grads);
            }
            if !epoch_loss_sum.is_finite() {
                return Err(WalkForwardTrainingError::NonFiniteLoss);
            }
            epoch_train_losses.push(epoch_loss_sum);
            let total_grads = accumulator.grads();
            weights = optim.step(train_config.learning_rate(), weights, total_grads);
        }

        let valid_model = FundamentalWorldModel {
            weights: weights.valid(),
            config: *model_config,
            trained_through: Some(dataset.fold().train_cutoff()),
        };
        let eval_device = valid_model.decoder().device();
        let final_train_loss = evaluate_plans_loss(
            &valid_model.weights,
            &train_plans,
            peer_metadata,
            objective,
            total_train_observed,
            &eval_device,
        )?;
        let eval_loss = evaluate_plans_loss(
            &valid_model.weights,
            &eval_plans,
            peer_metadata,
            objective,
            total_eval_observed,
            &eval_device,
        )?;
        let eval_diagnostics = compute_eval_diagnostics(
            &valid_model.weights,
            &eval_plans,
            peer_metadata,
            &eval_device,
        )?;

        Ok(WalkForwardFoldOutcome {
            fold: dataset.fold(),
            train_example_count: dataset.train_examples().len(),
            eval_example_count: dataset.eval_examples().len(),
            epoch_train_losses: epoch_train_losses.into_boxed_slice(),
            final_train_loss,
            eval_loss,
            eval_diagnostics,
            trained_model: valid_model,
        })
    }

    /// Execute walk-forward training and out-of-sample evaluation across every
    /// fold of a validated [`WalkForwardSchedule`] without peer-attention
    /// context.
    ///
    /// # Errors
    /// Returns [`WalkForwardTrainingError`] if `datasets` does not match
    /// `schedule.folds()` or if any fold fails training or evaluation.
    pub fn run_schedule<B: AutodiffBackend>(
        schedule: &WalkForwardSchedule,
        model_config: &FundamentalWorldModelConfig,
        train_config: &WalkForwardTrainingConfig,
        datasets: &[WalkForwardFoldTrainingSet],
        device: &B::Device,
    ) -> Result<Vec<WalkForwardFoldOutcome<B::InnerBackend>>, WalkForwardTrainingError> {
        Self::run_schedule_with_peers::<B>(
            schedule,
            model_config,
            train_config,
            datasets,
            None,
            device,
        )
    }

    /// Execute walk-forward training and out-of-sample evaluation across every
    /// fold of a validated [`WalkForwardSchedule`] with a survivorship-safe
    /// [`PeerCohortContext`] for peer self-attention.
    ///
    /// # Errors
    /// Returns [`WalkForwardTrainingError`] if `datasets` does not match
    /// `schedule.folds()` or if any fold fails training or evaluation.
    pub fn run_schedule_with_peers<B: AutodiffBackend>(
        schedule: &WalkForwardSchedule,
        model_config: &FundamentalWorldModelConfig,
        train_config: &WalkForwardTrainingConfig,
        datasets: &[WalkForwardFoldTrainingSet],
        peer_context: Option<&PeerCohortContext>,
        device: &B::Device,
    ) -> Result<Vec<WalkForwardFoldOutcome<B::InnerBackend>>, WalkForwardTrainingError> {
        let folds = schedule.folds();
        if folds.len() != datasets.len() {
            return Err(WalkForwardTrainingError::ScheduleDatasetMismatch {
                schedule: folds.len(),
                datasets: datasets.len(),
            });
        }
        for (index, (&fold, ds)) in folds.iter().zip(datasets.iter()).enumerate() {
            if ds.fold() != fold {
                return Err(WalkForwardTrainingError::ScheduleFoldMismatch { index });
            }
        }

        let mut outcomes = Vec::with_capacity(datasets.len());
        for ds in datasets {
            outcomes.push(Self::train_and_evaluate_fold_with_peers::<B>(
                model_config,
                train_config,
                ds,
                peer_context,
                device,
            )?);
        }
        Ok(outcomes)
    }
}

type CohortKey = (KnowledgeTime, NormalizationProfileId, Currency);

fn group_cohorts(
    examples: &[CausalTransitionExample],
) -> BTreeMap<CohortKey, Vec<&CausalTransitionExample>> {
    let mut cohorts: BTreeMap<CohortKey, Vec<&CausalTransitionExample>> = BTreeMap::new();
    for ex in examples {
        let key = (
            ex.input_cutoff(),
            ex.input_state().profile_id(),
            ex.input_state().currency(),
        );
        cohorts.entry(key).or_default().push(ex);
    }
    cohorts
}

struct PreparedCohortPlan<'a> {
    encode_states: Box<[LatentIntrinsicState]>,
    flat_steps: Box<[(usize, &'a CausalTransitionStep)]>,
}

fn prepare_cohort_plans<'a>(
    cohorts: &BTreeMap<CohortKey, Vec<&'a CausalTransitionExample>>,
    peer_context: Option<&PeerCohortContext>,
    requires_peer_context: bool,
) -> Result<(Vec<PreparedCohortPlan<'a>>, usize), WalkForwardTrainingError> {
    if requires_peer_context && peer_context.is_none() {
        return Err(WalkForwardTrainingError::UnsupportedPeerAttention);
    }
    let mut plans = Vec::with_capacity(cohorts.len());
    let mut total_observed = 0_usize;
    let mut total_peer_rows = 0_usize;

    for (key, cohort) in cohorts {
        let (encode_states, row_map) = if let Some(ctx) = peer_context {
            let full_states = ctx
                .cohort_states(key)
                .ok_or(WalkForwardTrainingError::MissingPeerCohort { cutoff: key.0 })?;
            total_peer_rows = total_peer_rows.saturating_add(full_states.len());
            if total_peer_rows > MAX_FOLD_PEER_COHORT_ROWS {
                return Err(WalkForwardTrainingError::FoldPeerBudgetExceeded {
                    actual: total_peer_rows,
                    limit: MAX_FOLD_PEER_COHORT_ROWS,
                });
            }
            let index_by_firm: BTreeMap<&FirmId, usize> = full_states
                .iter()
                .enumerate()
                .map(|(idx, s)| (s.firm(), idx))
                .collect();
            let mut row_map = Vec::with_capacity(cohort.len());
            for ex in cohort {
                let Some(&pos) = index_by_firm.get(ex.input_state().firm()) else {
                    return Err(WalkForwardTrainingError::PeerCohortStateMismatch);
                };
                if &full_states[pos] != ex.input_state() {
                    return Err(WalkForwardTrainingError::PeerCohortStateMismatch);
                }
                row_map.push(pos);
            }
            (full_states.to_vec().into_boxed_slice(), row_map)
        } else {
            let states: Vec<LatentIntrinsicState> =
                cohort.iter().map(|ex| ex.input_state().clone()).collect();
            let row_map: Vec<usize> = (0..cohort.len()).collect();
            (states.into_boxed_slice(), row_map)
        };

        let mut flat_steps = Vec::new();
        for (&encoded_row_idx, &ex) in row_map.iter().zip(cohort.iter()) {
            for step in ex.steps() {
                flat_steps.push((encoded_row_idx, step));
                total_observed += step.observed_driver_count();
            }
        }
        plans.push(PreparedCohortPlan {
            encode_states,
            flat_steps: flat_steps.into_boxed_slice(),
        });
    }

    if total_observed == 0 {
        return Err(WalkForwardTrainingError::NonFiniteLoss);
    }
    Ok((plans, total_observed))
}

fn encode_plan_latent<B: Backend>(
    weights: &WorldModelWeights<B>,
    plan: &PreparedCohortPlan<'_>,
    peer_metadata: Option<&CrossSectionMetadata>,
    device: &B::Device,
) -> Result<Tensor<B, 2>, WalkForwardTrainingError> {
    if weights.encoder.has_peer_attention() && peer_metadata.is_none() {
        return Err(WalkForwardTrainingError::UnsupportedPeerAttention);
    }
    let encoded = match peer_metadata {
        Some(meta) => {
            weights
                .encoder
                .encode_states_with_peers(&plan.encode_states, meta, device)?
        }
        None => weights.encoder.encode_states(&plan.encode_states, device)?,
    };
    Ok(encoded.into_latent_z())
}

fn clamp_to_logit(raw: f32, lo: f32, hi: f32) -> f64 {
    let lo64 = f64::from(lo);
    let hi64 = f64::from(hi);
    let u = ((f64::from(raw).clamp(lo64, hi64) - lo64) / (hi64 - lo64))
        .clamp(LOGIT_EPS, 1.0 - LOGIT_EPS);
    libm::log(u / (1.0 - u))
}

fn sigmoid_f64(x: f64) -> f64 {
    if x >= 0.0 {
        1.0 / (1.0 + libm::exp(-x))
    } else {
        let e = libm::exp(x);
        e / (1.0 + e)
    }
}

#[allow(clippy::too_many_lines)]
fn compute_single_cohort_loss<B: Backend>(
    weights: &WorldModelWeights<B>,
    plan: &PreparedCohortPlan<'_>,
    peer_metadata: Option<&CrossSectionMetadata>,
    objective: TrainingObjective,
    total_observed: usize,
    device: &B::Device,
) -> Result<Tensor<B, 1>, WalkForwardTrainingError> {
    let bounds = weights.decoder.driver_bounds().as_array();
    let inv_spans: Vec<f32> = bounds.iter().map(|&(lo, hi)| 1.0_f32 / (hi - lo)).collect();

    let z = encode_plan_latent(weights, plan, peer_metadata, device)?;
    let dtype = z.dtype();

    let mut cohort_loss_acc: Option<Tensor<B, 1>> = None;

    for chunk in plan.flat_steps.chunks(MAX_NEURAL_BATCH_FIRMS) {
        let chunk_len = chunk.len();
        let mut row_ids = Vec::with_capacity(chunk_len);
        let mut feat_buf = Vec::with_capacity(chunk_len * STATE_FEATURE_DIM);
        let mut target_buf = Vec::with_capacity(chunk_len * FREE_DRIVER_COUNT);
        let mut mask_buf = Vec::with_capacity(chunk_len * FREE_DRIVER_COUNT);

        for &(encoded_row_idx, step) in chunk {
            row_ids.push(i64::try_from(encoded_row_idx).expect("cohort bounded"));
            feat_buf.extend_from_slice(step.state_features());
            for (&raw_t, (&present, &(lo, hi))) in step
                .target_drivers()
                .iter()
                .zip(step.target_mask().iter().zip(bounds.iter()))
            {
                if present {
                    let target_val = match objective {
                        TrainingObjective::GaussianNll => {
                            #[allow(clippy::cast_possible_truncation)]
                            {
                                clamp_to_logit(raw_t, lo, hi) as f32
                            }
                        }
                        TrainingObjective::Huber { .. } | TrainingObjective::Mse => {
                            raw_t.clamp(lo, hi)
                        }
                    };
                    target_buf.push(target_val);
                    mask_buf.push(1.0_f32);
                } else {
                    target_buf.push(0.0_f32);
                    mask_buf.push(0.0_f32);
                }
            }
        }

        let idx_tensor =
            Tensor::<B, 1, Int>::from_data(TensorData::new(row_ids, [chunk_len]), device);
        let z_chunk = z.clone().select(0, idx_tensor);
        let state_features = Tensor::<B, 2>::from_data(
            TensorData::new(feat_buf, [chunk_len, STATE_FEATURE_DIM]),
            (device, dtype),
        );
        let dist = weights
            .decoder
            .predict_distribution_differentiable(z_chunk, state_features)?;

        let targets = Tensor::<B, 2>::from_data(
            TensorData::new(target_buf, [chunk_len, FREE_DRIVER_COUNT]),
            (device, dtype),
        );
        let mask = Tensor::<B, 2>::from_data(
            TensorData::new(mask_buf, [chunk_len, FREE_DRIVER_COUNT]),
            (device, dtype),
        );

        let element_loss = match objective {
            TrainingObjective::GaussianNll => {
                let loc = dist.logit_loc().clone();
                let scale = dist.logit_scale().clone();
                let standardized = (targets - loc) / scale.clone();
                standardized.powf_scalar(2.0).mul_scalar(0.5_f32) + scale.log() + HALF_LOG_TAU_F32
            }
            TrainingObjective::Mse => {
                let inv_span = Tensor::<B, 2>::from_data(
                    TensorData::new(inv_spans.clone(), [1, FREE_DRIVER_COUNT]),
                    (device, dtype),
                );
                let norm_err = (dist.median_drivers() - targets) * inv_span;
                norm_err.powf_scalar(2.0)
            }
            TrainingObjective::Huber { delta } => {
                let inv_span = Tensor::<B, 2>::from_data(
                    TensorData::new(inv_spans.clone(), [1, FREE_DRIVER_COUNT]),
                    (device, dtype),
                );
                let norm_err = (dist.median_drivers() - targets) * inv_span;
                // Since predictions and clipped targets both lie in [lo, hi],
                // |norm_err| <= 1.0 always; when delta >= 1.0 the loss is purely
                // quadratic with zero delta cancellation in f32 backward.
                if delta >= 1.0 {
                    norm_err.powf_scalar(2.0).mul_scalar(0.5_f32)
                } else {
                    let delta_t = Tensor::<B, 2>::from_data(
                        TensorData::new(vec![delta], [1, 1]),
                        (device, dtype),
                    );
                    let abs_err = norm_err.abs();
                    let is_quad = abs_err.clone().lower_equal(delta_t.clone());
                    let quad_branch = abs_err.clone().powf_scalar(2.0).mul_scalar(0.5_f32);
                    let lin_branch = (abs_err - delta_t.clone().mul_scalar(0.5_f32)) * delta_t;
                    lin_branch.mask_where(is_quad, quad_branch)
                }
            }
        };

        let chunk_loss = (element_loss * mask).sum().reshape([1]);
        cohort_loss_acc = Some(match cohort_loss_acc {
            Some(acc) => acc + chunk_loss,
            None => chunk_loss,
        });
    }

    let Some(sum_loss) = cohort_loss_acc else {
        return Err(WalkForwardTrainingError::NonFiniteLoss);
    };
    #[allow(clippy::cast_precision_loss)]
    let denom = total_observed as f32;
    Ok(sum_loss / denom)
}

fn evaluate_plans_loss<B: Backend>(
    weights: &WorldModelWeights<B>,
    plans: &[PreparedCohortPlan<'_>],
    peer_metadata: Option<&CrossSectionMetadata>,
    objective: TrainingObjective,
    total_observed: usize,
    device: &B::Device,
) -> Result<f64, WalkForwardTrainingError> {
    let mut sum = 0.0_f64;
    for plan in plans {
        let loss = compute_single_cohort_loss(
            weights,
            plan,
            peer_metadata,
            objective,
            total_observed,
            device,
        )?;
        sum += scalar_loss_to_f64(&loss)?;
    }
    if !sum.is_finite() {
        return Err(WalkForwardTrainingError::NonFiniteLoss);
    }
    Ok(sum)
}

#[derive(Default, Clone, Copy)]
struct DriverAccumulator {
    count: usize,
    out_of_support: usize,
    sq_err_sum: f64,
    abs_err_sum: f64,
    clipped_nll_sum: f64,
    hit_80: usize,
    hit_90: usize,
}

#[allow(clippy::too_many_lines)]
fn compute_eval_diagnostics<B: Backend>(
    weights: &WorldModelWeights<B>,
    plans: &[PreparedCohortPlan<'_>],
    peer_metadata: Option<&CrossSectionMetadata>,
    device: &B::Device,
) -> Result<EvaluationDiagnostics, WalkForwardTrainingError> {
    let bounds = weights.decoder.driver_bounds().as_array();
    let mut accs = [DriverAccumulator::default(); FREE_DRIVER_COUNT];

    for plan in plans {
        let z = encode_plan_latent(weights, plan, peer_metadata, device)?;
        let dtype = z.dtype();

        for chunk in plan.flat_steps.chunks(MAX_NEURAL_BATCH_FIRMS) {
            let chunk_len = chunk.len();
            let mut row_ids = Vec::with_capacity(chunk_len);
            let mut feat_buf = Vec::with_capacity(chunk_len * STATE_FEATURE_DIM);
            for &(encoded_row_idx, step) in chunk {
                row_ids.push(i64::try_from(encoded_row_idx).expect("cohort bounded"));
                feat_buf.extend_from_slice(step.state_features());
            }

            let idx_tensor =
                Tensor::<B, 1, Int>::from_data(TensorData::new(row_ids, [chunk_len]), device);
            let z_chunk = z.clone().select(0, idx_tensor);
            let state_features = Tensor::<B, 2>::from_data(
                TensorData::new(feat_buf, [chunk_len, STATE_FEATURE_DIM]),
                (device, dtype),
            );

            let dist = weights
                .decoder
                .predict_distribution(z_chunk, state_features)?;
            let loc_vals = read_tensor_f64(dist.logit_loc())?;
            let scale_vals = read_tensor_f64(dist.logit_scale())?;
            let median_vals = read_tensor_f64(&dist.median_drivers())?;
            let expected_len = chunk_len * FREE_DRIVER_COUNT;
            if loc_vals.len() != expected_len
                || scale_vals.len() != expected_len
                || median_vals.len() != expected_len
            {
                return Err(WalkForwardTrainingError::BackendExecution);
            }

            for (row_pos, &(_, step)) in chunk.iter().enumerate() {
                let base = row_pos * FREE_DRIVER_COUNT;
                for j in 0..FREE_DRIVER_COUNT {
                    if !step.target_mask()[j] {
                        continue;
                    }
                    let (lo, hi) = bounds[j];
                    let lo64 = f64::from(lo);
                    let hi64 = f64::from(hi);
                    let span64 = hi64 - lo64;
                    let raw_target = f64::from(step.target_drivers()[j]);
                    let pred_median = median_vals[base + j];
                    let mu = loc_vals[base + j];
                    let sigma = scale_vals[base + j];
                    if !raw_target.is_finite()
                        || !pred_median.is_finite()
                        || !mu.is_finite()
                        || !sigma.is_finite()
                        || sigma <= 0.0
                    {
                        return Err(WalkForwardTrainingError::NonFiniteLoss);
                    }

                    // Raw unclamped point error in economic driver space.
                    let err = pred_median - raw_target;

                    // Economic-space predictive intervals: observations outside
                    // the open support (lo, hi) are guaranteed misses.
                    let in_support = raw_target > lo64 && raw_target < hi64;
                    let lower_80 =
                        (lo64 + sigmoid_f64(mu - NORMAL_Z_80 * sigma) * span64).clamp(lo64, hi64);
                    let upper_80 =
                        (lo64 + sigmoid_f64(mu + NORMAL_Z_80 * sigma) * span64).clamp(lo64, hi64);
                    let lower_90 =
                        (lo64 + sigmoid_f64(mu - NORMAL_Z_90 * sigma) * span64).clamp(lo64, hi64);
                    let upper_90 =
                        (lo64 + sigmoid_f64(mu + NORMAL_Z_90 * sigma) * span64).clamp(lo64, hi64);

                    let target_logit = clamp_to_logit(step.target_drivers()[j], lo, hi);
                    let z_score = (target_logit - mu) / sigma;
                    let clipped_nll = 0.5 * z_score * z_score + libm::log(sigma) + HALF_LOG_TAU_F64;
                    if !clipped_nll.is_finite() {
                        return Err(WalkForwardTrainingError::NonFiniteLoss);
                    }

                    let acc = &mut accs[j];
                    acc.count += 1;
                    if !in_support {
                        acc.out_of_support += 1;
                    }
                    acc.sq_err_sum += err * err;
                    acc.abs_err_sum += err.abs();
                    acc.clipped_nll_sum += clipped_nll;
                    if in_support && raw_target >= lower_80 && raw_target <= upper_80 {
                        acc.hit_80 += 1;
                    }
                    if in_support && raw_target >= lower_90 && raw_target <= upper_90 {
                        acc.hit_90 += 1;
                    }
                }
            }
        }
    }

    let mut per_driver = [None; FREE_DRIVER_COUNT];
    let mut total_count = 0_usize;
    let mut total_out_of_support = 0_usize;
    let mut total_sq_err = 0.0_f64;
    let mut total_abs_err = 0.0_f64;
    let mut total_clipped_nll = 0.0_f64;
    let mut total_hit_80 = 0_usize;
    let mut total_hit_90 = 0_usize;

    for (driver, acc) in FreeDriverIndex::ALL.into_iter().zip(accs) {
        if acc.count == 0 {
            continue;
        }
        #[allow(clippy::cast_precision_loss)]
        let n = acc.count as f64;
        let rmse = libm::sqrt(acc.sq_err_sum / n);
        let mae = acc.abs_err_sum / n;
        let mean_clipped_nll = acc.clipped_nll_sum / n;
        #[allow(clippy::cast_precision_loss)]
        let coverage_80 = (acc.hit_80 as f64) / n;
        #[allow(clippy::cast_precision_loss)]
        let coverage_90 = (acc.hit_90 as f64) / n;
        if !rmse.is_finite()
            || !mae.is_finite()
            || !mean_clipped_nll.is_finite()
            || !coverage_80.is_finite()
            || !coverage_90.is_finite()
        {
            return Err(WalkForwardTrainingError::NonFiniteLoss);
        }
        per_driver[driver.index()] = Some(DriverDiagnostics {
            driver,
            observed_count: acc.count,
            out_of_support_count: acc.out_of_support,
            rmse,
            mae,
            mean_clipped_nll,
            coverage_80,
            coverage_90,
        });
        total_count += acc.count;
        total_out_of_support += acc.out_of_support;
        total_sq_err += acc.sq_err_sum;
        total_abs_err += acc.abs_err_sum;
        total_clipped_nll += acc.clipped_nll_sum;
        total_hit_80 += acc.hit_80;
        total_hit_90 += acc.hit_90;
    }

    if total_count == 0 {
        return Err(WalkForwardTrainingError::NonFiniteLoss);
    }
    #[allow(clippy::cast_precision_loss)]
    let n_all = total_count as f64;
    let mean_rmse = libm::sqrt(total_sq_err / n_all);
    let mean_mae = total_abs_err / n_all;
    let mean_clipped_nll = total_clipped_nll / n_all;
    #[allow(clippy::cast_precision_loss)]
    let coverage_80 = (total_hit_80 as f64) / n_all;
    #[allow(clippy::cast_precision_loss)]
    let coverage_90 = (total_hit_90 as f64) / n_all;
    if !mean_rmse.is_finite()
        || !mean_mae.is_finite()
        || !mean_clipped_nll.is_finite()
        || !coverage_80.is_finite()
        || !coverage_90.is_finite()
    {
        return Err(WalkForwardTrainingError::NonFiniteLoss);
    }

    Ok(EvaluationDiagnostics {
        total_observed_drivers: total_count,
        out_of_support_count: total_out_of_support,
        mean_rmse,
        mean_mae,
        mean_clipped_nll,
        coverage_80,
        coverage_90,
        per_driver,
    })
}

fn scalar_loss_to_f64<B: Backend>(loss: &Tensor<B, 1>) -> Result<f64, WalkForwardTrainingError> {
    let vals = read_tensor_f64(loss).map_err(|_| WalkForwardTrainingError::BackendExecution)?;
    let Some(&v) = vals.first() else {
        return Err(WalkForwardTrainingError::BackendExecution);
    };
    if !v.is_finite() {
        return Err(WalkForwardTrainingError::NonFiniteLoss);
    }
    Ok(v)
}

#[cfg(test)]
mod checkpoint_tests {
    use burn_ndarray::{NdArray, NdArrayDevice};
    use clero::SixHeadNeuralEncoderConfig;
    use serde::de::value::Error as DeError;
    use serde::de::{DeserializeSeed, Deserializer, SeqAccess, Visitor};

    use super::*;

    struct AdversarialStreamSeq<'a> {
        consumed: &'a mut usize,
        size_hint_val: Option<usize>,
    }

    impl<'de> SeqAccess<'de> for AdversarialStreamSeq<'_> {
        type Error = DeError;

        fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>, Self::Error>
        where
            T: DeserializeSeed<'de>,
        {
            *self.consumed += 1;
            seed.deserialize(serde::de::value::U8Deserializer::new(0x5a))
                .map(Some)
        }

        fn size_hint(&self) -> Option<usize> {
            self.size_hint_val
        }
    }

    struct AdversarialStreamDeserializer<'a> {
        consumed: &'a mut usize,
        size_hint_val: Option<usize>,
    }

    impl<'de> Deserializer<'de> for AdversarialStreamDeserializer<'_> {
        type Error = DeError;

        fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
        where
            V: Visitor<'de>,
        {
            visitor.visit_seq(AdversarialStreamSeq {
                consumed: self.consumed,
                size_hint_val: self.size_hint_val,
            })
        }

        serde::forward_to_deserialize_any! {
            bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
            bytes byte_buf option unit unit_struct newtype_struct seq tuple
            tuple_struct map struct enum identifier ignored_any
        }
    }

    #[test]
    fn bounded_checkpoint_bytes_stops_immediately_without_exhausting_stream() {
        for limit in [16_usize, 100_000_usize] {
            let mut consumed = 0_usize;
            let de = AdversarialStreamDeserializer {
                consumed: &mut consumed,
                size_hint_val: Some(usize::MAX),
            };
            let err = deserialize_bounded_bytes(de, limit).unwrap_err();
            assert!(err.to_string().contains("MAX_CHECKPOINT_BYTES"));
            assert_eq!(
                consumed,
                limit + 1,
                "visitor must halt on the first byte beyond limit without collecting the remainder"
            );
        }
    }

    #[test]
    fn corrupt_weights_blob_with_recomputed_digest_fails_closed_without_panicking() {
        let device = NdArrayDevice::Cpu;
        let enc_cfg = SixHeadNeuralEncoderConfig::standard(8, 8).unwrap();
        let dec_cfg = NeuralTransitionDecoderConfig::standard(8, 16).unwrap();
        let cfg = FundamentalWorldModelConfig::try_new(enc_cfg, dec_cfg).unwrap();
        let valid_ckpt = cfg
            .init::<NdArray<f32>>(7, 11, &device)
            .to_checkpoint()
            .unwrap();

        let make_tampered = |blob: Vec<u8>| WorldModelCheckpoint {
            config: cfg,
            trained_through: None,
            integrity_sha256: compute_checkpoint_digest(&cfg, None, &blob),
            weights_blob: blob,
        };

        // 1. Bad magic
        let mut bad_magic = valid_ckpt.weights_blob.clone();
        bad_magic[0] ^= 0xff;
        assert_eq!(
            make_tampered(bad_magic)
                .restore::<NdArray<f32>>(&device)
                .unwrap_err(),
            NeuralTransitionError::InvalidModuleParameters
        );

        // 2. Trailing byte
        let mut trailing = valid_ckpt.weights_blob.clone();
        trailing.push(0x00);
        assert_eq!(
            make_tampered(trailing)
                .restore::<NdArray<f32>>(&device)
                .unwrap_err(),
            NeuralTransitionError::InvalidModuleParameters
        );

        // 3. Invalid tensor rank (rank = 3)
        let mut bad_rank = Vec::new();
        bad_rank.extend_from_slice(CHECKPOINT_WEIGHTS_MAGIC);
        bad_rank.extend_from_slice(&1_u32.to_le_bytes());
        bad_rank.extend_from_slice(&0_u16.to_le_bytes());
        bad_rank.push(3_u8);
        assert_eq!(
            make_tampered(bad_rank)
                .restore::<NdArray<f32>>(&device)
                .unwrap_err(),
            NeuralTransitionError::InvalidModuleParameters
        );

        // 4. Non-finite f64 (NaN) inside a structurally valid tensor blob
        let mut nan_blob = Vec::new();
        nan_blob.extend_from_slice(CHECKPOINT_WEIGHTS_MAGIC);
        nan_blob.extend_from_slice(&1_u32.to_le_bytes());
        nan_blob.extend_from_slice(&1_u16.to_le_bytes());
        nan_blob.push(b'x');
        nan_blob.push(1_u8);
        nan_blob.extend_from_slice(&1_u64.to_le_bytes());
        nan_blob.extend_from_slice(&f64::NAN.to_le_bytes());
        assert_eq!(
            make_tampered(nan_blob)
                .restore::<NdArray<f32>>(&device)
                .unwrap_err(),
            NeuralTransitionError::InvalidModuleParameters
        );

        // 5. Wrong submodule path / wrong tensor count / wrong dims with valid finite framing
        let mut decoded = decode_weights_blob(&valid_ckpt.weights_blob).unwrap();
        decoded[0].path = "encoder.tampered_layer".to_owned();
        let mut wrong_path = Vec::new();
        wrong_path.extend_from_slice(CHECKPOINT_WEIGHTS_MAGIC);
        wrong_path.extend_from_slice(&(u32::try_from(decoded.len()).unwrap()).to_le_bytes());
        for t in &decoded {
            wrong_path.extend_from_slice(&(u16::try_from(t.path.len()).unwrap()).to_le_bytes());
            wrong_path.extend_from_slice(t.path.as_bytes());
            wrong_path.push(u8::try_from(t.dims.len()).unwrap());
            for &d in &t.dims {
                wrong_path.extend_from_slice(&(u64::try_from(d).unwrap()).to_le_bytes());
            }
            for &v in &t.values {
                wrong_path.extend_from_slice(&v.to_le_bytes());
            }
        }
        assert_eq!(
            make_tampered(wrong_path)
                .restore::<NdArray<f32>>(&device)
                .unwrap_err(),
            NeuralTransitionError::InvalidModuleParameters
        );

        // 6. Finite f64 coordinate overflowing destination NdArray<f32> fails closed.
        let mut overflow_decoded = decode_weights_blob(&valid_ckpt.weights_blob).unwrap();
        overflow_decoded[0].values[0] = f64::MAX;
        let mut overflow_blob = Vec::new();
        overflow_blob.extend_from_slice(CHECKPOINT_WEIGHTS_MAGIC);
        overflow_blob
            .extend_from_slice(&(u32::try_from(overflow_decoded.len()).unwrap()).to_le_bytes());
        for t in &overflow_decoded {
            overflow_blob.extend_from_slice(&(u16::try_from(t.path.len()).unwrap()).to_le_bytes());
            overflow_blob.extend_from_slice(t.path.as_bytes());
            overflow_blob.push(u8::try_from(t.dims.len()).unwrap());
            for &d in &t.dims {
                overflow_blob.extend_from_slice(&(u64::try_from(d).unwrap()).to_le_bytes());
            }
            for &v in &t.values {
                overflow_blob.extend_from_slice(&v.to_le_bytes());
            }
        }
        assert_eq!(
            make_tampered(overflow_blob)
                .restore::<NdArray<f32>>(&device)
                .unwrap_err(),
            NeuralTransitionError::InvalidModuleParameters
        );
    }

    #[test]
    fn restored_autodiff_checkpoint_preserves_parameter_gradients() {
        type DiffB = burn_autodiff::Autodiff<NdArray<f32>>;
        let device = NdArrayDevice::Cpu;
        let enc_cfg = SixHeadNeuralEncoderConfig::standard(8, 8).unwrap();
        let dec_cfg = NeuralTransitionDecoderConfig::standard(8, 16).unwrap();
        let cfg = FundamentalWorldModelConfig::try_new(enc_cfg, dec_cfg).unwrap();
        let ckpt = cfg
            .init::<NdArray<f32>>(7, 11, &device)
            .to_checkpoint()
            .unwrap();
        let restored = ckpt.restore::<DiffB>(&device).unwrap();

        let z = Tensor::<DiffB, 2>::zeros([2, 8], &device);
        let state = Tensor::<DiffB, 2>::ones([2, STATE_FEATURE_DIM], &device);
        let dist = restored
            .decoder()
            .predict_distribution_differentiable(z, state)
            .unwrap();
        let loss = dist.logit_loc().clone().sum() + dist.logit_scale().clone().sum();
        let grads = loss.backward();
        let dec_grads = GradientsParams::from_grads(grads, &restored.weights);
        assert!(
            !dec_grads.is_empty(),
            "restored AutodiffBackend checkpoint must preserve require_grad on parameters"
        );
    }

    #[test]
    fn bounded_reader_rejects_oversized_json_string_before_deserializer_buffering() {
        struct InfiniteStringJsonReader {
            prefix: &'static [u8],
            pos: usize,
            total_read: usize,
        }

        impl std::io::Read for InfiniteStringJsonReader {
            fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
                let mut written = 0_usize;
                while written < buf.len() {
                    if self.pos < self.prefix.len() {
                        buf[written] = self.prefix[self.pos];
                        self.pos += 1;
                    } else {
                        buf[written] = b'A';
                    }
                    written += 1;
                }
                self.total_read += written;
                Ok(written)
            }
        }

        let mut reader = InfiniteStringJsonReader {
            prefix: br#"{"weights_blob":""#,
            pos: 0,
            total_read: 0,
        };
        let limit = 1_024_usize;
        let err = WorldModelCheckpoint::from_bounded_reader(&mut reader, limit, |bytes| {
            serde_json::from_slice::<WorldModelCheckpoint>(bytes)
        })
        .unwrap_err();
        assert!(matches!(
            err,
            CheckpointReadError::InputTooLarge { limit: 1_024 }
        ));
        assert!(
            reader.total_read <= limit + 1,
            "bounded reader pulled {} bytes (> limit + 1 = {})",
            reader.total_read,
            limit + 1
        );
    }
}
