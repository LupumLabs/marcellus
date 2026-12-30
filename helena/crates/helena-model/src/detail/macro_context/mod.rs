use std::sync::atomic::{AtomicU64, Ordering};

use burn::module::Param;
use burn::nn::{LayerNorm, LayerNormConfig, Linear, LinearConfig};
use burn::prelude::*;
use burn::tensor::FloatDType;
use burn::tensor::activation::{gelu, tanh};
use helena::{Error, Result};
use helena_dsp::HaarNormalizationFingerprint;

use super::{BandCodeSet, HaarDetailProbeConfig};

mod cache;
mod checkpoint;
mod config;
mod prior;

pub use cache::HaarMacroAttentionCache;
pub use checkpoint::{
    HAAR_MACRO_ATTENTION_META_FILE, HAAR_MACRO_ATTENTION_SIDECAR_SCHEMA,
    HaarMacroAttentionCheckpointMeta, HaarMacroAttentionDecoder, HaarMacroAttentionEncoderState,
    HaarMacroAttentionSource, HaarMacroAttentionTeacher, load_haar_macro_attention,
    load_haar_macro_attention_with_weights_fingerprint,
};
#[cfg(test)]
use config::MLP_CHANNELS;
use config::{
    ATTENTION_HEADS, CODE_FRAMES_PER_TOKEN, CONTEXT_TOKENS, MODEL_CHANNELS, MacroAttentionShape,
};
pub use config::{
    HaarMacroAttentionConfig, HaarMacroAttentionSourceIdentity, HaarMacroAttentionTopology,
};
pub use prior::{
    HAAR_MACRO_INNOVATION_DRAW_POLICY, HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA,
    HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED, HAAR_MACRO_PRIOR_META_FILE,
    HAAR_MACRO_PRIOR_SIDECAR_SCHEMA, HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA,
    HaarMacroCorrectedStep, HaarMacroFactorizedPhysicalPrediction, HaarMacroInnovation,
    HaarMacroInnovationDrawPolicy, HaarMacroInnovationSeed, HaarMacroInnovationStream,
    HaarMacroNoise, HaarMacroPhysicalFeedbackStart, HaarMacroPhysicalFeedbackState,
    HaarMacroPhysicalFeedbackTokens, HaarMacroPhysicalPrediction,
    HaarMacroPredictedFactorizedPhysicalToken, HaarMacroPredictedPhysicalToken,
    HaarMacroPredictedStochasticPhysicalToken, HaarMacroPredictedToken, HaarMacroPrior,
    HaarMacroPriorCalibrationDiagnostics, HaarMacroPriorCheckpointMeta, HaarMacroPriorConfig,
    HaarMacroPriorContext, HaarMacroPriorObjectiveProfile, HaarMacroPriorPrediction,
    HaarMacroPriorSource, HaarMacroPriorSourceIdentity, HaarMacroPriorState,
    HaarMacroPriorTokenDiagnostics, HaarMacroPriorTopology, HaarMacroStochasticPhysicalSupport,
    load_haar_macro_prior, load_haar_macro_prior_context, physical_haar_energy_distance,
};

const MAX_CODE_CORRECTION: f64 = 1.0;
const MASK_SCORE: f32 = f32::NEG_INFINITY;

static NEXT_MACRO_ATTENTION_ID: AtomicU64 = AtomicU64::new(1);

fn next_macro_attention_id() -> u64 {
    NEXT_MACRO_ATTENTION_ID.fetch_add(1, Ordering::Relaxed)
}

/// Macro-rate causal correction over an otherwise complete fine Haar code path.
#[derive(Module, Debug)]
pub struct HaarMacroAttention {
    token_in: Linear,
    query_norm: LayerNorm,
    to_q: Linear,
    to_k: Linear,
    to_v: Linear,
    to_out: Linear,
    mlp_norm: LayerNorm,
    mlp_in: Linear,
    mlp_out: Linear,
    fine_norm: LayerNorm,
    fine_in: Linear,
    context_gate: Linear,
    correction: Linear,
    source_marker: Param<Tensor<1>>,
    raw_gain: Param<Tensor<1>>,
    #[module(skip)]
    config: HaarMacroAttentionConfig,
    #[module(skip)]
    shape: MacroAttentionShape,
    #[module(skip)]
    normalization: HaarNormalizationFingerprint,
    #[module(skip)]
    source_identity: HaarMacroAttentionSourceIdentity,
    #[module(skip)]
    instance_id: u64,
}

impl HaarMacroAttention {
    fn try_init_with(
        config: HaarMacroAttentionConfig,
        shape: MacroAttentionShape,
        normalization: HaarNormalizationFingerprint,
        source_identity: HaarMacroAttentionSourceIdentity,
        device: &Device,
    ) -> Result<Self> {
        let joint_channels = joint_code_channels();
        shape.validate(joint_channels)?;
        let token_width = joint_channels * shape.code_frames_per_token;
        let linear = |input, output| LinearConfig::new(input, output).init(device);
        Ok(Self {
            token_in: linear(token_width, shape.model_channels),
            query_norm: LayerNormConfig::new(shape.model_channels).init(device),
            to_q: linear(shape.model_channels, shape.model_channels),
            to_k: linear(shape.model_channels, shape.model_channels),
            to_v: linear(shape.model_channels, shape.model_channels),
            to_out: linear(shape.model_channels, shape.model_channels),
            mlp_norm: LayerNormConfig::new(shape.model_channels).init(device),
            mlp_in: linear(shape.model_channels, shape.mlp_channels),
            mlp_out: linear(shape.mlp_channels, shape.model_channels),
            fine_norm: LayerNormConfig::new(joint_channels).init(device),
            fine_in: linear(joint_channels, shape.model_channels),
            context_gate: LinearConfig::new(shape.model_channels, shape.model_channels)
                .with_bias(false)
                .init(device),
            correction: LinearConfig::new(shape.model_channels, joint_channels)
                .with_bias(false)
                .init(device),
            source_marker: Param::from_data(source_identity.marker(), device)
                .set_require_grad(false),
            raw_gain: Param::from_tensor(Tensor::zeros([1], device)),
            config,
            shape,
            normalization,
            source_identity,
            instance_id: next_macro_attention_id(),
        })
    }

    /// Immutable topology identity for this sidecar.
    pub const fn config(&self) -> HaarMacroAttentionConfig {
        self.config
    }

    /// Normalization artifact required by every input code set.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Exact teacher checkpoint identity this sidecar may be published against.
    pub const fn source_identity(&self) -> HaarMacroAttentionSourceIdentity {
        self.source_identity
    }

    pub(crate) fn validate_source_marker(&self) -> Result<()> {
        let actual = self
            .source_marker
            .val()
            .try_into_data()
            .map_err(burn::tensor::TensorReadError::from)
            .and_then(|data| data.try_into_vec::<f32>().map_err(Into::into))
            .map_err(|error| Error::validation(format!("invalid source marker: {error}")))?;
        if actual.as_slice() != self.source_identity.marker() {
            return Err(Error::Checkpoint(
                "macro attention weights carry a different Haar teacher identity".to_owned(),
            ));
        }
        Ok(())
    }

    /// Correct a complete sequence while preserving the fine code route.
    pub fn forward(&self, codes: BandCodeSet) -> Result<BandCodeSet> {
        self.validate_codes(&codes)?;
        let frames = codes.frames();
        if !frames.is_multiple_of(self.shape.code_frames_per_token) {
            return Err(Error::validation(format!(
                "macro attention full-sequence input needs a multiple of {} code frames",
                self.shape.code_frames_per_token
            )));
        }
        let tokens = frames / self.shape.code_frames_per_token;
        if tokens > self.shape.context_tokens {
            return Err(Error::validation(format!(
                "macro attention input has {tokens} records but the bounded memory holds {}",
                self.shape.context_tokens
            )));
        }
        let (identity, fine) = unpack_codes(codes);
        let macro_tokens = self.encode_tokens(fine.clone());
        let attended = self.attend_full(macro_tokens);
        let corrections = self.fine_correction(fine.clone(), self.shift_context(attended, frames));
        repack_codes(identity, fine + corrections)
    }

    fn validate_codes(&self, codes: &BandCodeSet) -> Result<()> {
        if codes.config() != HaarDetailProbeConfig::four_channel_v1() {
            return Err(Error::validation(
                "macro attention requires four_channel_v1 Haar codes",
            ));
        }
        if codes.normalization() != self.normalization {
            return Err(Error::validation(format!(
                "macro attention normalization {} does not match codes {}",
                self.normalization,
                codes.normalization()
            )));
        }
        crate::validate_module_placement(self, &codes.device(), codes.low().tensor().dtype())
    }

    fn encode_tokens(&self, fine: Tensor<3>) -> Tensor<3> {
        let [batch, channels, frames] = fine.dims();
        let tokens = frames / self.shape.code_frames_per_token;
        self.token_in.forward(
            fine.reshape([batch, channels, tokens, self.shape.code_frames_per_token])
                .swap_dims(1, 2)
                .reshape([batch, tokens, channels * self.shape.code_frames_per_token]),
        )
    }

    fn attend_full(&self, tokens: Tensor<3>) -> Tensor<3> {
        let [batch, len, channels] = tokens.dims();
        let head_dim = channels / self.shape.heads;
        let q = split_heads(
            self.to_q.forward(self.query_norm.forward(tokens.clone())),
            batch,
            len,
            self.shape.heads,
            head_dim,
        );
        let k = split_heads(
            self.to_k.forward(tokens.clone()),
            batch,
            len,
            self.shape.heads,
            head_dim,
        );
        let v = split_heads(
            self.to_v.forward(tokens.clone()),
            batch,
            len,
            self.shape.heads,
            head_dim,
        );
        let mut scores = q
            .matmul(k.swap_dims(2, 3))
            .mul_scalar(1.0 / (head_dim as f32).sqrt());
        let (bias, future) = full_age_bias_and_mask(
            batch,
            self.shape.heads,
            len,
            &tokens.device(),
            tokens.dtype().into(),
        );
        scores = scores - bias;
        let context = crate::index_safe_softmax(scores.mask_fill(future, MASK_SCORE), 3).matmul(v);
        self.finish_attention(tokens, merge_heads(context, batch, len, channels))
    }

    fn finish_attention(&self, residual: Tensor<3>, context: Tensor<3>) -> Tensor<3> {
        let attended = residual + self.to_out.forward(context);
        attended.clone()
            + self
                .mlp_out
                .forward(gelu(self.mlp_in.forward(self.mlp_norm.forward(attended))))
    }

    fn fine_correction(&self, fine: Tensor<3>, context: Tensor<3>) -> Tensor<3> {
        let [batch, channels, frames] = fine.dims();
        let gain = tanh(self.raw_gain.val())
            .mul_scalar(MAX_CODE_CORRECTION)
            .reshape([1, 1, 1]);
        let local = gelu(
            self.fine_in
                .forward(self.fine_norm.forward(fine.swap_dims(1, 2))),
        );
        let gated = local * tanh(self.context_gate.forward(context));
        tanh(self.correction.forward(gated))
            .mul(gain)
            .swap_dims(1, 2)
            .reshape([batch, channels, frames])
    }

    fn shift_context(&self, attended: Tensor<3>, fine_frames: usize) -> Tensor<3> {
        let [batch, tokens, channels] = attended.dims();
        let shifted = if tokens == 1 {
            attended.zeros_like()
        } else {
            Tensor::cat(
                vec![
                    Tensor::zeros([batch, 1, channels], (&attended.device(), attended.dtype())),
                    attended.narrow(1, 0, tokens - 1),
                ],
                1,
            )
        };
        shifted
            .unsqueeze_dim::<4>(2)
            .repeat_dim(2, self.shape.code_frames_per_token)
            .reshape([batch, fine_frames, channels])
    }

    #[cfg(test)]
    fn set_raw_gain(&mut self, gain: f64) {
        self.raw_gain = Param::from_tensor(self.raw_gain.val().ones_like().mul_scalar(gain));
    }
}

#[derive(Clone, Copy)]
struct CodeIdentity {
    config: HaarDetailProbeConfig,
    original_len: usize,
    normalization: HaarNormalizationFingerprint,
    batch: usize,
    frames: usize,
}

fn unpack_codes(codes: BandCodeSet) -> (CodeIdentity, Tensor<3>) {
    let identity = CodeIdentity {
        config: codes.config,
        original_len: codes.original_len,
        normalization: codes.normalization,
        batch: codes.batch(),
        frames: codes.frames(),
    };
    (
        identity,
        Tensor::cat(
            vec![
                codes.low.into_tensor(),
                codes.low_mid.into_tensor(),
                codes.high_mid.into_tensor(),
                codes.high.into_tensor(),
            ],
            1,
        ),
    )
}

fn repack_codes(identity: CodeIdentity, joint: Tensor<3>) -> Result<BandCodeSet> {
    let channels = identity.config.code_channels();
    let expected = [identity.batch, 4 * channels, identity.frames];
    if joint.dims() != expected {
        return Err(Error::shape(expected.to_vec(), joint.dims().to_vec()));
    }
    BandCodeSet::new(
        identity.config,
        identity.original_len,
        identity.normalization,
        joint.clone().narrow(1, 0, channels),
        joint.clone().narrow(1, channels, channels),
        joint.clone().narrow(1, 2 * channels, channels),
        joint.narrow(1, 3 * channels, channels),
    )
}

const fn joint_code_channels() -> usize {
    4 * HaarDetailProbeConfig::four_channel_v1().code_channels()
}

fn split_heads(
    tensor: Tensor<3>,
    batch: usize,
    len: usize,
    heads: usize,
    head_dim: usize,
) -> Tensor<4> {
    tensor
        .reshape([batch, len, heads, head_dim])
        .swap_dims(1, 2)
}

fn merge_heads(tensor: Tensor<4>, batch: usize, len: usize, channels: usize) -> Tensor<3> {
    tensor.swap_dims(1, 2).reshape([batch, len, channels])
}

fn token_positions(len: usize, device: &Device) -> Tensor<1, Int> {
    // The bounded context and all signed pairwise distances fit in I32.
    Tensor::arange(0..len as i64, (device, burn::tensor::DType::I32))
}

fn full_age_bias_and_mask(
    batch: usize,
    heads: usize,
    len: usize,
    device: &Device,
    dtype: FloatDType,
) -> (Tensor<4>, Tensor<4, Bool>) {
    let positions = token_positions(len, device);
    let distance = positions.clone().reshape([1, 1, len, 1]) - positions.reshape([1, 1, 1, len]);
    // Burn's triangular mask would recreate the indices in the default integer dtype.
    let future = distance
        .clone()
        .lower_scalar(0)
        .expand([batch, heads, len, len]);
    let bias = distance
        .cast(dtype)
        .clamp_min(0.0)
        .expand([batch, heads, len, len])
        .mul(head_slopes(heads, device, dtype).reshape([1, heads, 1, 1]));
    (bias, future)
}

fn streaming_age_bias(
    batch: usize,
    heads: usize,
    len: usize,
    device: &Device,
    dtype: FloatDType,
) -> Tensor<4> {
    let ages = token_positions(len, device)
        .mul_scalar(-1)
        .add_scalar((len - 1) as i32)
        .cast(dtype)
        .reshape([1, 1, 1, len]);
    ages.expand([batch, heads, 1, len])
        .mul(head_slopes(heads, device, dtype).reshape([1, heads, 1, 1]))
}

fn head_slopes(heads: usize, device: &Device, dtype: FloatDType) -> Tensor<1> {
    let values = (0..heads)
        .map(|head| 1.0f32 / 16.0f32.powf(1.0 + 3.0 * head as f32 / (heads - 1).max(1) as f32))
        .collect::<Vec<_>>();
    Tensor::from_data(values.as_slice(), (device, dtype.into()))
}

#[cfg(test)]
mod tests;
