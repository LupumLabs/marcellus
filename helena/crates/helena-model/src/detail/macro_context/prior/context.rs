use std::collections::VecDeque;
use std::path::Path;

use burn::prelude::*;
use helena::{Error, Fingerprint, RecipeFingerprint, Result};
use helena_dsp::HaarNormalization;

use super::super::CONTEXT_TOKENS;
use super::{
    CODE_FRAMES_PER_TOKEN, CodeIdentity, HaarMacroAttention, HaarMacroAttentionCheckpointMeta,
    HaarMacroAttentionSource, HaarMacroAttentionSourceIdentity, HaarMacroAttentionTeacher,
    HaarMacroPhysicalFeedbackStart, HaarMacroPredictedToken, HaarMacroPrior, HaarMacroPriorConfig,
    HaarMacroPriorSourceIdentity, HaarMacroPriorState, MAX_HAAR_MACRO_PRIOR_LANES, MODEL_CHANNELS,
    load_haar_macro_attention_with_weights_fingerprint, repack_codes, slice_physical_tokens,
    unpack_codes, validate_feedback_teacher, validate_physical_feedback_extent,
};
use crate::detail::{BandCodeSet, BandSignalSet};

const MAX_PRIOR_ATTENTION_SCORES: usize = 8_388_608;
pub(super) const MAX_PRIOR_ROLLOUT_ATTENTION_SCORES: usize = 33_554_432;
pub(super) const MAX_PRIOR_PHYSICAL_FEEDBACK_VALUES: usize = 8_388_608;
const MAX_PRIOR_STOCHASTIC_EVALUATION_ATTENTION_SCORES: usize = 134_217_728;
const MAX_PRIOR_STOCHASTIC_EVALUATION_PHYSICAL_VALUES: usize = 67_108_864;

/// Positive generated-token budget for one physical-feedback stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HaarMacroPhysicalFeedbackTokens(usize);

impl HaarMacroPhysicalFeedbackTokens {
    /// Bound a declared rollout to the fixed macro context.
    pub fn new(tokens: usize) -> Result<Self> {
        if tokens == 0 || tokens >= CONTEXT_TOKENS {
            return Err(Error::validation(format!(
                "physical feedback tokens must be in 1..{}, got {tokens}",
                CONTEXT_TOKENS
            )));
        }
        Ok(Self(tokens))
    }

    /// Generated tokens in the declared rollout.
    pub const fn get(self) -> usize {
        self.0
    }
}

/// Authenticate and freeze the exact trained attention checkpoint used by a prior.
pub fn load_haar_macro_prior_context(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    expected_source: &HaarMacroAttentionSource,
    device: &Device,
) -> Result<(HaarMacroAttentionCheckpointMeta, HaarMacroPriorContext)> {
    let (meta, attention, _) = load_haar_macro_attention_with_weights_fingerprint(
        dir,
        expected_recipe,
        expected_source,
        device,
    )?;
    let context = HaarMacroPriorContext::from_loaded(&meta, attention)?;
    Ok((meta, context))
}

pub(super) fn validate_prior_prefix_extent(
    batch: usize,
    tokens: usize,
    context_tokens: usize,
    heads: usize,
) -> Result<()> {
    if !(1..=MAX_HAAR_MACRO_PRIOR_LANES).contains(&batch) {
        return Err(Error::validation(format!(
            "macro prior prefix batch must be in 1..={MAX_HAAR_MACRO_PRIOR_LANES}, got {batch}"
        )));
    }
    if tokens == 0 || tokens >= context_tokens {
        return Err(Error::validation(format!(
            "macro prior prefix tokens must be in 1..{context_tokens}, got {tokens}"
        )));
    }
    validate_prior_attention_extent(batch, tokens, heads)
}

/// Frozen causal feature capability derived from one trained attention sidecar.
#[derive(Debug)]
pub struct HaarMacroPriorContext {
    attention: HaarMacroAttention,
    normalization: HaarNormalization,
    source_identity: HaarMacroPriorSourceIdentity,
}

/// One prefix-conditioned continuation after the authenticated frozen correction path.
pub struct HaarMacroCorrectedStep {
    prefix: BandCodeSet,
    token: BandCodeSet,
    decoder_source: HaarMacroAttentionSourceIdentity,
}

impl HaarMacroCorrectedStep {
    pub(crate) fn into_parts(self) -> (HaarMacroAttentionSourceIdentity, BandCodeSet, BandCodeSet) {
        (self.decoder_source, self.prefix, self.token)
    }
}

impl HaarMacroPriorContext {
    pub(in crate::detail::macro_context::prior) fn from_loaded(
        meta: &HaarMacroAttentionCheckpointMeta,
        attention: HaarMacroAttention,
    ) -> Result<Self> {
        attention.validate_source_marker()?;
        if attention.config() != meta.config
            || attention.source_identity() != meta.source.identity()?
            || attention.normalization() != meta.source.probe().normalization.fingerprint()
        {
            return Err(Error::Checkpoint(
                "macro prior context does not match its attention checkpoint".to_owned(),
            ));
        }
        Ok(Self::from_identity(
            attention,
            meta.source.probe().normalization.clone(),
            HaarMacroPriorSourceIdentity(Fingerprint::of(meta)?),
        ))
    }

    pub(in crate::detail::macro_context::prior) fn from_identity(
        attention: HaarMacroAttention,
        normalization: HaarNormalization,
        source_identity: HaarMacroPriorSourceIdentity,
    ) -> Self {
        debug_assert_eq!(attention.normalization(), normalization.fingerprint());
        Self {
            attention: attention.no_grad(),
            normalization,
            source_identity,
        }
    }

    /// Initialize a trainable prior branded to this context source.
    pub fn init_prior(&self, config: HaarMacroPriorConfig) -> Result<HaarMacroPrior> {
        config.init(
            self.source_identity,
            &self.normalization,
            &self.attention.source_marker.device(),
        )
    }

    /// Exact attention checkpoint authenticated into this context.
    pub const fn source_identity(&self) -> HaarMacroPriorSourceIdentity {
        self.source_identity
    }

    /// Haar teacher checkpoint authenticated by the frozen attention context.
    pub fn teacher_source_identity(&self) -> super::HaarMacroAttentionSourceIdentity {
        self.attention.source_identity()
    }

    /// Normalization identity shared by the attention context and Haar teacher.
    pub fn normalization(&self) -> helena_dsp::HaarNormalizationFingerprint {
        self.attention.normalization()
    }

    /// Exact authenticated normalization used by physical-output topologies.
    pub const fn normalization_artifact(&self) -> &HaarNormalization {
        &self.normalization
    }

    /// Device shared by the frozen context and any prior it initializes.
    pub fn device(&self) -> Device {
        self.attention.source_marker.device()
    }

    /// Mint an unprimed physical-feedback stream bound to this exact context.
    pub fn physical_feedback_start(
        &self,
        teacher: &HaarMacroAttentionTeacher,
        batch: usize,
        target_tokens: HaarMacroPhysicalFeedbackTokens,
    ) -> Result<HaarMacroPhysicalFeedbackStart> {
        HaarMacroPriorConfig::default().validate_prefix_extent(batch, 1)?;
        let device = self.device();
        validate_feedback_teacher(
            self.teacher_source_identity(),
            self.normalization(),
            &device,
            teacher.source_identity(),
            teacher.normalization(),
            teacher.device(),
        )?;
        Ok(HaarMacroPhysicalFeedbackStart {
            encoder: teacher.empty_encoder_state(batch)?,
            source_identity: self.source_identity,
            batch,
            target_tokens,
            device,
        })
    }

    /// Preflight a complete direct-physical rollout before tensor execution.
    pub fn validate_physical_feedback_rollout(
        &self,
        batch: usize,
        prefix_tokens: usize,
        target_tokens: HaarMacroPhysicalFeedbackTokens,
    ) -> Result<()> {
        validate_physical_feedback_extent(
            batch,
            prefix_tokens,
            target_tokens.get(),
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )
    }

    /// Preflight paired true-prefix and physical-feedback samples as one request.
    pub fn validate_stochastic_physical_evaluation_extent(
        &self,
        batch: usize,
        prefix_tokens: usize,
        target_tokens: HaarMacroPhysicalFeedbackTokens,
        sample_count: usize,
    ) -> Result<()> {
        if sample_count == 0 {
            return Err(Error::validation(
                "stochastic physical evaluation needs at least one sample",
            ));
        }
        validate_prior_prefix_extent(
            batch,
            prefix_tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        let end_tokens = prefix_tokens
            .checked_add(target_tokens.get())
            .filter(|tokens| *tokens <= self.attention.shape.context_tokens)
            .ok_or_else(|| Error::validation("stochastic physical evaluation exceeds context"))?;
        let observation_passes = sample_count
            .checked_mul(2)
            .and_then(|passes| passes.checked_add(1))
            .ok_or_else(|| Error::validation("stochastic evaluation pass count overflows usize"))?;
        let attention_scores = (prefix_tokens..end_tokens)
            .try_fold(0usize, |total, tokens| {
                rollout_prefix_attention_scores(batch, tokens, self.attention.shape.heads)
                    .and_then(|scores| total.checked_add(scores))
            })
            .and_then(|scores| scores.checked_mul(observation_passes))
            .ok_or_else(|| Error::validation("stochastic evaluation work overflows usize"))?;
        if attention_scores > MAX_PRIOR_STOCHASTIC_EVALUATION_ATTENTION_SCORES {
            return Err(Error::validation(format!(
                "stochastic physical evaluation needs {attention_scores} attention-score evaluations but the aggregate bound is {MAX_PRIOR_STOCHASTIC_EVALUATION_ATTENTION_SCORES}"
            )));
        }
        let physical_values = batch
            .checked_mul(end_tokens)
            .and_then(|values| values.checked_mul(4 * 256))
            .and_then(|values| values.checked_mul(sample_count))
            .ok_or_else(|| {
                Error::validation("stochastic evaluation feedback work overflows usize")
            })?;
        if physical_values > MAX_PRIOR_STOCHASTIC_EVALUATION_PHYSICAL_VALUES {
            return Err(Error::validation(format!(
                "stochastic physical evaluation needs {physical_values} feedback values but the aggregate bound is {MAX_PRIOR_STOCHASTIC_EVALUATION_PHYSICAL_VALUES}"
            )));
        }
        Ok(())
    }

    /// Encode a non-empty prefix without admitting the token to be predicted.
    pub fn observe_prefix(&self, codes: BandCodeSet) -> Result<HaarMacroPriorState> {
        codes.validate_device(&self.device())?;
        self.attention.validate_codes(&codes)?;
        let frames = codes.frames();
        if frames == 0 || !frames.is_multiple_of(CODE_FRAMES_PER_TOKEN) {
            return Err(Error::validation(format!(
                "macro prior prefix needs a positive multiple of {CODE_FRAMES_PER_TOKEN} code frames"
            )));
        }
        let tokens = frames / CODE_FRAMES_PER_TOKEN;
        validate_prior_prefix_extent(
            codes.batch(),
            tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        let (identity, fine) = unpack_codes(codes);
        let encoded = self.attention.encode_tokens(fine);
        let mut memory = VecDeque::with_capacity(tokens);
        let mut latest = None;
        for index in 0..tokens {
            let (attended, record) = self
                .attention
                .attend_one(encoded.clone().narrow(1, index, 1), &memory);
            memory.push_back(record);
            latest = Some(attended);
        }
        let attended = latest
            .ok_or_else(|| Error::validation("macro prior prefix must not be empty"))?
            .reshape([identity.batch, MODEL_CHANNELS]);
        Ok(HaarMacroPriorState {
            context: attended,
            output: CodeIdentity {
                config: identity.config,
                original_len: identity.config.block_samples() * CODE_FRAMES_PER_TOKEN,
                normalization: identity.normalization,
                batch: identity.batch,
                frames: CODE_FRAMES_PER_TOKEN,
            },
            source_identity: self.source_identity,
        })
    }

    /// Retain an exact causal prefix from a longer source-matched code sequence.
    pub fn causal_prefix(&self, codes: BandCodeSet, tokens: usize) -> Result<BandCodeSet> {
        self.attention.validate_codes(&codes)?;
        validate_prior_prefix_extent(
            codes.batch(),
            tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        let frames = tokens
            .checked_mul(CODE_FRAMES_PER_TOKEN)
            .ok_or_else(|| Error::validation("macro prior prefix frames overflow usize"))?;
        if frames > codes.frames() {
            return Err(Error::validation(format!(
                "macro prior prefix needs {frames} code frames but the source has {}",
                codes.frames()
            )));
        }
        let (mut identity, packed) = unpack_codes(codes);
        identity.original_len = identity
            .config
            .block_samples()
            .checked_mul(frames)
            .ok_or_else(|| Error::validation("macro prior prefix samples overflow usize"))?;
        identity.frames = frames;
        repack_codes(identity, packed.narrow(2, 0, frames))
    }

    /// Select the one complete token immediately following a causal prefix.
    pub fn next_token(&self, codes: BandCodeSet, prefix_tokens: usize) -> Result<BandCodeSet> {
        self.attention.validate_codes(&codes)?;
        validate_prior_prefix_extent(
            codes.batch(),
            prefix_tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        let start = prefix_tokens
            .checked_mul(CODE_FRAMES_PER_TOKEN)
            .ok_or_else(|| Error::validation("macro prior target offset overflows usize"))?;
        let end = start
            .checked_add(CODE_FRAMES_PER_TOKEN)
            .ok_or_else(|| Error::validation("macro prior target extent overflows usize"))?;
        if end > codes.frames() {
            return Err(Error::validation(format!(
                "macro prior target ends at code frame {end} but the source has {}",
                codes.frames()
            )));
        }
        let (mut identity, packed) = unpack_codes(codes);
        identity.original_len = identity
            .config
            .block_samples()
            .checked_mul(CODE_FRAMES_PER_TOKEN)
            .ok_or_else(|| Error::validation("macro prior target samples overflow usize"))?;
        identity.frames = CODE_FRAMES_PER_TOKEN;
        repack_codes(identity, packed.narrow(2, start, CODE_FRAMES_PER_TOKEN))
    }

    /// Retain the complete physical prefix corresponding to causal code tokens.
    pub fn physical_prefix(&self, bands: BandSignalSet, tokens: usize) -> Result<BandSignalSet> {
        self.validate_physical_source(&bands)?;
        validate_prior_prefix_extent(
            bands.batch(),
            tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        slice_physical_tokens(bands, 0, tokens)
    }

    /// Select the complete physical token immediately following a causal prefix.
    pub fn next_physical_token(
        &self,
        bands: BandSignalSet,
        prefix_tokens: usize,
    ) -> Result<BandSignalSet> {
        self.validate_physical_source(&bands)?;
        validate_prior_prefix_extent(
            bands.batch(),
            prefix_tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        slice_physical_tokens(bands, prefix_tokens, 1)
    }

    fn validate_physical_source(&self, bands: &BandSignalSet) -> Result<()> {
        bands.validate_device(&self.device())?;
        if bands.normalization() != self.normalization() {
            return Err(Error::validation(
                "physical macro sequence does not match its prior normalization",
            ));
        }
        Ok(())
    }

    /// Append one prediction minted by this exact attention context.
    pub fn append_prediction(
        &self,
        prefix: BandCodeSet,
        prediction: HaarMacroPredictedToken,
    ) -> Result<BandCodeSet> {
        self.attention.validate_codes(&prefix)?;
        if prediction.source_identity != self.source_identity {
            return Err(Error::validation(
                "macro prior prediction belongs to a different attention source",
            ));
        }
        self.append_token_codes(prefix, prediction.codes)
    }

    /// Correct one source-branded prediction under the exact true prefix.
    pub fn correct_prediction_one_step(
        &self,
        prefix: BandCodeSet,
        prediction: HaarMacroPredictedToken,
    ) -> Result<HaarMacroCorrectedStep> {
        let prefix_tokens = prefix.frames() / CODE_FRAMES_PER_TOKEN;
        let continued = self.append_prediction(prefix, prediction)?;
        self.correct_one_step(continued, prefix_tokens)
    }

    /// Correct one true target token under the exact true prefix.
    pub fn correct_target_one_step(
        &self,
        prefix: BandCodeSet,
        target: BandCodeSet,
    ) -> Result<HaarMacroCorrectedStep> {
        let prefix_tokens = prefix.frames() / CODE_FRAMES_PER_TOKEN;
        let continued = self.append_token_codes(prefix, target)?;
        self.correct_one_step(continued, prefix_tokens)
    }

    pub(in crate::detail::macro_context::prior) fn append_token_codes(
        &self,
        prefix: BandCodeSet,
        token: BandCodeSet,
    ) -> Result<BandCodeSet> {
        self.attention.validate_codes(&prefix)?;
        self.attention.validate_codes(&token)?;
        if prefix.frames() == 0 || !prefix.frames().is_multiple_of(CODE_FRAMES_PER_TOKEN) {
            return Err(Error::validation(format!(
                "macro prior continuation prefix needs a positive multiple of {CODE_FRAMES_PER_TOKEN} code frames"
            )));
        }
        validate_prior_prefix_extent(
            prefix.batch(),
            prefix.frames() / CODE_FRAMES_PER_TOKEN,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        let (mut prefix_identity, prefix) = unpack_codes(prefix);
        let (token_identity, token) = unpack_codes(token);
        if prefix_identity.config != token_identity.config
            || prefix_identity.normalization != token_identity.normalization
            || prefix_identity.batch != token_identity.batch
            || token_identity.frames != CODE_FRAMES_PER_TOKEN
        {
            return Err(Error::validation(
                "macro prior token does not match its continuation prefix",
            ));
        }
        prefix_identity.frames = prefix_identity
            .frames
            .checked_add(token_identity.frames)
            .ok_or_else(|| Error::validation("macro prior continuation frames overflow usize"))?;
        prefix_identity.original_len = prefix_identity
            .original_len
            .checked_add(token_identity.original_len)
            .ok_or_else(|| Error::validation("macro prior continuation samples overflow usize"))?;
        repack_codes(prefix_identity, Tensor::cat(vec![prefix, token], 2))
    }

    fn correct_one_step(
        &self,
        continued: BandCodeSet,
        prefix_tokens: usize,
    ) -> Result<HaarMacroCorrectedStep> {
        validate_one_step_correction_extent(
            continued.batch(),
            prefix_tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        let corrected = self.correct(continued)?;
        let prefix = self.causal_prefix(corrected.clone(), prefix_tokens)?;
        let token = self.next_token(corrected, prefix_tokens)?;
        Ok(HaarMacroCorrectedStep {
            prefix,
            token,
            decoder_source: self.attention.source_identity(),
        })
    }

    /// Apply the frozen source attention to a complete generated sequence.
    pub fn correct(&self, codes: BandCodeSet) -> Result<BandCodeSet> {
        self.attention.forward(codes)
    }

    /// Preflight repeated prefix observations and full-sequence corrections.
    pub fn validate_rollout_extent(
        &self,
        batch: usize,
        prefix_tokens: usize,
        target_tokens: usize,
        observation_passes: usize,
        correction_passes: usize,
    ) -> Result<()> {
        if target_tokens == 0 || observation_passes == 0 || correction_passes == 0 {
            return Err(Error::validation(
                "macro prior rollout needs positive target, observation, and correction counts",
            ));
        }
        let end_tokens = prefix_tokens
            .checked_add(target_tokens)
            .ok_or_else(|| Error::validation("macro prior rollout tokens overflow usize"))?;
        if end_tokens > self.attention.shape.context_tokens {
            return Err(Error::validation(format!(
                "macro prior rollout ends at token {end_tokens}, beyond the {}-token context",
                self.attention.shape.context_tokens
            )));
        }
        validate_prior_prefix_extent(
            batch,
            prefix_tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        let observed_scores = (prefix_tokens..end_tokens).try_fold(0usize, |total, tokens| {
            rollout_prefix_attention_scores(batch, tokens, self.attention.shape.heads)
                .and_then(|scores| total.checked_add(scores))
        });
        let observed_scores = observed_scores
            .and_then(|scores| scores.checked_mul(observation_passes))
            .ok_or_else(|| Error::validation("macro prior rollout work overflows usize"))?;
        let correction_scores =
            full_attention_scores(batch, end_tokens, self.attention.shape.heads)
                .and_then(|scores| scores.checked_mul(correction_passes))
                .ok_or_else(|| Error::validation("macro prior correction work overflows usize"))?;
        let scores = observed_scores
            .checked_add(correction_scores)
            .ok_or_else(|| Error::validation("macro prior evaluation work overflows usize"))?;
        if scores > MAX_PRIOR_ROLLOUT_ATTENTION_SCORES {
            return Err(Error::validation(format!(
                "macro prior rollout needs {scores} attention-score evaluations but the aggregate bound is {MAX_PRIOR_ROLLOUT_ATTENTION_SCORES}"
            )));
        }
        Ok(())
    }

    /// Preflight one prediction pass and both correction branches used by training.
    pub fn validate_deployed_one_step_extent(
        &self,
        batch: usize,
        prefix_tokens: usize,
    ) -> Result<()> {
        validate_prior_prefix_extent(
            batch,
            prefix_tokens,
            self.attention.shape.context_tokens,
            self.attention.shape.heads,
        )?;
        let corrected_tokens = prefix_tokens
            .checked_add(1)
            .ok_or_else(|| Error::validation("macro prior corrected extent overflows usize"))?;
        let observed =
            rollout_prefix_attention_scores(batch, prefix_tokens, self.attention.shape.heads)
                .ok_or_else(|| Error::validation("macro prior observation work overflows usize"))?;
        let corrected = full_attention_scores(batch, corrected_tokens, self.attention.shape.heads)
            .and_then(|scores| scores.checked_mul(2))
            .ok_or_else(|| Error::validation("macro prior correction work overflows usize"))?;
        let scores = observed
            .checked_add(corrected)
            .ok_or_else(|| Error::validation("macro prior one-step work overflows usize"))?;
        if scores > MAX_PRIOR_ROLLOUT_ATTENTION_SCORES {
            return Err(Error::validation(format!(
                "macro prior deployed one-step objective needs {scores} attention-score evaluations but the aggregate bound is {MAX_PRIOR_ROLLOUT_ATTENTION_SCORES}"
            )));
        }
        Ok(())
    }
}

pub(super) fn validate_one_step_correction_extent(
    batch: usize,
    prefix_tokens: usize,
    context_tokens: usize,
    heads: usize,
) -> Result<()> {
    validate_prior_prefix_extent(batch, prefix_tokens, context_tokens, heads)?;
    let corrected_tokens = prefix_tokens
        .checked_add(1)
        .ok_or_else(|| Error::validation("macro prior corrected extent overflows usize"))?;
    let scores = full_attention_scores(batch, corrected_tokens, heads)
        .ok_or_else(|| Error::validation("macro prior correction work overflows usize"))?;
    if scores > MAX_PRIOR_ATTENTION_SCORES {
        return Err(Error::validation(format!(
            "macro prior correction needs {scores} attention-score evaluations but the bound is {MAX_PRIOR_ATTENTION_SCORES}"
        )));
    }
    Ok(())
}

pub(super) fn rollout_prefix_attention_scores(
    batch: usize,
    tokens: usize,
    heads: usize,
) -> Option<usize> {
    tokens
        .checked_add(1)
        .and_then(|value| tokens.checked_mul(value))
        .map(|value| value / 2)
        .and_then(|value| value.checked_mul(batch))
        .and_then(|value| value.checked_mul(heads))
}

pub(super) fn full_attention_scores(batch: usize, tokens: usize, heads: usize) -> Option<usize> {
    tokens
        .checked_mul(tokens)
        .and_then(|value| value.checked_mul(batch))
        .and_then(|value| value.checked_mul(heads))
}

pub(super) fn validate_prior_attention_extent(
    batch: usize,
    tokens: usize,
    heads: usize,
) -> Result<()> {
    let scores = rollout_prefix_attention_scores(batch, tokens, heads)
        .ok_or_else(|| Error::validation("macro prior attention work overflows usize"))?;
    if scores > MAX_PRIOR_ATTENTION_SCORES {
        return Err(Error::validation(format!(
            "macro prior attention needs {scores} score evaluations but the bound is {MAX_PRIOR_ATTENTION_SCORES}"
        )));
    }
    Ok(())
}
