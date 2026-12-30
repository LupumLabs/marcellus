use burn::prelude::*;
use helena::{Error, Result};

use super::super::{
    HaarMacroAttentionEncoderState, HaarMacroAttentionSourceIdentity, HaarMacroAttentionTeacher,
};
use super::physical::deterministic_physical_diagnostics;
use super::{
    HaarMacroFactorizedPhysicalPrediction, HaarMacroInnovation, HaarMacroPhysicalFeedbackTokens,
    HaarMacroPhysicalPrediction, HaarMacroPredictedFactorizedPhysicalToken,
    HaarMacroPredictedPhysicalToken, HaarMacroPredictedStochasticPhysicalToken, HaarMacroPrior,
    HaarMacroPriorContext, HaarMacroPriorSourceIdentity, HaarMacroPriorState,
    HaarMacroPriorTokenDiagnostics, MAX_PRIOR_PHYSICAL_FEEDBACK_VALUES,
    MAX_PRIOR_ROLLOUT_ATTENTION_SCORES, rollout_prefix_attention_scores,
    validate_prior_prefix_extent,
};
use crate::detail::{BandCodeSet, BandSignalSet};
use crate::same_execution_device;

/// Unprimed source-bound encoder state that cannot accept generated feedback.
pub struct HaarMacroPhysicalFeedbackStart {
    pub(super) encoder: HaarMacroAttentionEncoderState,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
    pub(super) batch: usize,
    pub(super) target_tokens: HaarMacroPhysicalFeedbackTokens,
    pub(super) device: Device,
}

impl HaarMacroPhysicalFeedbackStart {
    /// Prime causal encoder history with the complete true physical prefix.
    pub fn prime(
        mut self,
        teacher: &HaarMacroAttentionTeacher,
        prefix: BandSignalSet,
    ) -> Result<HaarMacroPhysicalFeedbackState> {
        let token_samples =
            super::super::HaarMacroAttentionConfig::macro_64x1024_v1().token_waveform_samples();
        if !prefix.original_len().is_multiple_of(token_samples) {
            return Err(Error::validation(format!(
                "physical feedback prefix needs a positive multiple of {token_samples} waveform samples"
            )));
        }
        if prefix.batch() != self.batch {
            return Err(Error::shape(vec![self.batch], vec![prefix.batch()]));
        }
        if !same_execution_device(teacher.device(), &self.device) {
            return Err(Error::validation(
                "physical feedback teacher and stream must share one device",
            ));
        }
        prefix.validate_device(&self.device)?;
        let tokens = prefix.original_len() / token_samples;
        validate_physical_feedback_extent(
            self.batch,
            tokens,
            self.target_tokens.get(),
            super::super::CONTEXT_TOKENS,
            super::super::ATTENTION_HEADS,
        )?;
        let codes = teacher.encode_streaming(&mut self.encoder, prefix)?;
        Ok(HaarMacroPhysicalFeedbackState {
            encoder: self.encoder,
            source_identity: self.source_identity,
            codes,
            batch: self.batch,
            remaining_tokens: self.target_tokens.get(),
            target_tokens: self.target_tokens,
            device: self.device,
        })
    }

    /// Keep an empty stream empty. Idempotent.
    pub fn reset(mut self) -> Self {
        self.encoder.reset();
        self
    }
}

/// Primed source-bound encoder state for physical autoregressive feedback.
pub struct HaarMacroPhysicalFeedbackState {
    encoder: HaarMacroAttentionEncoderState,
    source_identity: HaarMacroPriorSourceIdentity,
    codes: BandCodeSet,
    batch: usize,
    remaining_tokens: usize,
    target_tokens: HaarMacroPhysicalFeedbackTokens,
    device: Device,
}

impl HaarMacroPhysicalFeedbackState {
    /// Borrow the complete raw-code prefix owned by this stream.
    pub const fn codes(&self) -> &BandCodeSet {
        &self.codes
    }

    /// Observe only this stream's current prefix under its exact context.
    pub fn observe(&self, context: &HaarMacroPriorContext) -> Result<HaarMacroPriorState> {
        if context.source_identity() != self.source_identity
            || !same_execution_device(&context.device(), &self.device)
        {
            return Err(Error::validation(
                "physical feedback stream belongs to a different prior context or device",
            ));
        }
        context.observe_prefix(self.codes.clone())
    }

    /// Predict, emit, encode, and append exactly one token to this stream.
    pub fn advance(
        &mut self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prior: &HaarMacroPrior,
    ) -> Result<HaarMacroPredictedPhysicalToken> {
        let prediction = self.prepare_advance(context, teacher, prior)?.mean()?;
        self.commit_advance(context, teacher, prediction)
    }

    /// Diagnose, emit, encode, and append one token as one state transition.
    pub fn advance_diagnosed(
        &mut self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prior: &HaarMacroPrior,
        target: BandSignalSet,
    ) -> Result<(
        HaarMacroPredictedPhysicalToken,
        HaarMacroPriorTokenDiagnostics,
    )> {
        self.validate_feedback_target(context, &target)?;
        let (prediction, diagnostics) = self
            .prepare_advance(context, teacher, prior)?
            .diagnose(target)?;
        let prediction = self.commit_advance(context, teacher, prediction)?;
        Ok((prediction, diagnostics))
    }

    /// Compose, normalize, encode, and append one factorized physical token.
    pub fn advance_factorized(
        &mut self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prior: &HaarMacroPrior,
    ) -> Result<HaarMacroPredictedFactorizedPhysicalToken> {
        let prediction = self
            .prepare_factorized_advance(context, teacher, prior)?
            .mean();
        let feedback = prediction.normalized(context.normalization_artifact())?;
        self.commit_bands(context, teacher, feedback)?;
        Ok(prediction)
    }

    /// Diagnose and atomically append one factorized physical token.
    pub fn advance_factorized_diagnosed(
        &mut self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prior: &HaarMacroPrior,
        target: BandSignalSet,
    ) -> Result<(
        HaarMacroPredictedFactorizedPhysicalToken,
        HaarMacroPriorTokenDiagnostics,
    )> {
        self.validate_feedback_target(context, &target)?;
        let prediction = self
            .prepare_factorized_advance(context, teacher, prior)?
            .mean();
        let feedback = prediction.normalized(context.normalization_artifact())?;
        let diagnostics = deterministic_physical_diagnostics(&feedback, target)?;
        self.commit_bands(context, teacher, feedback)?;
        Ok((prediction, diagnostics))
    }

    /// Sample, diagnose, encode, and append one stochastic physical token.
    pub fn advance_stochastic_diagnosed(
        &mut self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prior: &HaarMacroPrior,
        innovation: HaarMacroInnovation,
        target: BandSignalSet,
    ) -> Result<(
        HaarMacroPredictedStochasticPhysicalToken,
        HaarMacroPriorTokenDiagnostics,
    )> {
        self.validate_feedback_target(context, &target)?;
        self.validate_prepare_advance(context, teacher, prior)?;
        let prediction = prior.stochastic_physical_sample(self.observe(context)?, innovation)?;
        let diagnostics = deterministic_physical_diagnostics(prediction.bands(), target)?;
        self.commit_bands(context, teacher, prediction.bands().clone())?;
        Ok((prediction, diagnostics))
    }

    fn prepare_advance(
        &self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prior: &HaarMacroPrior,
    ) -> Result<HaarMacroPhysicalPrediction> {
        self.validate_prepare_advance(context, teacher, prior)?;
        prior.physical_prediction(self.observe(context)?)
    }

    fn prepare_factorized_advance(
        &self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prior: &HaarMacroPrior,
    ) -> Result<HaarMacroFactorizedPhysicalPrediction> {
        self.validate_prepare_advance(context, teacher, prior)?;
        prior.factorized_physical_prediction(self.observe(context)?)
    }

    fn validate_prepare_advance(
        &self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prior: &HaarMacroPrior,
    ) -> Result<()> {
        if self.remaining_tokens == 0 {
            return Err(Error::validation(
                "physical feedback stream exhausted its declared token budget",
            ));
        }
        let context_device = context.device();
        validate_feedback_advance(
            self.source_identity,
            context.source_identity(),
            context.teacher_source_identity(),
            context.normalization(),
            &context_device,
            teacher.source_identity(),
            teacher.normalization(),
            teacher.device(),
            prior.source_identity(),
            &prior.device(),
        )?;
        Ok(())
    }

    fn validate_feedback_target(
        &self,
        context: &HaarMacroPriorContext,
        target: &BandSignalSet,
    ) -> Result<()> {
        let token_samples =
            super::super::HaarMacroAttentionConfig::macro_64x1024_v1().token_waveform_samples();
        target.validate_device(&self.device)?;
        if target.batch() != self.batch
            || target.original_len() != token_samples
            || target.normalization() != context.normalization()
        {
            return Err(Error::validation(
                "physical feedback target does not match its stream token identity",
            ));
        }
        Ok(())
    }

    fn commit_advance(
        &mut self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        prediction: HaarMacroPredictedPhysicalToken,
    ) -> Result<HaarMacroPredictedPhysicalToken> {
        let bands = prediction.bands.clone();
        self.commit_bands(context, teacher, bands)?;
        Ok(prediction)
    }

    fn commit_bands(
        &mut self,
        context: &HaarMacroPriorContext,
        teacher: &HaarMacroAttentionTeacher,
        bands: BandSignalSet,
    ) -> Result<()> {
        let mut encoder = self.encoder.clone();
        let codes = teacher.encode_streaming(&mut encoder, bands)?;
        let continued = context.append_token_codes(self.codes.clone(), codes)?;
        self.encoder = encoder;
        self.codes = continued;
        self.remaining_tokens -= 1;
        Ok(())
    }

    /// Forget encoder history and require true-prefix priming again.
    pub fn reset(mut self) -> HaarMacroPhysicalFeedbackStart {
        self.encoder.reset();
        HaarMacroPhysicalFeedbackStart {
            encoder: self.encoder,
            source_identity: self.source_identity,
            batch: self.batch,
            target_tokens: self.target_tokens,
            device: self.device,
        }
    }
}

pub(super) fn validate_feedback_teacher(
    context_source: HaarMacroAttentionSourceIdentity,
    context_normalization: helena_dsp::HaarNormalizationFingerprint,
    context_device: &Device,
    teacher_source: HaarMacroAttentionSourceIdentity,
    teacher_normalization: helena_dsp::HaarNormalizationFingerprint,
    teacher_device: &Device,
) -> Result<()> {
    if teacher_source != context_source || teacher_normalization != context_normalization {
        return Err(Error::validation(
            "physical feedback teacher does not match its prior context",
        ));
    }
    if !same_execution_device(teacher_device, context_device) {
        return Err(Error::validation(
            "physical feedback teacher and prior context must share one device",
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_feedback_advance(
    stream_source: HaarMacroPriorSourceIdentity,
    context_source: HaarMacroPriorSourceIdentity,
    context_teacher_source: HaarMacroAttentionSourceIdentity,
    context_normalization: helena_dsp::HaarNormalizationFingerprint,
    context_device: &Device,
    teacher_source: HaarMacroAttentionSourceIdentity,
    teacher_normalization: helena_dsp::HaarNormalizationFingerprint,
    teacher_device: &Device,
    prior_source: HaarMacroPriorSourceIdentity,
    prior_device: &Device,
) -> Result<()> {
    if stream_source != context_source
        || stream_source != prior_source
        || context_teacher_source != teacher_source
        || context_normalization != teacher_normalization
        || !same_execution_device(context_device, teacher_device)
        || !same_execution_device(context_device, prior_device)
    {
        return Err(Error::validation(
            "physical feedback capabilities do not share one prior context and device",
        ));
    }
    Ok(())
}

pub(super) fn validate_physical_feedback_extent(
    batch: usize,
    prefix_tokens: usize,
    target_tokens: usize,
    context_tokens: usize,
    heads: usize,
) -> Result<()> {
    validate_prior_prefix_extent(batch, prefix_tokens, context_tokens, heads)?;
    let end_tokens = prefix_tokens
        .checked_add(target_tokens)
        .filter(|tokens| *tokens <= context_tokens)
        .ok_or_else(|| Error::validation("physical feedback rollout exceeds its context"))?;
    let physical_values = batch
        .checked_mul(end_tokens)
        .and_then(|values| values.checked_mul(4 * 256))
        .ok_or_else(|| Error::validation("physical feedback re-encoding work overflows usize"))?;
    if physical_values > MAX_PRIOR_PHYSICAL_FEEDBACK_VALUES {
        return Err(Error::validation(format!(
            "physical feedback needs {physical_values} physical values but the bound is {MAX_PRIOR_PHYSICAL_FEEDBACK_VALUES}"
        )));
    }
    let attention_scores = (prefix_tokens..end_tokens).try_fold(0usize, |total, tokens| {
        rollout_prefix_attention_scores(batch, tokens, heads)
            .and_then(|scores| total.checked_add(scores))
    });
    let attention_scores = attention_scores
        .ok_or_else(|| Error::validation("physical feedback attention work overflows usize"))?;
    if attention_scores > MAX_PRIOR_ROLLOUT_ATTENTION_SCORES {
        return Err(Error::validation(format!(
            "physical feedback needs {attention_scores} attention-score evaluations but the aggregate bound is {MAX_PRIOR_ROLLOUT_ATTENTION_SCORES}"
        )));
    }
    Ok(())
}
