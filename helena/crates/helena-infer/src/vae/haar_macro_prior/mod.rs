use helena::{ChannelLayout, Error, Pcm, Result, SampleRate};
pub use helena_model::HaarMacroPriorTokenDiagnostics;
use helena_model::{
    BandCodeSet, HaarMacroAttentionConfig, HaarMacroAttentionTeacher, HaarMacroNoise,
    HaarMacroPhysicalFeedbackTokens, HaarMacroPrior, HaarMacroPriorCheckpointMeta,
    HaarMacroPriorContext, HaarMacroPriorTopology,
};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use rand_distr::StandardNormal;

use super::haar_detail::{
    factorized_physical_token_to_pcm, normalized_signal_set, signal_set_to_pcm,
};
mod evaluation;
mod physical;
mod runtime;
mod stochastic_physical;

pub use evaluation::{
    HaarMacroPriorEvaluation, HaarMacroPriorPhysicalEnergyToken, HaarMacroPriorPhysicalEvaluation,
    HaarMacroPriorPhysicalSample, HaarMacroPriorRolloutTokens, HaarMacroPriorSample,
};
pub use runtime::load_trained_haar_macro_prior_codec_with_runtime;

const MAX_SAMPLE_ROLLOUTS: usize = 8;

#[derive(Clone, Copy)]
enum PhysicalOutputKind {
    Direct,
    Factorized,
}

/// Authenticated prior, frozen context, and Haar decoder on one device.
pub struct HaarMacroPriorCodec {
    context: HaarMacroPriorContext,
    prior: HaarMacroPrior,
    teacher: HaarMacroAttentionTeacher,
    rate: SampleRate,
    layout: ChannelLayout,
}

impl HaarMacroPriorCodec {
    fn new(
        meta: &HaarMacroPriorCheckpointMeta,
        context: HaarMacroPriorContext,
        prior: HaarMacroPrior,
        teacher: HaarMacroAttentionTeacher,
    ) -> Result<Self> {
        super::runtime::require_inference_device(teacher.device())?;
        if context.device() != *teacher.device()
            || prior.device() != *teacher.device()
            || context.device().is_autodiff()
            || prior.device().is_autodiff()
        {
            return Err(Error::validation(
                "macro prior and frozen source models must share one inference device",
            ));
        }
        if context.source_identity() != meta.source.identity()?
            || prior.source_identity() != context.source_identity()
            || teacher.source_identity() != meta.source.attention().source.identity()?
        {
            return Err(Error::Checkpoint(
                "macro prior runtime capabilities carry different source identities".to_owned(),
            ));
        }
        Ok(Self {
            rate: SampleRate::try_from(
                meta.source
                    .attention()
                    .source
                    .probe()
                    .source
                    .vae()
                    .config
                    .synth
                    .sample_rate,
            )?,
            layout: ChannelLayout::from_channels(
                meta.source
                    .attention()
                    .source
                    .probe()
                    .source
                    .vae()
                    .config
                    .synth
                    .channels,
            )?,
            context,
            prior,
            teacher,
        })
    }

    /// Evaluate true-code controls and exact-length autoregressive continuations.
    pub fn evaluate(
        &self,
        residual: &Pcm,
        target_tokens: HaarMacroPriorRolloutTokens,
        sample_seeds: &[u64],
    ) -> Result<HaarMacroPriorEvaluation> {
        let target_tokens = target_tokens.get();
        let tokens = self.validate_request(residual, target_tokens, sample_seeds)?;
        let bands = normalized_signal_set(
            residual,
            self.rate,
            self.layout,
            self.teacher.normalization_artifact(),
            self.teacher.device(),
        )?;
        let codes = self.teacher.encode(bands.clone())?;
        let identity = self.teacher.decode(codes.clone())?;
        let contextual = self.teacher.decode(self.context.correct(codes.clone())?)?;
        let prefix_tokens = tokens - target_tokens;
        let physical_output = match self.prior.config().topology() {
            HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1 => {
                Some(PhysicalOutputKind::Direct)
            }
            HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                Some(PhysicalOutputKind::Factorized)
            }
            _ => None,
        };
        let (teacher_forced_mean, teacher_forced_token_diagnostics) =
            if let Some(kind) = physical_output {
                self.teacher_forced_physical(
                    codes.clone(),
                    bands.clone(),
                    prefix_tokens,
                    target_tokens,
                    kind,
                )?
            } else {
                self.teacher_forced_codes(codes.clone(), prefix_tokens, target_tokens)?
            };
        let (deterministic_mean, deterministic_mean_token_diagnostics) =
            if let Some(kind) = physical_output {
                self.rollout_physical(bands, prefix_tokens, target_tokens, kind)?
            } else {
                self.rollout_codes(codes.clone(), prefix_tokens, target_tokens, None)?
            };
        let mut samples = Vec::new();
        samples
            .try_reserve_exact(sample_seeds.len())
            .map_err(|error| {
                Error::validation(format!("cannot allocate macro prior samples: {error}"))
            })?;
        for &seed in sample_seeds {
            let (residual, token_diagnostics) =
                self.rollout_codes(codes.clone(), prefix_tokens, target_tokens, Some(seed))?;
            samples.push(HaarMacroPriorSample {
                seed,
                residual,
                token_diagnostics,
            });
        }
        Ok(HaarMacroPriorEvaluation {
            teacher_identity: signal_set_to_pcm(
                &identity,
                self.rate,
                self.layout,
                self.teacher.normalization_artifact(),
            )?,
            macro_context: signal_set_to_pcm(
                &contextual,
                self.rate,
                self.layout,
                self.teacher.normalization_artifact(),
            )?,
            teacher_forced_mean,
            deterministic_mean,
            teacher_forced_token_diagnostics,
            deterministic_mean_token_diagnostics,
            samples,
        })
    }

    fn teacher_forced_codes(
        &self,
        codes: BandCodeSet,
        prefix_tokens: usize,
        target_tokens: usize,
    ) -> Result<(Pcm, Vec<HaarMacroPriorTokenDiagnostics>)> {
        let prefix = self.context.causal_prefix(codes.clone(), prefix_tokens)?;
        let decoded_prefix = self.teacher.decode(self.context.correct(prefix)?)?;
        let mut samples = signal_set_to_pcm(
            &decoded_prefix,
            self.rate,
            self.layout,
            self.teacher.normalization_artifact(),
        )?
        .into_samples();
        let token_sample_count = HaarMacroAttentionConfig::default()
            .token_waveform_samples()
            .checked_mul(self.layout.channels())
            .ok_or_else(|| Error::validation("teacher-forced token samples overflow usize"))?;
        let suffix_sample_count = token_sample_count
            .checked_mul(target_tokens)
            .ok_or_else(|| Error::validation("teacher-forced suffix samples overflow usize"))?;
        samples
            .try_reserve_exact(suffix_sample_count)
            .map_err(|error| {
                Error::validation(format!(
                    "cannot allocate teacher-forced macro prior waveform: {error}"
                ))
            })?;
        let mut diagnostics = Vec::new();
        diagnostics
            .try_reserve_exact(target_tokens)
            .map_err(|error| {
                Error::validation(format!(
                    "cannot allocate teacher-forced macro prior diagnostics: {error}"
                ))
            })?;
        for offset in 0..target_tokens {
            let tokens = prefix_tokens + offset;
            let prefix = self.context.causal_prefix(codes.clone(), tokens)?;
            let target = self.context.next_token(codes.clone(), tokens)?;
            let state = self.context.observe_prefix(prefix)?;
            let (prediction, item) = self.prior.prediction(state)?.diagnose(target, None)?;
            let predicted = self.context.causal_prefix(codes.clone(), tokens)?;
            let predicted = self.context.append_prediction(predicted, prediction)?;
            let corrected = self.context.correct(predicted)?;
            let corrected_prefix = self.context.causal_prefix(corrected.clone(), tokens)?;
            let corrected_token = self.context.next_token(corrected, tokens)?;
            let decoded_token = self
                .teacher
                .decode_token_with_prefix(&corrected_prefix, corrected_token)?;
            let decoded_token = signal_set_to_pcm(
                &decoded_token,
                self.rate,
                self.layout,
                self.teacher.normalization_artifact(),
            )?;
            if decoded_token.samples().len() != token_sample_count {
                return Err(Error::validation(format!(
                    "teacher-forced token decoded to {} samples, expected {token_sample_count}",
                    decoded_token.samples().len()
                )));
            }
            samples.extend_from_slice(decoded_token.samples());
            diagnostics.push(item);
        }
        Ok((Pcm::new(self.rate, self.layout, samples)?, diagnostics))
    }

    fn teacher_forced_physical(
        &self,
        codes: BandCodeSet,
        bands: helena_model::BandSignalSet,
        prefix_tokens: usize,
        target_tokens: usize,
        kind: PhysicalOutputKind,
    ) -> Result<(Pcm, Vec<HaarMacroPriorTokenDiagnostics>)> {
        let prefix = self.context.physical_prefix(bands.clone(), prefix_tokens)?;
        let mut samples = signal_set_to_pcm(
            &prefix,
            self.rate,
            self.layout,
            self.teacher.normalization_artifact(),
        )?
        .into_samples();
        let (token_sample_count, suffix_sample_count, mut diagnostics) =
            self.physical_output_storage(target_tokens, "teacher-forced")?;
        samples
            .try_reserve_exact(suffix_sample_count)
            .map_err(|error| {
                Error::validation(format!(
                    "cannot allocate teacher-forced direct physical waveform: {error}"
                ))
            })?;
        for offset in 0..target_tokens {
            let tokens = prefix_tokens + offset;
            let prefix = self.context.causal_prefix(codes.clone(), tokens)?;
            let target = self.context.next_physical_token(bands.clone(), tokens)?;
            let state = self.context.observe_prefix(prefix)?;
            let (token, item) = match kind {
                PhysicalOutputKind::Direct => {
                    let (prediction, item) =
                        self.prior.physical_prediction(state)?.diagnose(target)?;
                    (
                        signal_set_to_pcm(
                            prediction.bands(),
                            self.rate,
                            self.layout,
                            self.teacher.normalization_artifact(),
                        )?,
                        item,
                    )
                }
                PhysicalOutputKind::Factorized => {
                    let (prediction, item) = self
                        .prior
                        .factorized_physical_prediction(state)?
                        .diagnose(target, self.teacher.normalization_artifact())?;
                    (
                        factorized_physical_token_to_pcm(
                            prediction.token(),
                            self.rate,
                            self.layout,
                        )?,
                        item,
                    )
                }
            };
            if token.samples().len() != token_sample_count {
                return Err(Error::validation(format!(
                    "physical token synthesized to {} samples, expected {token_sample_count}",
                    token.samples().len()
                )));
            }
            samples.extend_from_slice(token.samples());
            diagnostics.push(item);
        }
        Ok((Pcm::new(self.rate, self.layout, samples)?, diagnostics))
    }

    fn validate_request(
        &self,
        residual: &Pcm,
        target_tokens: usize,
        sample_seeds: &[u64],
    ) -> Result<usize> {
        if self.prior.config().stochastic_physical_support().is_some() {
            return Err(Error::validation(
                "stochastic physical macro prior evaluation requires the physical-sample evaluator",
            ));
        }
        if residual.rate() != self.rate || residual.layout() != self.layout {
            return Err(Error::validation(
                "macro prior residual does not match checkpoint audio layout",
            ));
        }
        if sample_seeds.len() > MAX_SAMPLE_ROLLOUTS {
            return Err(Error::validation(format!(
                "macro prior evaluation supports at most {MAX_SAMPLE_ROLLOUTS} stochastic rollouts"
            )));
        }
        if !self.prior.config().supports_sampling() && !sample_seeds.is_empty() {
            return Err(Error::validation(
                "deterministic macro prior evaluation cannot request stochastic samples",
            ));
        }
        let token_samples = HaarMacroAttentionConfig::default().token_waveform_samples();
        if residual.frames() == 0 || !residual.frames().is_multiple_of(token_samples) {
            return Err(Error::validation(format!(
                "macro prior residual must contain complete {token_samples}-sample tokens"
            )));
        }
        let tokens = residual.frames() / token_samples;
        let context_tokens = HaarMacroAttentionConfig::default().context_tokens();
        if !(2..=context_tokens).contains(&tokens) {
            return Err(Error::validation(format!(
                "macro prior residual tokens must be in 2..={context_tokens}, got {tokens}"
            )));
        }
        if target_tokens == 0 || target_tokens >= tokens {
            return Err(Error::validation(format!(
                "macro prior target tokens must be in 1..{tokens}, got {target_tokens}"
            )));
        }
        if matches!(
            self.prior.config().topology(),
            HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1
                | HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1
        ) {
            self.context.validate_physical_feedback_rollout(
                self.layout.channels(),
                tokens - target_tokens,
                HaarMacroPhysicalFeedbackTokens::new(target_tokens)?,
            )?;
            self.context.validate_rollout_extent(
                self.layout.channels(),
                tokens - target_tokens,
                target_tokens,
                2,
                1,
            )?;
        } else {
            let correction_passes = target_tokens
                .checked_add(sample_seeds.len())
                .and_then(|passes| passes.checked_add(3))
                .ok_or_else(|| Error::validation("macro prior correction count overflows usize"))?;
            self.context.validate_rollout_extent(
                self.layout.channels(),
                tokens - target_tokens,
                target_tokens,
                sample_seeds.len() + 2,
                correction_passes,
            )?;
        }
        Ok(tokens)
    }

    fn rollout_codes(
        &self,
        codes: BandCodeSet,
        prefix_tokens: usize,
        target_tokens: usize,
        seed: Option<u64>,
    ) -> Result<(Pcm, Vec<HaarMacroPriorTokenDiagnostics>)> {
        let mut generated = self.context.causal_prefix(codes.clone(), prefix_tokens)?;
        let batch = generated.batch();
        let mut rng = seed.map(StdRng::seed_from_u64);
        let mut diagnostics = Vec::new();
        diagnostics
            .try_reserve_exact(target_tokens)
            .map_err(|error| {
                Error::validation(format!("cannot allocate macro prior diagnostics: {error}"))
            })?;
        for offset in 0..target_tokens {
            let state = self.context.observe_prefix(generated.clone())?;
            let prediction = self.prior.prediction(state)?;
            let target = self
                .context
                .next_token(codes.clone(), prefix_tokens + offset)?;
            let noise = match &mut rng {
                None => None,
                Some(rng) => Some(standard_noise(rng, batch)?),
            };
            let (prediction, item) = prediction.diagnose(target, noise.as_ref())?;
            diagnostics.push(item);
            generated = self.context.append_prediction(generated, prediction)?;
        }
        let decoded = self.teacher.decode(self.context.correct(generated)?)?;
        Ok((
            signal_set_to_pcm(
                &decoded,
                self.rate,
                self.layout,
                self.teacher.normalization_artifact(),
            )?,
            diagnostics,
        ))
    }

    fn rollout_physical(
        &self,
        bands: helena_model::BandSignalSet,
        prefix_tokens: usize,
        target_tokens: usize,
        kind: PhysicalOutputKind,
    ) -> Result<(Pcm, Vec<HaarMacroPriorTokenDiagnostics>)> {
        let prefix = self.context.physical_prefix(bands.clone(), prefix_tokens)?;
        let mut samples = signal_set_to_pcm(
            &prefix,
            self.rate,
            self.layout,
            self.teacher.normalization_artifact(),
        )?
        .into_samples();
        let (token_sample_count, suffix_sample_count, mut diagnostics) =
            self.physical_output_storage(target_tokens, "autoregressive")?;
        samples
            .try_reserve_exact(suffix_sample_count)
            .map_err(|error| {
                Error::validation(format!(
                    "cannot allocate autoregressive direct physical waveform: {error}"
                ))
            })?;
        let budget = HaarMacroPhysicalFeedbackTokens::new(target_tokens)?;
        let mut feedback = self
            .context
            .physical_feedback_start(&self.teacher, bands.batch(), budget)?
            .prime(&self.teacher, prefix)?;
        for offset in 0..target_tokens {
            let target = self
                .context
                .next_physical_token(bands.clone(), prefix_tokens + offset)?;
            let (token, item) = match kind {
                PhysicalOutputKind::Direct => {
                    let (prediction, item) = feedback.advance_diagnosed(
                        &self.context,
                        &self.teacher,
                        &self.prior,
                        target,
                    )?;
                    (
                        signal_set_to_pcm(
                            prediction.bands(),
                            self.rate,
                            self.layout,
                            self.teacher.normalization_artifact(),
                        )?,
                        item,
                    )
                }
                PhysicalOutputKind::Factorized => {
                    let (prediction, item) = feedback.advance_factorized_diagnosed(
                        &self.context,
                        &self.teacher,
                        &self.prior,
                        target,
                    )?;
                    (
                        factorized_physical_token_to_pcm(
                            prediction.token(),
                            self.rate,
                            self.layout,
                        )?,
                        item,
                    )
                }
            };
            if token.samples().len() != token_sample_count {
                return Err(Error::validation(format!(
                    "physical token synthesized to {} samples, expected {token_sample_count}",
                    token.samples().len()
                )));
            }
            samples.extend_from_slice(token.samples());
            diagnostics.push(item);
        }
        Ok((Pcm::new(self.rate, self.layout, samples)?, diagnostics))
    }

    fn physical_output_storage(
        &self,
        target_tokens: usize,
        mode: &str,
    ) -> Result<(usize, usize, Vec<HaarMacroPriorTokenDiagnostics>)> {
        let token_sample_count = HaarMacroAttentionConfig::default()
            .token_waveform_samples()
            .checked_mul(self.layout.channels())
            .ok_or_else(|| Error::validation("direct physical token samples overflow usize"))?;
        let suffix_sample_count = token_sample_count
            .checked_mul(target_tokens)
            .ok_or_else(|| Error::validation("direct physical suffix samples overflow usize"))?;
        let mut diagnostics = Vec::new();
        diagnostics
            .try_reserve_exact(target_tokens)
            .map_err(|error| {
                Error::validation(format!(
                    "cannot allocate {mode} direct physical diagnostics: {error}"
                ))
            })?;
        Ok((token_sample_count, suffix_sample_count, diagnostics))
    }
}

fn standard_noise(rng: &mut StdRng, batch: usize) -> Result<HaarMacroNoise> {
    let count = HaarMacroNoise::values_per_batch()
        .checked_mul(batch)
        .ok_or_else(|| Error::validation("macro prior noise length overflows usize"))?;
    let mut values = Vec::new();
    values.try_reserve_exact(count).map_err(|error| {
        Error::validation(format!("cannot allocate macro prior noise: {error}"))
    })?;
    values.extend((0..count).map(|_| rng.sample::<f32, _>(StandardNormal).clamp(-4.0, 4.0)));
    HaarMacroNoise::new(batch, values)
}

#[cfg(test)]
mod tests;
