use helena::{Error, Pcm, Result};
use helena_model::{
    HaarMacroAttentionConfig, HaarMacroPhysicalFeedbackTokens, HaarMacroPriorTopology,
};

use super::physical::{
    append_physical_token, innovation_streams, physical_energy_token, sample_builders,
};
use super::{
    HaarMacroPriorCodec, HaarMacroPriorPhysicalEvaluation, HaarMacroPriorPhysicalSample,
    HaarMacroPriorRolloutTokens, MAX_SAMPLE_ROLLOUTS,
};
use crate::vae::haar_detail::{normalized_signal_set, signal_set_to_pcm};

impl HaarMacroPriorCodec {
    /// Evaluate paired seeded physical samples without constructing a mean.
    pub fn evaluate_stochastic_physical(
        &self,
        direct_baseline: &Self,
        residual: &Pcm,
        target_tokens: HaarMacroPriorRolloutTokens,
        sample_seeds: &[u64],
    ) -> Result<HaarMacroPriorPhysicalEvaluation> {
        let target_tokens = target_tokens.get();
        let tokens = self.validate_stochastic_physical_request(
            direct_baseline,
            residual,
            target_tokens,
            sample_seeds,
        )?;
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
        let prefix = self.context.physical_prefix(bands.clone(), prefix_tokens)?;
        let prefix_pcm = signal_set_to_pcm(
            &prefix,
            self.rate,
            self.layout,
            self.teacher.normalization_artifact(),
        )?;
        let token_sample_count = HaarMacroAttentionConfig::default()
            .token_waveform_samples()
            .checked_mul(self.layout.channels())
            .ok_or_else(|| Error::validation("stochastic physical token samples overflow usize"))?;

        let mut teacher_streams = innovation_streams(sample_seeds);
        let mut teacher_samples = sample_builders(sample_seeds, &prefix_pcm, target_tokens)?;
        let mut baseline_teacher = prefix_pcm.samples().to_vec();
        let mut teacher_forced_energy = Vec::with_capacity(target_tokens);
        for offset in 0..target_tokens {
            let position = prefix_tokens + offset;
            let state = self
                .context
                .observe_prefix(self.context.causal_prefix(codes.clone(), position)?)?;
            let target = self.context.next_physical_token(bands.clone(), position)?;
            let baseline = direct_baseline
                .prior
                .physical_prediction(state.clone())?
                .mean()?;
            append_physical_token(
                &mut baseline_teacher,
                baseline.bands(),
                direct_baseline,
                token_sample_count,
            )?;
            let mut generated = Vec::with_capacity(sample_seeds.len());
            for ((stream, builder), _) in teacher_streams
                .iter_mut()
                .zip(&mut teacher_samples)
                .zip(sample_seeds)
            {
                let innovation = stream.draw(bands.batch())?;
                let (sample, diagnostics) = self
                    .prior
                    .stochastic_physical_sample(state.clone(), innovation)?
                    .diagnose(target.clone())?;
                append_physical_token(
                    &mut builder.samples,
                    sample.bands(),
                    self,
                    token_sample_count,
                )?;
                builder.diagnostics.push(diagnostics);
                generated.push(sample.into_bands());
            }
            teacher_forced_energy.push(physical_energy_token(
                &generated,
                &target,
                baseline.bands(),
                self.context.normalization_artifact(),
            )?);
        }

        let budget = HaarMacroPhysicalFeedbackTokens::new(target_tokens)?;
        let mut rollout_streams = innovation_streams(sample_seeds);
        let mut rollout_samples = sample_builders(sample_seeds, &prefix_pcm, target_tokens)?;
        let mut feedback = (0..sample_seeds.len())
            .map(|_| {
                self.context
                    .physical_feedback_start(&self.teacher, bands.batch(), budget)?
                    .prime(&self.teacher, prefix.clone())
            })
            .collect::<Result<Vec<_>>>()?;
        let mut baseline_feedback = direct_baseline
            .context
            .physical_feedback_start(&direct_baseline.teacher, bands.batch(), budget)?
            .prime(&direct_baseline.teacher, prefix)?;
        let mut baseline_rollout = prefix_pcm.samples().to_vec();
        let mut autoregressive_energy = Vec::with_capacity(target_tokens);
        for offset in 0..target_tokens {
            let target = self
                .context
                .next_physical_token(bands.clone(), prefix_tokens + offset)?;
            let (baseline, _) = baseline_feedback.advance_diagnosed(
                &direct_baseline.context,
                &direct_baseline.teacher,
                &direct_baseline.prior,
                target.clone(),
            )?;
            append_physical_token(
                &mut baseline_rollout,
                baseline.bands(),
                direct_baseline,
                token_sample_count,
            )?;
            let mut generated = Vec::with_capacity(sample_seeds.len());
            for (((stream, state), builder), _) in rollout_streams
                .iter_mut()
                .zip(&mut feedback)
                .zip(&mut rollout_samples)
                .zip(sample_seeds)
            {
                let innovation = stream.draw(bands.batch())?;
                let (sample, diagnostics) = state.advance_stochastic_diagnosed(
                    &self.context,
                    &self.teacher,
                    &self.prior,
                    innovation,
                    target.clone(),
                )?;
                append_physical_token(
                    &mut builder.samples,
                    sample.bands(),
                    self,
                    token_sample_count,
                )?;
                builder.diagnostics.push(diagnostics);
                generated.push(sample.into_bands());
            }
            autoregressive_energy.push(physical_energy_token(
                &generated,
                &target,
                baseline.bands(),
                self.context.normalization_artifact(),
            )?);
        }

        let samples = teacher_samples
            .into_iter()
            .zip(rollout_samples)
            .map(|(teacher, rollout)| {
                if teacher.seed != rollout.seed {
                    return Err(Error::validation(
                        "stochastic physical sample builders changed seed order",
                    ));
                }
                Ok(HaarMacroPriorPhysicalSample {
                    seed: teacher.seed,
                    teacher_forced: Pcm::new(self.rate, self.layout, teacher.samples)?,
                    autoregressive: Pcm::new(self.rate, self.layout, rollout.samples)?,
                    teacher_forced_token_diagnostics: teacher.diagnostics,
                    autoregressive_token_diagnostics: rollout.diagnostics,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(HaarMacroPriorPhysicalEvaluation {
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
            direct_baseline_teacher_forced: Pcm::new(self.rate, self.layout, baseline_teacher)?,
            direct_baseline_autoregressive: Pcm::new(self.rate, self.layout, baseline_rollout)?,
            samples,
            teacher_forced_energy,
            autoregressive_energy,
        })
    }

    fn validate_stochastic_physical_request(
        &self,
        direct_baseline: &Self,
        residual: &Pcm,
        target_tokens: usize,
        sample_seeds: &[u64],
    ) -> Result<usize> {
        if self.prior.device() != direct_baseline.prior.device() {
            return Err(Error::validation(
                "stochastic prior and direct baseline must use the same device",
            ));
        }
        if self.prior.config().stochastic_physical_support().is_none()
            || direct_baseline.prior.config().topology()
                != HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1
        {
            return Err(Error::validation(
                "physical-sample evaluation needs a stochastic prior and direct-physical baseline",
            ));
        }
        if self.context.source_identity() != direct_baseline.context.source_identity()
            || self.rate != direct_baseline.rate
            || self.layout != direct_baseline.layout
        {
            return Err(Error::validation(
                "stochastic prior and direct baseline do not share one source and audio layout",
            ));
        }
        if !(2..=MAX_SAMPLE_ROLLOUTS).contains(&sample_seeds.len()) {
            return Err(Error::validation(format!(
                "physical-sample evaluation needs 2..={MAX_SAMPLE_ROLLOUTS} seeds"
            )));
        }
        for (index, seed) in sample_seeds.iter().enumerate() {
            if sample_seeds[..index].contains(seed) {
                return Err(Error::validation(
                    "physical-sample evaluation seeds must be distinct",
                ));
            }
        }
        if residual.rate() != self.rate || residual.layout() != self.layout {
            return Err(Error::validation(
                "physical-sample residual does not match checkpoint audio layout",
            ));
        }
        let token_samples = HaarMacroAttentionConfig::default().token_waveform_samples();
        if residual.frames() == 0 || !residual.frames().is_multiple_of(token_samples) {
            return Err(Error::validation(format!(
                "physical-sample residual must contain complete {token_samples}-sample tokens"
            )));
        }
        let tokens = residual.frames() / token_samples;
        if target_tokens == 0 || target_tokens >= tokens {
            return Err(Error::validation(format!(
                "physical-sample target tokens must be in 1..{tokens}, got {target_tokens}"
            )));
        }
        let budget = HaarMacroPhysicalFeedbackTokens::new(target_tokens)?;
        self.context
            .validate_stochastic_physical_evaluation_extent(
                self.layout.channels(),
                tokens - target_tokens,
                budget,
                sample_seeds.len(),
            )?;
        Ok(tokens)
    }
}
