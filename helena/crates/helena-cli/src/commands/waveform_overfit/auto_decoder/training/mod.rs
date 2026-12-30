use std::num::NonZeroU64;

use helena::{ExperimentSpec, SampleRate};
use helena_train::{
    WaveformAutoDecoderEvaluationSpec, WaveformAutoDecoderFrameContext,
    WaveformAutoDecoderOverfitSpec, WaveformAutoDecoderTrainerConfig, WaveformBatch,
    WaveformMlpSampling, WaveformTrainingBackend,
};

use crate::commands::WaveformOverfitArgs;

use super::super::LOG_EVERY;
use super::super::coordinates::WaveformAutoDecoderCoordinatePlan;
use super::super::targets::WaveformOverfitTargets;

pub(super) struct AutoDecoderTrainingPlan {
    trainer: WaveformAutoDecoderTrainerConfig,
    backend: WaveformTrainingBackend,
    max_steps: NonZeroU64,
    latent_fit_steps: NonZeroU64,
    log_every: NonZeroU64,
}

pub(super) struct AutoDecoderTrainingPlanSpec<'a> {
    pub(super) args: &'a WaveformOverfitArgs,
    pub(super) spec: &'a ExperimentSpec,
    pub(super) targets: &'a WaveformOverfitTargets,
    pub(super) coordinate_plan: WaveformAutoDecoderCoordinatePlan,
    pub(super) backend: WaveformTrainingBackend,
}

impl AutoDecoderTrainingPlan {
    pub(super) fn new(spec: AutoDecoderTrainingPlanSpec<'_>) -> Self {
        let args = spec.args;
        let max_steps = spec.spec.training().max_steps();
        let trainer = WaveformAutoDecoderTrainerConfig::new(
            usize::from(spec.targets.target_batch().channels()),
            args.hidden_dim,
            args.hidden_layers,
            args.fourier_bands,
            spec.targets.train_windows().len(),
            spec.coordinate_plan.latent_dim().get(),
        )
        .with_global_fourier_bands(spec.coordinate_plan.global_fourier_bands())
        .with_latent_init_scale(args.auto_decoder_latent_init_scale)
        .with_learning_rate(spec.spec.training().learning_rate());

        Self {
            trainer,
            backend: spec.backend,
            max_steps,
            latent_fit_steps: resolve_heldout_latent_fit_steps(
                args.heldout_latent_fit_steps,
                max_steps,
            ),
            log_every: NonZeroU64::new(LOG_EVERY).expect("LOG_EVERY is non-zero"),
        }
    }

    pub(super) const fn backend(&self) -> WaveformTrainingBackend {
        self.backend
    }

    pub(super) const fn max_steps(&self) -> NonZeroU64 {
        self.max_steps
    }

    pub(super) const fn latent_fit_steps(&self) -> NonZeroU64 {
        self.latent_fit_steps
    }

    pub(super) fn into_overfit_spec<'a>(
        self,
        inputs: AutoDecoderOverfitInputs<'a>,
    ) -> WaveformAutoDecoderOverfitSpec<'a> {
        WaveformAutoDecoderOverfitSpec {
            target: inputs.target,
            sample_rate: inputs.sample_rate,
            trainer: self.trainer,
            sampling: inputs.sampling,
            frame_context: inputs.frame_context,
            evaluations: inputs.evaluations,
            latent_fit_steps: self.latent_fit_steps,
            train_latent_fit_steps: inputs.train_latent_fit_steps,
            log_every: self.log_every,
            max_steps: self.max_steps,
            seed: inputs.seed,
            backend: self.backend,
            run_id: inputs.run_id,
        }
    }
}

pub(super) struct AutoDecoderOverfitInputs<'a> {
    pub(super) target: &'a WaveformBatch,
    pub(super) sample_rate: SampleRate,
    pub(super) sampling: WaveformMlpSampling,
    pub(super) frame_context: &'a WaveformAutoDecoderFrameContext,
    pub(super) evaluations: &'a [WaveformAutoDecoderEvaluationSpec<'a>],
    pub(super) train_latent_fit_steps: Option<NonZeroU64>,
    pub(super) seed: u64,
    pub(super) run_id: String,
}

fn resolve_heldout_latent_fit_steps(
    requested: Option<NonZeroU64>,
    max_steps: NonZeroU64,
) -> NonZeroU64 {
    requested.unwrap_or(max_steps)
}

#[cfg(test)]
mod tests;
