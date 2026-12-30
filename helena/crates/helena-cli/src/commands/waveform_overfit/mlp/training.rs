use std::num::NonZeroU64;

use helena::{ExperimentSpec, SampleRate};
use helena_train::{
    WaveformBatch, WaveformMlpEvaluationSpec, WaveformMlpFrameContext, WaveformMlpOverfitSpec,
    WaveformMlpSampling, WaveformMlpTrainerConfig, WaveformTrainingBackend,
};

use crate::commands::WaveformOverfitArgs;

use super::super::LOG_EVERY;
use super::super::coordinates::WaveformMlpCoordinatePlan;
use super::super::targets::WaveformOverfitTargets;

pub(super) struct MlpTrainingPlan {
    trainer: WaveformMlpTrainerConfig,
    backend: WaveformTrainingBackend,
    max_steps: NonZeroU64,
    log_every: NonZeroU64,
}

pub(super) struct MlpTrainingPlanSpec<'a> {
    pub(super) args: &'a WaveformOverfitArgs,
    pub(super) spec: &'a ExperimentSpec,
    pub(super) targets: &'a WaveformOverfitTargets,
    pub(super) coordinate_plan: WaveformMlpCoordinatePlan,
    pub(super) backend: WaveformTrainingBackend,
}

impl MlpTrainingPlan {
    pub(super) fn new(spec: MlpTrainingPlanSpec<'_>) -> Self {
        let args = spec.args;
        let trainer = WaveformMlpTrainerConfig::new(
            usize::from(spec.targets.target_batch().channels()),
            args.hidden_dim,
            args.hidden_layers,
            args.fourier_bands,
        )
        .with_global_fourier_bands(spec.coordinate_plan.global_fourier_bands())
        .with_learning_rate(spec.spec.training().learning_rate());

        Self {
            trainer,
            backend: spec.backend,
            max_steps: spec.spec.training().max_steps(),
            log_every: NonZeroU64::new(LOG_EVERY).expect("LOG_EVERY is non-zero"),
        }
    }

    pub(super) const fn backend(&self) -> WaveformTrainingBackend {
        self.backend
    }

    pub(super) const fn max_steps(&self) -> NonZeroU64 {
        self.max_steps
    }

    pub(super) fn into_overfit_spec<'a>(
        self,
        inputs: MlpOverfitInputs<'a>,
    ) -> WaveformMlpOverfitSpec<'a> {
        WaveformMlpOverfitSpec {
            target: inputs.target,
            sample_rate: inputs.sample_rate,
            trainer: self.trainer,
            sampling: inputs.sampling,
            frame_context: inputs.frame_context,
            evaluations: inputs.evaluations,
            max_steps: self.max_steps,
            log_every: self.log_every,
            seed: inputs.seed,
            backend: self.backend,
            run_id: inputs.run_id,
        }
    }
}

pub(super) struct MlpOverfitInputs<'a> {
    pub(super) target: &'a WaveformBatch,
    pub(super) sample_rate: SampleRate,
    pub(super) sampling: WaveformMlpSampling,
    pub(super) frame_context: Option<&'a WaveformMlpFrameContext>,
    pub(super) evaluations: &'a [WaveformMlpEvaluationSpec<'a>],
    pub(super) seed: u64,
    pub(super) run_id: String,
}
