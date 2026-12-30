use helena::{ExperimentSpec, RecipeFingerprint};
use helena_train::vae::metrics::RESIDUAL_PROBE_FRAME_ENERGY_VARIATION_LOSS;
use helena_train::{
    FrozenResidualProbeCorpus, ResidualProbeCorpusRuntime, RunMetrics, VaeTrainingBackend,
};

use crate::commands::TrainResidualProbeArgs;
use crate::commands::shared::path_string;
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{
    BestCheckpointReport, ResidualProbeCorpusFreezeReport, ResidualProbeLossComponentSummaryReport,
    ResidualProbeSourceReport, TrainResidualProbeReport,
};

use super::data::ResidualProbeData;

pub(super) struct ResidualProbeReportSpec<'a> {
    pub(super) args: &'a TrainResidualProbeArgs,
    pub(super) experiment: &'a ExperimentSpec,
    pub(super) corpus: &'a FrozenResidualProbeCorpus,
    pub(super) data: &'a ResidualProbeData,
    pub(super) backend: VaeTrainingBackend,
    pub(super) recipe: &'a RecipeFingerprint,
    pub(super) probe_config: serde_json::Value,
    pub(super) experiment_config_hash: String,
    pub(super) probe_config_hash: String,
    pub(super) corpus_runtime: ResidualProbeCorpusRuntime,
    pub(super) corpus_freeze_seconds: f64,
}

pub(super) fn build_residual_probe_report(
    spec: ResidualProbeReportSpec<'_>,
    metrics: RunMetrics,
) -> TrainResidualProbeReport {
    let source = spec.corpus.source_vae();
    let best_checkpoint = metrics
        .best_checkpoint
        .as_ref()
        .map(BestCheckpointReport::from);
    let mut loss_samples = metrics.loss_samples;
    for sample in &mut loss_samples {
        sample
            .scalars
            .remove(RESIDUAL_PROBE_FRAME_ENERGY_VARIATION_LOSS.as_str());
    }
    let loss_component_summary =
        ResidualProbeLossComponentSummaryReport::from_loss_samples(&loss_samples);
    TrainResidualProbeReport {
        project: spec.experiment.project().to_owned(),
        experiment_name: spec.experiment.experiment_name().to_owned(),
        backend: spec.backend.as_str().to_owned(),
        corpus_freeze: ResidualProbeCorpusFreezeReport::new(
            spec.corpus_runtime,
            spec.corpus_freeze_seconds,
        ),
        audio_files: spec.data.digests().len(),
        windows: spec.data.windows(),
        sample_rate: spec.experiment.sample_rate().get(),
        channels: source.config.synth.channels,
        source: ResidualProbeSourceReport {
            checkpoint_dir: path_string(&spec.args.source_checkpoint),
            recipe_hash: source.provenance.recipe.to_string(),
            run_id: source.provenance.run_id.clone(),
            step: source.provenance.step,
            weights_file: path_string(&source.provenance.weights_file),
            weights_fingerprint: spec.corpus.source_weights().to_string(),
        },
        probe_config: spec.probe_config,
        max_windows: spec.args.max_windows.get(),
        input_audio: audio_input_digest_reports(spec.data.digests()),
        max_steps: spec.experiment.training().max_steps().get(),
        steps: metrics.steps,
        final_loss: metrics.loss_curve.last().map(|&(_, loss)| loss),
        best_checkpoint,
        loss_component_summary,
        loss_samples,
        checkpoint_dir: path_string(&spec.args.out),
        experiment_config_hash: spec.experiment_config_hash,
        probe_config_hash: spec.probe_config_hash,
        recipe_hash: spec.recipe.to_string(),
    }
}
