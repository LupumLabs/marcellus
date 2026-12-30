use std::num::NonZeroU64;
use std::path::Path;

use helena_train::RunMetrics;

use crate::commands::shared::path_string;
use crate::reports::TrainReport;

pub(super) struct TrainReportSpec<'a> {
    pub(super) project: String,
    pub(super) experiment_name: String,
    pub(super) generator_kind: &'a str,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) windows: usize,
    pub(super) max_steps: NonZeroU64,
    pub(super) metrics: &'a RunMetrics,
    pub(super) checkpoint_dir: &'a Path,
    pub(super) config_hash: String,
}

pub(super) fn train_report(spec: TrainReportSpec<'_>) -> TrainReport {
    TrainReport {
        project: spec.project,
        experiment_name: spec.experiment_name,
        generator_kind: spec.generator_kind.to_owned(),
        latent_dim: spec.latent_dim,
        cond_dim: spec.cond_dim,
        windows: spec.windows,
        max_steps: spec.max_steps.get(),
        steps: spec.metrics.steps,
        final_loss: spec.metrics.loss_curve.last().map(|&(_, loss)| loss),
        checkpoint_dir: path_string(spec.checkpoint_dir),
        config_hash: spec.config_hash,
    }
}
