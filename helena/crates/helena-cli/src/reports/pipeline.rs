use helena_data::DatasetProfile;
use serde::Serialize;

use super::{CodecReport, ConditioningReport, LatentFileReport, ManifestReport};

#[derive(Debug, Serialize)]
pub(crate) struct InitReport {
    pub project_dir: String,
    pub config: String,
    pub manifest: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct IngestReport {
    pub project: String,
    pub experiment_name: String,
    pub manifest: ManifestReport,
    pub encoder: String,
    pub codec: CodecReport,
    pub conditioning: ConditioningReport,
    pub profile: DatasetProfile,
}

#[derive(Debug, Serialize)]
pub(crate) struct EncodeAudioReport {
    pub project: String,
    pub experiment_name: String,
    pub manifest: ManifestReport,
    pub codec: CodecReport,
    pub output_dir: String,
    pub files: Vec<LatentFileReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct FitStatsReport {
    pub latents_dir: String,
    pub out: String,
    pub latent_dim: usize,
    pub sidecars: usize,
    pub eps: f32,
}

#[derive(Debug, Serialize)]
pub(crate) struct TrainReport {
    pub project: String,
    pub experiment_name: String,
    pub generator_kind: String,
    pub latent_dim: usize,
    pub cond_dim: usize,
    pub windows: usize,
    pub max_steps: u64,
    pub steps: u64,
    pub final_loss: Option<f32>,
    pub checkpoint_dir: String,
    pub config_hash: String,
}
