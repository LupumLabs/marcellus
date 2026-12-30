use helena_train::ActiveRankLatentLayout;
use serde::Serialize;

use super::super::AudioInputDigestReport;

#[derive(Debug, Serialize)]
pub(crate) struct ActiveRankCliReport {
    pub project: String,
    pub experiment_name: String,
    pub checkpoint: String,
    pub recipe_hash: String,
    pub out: String,
    pub config: String,
    pub config_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub sample_rate: u32,
    pub channels: usize,
    pub backend: String,
    pub batch_size: usize,
    pub latent_dim: usize,
    pub energy_fraction: f64,
    pub audio_files: usize,
    pub windows: usize,
    pub max_windows: Option<usize>,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub observation_count: usize,
    pub active_rank: usize,
    pub active_rank_fraction: f64,
    pub latent_layout: ActiveRankLatentLayout,
    pub timings_seconds: ActiveRankTimingsReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct ActiveRankTimingsReport {
    pub setup: f64,
    pub input: f64,
    pub runtime_load: f64,
    pub encode: f64,
    pub spectrum: f64,
    pub analysis: f64,
    pub artifact_write: f64,
    pub total: f64,
}
