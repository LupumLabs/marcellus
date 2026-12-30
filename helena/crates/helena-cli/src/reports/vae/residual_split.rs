use serde::Serialize;

use super::{ResidualProbeAttributedComponentReport, ResidualProbeControlReport};
use crate::reports::AudioInputDigestReport;

#[derive(Debug, Serialize)]
pub(crate) struct EvaluateVaeResidualSplitReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub batch_size: usize,
    pub audio_files: usize,
    pub windows: usize,
    pub max_windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub checkpoint_weights: String,
    pub config_hash: String,
    pub latent_dim: usize,
    pub body_latent_dim: usize,
    pub residual_latent_dim: usize,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub controls: Vec<ResidualProbeControlReport>,
    pub attribution: VaeResidualSplitAttributionReport,
    pub carrier_invariance: WaveformDifferenceReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeResidualSplitAttributionReport {
    pub fine_detail_without_latent_skip: ResidualProbeAttributedComponentReport,
    pub latent_skip_effect: ResidualProbeAttributedComponentReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformDifferenceReport {
    pub max_abs_difference: f64,
    pub rms_difference: f64,
}
