use serde::Serialize;

use super::AudioInputDigestReport;

/// Aggregate report for one completed multisect plan.
#[derive(Debug, Serialize)]
pub(crate) struct MultisectReport {
    pub schema_version: u32,
    pub plan: String,
    pub plan_hash: String,
    pub workload: MultisectWorkloadReport,
    pub cases: Vec<MultisectCaseReport>,
}

/// Bounded workload identity shared by every case in a multisect plan.
#[derive(Debug, Serialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub(crate) enum MultisectWorkloadReport {
    TrainVae {
        backend: String,
        audio_candidates: Vec<AudioInputDigestReport>,
        input_audio: Vec<AudioInputDigestReport>,
        windows: usize,
        steps: u64,
        warmup_steps: u64,
        sample_rate: u32,
        window_frames: u64,
        overlap_frames: u64,
        channels: usize,
    },
}

/// Validated outcome of one isolated multisect case.
#[derive(Debug, Serialize)]
pub(crate) struct MultisectCaseReport {
    pub id: String,
    pub experiment_config_source: String,
    pub experiment_config_hash: String,
    pub vae_config_source: String,
    pub vae_config_hash: String,
    pub recipe_hash: String,
    pub final_loss: f64,
    pub cold_step_seconds: f64,
    pub steady_seconds_per_step: f64,
    pub training_seconds: f64,
    pub process_wall_seconds: f64,
    pub steady_speedup_vs_first_case: f64,
}
