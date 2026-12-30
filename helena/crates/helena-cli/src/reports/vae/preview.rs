use serde::Serialize;

#[derive(Debug, Serialize)]
pub(crate) struct VaePreviewCliReport {
    pub checkpoint: String,
    pub recipe_hash: String,
    pub active_rank: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub sample_rate: u32,
    pub channels: usize,
    pub backend: String,
    pub batch_size: usize,
    pub latent_dim: usize,
    pub control_dim: usize,
    pub path: String,
    pub axis: Option<usize>,
    pub control_amplitude: f32,
    pub requested_duration_seconds: f64,
    pub actual_duration_seconds: f64,
    pub latent_frames: usize,
    pub max_latent_frames: usize,
    pub wavs: Vec<String>,
}
