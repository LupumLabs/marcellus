use helena_train::RunLossSample;
use serde::Serialize;

use super::{AudioInputDigestReport, SignalPreservationReport, WaveformQualityReport};

#[derive(Debug, Serialize)]
pub(crate) struct WaveformOverfitReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub audio_files: usize,
    pub windows: usize,
    pub max_windows: Option<usize>,
    pub heldout_windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub training_target_frames: usize,
    pub target_frames: usize,
    pub training_source: WaveformOverfitSourceCoverageReport,
    pub target_normalization: Option<WaveformOverfitTargetNormalizationReport>,
    pub model: WaveformMlpReport,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub max_steps: u64,
    pub steps: u64,
    pub final_loss: Option<f32>,
    pub loss_samples: Vec<RunLossSample>,
    pub target_wav: String,
    pub reconstruction_wav: String,
    pub rms_error: f64,
    pub target: WaveformQualityReport,
    pub reconstruction: WaveformQualityReport,
    pub signal: SignalPreservationReport,
    pub generalization: Option<WaveformOverfitGeneralizationReport>,
    pub evaluations: Vec<WaveformOverfitEvaluationReport>,
    pub auto_decoder_audits: Vec<WaveformAutoDecoderAuditReport>,
    pub config_hash: String,
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct WaveformOverfitTargetNormalizationReport {
    pub mode: String,
    pub requested_rms: f32,
    pub training_rms_before: f32,
    pub gain: f32,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformOverfitEvaluationReport {
    pub label: String,
    pub windows: usize,
    pub target_frames: usize,
    pub source: WaveformOverfitSourceCoverageReport,
    pub target_wav: String,
    pub reconstruction_wav: String,
    pub rms_error: f64,
    pub target: WaveformQualityReport,
    pub reconstruction: WaveformQualityReport,
    pub signal: SignalPreservationReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformAutoDecoderAuditReport {
    pub label: String,
    pub target_wav: String,
    pub reconstruction_wav: String,
    pub rms_error: f64,
    pub reconstruction: WaveformQualityReport,
    pub signal: SignalPreservationReport,
    pub latent_fit: Option<WaveformAutoDecoderLatentFitReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformAutoDecoderLatentFitReport {
    pub steps: u64,
    pub final_loss: Option<f32>,
    pub loss_samples: Vec<RunLossSample>,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformOverfitSourceCoverageReport {
    pub windows: usize,
    pub concatenated_frames: usize,
    pub stitched_frames: usize,
    pub spans: Vec<WaveformOverfitSourceSpanReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformOverfitSourceSpanReport {
    pub item_index: usize,
    pub windows: usize,
    pub first_window_index: usize,
    pub last_window_index: usize,
    pub start_frame: usize,
    pub end_frame_exclusive: usize,
    pub frames: usize,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformOverfitGeneralizationReport {
    pub evaluation_label: String,
    pub train_windows: usize,
    pub evaluation_windows: usize,
    pub train_target_frames: usize,
    pub evaluation_target_frames: usize,
    pub train_rms_error: f64,
    pub evaluation_rms_error: f64,
    pub rms_error_ratio: Option<f64>,
    pub train_max_abs_correlation: f64,
    pub evaluation_max_abs_correlation: f64,
    pub max_abs_correlation_delta: f64,
    pub train_scale_invariant_snr_db: Option<f64>,
    pub evaluation_scale_invariant_snr_db: Option<f64>,
    pub scale_invariant_snr_db_delta: Option<f64>,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformMlpReport {
    pub channels: usize,
    pub hidden_dim: usize,
    pub hidden_layers: usize,
    pub coordinate_mode: String,
    pub fourier_bands: usize,
    pub global_fourier_bands: usize,
    pub learning_rate: f64,
    pub train_sampling: String,
    pub train_frames_per_step: usize,
    pub auto_decoder: Option<WaveformAutoDecoderReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformAutoDecoderReport {
    pub latent_dim: usize,
    pub train_latents: usize,
    pub latent_init_scale: f32,
    pub heldout_latent_fit_steps: u64,
    pub train_latent_fit_steps: Option<u64>,
}
