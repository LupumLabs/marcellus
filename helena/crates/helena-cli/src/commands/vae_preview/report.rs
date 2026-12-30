use std::path::Path;

use helena_model::VaeCheckpointMeta;

use crate::commands::shared::path_string;
use crate::reports::VaePreviewCliReport;

use super::controls::PreviewControlPlan;

pub(super) struct VaePreviewReportSpec<'a> {
    pub(super) checkpoint: &'a Path,
    pub(super) recipe_hash: String,
    pub(super) active_rank: &'a Path,
    pub(super) checkpoint_meta: &'a VaeCheckpointMeta,
    pub(super) backend: &'a str,
    pub(super) batch_size: usize,
    pub(super) latent_dim: usize,
    pub(super) control_dim: usize,
    pub(super) control_plan: &'a PreviewControlPlan,
    pub(super) control_amplitude: f32,
    pub(super) requested_duration_seconds: f64,
    pub(super) max_latent_frames: usize,
    pub(super) wav_path: &'a Path,
}

pub(super) fn vae_preview_report(spec: VaePreviewReportSpec<'_>) -> VaePreviewCliReport {
    let audio_frames_per_latent = spec.checkpoint_meta.config.encoder.total_stride();
    let actual_duration_seconds = spec.control_plan.latent_frames() as f64
        * audio_frames_per_latent as f64
        / f64::from(spec.checkpoint_meta.config.synth.sample_rate);

    VaePreviewCliReport {
        checkpoint: path_string(spec.checkpoint),
        recipe_hash: spec.recipe_hash,
        active_rank: path_string(spec.active_rank),
        checkpoint_run_id: spec.checkpoint_meta.provenance.run_id.clone(),
        checkpoint_step: spec.checkpoint_meta.provenance.step,
        sample_rate: spec.checkpoint_meta.config.synth.sample_rate,
        channels: spec.checkpoint_meta.config.synth.channels,
        backend: spec.backend.to_owned(),
        batch_size: spec.batch_size,
        latent_dim: spec.latent_dim,
        control_dim: spec.control_dim,
        path: spec.control_plan.path_label().to_owned(),
        axis: spec.control_plan.axis(),
        control_amplitude: spec.control_amplitude,
        requested_duration_seconds: spec.requested_duration_seconds,
        actual_duration_seconds,
        latent_frames: spec.control_plan.latent_frames(),
        max_latent_frames: spec.max_latent_frames,
        wavs: vec![path_string(spec.wav_path)],
    }
}
