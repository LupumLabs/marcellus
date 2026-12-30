use helena::Fingerprint;
use serde::Serialize;

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum CodecEvidenceAssessment {
    NotPerformed,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeLatentExportCliReport {
    pub method: &'static str,
    pub codec_evidence_assessment: CodecEvidenceAssessment,
    pub checkpoint: String,
    pub backend: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub recipe_hash: String,
    pub checkpoint_metadata_fingerprint: Fingerprint,
    pub weights_fingerprint: Fingerprint,
    pub codec_artifact_fingerprint: Fingerprint,
    pub codec_evidence: String,
    pub codec_evidence_fingerprint: Fingerprint,
    pub config: String,
    pub config_hash: String,
    pub plan: String,
    pub plan_fingerprint: Fingerprint,
    pub audio_root: String,
    pub region_coordinate_space: &'static str,
    pub sample_rate: u32,
    pub channels: usize,
    pub audio_frames_per_sequence: usize,
    pub latent_frames_per_sequence: usize,
    pub latent_dim: usize,
    pub latent_stride: u32,
    pub total_latent_values: usize,
    pub input_audio: Vec<VaeLatentExportAudioReport>,
    pub output_directory: String,
    pub manifest: String,
    pub manifest_fingerprint: Fingerprint,
    pub export_report: String,
    pub completed_marker: String,
    pub sequences: Vec<VaeLatentExportSequenceReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeLatentExportAudioReport {
    pub path: String,
    pub fingerprint: Fingerprint,
    pub normalized_fingerprint: Fingerprint,
    pub source_sample_rate: u32,
    pub source_channels: usize,
    pub source_frames: usize,
    pub normalized_frames: usize,
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct VaeLatentExportSequenceReport {
    pub id: String,
    pub source: String,
    pub session: String,
    pub population: String,
    pub audio_path: String,
    pub start_frame: u64,
    pub frames: u64,
    pub path: String,
    pub fingerprint: Fingerprint,
}
