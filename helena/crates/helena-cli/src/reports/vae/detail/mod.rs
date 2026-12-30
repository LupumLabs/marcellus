use helena_dsp::HaarBand;
use helena_model::{
    HaarDetailAdapterConfig, HaarDetailProbeConfig, HaarDetailProbeObjectiveProfile,
};
use helena_train::RunLossSample;
use serde::Serialize;

use super::{
    BestCheckpointReport, ResidualProbeControlReport, ResidualProbeCorpusFreezeReport,
    ResidualProbeSourceReport,
};
use crate::reports::AudioInputDigestReport;

#[derive(Debug, Serialize)]
pub(crate) struct TrainHaarDetailProbeReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub topology: HaarDetailProbeConfig,
    pub objective: HaarDetailProbeObjectiveProfile,
    pub corpus_freeze: ResidualProbeCorpusFreezeReport,
    pub audio_files: usize,
    pub windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub source: ResidualProbeSourceReport,
    pub normalization_fingerprint: String,
    pub normalization_observations: u64,
    pub frame_split: HaarDetailFrameSplitReport,
    pub max_windows: usize,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub max_steps: u64,
    pub steps: u64,
    pub final_loss: Option<f32>,
    pub best_checkpoint: Option<BestCheckpointReport>,
    pub loss_samples: Vec<RunLossSample>,
    pub checkpoint_dir: String,
    pub experiment_config_hash: String,
    pub recipe_hash: String,
}

mod macro_reports;

pub(crate) use macro_reports::{
    EvaluateHaarMacroAttentionReport, EvaluateHaarMacroPriorReport,
    HaarMacroAttentionPreviewReport, HaarMacroAttentionSourceReport,
    HaarMacroPriorCalibrationPositionReport, HaarMacroPriorDirectBaselineReport,
    HaarMacroPriorEnergyEstimator, HaarMacroPriorEnergyPathReport, HaarMacroPriorOracleBandReport,
    HaarMacroPriorOracleGainShapeReport, HaarMacroPriorOracleScope,
    HaarMacroPriorPhysicalEnergyReport, HaarMacroPriorPreviewReport, HaarMacroPriorSampleRmsReport,
    HaarMacroPriorSourceReport, HaarMacroPriorSynthesisPath,
    HaarMacroPriorTokenDiagnosticPositionReport, HaarMacroPriorTokenDiagnosticSeriesReport,
    TrainHaarMacroAttentionReport, TrainHaarMacroPriorReport,
};

#[cfg(test)]
mod tests;

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailAdapterSourceReport {
    pub vae: ResidualProbeSourceReport,
    pub teacher_checkpoint_dir: String,
    pub teacher_recipe_hash: String,
    pub teacher_run_id: String,
    pub teacher_step: u64,
    pub teacher_weights: String,
    pub normalization_fingerprint: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct TrainHaarDetailAdapterReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub corpus_freeze: ResidualProbeCorpusFreezeReport,
    pub audio_files: usize,
    pub windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub topology: HaarDetailAdapterConfig,
    pub source: HaarDetailAdapterSourceReport,
    pub frame_split: HaarDetailFrameSplitReport,
    pub max_windows: usize,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub max_steps: u64,
    pub steps: u64,
    pub final_loss: Option<f32>,
    pub best_checkpoint: Option<BestCheckpointReport>,
    pub loss_samples: Vec<RunLossSample>,
    pub checkpoint_dir: String,
    pub experiment_config_hash: String,
    pub recipe_hash: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailFrameSplitReport {
    pub path: String,
    pub fingerprint: String,
    pub sample_rate: u32,
    pub embargo_frames: usize,
    pub sources: Vec<HaarDetailSplitSourceReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailSplitSourceReport {
    pub filename: String,
    pub sha256: String,
    pub frames: usize,
    pub evaluation: Vec<HaarDetailEvaluationRangeReport>,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub(crate) struct HaarDetailEvaluationRangeReport {
    pub start_frame: usize,
    pub end_frame: usize,
}

#[derive(Debug, Serialize)]
pub(crate) struct EvaluateHaarDetailProbeReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub topology: HaarDetailProbeConfig,
    pub objective: HaarDetailProbeObjectiveProfile,
    pub batch_size: usize,
    pub audio_files: usize,
    pub windows: usize,
    pub max_windows: usize,
    pub training_max_windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub checkpoint_weights: String,
    pub normalization_fingerprint: String,
    pub source: ResidualProbeSourceReport,
    pub frame_split: HaarDetailFrameSplitReport,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub mismatch_pairs: Vec<HaarDetailMismatchPairReport>,
    pub controls: Vec<ResidualProbeControlReport>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub donor_lag_sweep: Vec<HaarDetailDonorLagReport>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub previews: Vec<HaarDetailPreviewReport>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub donor_previews: Vec<HaarDetailDonorPreviewReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub donor_array: Option<HaarDetailDonorArrayReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailDonorArrayReport {
    pub donor_scope: HaarDetailDonorScope,
    pub mode: HaarDetailDonorArrayModeReport,
    pub source_index: usize,
    pub block_index: usize,
    pub sequence_windows: usize,
    pub sequence_frames: usize,
    pub target_start_frame: usize,
    pub target_end_frame: usize,
    pub donors: Vec<HaarDetailDonorArrayIntervalReport>,
    pub target_identity_control: ResidualProbeControlReport,
    pub donor_identity_control: ResidualProbeControlReport,
    pub variations: Vec<HaarDetailDonorArrayVariationReport>,
    pub files: Vec<HaarDetailPreviewFileReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailDonorArrayIntervalReport {
    pub slot: usize,
    pub start_frame: usize,
    pub end_frame: usize,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailDonorArrayVariationReport {
    pub donor_bands: Vec<HaarBand>,
    pub intervention: HaarDetailDonorArrayInterventionReport,
    pub donor_code_rms_distances: Vec<f64>,
    pub candidate_code_rms_distances: Vec<f64>,
    pub candidate_code_rms_distance_floors: Vec<f64>,
    pub attribution: HaarDetailDonorArrayAttributionReport,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(crate) enum HaarDetailDonorArrayInterventionReport {
    BandTransplant,
    BlockInnovation {
        block_code_frames: usize,
        block_waveform_frames: usize,
    },
    CenteredInnovation {
        gain_per_mille: u16,
    },
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailDonorArrayAttributionReport {
    pub target_relative: ResidualProbeControlReport,
    pub donor_relative: ResidualProbeControlReport,
}

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum HaarDetailDonorArrayModeReport {
    Compatibility,
    StructuralMismatch,
    TargetAnchoredInnovation,
    ContinuousInnovation,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailDonorLagReport {
    pub donor_scope: HaarDetailDonorScope,
    pub lag_windows: usize,
    pub distance_frames: usize,
    pub distance_seconds: f64,
    pub pairs: Vec<HaarDetailDonorPairReport>,
    pub identity_control: ResidualProbeControlReport,
    pub zero_control: ResidualProbeControlReport,
    pub band_transplants: Vec<HaarDetailBandTransplantReport>,
}

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum HaarDetailDonorScope {
    EvaluationDiagnostic,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailDonorPairReport {
    pub target_index: usize,
    pub target_source: usize,
    pub target_block: usize,
    pub target_start_frame: usize,
    pub target_end_frame: usize,
    pub donor_index: usize,
    pub donor_source: usize,
    pub donor_block: usize,
    pub donor_start_frame: usize,
    pub donor_end_frame: usize,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailBandTransplantReport {
    pub donor_bands: Vec<HaarBand>,
    pub control: ResidualProbeControlReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct EvaluateHaarDetailAdapterReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub batch_size: usize,
    pub audio_files: usize,
    pub windows: usize,
    pub max_windows: usize,
    pub training_max_windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub checkpoint_weights: String,
    pub source: HaarDetailAdapterSourceReport,
    pub frame_split: HaarDetailFrameSplitReport,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub mismatch_pairs: Vec<HaarDetailMismatchPairReport>,
    pub teacher_code_diagnostics: Vec<HaarDetailCodeBandReport>,
    pub controls: Vec<ResidualProbeControlReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct EvaluateHaarDetailAdapterTrainingCodesReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub batch_size: usize,
    pub audio_files: usize,
    pub windows: usize,
    pub training_max_windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub checkpoint_weights: String,
    pub source: HaarDetailAdapterSourceReport,
    pub frame_split: HaarDetailFrameSplitReport,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub training_windows: Vec<HaarDetailTrainingWindowReport>,
    pub teacher_code_diagnostics: Vec<HaarDetailCodeBandReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailTrainingWindowReport {
    pub index: usize,
    pub source_index: usize,
    pub source_window_index: usize,
    pub start_frame: usize,
    pub frames: usize,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailCodeBandReport {
    pub band: HaarBand,
    pub windows: usize,
    pub values: usize,
    pub value_weighted_mean_teacher_absolute_value: f64,
    pub value_weighted_mean_prediction_absolute_value: f64,
    pub value_weighted_mean_absolute_error: f64,
    pub value_weighted_normalized_error: Option<f64>,
    pub correlation_windows: usize,
    pub mean_window_centered_correlation: Option<f64>,
    pub pairs: Vec<HaarDetailCodePairReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailCodePairReport {
    pub index: usize,
    pub values: usize,
    pub teacher_mean_absolute_value: f64,
    pub prediction_mean_absolute_value: f64,
    pub mean_absolute_error: f64,
    pub normalized_error: Option<f64>,
    pub centered_correlation: Option<f64>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailMismatchPairReport {
    pub target_index: usize,
    pub target_source: usize,
    pub target_block: usize,
    pub code_index: usize,
    pub code_source: usize,
    pub code_block: usize,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailPreviewReport {
    pub source_index: usize,
    pub block_index: usize,
    pub windows: usize,
    pub frames: usize,
    pub files: Vec<HaarDetailPreviewFileReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailPreviewFileReport {
    pub control: String,
    pub path: String,
    pub sha256: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarDetailDonorPreviewReport {
    pub donor_scope: HaarDetailDonorScope,
    pub lag_windows: usize,
    pub target_slot: usize,
    pub distance_frames: usize,
    pub distance_seconds: f64,
    pub target_index: usize,
    pub target_source: usize,
    pub target_block: usize,
    pub target_start_frame: usize,
    pub target_end_frame: usize,
    pub donor_index: usize,
    pub donor_source: usize,
    pub donor_block: usize,
    pub donor_start_frame: usize,
    pub donor_end_frame: usize,
    pub files: Vec<HaarDetailPreviewFileReport>,
}
