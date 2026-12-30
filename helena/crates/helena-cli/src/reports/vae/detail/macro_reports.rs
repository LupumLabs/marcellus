use helena_dsp::HaarBand;
use helena_model::{HaarMacroAttentionConfig, HaarMacroPriorConfig};
use helena_train::RunLossSample;
use serde::Serialize;

use super::{HaarDetailFrameSplitReport, HaarDetailPreviewFileReport};
use crate::commands::{HaarMacroPriorEvaluationPopulation, HaarMacroPriorLearningContract};
use crate::reports::{
    AudioInputDigestReport, BestCheckpointReport, BootstrapReport, ConfidenceIntervalReport,
    ResidualProbeControlReport, ResidualProbeSourceReport,
};

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroAttentionSourceReport {
    pub vae: ResidualProbeSourceReport,
    pub teacher_checkpoint_dir: String,
    pub teacher_recipe_hash: String,
    pub teacher_run_id: String,
    pub teacher_step: u64,
    pub teacher_weights: String,
    pub normalization_fingerprint: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct TrainHaarMacroAttentionReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub source_freeze: String,
    pub teacher_freeze: String,
    pub corpus_freeze_seconds: f64,
    pub audio_files: usize,
    pub excerpts: usize,
    pub excerpt_samples: usize,
    pub excerpt_tokens: usize,
    pub selection_hop_samples: usize,
    pub loss_tokens: usize,
    pub scored_samples: usize,
    pub context_samples: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub topology: HaarMacroAttentionConfig,
    pub source: HaarMacroAttentionSourceReport,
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
pub(crate) struct HaarMacroPriorSourceReport {
    pub attention_checkpoint_dir: String,
    pub attention_recipe_hash: String,
    pub attention_run_id: String,
    pub attention_step: u64,
    pub attention_weights: String,
    pub macro_attention: HaarMacroAttentionSourceReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct TrainHaarMacroPriorReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub source_freeze: String,
    pub teacher_freeze: String,
    pub corpus_freeze_seconds: f64,
    pub audio_files: usize,
    pub excerpts: usize,
    pub examples: usize,
    pub excerpt_samples: usize,
    pub excerpt_tokens: usize,
    pub selection_hop_samples: usize,
    pub target_tokens: usize,
    pub minimum_prefix_tokens: usize,
    pub maximum_prefix_tokens: usize,
    pub predicted_samples: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub learning_contract: HaarMacroPriorLearningContract,
    pub topology: HaarMacroPriorConfig,
    pub objective: helena_model::HaarMacroPriorObjectiveProfile,
    pub gain_head_parameter_delta: usize,
    pub innovation_projection_parameter_delta: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub innovation_draw_policy: Option<helena_model::HaarMacroInnovationDrawPolicy>,
    pub source: HaarMacroPriorSourceReport,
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
pub(crate) struct EvaluateHaarMacroPriorReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub batch_size: usize,
    pub audio_files: usize,
    pub evaluation_population: HaarMacroPriorEvaluationPopulation,
    pub excerpts: usize,
    pub excerpt_samples: usize,
    pub excerpt_tokens: usize,
    pub selection_hop_samples: usize,
    pub target_tokens: usize,
    pub context_tokens: usize,
    pub scored_samples: usize,
    pub sample_seeds: Vec<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub innovation_draw_policy: Option<helena_model::HaarMacroInnovationDrawPolicy>,
    pub sample_rate: u32,
    pub channels: usize,
    pub training_learning_contract: HaarMacroPriorLearningContract,
    pub topology: HaarMacroPriorConfig,
    pub objective: helena_model::HaarMacroPriorObjectiveProfile,
    pub synthesis_path: HaarMacroPriorSynthesisPath,
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub checkpoint_weights: String,
    pub source: HaarMacroPriorSourceReport,
    pub frame_split: HaarDetailFrameSplitReport,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub controls: Vec<ResidualProbeControlReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub physical_energy_score: Option<HaarMacroPriorPhysicalEnergyReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub oracle_gain_shape: Option<HaarMacroPriorOracleGainShapeReport>,
    pub token_diagnostics: Vec<HaarMacroPriorTokenDiagnosticSeriesReport>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub previews: Vec<HaarMacroPriorPreviewReport>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum HaarMacroPriorSynthesisPath {
    CorrectedCodeDecoder,
    DirectPhysicalHaar,
    FactorizedPhysicalHaar,
    StochasticPhysicalHaar,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorPhysicalEnergyReport {
    pub estimator: HaarMacroPriorEnergyEstimator,
    pub bootstrap: BootstrapReport,
    pub direct_baseline: HaarMacroPriorDirectBaselineReport,
    pub teacher_forced: HaarMacroPriorEnergyPathReport,
    pub autoregressive: HaarMacroPriorEnergyPathReport,
    pub waveform_rms_cap: f64,
    pub teacher_forced_sample_rms: HaarMacroPriorSampleRmsReport,
    pub autoregressive_sample_rms: HaarMacroPriorSampleRmsReport,
    pub maximum_sampled_suffix_rms: f64,
    pub all_samples_finite: bool,
    pub qualification_eligible: bool,
    pub qualifies: bool,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorSampleRmsReport {
    pub maximum_sampled_suffix_rms: f64,
}

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum HaarMacroPriorEnergyEstimator {
    UnbiasedDistinctPairV1,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorDirectBaselineReport {
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub run_id: String,
    pub step: u64,
    pub weights: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorEnergyPathReport {
    pub target_distance: f64,
    pub repulsive_distance: f64,
    pub score: f64,
    pub direct_baseline_score: f64,
    pub stochastic_minus_direct: ConfidenceIntervalReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorOracleGainShapeReport {
    pub scope: HaarMacroPriorOracleScope,
    pub excerpts: usize,
    pub channels: usize,
    pub tokens_per_excerpt: usize,
    pub token_samples: usize,
    pub bands: Vec<HaarMacroPriorOracleBandReport>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum HaarMacroPriorOracleScope {
    TeacherForcedTokenBand,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorOracleBandReport {
    pub band: HaarBand,
    pub coefficients: u64,
    pub target_rms: f64,
    pub predicted_rms: f64,
    pub predicted_to_target_rms_ratio: Option<f64>,
    pub cosine_similarity: Option<f64>,
    pub oracle_gain_mean: f64,
    pub oracle_gain_minimum: f64,
    pub oracle_gain_maximum: f64,
    pub zero_target_tokens: usize,
    pub zero_prediction_tokens: usize,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorTokenDiagnosticSeriesReport {
    pub control: String,
    pub positions: Vec<HaarMacroPriorTokenDiagnosticPositionReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorTokenDiagnosticPositionReport {
    pub generated_token: usize,
    pub excerpts: usize,
    pub mean_location_rms_error: f64,
    pub mean_prediction_rms_error: f64,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    pub calibration: Option<HaarMacroPriorCalibrationPositionReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorCalibrationPositionReport {
    pub mean_negative_log_likelihood: f64,
    pub mean_standardized_location_rms_error: f64,
    pub mean_scale: f64,
    pub minimum_scale: f64,
    pub maximum_scale: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroPriorPreviewReport {
    pub index: usize,
    pub source_index: usize,
    pub block_index: usize,
    pub start_frame: usize,
    pub end_frame: usize,
    pub files: Vec<HaarDetailPreviewFileReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct EvaluateHaarMacroAttentionReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub batch_size: usize,
    pub audio_files: usize,
    pub excerpts: usize,
    pub excerpt_samples: usize,
    pub excerpt_tokens: usize,
    pub selection_hop_samples: usize,
    pub loss_tokens: usize,
    pub scored_samples: usize,
    pub context_samples: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub checkpoint_weights: String,
    pub source: HaarMacroAttentionSourceReport,
    pub frame_split: HaarDetailFrameSplitReport,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub controls: Vec<ResidualProbeControlReport>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub previews: Vec<HaarMacroAttentionPreviewReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct HaarMacroAttentionPreviewReport {
    pub index: usize,
    pub source_index: usize,
    pub block_index: usize,
    pub start_frame: usize,
    pub end_frame: usize,
    pub files: Vec<HaarDetailPreviewFileReport>,
}
