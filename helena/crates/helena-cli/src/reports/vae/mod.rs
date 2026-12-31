use helena_model::{
    CausalWeightNormalization, DecoderAmplitudeActivation, DecoderCarrierConfig,
    DecoderEnergyEnvelopeConfig, DecoderFineDetailConfig, DecoderFineDetailHead,
    EncoderLatentLayout, VaeBetaSchedule, VaeConditioningConfig,
};
use helena_train::vae::metrics::{
    BETA, COMPLEX_STFT_LOSS, FINE_DETAIL_FRAME_CENTERED_LATENT_SKIP_CORRECTION_L1_LOSS,
    FINE_DETAIL_LATENT_SKIP_CORRECTION_L1_LOSS, FINE_DETAIL_WAVEFORM_L1_LOSS,
    FRAME_ENERGY_VARIATION_LOSS, KL_LOSS, LATENT_SPREAD_LOSS, RECONSTRUCTION_LOSS, SMOOTHNESS_LOSS,
    SPECTRAL_RECONSTRUCTION_LOSS, WAVEFORM_L1_LOSS,
};
use helena_train::{
    CheckpointKind, RunCheckpointSelection, RunLossSample, TermName, VaeLogvarClamp, VaeLrSchedule,
};
use serde::{Deserialize, Serialize};

use super::AudioInputDigestReport;

mod active_rank;
mod detail;
mod latent_export;
mod preview;
mod reconstruction;
mod residual_probe;
mod residual_split;

pub(crate) use active_rank::{ActiveRankCliReport, ActiveRankTimingsReport};
pub(crate) use detail::{
    EvaluateHaarDetailAdapterReport, EvaluateHaarDetailAdapterTrainingCodesReport,
    EvaluateHaarDetailProbeReport, EvaluateHaarMacroAttentionReport, EvaluateHaarMacroPriorReport,
    HaarDetailAdapterSourceReport, HaarDetailBandTransplantReport, HaarDetailCodeBandReport,
    HaarDetailCodePairReport, HaarDetailDonorArrayAttributionReport,
    HaarDetailDonorArrayIntervalReport, HaarDetailDonorArrayInterventionReport,
    HaarDetailDonorArrayModeReport, HaarDetailDonorArrayReport,
    HaarDetailDonorArrayVariationReport, HaarDetailDonorLagReport, HaarDetailDonorPairReport,
    HaarDetailDonorPreviewReport, HaarDetailDonorScope, HaarDetailEvaluationRangeReport,
    HaarDetailFrameSplitReport, HaarDetailMismatchPairReport, HaarDetailPreviewFileReport,
    HaarDetailPreviewReport, HaarDetailSplitSourceReport, HaarDetailTrainingWindowReport,
    HaarMacroAttentionPreviewReport, HaarMacroAttentionSourceReport,
    HaarMacroPriorCalibrationPositionReport, HaarMacroPriorDirectBaselineReport,
    HaarMacroPriorEnergyEstimator, HaarMacroPriorEnergyPathReport, HaarMacroPriorOracleBandReport,
    HaarMacroPriorOracleGainShapeReport, HaarMacroPriorOracleScope,
    HaarMacroPriorPhysicalEnergyReport, HaarMacroPriorPreviewReport, HaarMacroPriorSampleRmsReport,
    HaarMacroPriorSourceReport, HaarMacroPriorSynthesisPath,
    HaarMacroPriorTokenDiagnosticPositionReport, HaarMacroPriorTokenDiagnosticSeriesReport,
    TrainHaarDetailAdapterReport, TrainHaarDetailProbeReport, TrainHaarMacroAttentionReport,
    TrainHaarMacroPriorReport,
};
pub(crate) use latent_export::{
    CodecEvidenceAssessment, VaeLatentExportAudioReport, VaeLatentExportCliReport,
    VaeLatentExportSequenceReport,
};
pub(crate) use preview::VaePreviewCliReport;
pub(crate) use reconstruction::{
    ReconstructionResponsivenessReport, VaeBoundedLatentSkipAttributionReport,
    VaeBoundedLatentSkipCounterfactualReport, VaeBoundedLatentSkipGainReport,
    VaeBoundedLatentSkipProjectionDecompositionReport, VaeCarrierProjectionAttributionReport,
    VaeCarrierProjectionResponsivenessReport, VaeDecoderAttributionReport,
    VaeDecoderBodyFilmAttributionReport, VaeDecoderBodyFilmModulationReport,
    VaeDecoderInputFilmAttributionReport, VaeDecoderInputFilmModulationReport,
    VaeEnergyEnvelopeReport, VaeFilmCounterfactualResponsivenessReport, VaeFilmValueStatsReport,
    VaeLatentSkipAttributionReport, VaeReconstructCliReport, VaeReconstructPairReport,
};
pub(crate) use residual_probe::{
    EvaluateResidualProbeReport, ResidualProbeAttributedComponentReport,
    ResidualProbeAttributionReport, ResidualProbeControlReport, ResidualProbeCorpusFreezeReport,
    ResidualProbeFitReport, ResidualProbeLossComponentSummaryReport, ResidualProbePairReport,
    ResidualProbeReconstructionSummaryReport, ResidualProbeSourceReport,
    ResidualProbeStreamingReport, ResidualProbeWaveformSummaryReport, TrainResidualProbeReport,
};
pub(crate) use residual_split::{
    EvaluateVaeResidualSplitReport, VaeResidualSplitAttributionReport, WaveformDifferenceReport,
};

#[derive(Debug, Serialize)]
pub(crate) struct TrainVaeReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub audio_files: usize,
    pub windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub vae: VaeArchitectureReport,
    pub beta: f64,
    pub beta_schedule: VaeBetaSchedule,
    #[serde(skip_serializing_if = "VaeLrSchedule::is_constant")]
    pub lr_schedule: VaeLrSchedule,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub logvar_clamp: Option<VaeLogvarClamp>,
    pub latent_spread: Option<LatentSpreadReport>,
    pub free_bits: Option<FreeBitsReport>,
    pub time_domain_loss: Option<TimeDomainLossReport>,
    pub phase_loss: Option<PhaseLossReport>,
    pub fine_detail_loss: Option<FineDetailLossReport>,
    pub frame_energy_variation_loss: Option<FrameEnergyVariationLossReport>,
    pub reconstruction_resolutions: Vec<StftResolutionReport>,
    pub smoothness: Option<SmoothnessReport>,
    pub resume_from: Option<VaeResumeReport>,
    pub max_windows: Option<usize>,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub max_steps: u64,
    pub steps: u64,
    pub timing: Option<TrainVaeTimingReport>,
    pub final_loss: Option<f32>,
    pub best_checkpoint: Option<BestCheckpointReport>,
    pub loss_component_summary: Option<VaeLossComponentSummaryReport>,
    pub loss_samples: Vec<RunLossSample>,
    pub checkpoint_dir: String,
    pub config_hash: String,
    pub recipe_hash: String,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
pub(crate) struct TrainVaeTimingReport {
    pub warmup_steps: u64,
    pub steady_steps: u64,
    pub cold_step_seconds: f64,
    pub warmup_seconds: f64,
    pub steady_seconds: f64,
    pub steady_seconds_per_step: f64,
    pub training_seconds: f64,
}

impl From<helena_train::RunStepTiming> for TrainVaeTimingReport {
    fn from(timing: helena_train::RunStepTiming) -> Self {
        Self {
            warmup_steps: timing.warmup_steps(),
            steady_steps: timing.steady_steps(),
            cold_step_seconds: timing.cold_step_seconds(),
            warmup_seconds: timing.warmup_seconds(),
            steady_seconds: timing.steady_seconds(),
            steady_seconds_per_step: timing.steady_seconds_per_step(),
            training_seconds: timing.training_seconds(),
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct BestCheckpointReport {
    pub kind: CheckpointKind,
    pub checkpoint_dir: String,
    pub completed_steps: u64,
    pub epoch: u64,
    pub score_name: String,
    pub score: f64,
    pub score_samples: usize,
}

impl From<&RunCheckpointSelection> for BestCheckpointReport {
    fn from(selection: &RunCheckpointSelection) -> Self {
        Self {
            kind: selection.kind(),
            checkpoint_dir: selection.checkpoint_dir().display().to_string(),
            completed_steps: selection.completed_steps(),
            epoch: selection.epoch(),
            score_name: selection.score().name().to_owned(),
            score: selection.score().value(),
            score_samples: selection.score().samples().get(),
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct VaeResumeReport {
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub weights_file: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeArchitectureReport {
    pub latent_dim: usize,
    pub latent_layout: EncoderLatentLayout,
    pub encoder_stride: usize,
    pub encoder_downsample_kernels: Vec<usize>,
    pub decoder_upsample: usize,
    pub decoder_bands: usize,
    pub decoder_amplitude_activation: DecoderAmplitudeActivation,
    pub decoder_carrier: DecoderCarrierConfig,
    pub decoder_fine_detail: DecoderFineDetailConfig,
    pub decoder_fine_detail_head: DecoderFineDetailHead,
    pub decoder_energy_envelope: DecoderEnergyEnvelopeConfig,
    pub decoder_noise_band_gain: f64,
    pub conditioning: VaeConditioningConfig,
    pub causal_weight_normalization: CausalWeightNormalization,
    pub synth_bands: usize,
    pub synth_hop: usize,
    pub synth_filter_taps: usize,
    pub synth_noise_len: usize,
    pub synth_low_hz: f64,
    pub synth_seed: u64,
    pub synth_excitation: helena_model::NoiseBandExcitation,
}

#[derive(Debug, Serialize)]
pub(crate) struct LatentSpreadReport {
    pub min_std: f64,
    pub weight: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub covariance_weight: Option<f32>,
}

#[derive(Debug, Serialize)]
pub(crate) struct FreeBitsReport {
    pub nats_per_dim: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct TimeDomainLossReport {
    pub waveform_l1_weight: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct PhaseLossReport {
    pub complex_stft_weight: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct FineDetailLossReport {
    pub waveform_l1_weight: f64,
    pub latent_skip_correction_l1_weight: f64,
    pub latent_skip_frame_centered_correction_l1_weight: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct FrameEnergyVariationLossReport {
    pub weight: f64,
    pub rms_floor: f64,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub(crate) struct StftResolutionReport {
    pub window: usize,
    pub hop: usize,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub(crate) struct SmoothnessReport {
    pub weight: f64,
    pub perturbation: f64,
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct VaeLossComponentSummaryReport {
    pub samples: usize,
    pub first_completed_step: u64,
    pub last_completed_step: u64,
    pub reconstruction_loss: Option<ScalarSummaryReport>,
    pub spectral_reconstruction_loss: Option<ScalarSummaryReport>,
    pub waveform_l1_loss: Option<ScalarSummaryReport>,
    pub complex_stft_loss: Option<ScalarSummaryReport>,
    pub fine_detail_waveform_l1_loss: Option<ScalarSummaryReport>,
    pub fine_detail_latent_skip_correction_l1_loss: Option<ScalarSummaryReport>,
    pub fine_detail_frame_centered_latent_skip_correction_l1_loss: Option<ScalarSummaryReport>,
    pub frame_energy_variation_loss: Option<ScalarSummaryReport>,
    pub kl_loss: Option<ScalarSummaryReport>,
    pub beta: Option<ScalarSummaryReport>,
    pub latent_spread_loss: Option<ScalarSummaryReport>,
    pub smoothness_loss: Option<ScalarSummaryReport>,
}

impl VaeLossComponentSummaryReport {
    pub(crate) fn from_loss_samples(samples: &[RunLossSample]) -> Option<Self> {
        let mut summary = LossComponentAccumulator::default();
        for sample in samples {
            summary.observe(sample);
        }
        summary.finish()
    }
}

#[derive(Clone, Copy, Debug, Serialize)]
pub(crate) struct ScalarSummaryReport {
    pub samples: usize,
    pub first: f64,
    pub last: f64,
    pub min: f64,
    pub mean: f64,
    pub max: f64,
}

#[derive(Default)]
struct LossComponentAccumulator {
    samples: usize,
    first_completed_step: Option<u64>,
    last_completed_step: Option<u64>,
    reconstruction_loss: ScalarAccumulator,
    spectral_reconstruction_loss: ScalarAccumulator,
    waveform_l1_loss: ScalarAccumulator,
    complex_stft_loss: ScalarAccumulator,
    fine_detail_waveform_l1_loss: ScalarAccumulator,
    fine_detail_latent_skip_correction_l1_loss: ScalarAccumulator,
    fine_detail_frame_centered_latent_skip_correction_l1_loss: ScalarAccumulator,
    frame_energy_variation_loss: ScalarAccumulator,
    kl_loss: ScalarAccumulator,
    beta: ScalarAccumulator,
    latent_spread_loss: ScalarAccumulator,
    smoothness_loss: ScalarAccumulator,
}

impl LossComponentAccumulator {
    fn observe(&mut self, sample: &RunLossSample) {
        let mut observed = false;
        observed |= self
            .reconstruction_loss
            .observe(sample.scalar(RECONSTRUCTION_LOSS));
        observed |= self
            .spectral_reconstruction_loss
            .observe(sample.scalar(SPECTRAL_RECONSTRUCTION_LOSS));
        observed |= self
            .waveform_l1_loss
            .observe(sample.scalar(WAVEFORM_L1_LOSS));
        observed |= self
            .complex_stft_loss
            .observe(sample.scalar(COMPLEX_STFT_LOSS));
        observed |= self
            .fine_detail_waveform_l1_loss
            .observe(sample.scalar(FINE_DETAIL_WAVEFORM_L1_LOSS));
        observed |= self
            .fine_detail_latent_skip_correction_l1_loss
            .observe(sample.scalar(FINE_DETAIL_LATENT_SKIP_CORRECTION_L1_LOSS));
        observed |= self
            .fine_detail_frame_centered_latent_skip_correction_l1_loss
            .observe(sample.scalar(FINE_DETAIL_FRAME_CENTERED_LATENT_SKIP_CORRECTION_L1_LOSS));
        observed |= self
            .frame_energy_variation_loss
            .observe(sample.scalar(FRAME_ENERGY_VARIATION_LOSS));
        observed |= self.kl_loss.observe(sample.scalar(KL_LOSS));
        observed |= self.beta.observe(sample.scalar(BETA));
        observed |= self
            .latent_spread_loss
            .observe(sample.scalar(LATENT_SPREAD_LOSS));
        observed |= self.smoothness_loss.observe(sample.scalar(SMOOTHNESS_LOSS));

        if observed {
            self.samples += 1;
            self.first_completed_step
                .get_or_insert(sample.completed_steps);
            self.last_completed_step = Some(sample.completed_steps);
        }
    }

    fn finish(self) -> Option<VaeLossComponentSummaryReport> {
        let (Some(first_completed_step), Some(last_completed_step)) =
            (self.first_completed_step, self.last_completed_step)
        else {
            return None;
        };
        Some(VaeLossComponentSummaryReport {
            samples: self.samples,
            first_completed_step,
            last_completed_step,
            reconstruction_loss: self.reconstruction_loss.finish(),
            spectral_reconstruction_loss: self.spectral_reconstruction_loss.finish(),
            waveform_l1_loss: self.waveform_l1_loss.finish(),
            complex_stft_loss: self.complex_stft_loss.finish(),
            fine_detail_waveform_l1_loss: self.fine_detail_waveform_l1_loss.finish(),
            fine_detail_latent_skip_correction_l1_loss: self
                .fine_detail_latent_skip_correction_l1_loss
                .finish(),
            fine_detail_frame_centered_latent_skip_correction_l1_loss: self
                .fine_detail_frame_centered_latent_skip_correction_l1_loss
                .finish(),
            frame_energy_variation_loss: self.frame_energy_variation_loss.finish(),
            kl_loss: self.kl_loss.finish(),
            beta: self.beta.finish(),
            latent_spread_loss: self.latent_spread_loss.finish(),
            smoothness_loss: self.smoothness_loss.finish(),
        })
    }
}

trait RunLossSampleScalars {
    fn scalar(&self, name: TermName) -> Option<f64>;
}

impl RunLossSampleScalars for RunLossSample {
    fn scalar(&self, name: TermName) -> Option<f64> {
        self.scalars.get(name.as_str()).copied()
    }
}

#[derive(Default)]
struct ScalarAccumulator {
    samples: usize,
    first: f64,
    last: f64,
    min: f64,
    max: f64,
    sum: f64,
}

impl ScalarAccumulator {
    fn observe(&mut self, value: Option<f64>) -> bool {
        let Some(value) = value else {
            return false;
        };
        if self.samples == 0 {
            self.first = value;
            self.min = value;
            self.max = value;
        } else {
            self.min = self.min.min(value);
            self.max = self.max.max(value);
        }
        self.samples += 1;
        self.last = value;
        self.sum += value;
        true
    }

    fn finish(self) -> Option<ScalarSummaryReport> {
        if self.samples == 0 {
            return None;
        }
        Some(ScalarSummaryReport {
            samples: self.samples,
            first: self.first,
            last: self.last,
            min: self.min,
            mean: self.sum / self.samples as f64,
            max: self.max,
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use helena_train::{RunLossSample, TrainingBatchSource};

    use super::*;

    #[test]
    fn component_summary_is_absent_without_objective_scalars() {
        let samples = vec![sample(1, [])];

        assert!(VaeLossComponentSummaryReport::from_loss_samples(&samples).is_none());
    }

    #[test]
    fn component_summary_tracks_residual_loss_samples() {
        let samples = vec![
            sample(
                1,
                [
                    (RECONSTRUCTION_LOSS, 10.0),
                    (FINE_DETAIL_WAVEFORM_L1_LOSS, 0.5),
                    (FINE_DETAIL_LATENT_SKIP_CORRECTION_L1_LOSS, 0.75),
                    (KL_LOSS, 2.0),
                    (BETA, 0.1),
                ],
            ),
            sample(2, [(FINE_DETAIL_WAVEFORM_L1_LOSS, 0.25), (BETA, 0.2)]),
            sample(3, [(RECONSTRUCTION_LOSS, 4.0), (KL_LOSS, 1.0)]),
        ];

        let summary = VaeLossComponentSummaryReport::from_loss_samples(&samples).unwrap();

        assert_eq!(summary.samples, 3);
        assert_eq!(summary.first_completed_step, 1);
        assert_eq!(summary.last_completed_step, 3);
        let fine_detail = summary.fine_detail_waveform_l1_loss.unwrap();
        assert_eq!(fine_detail.samples, 2);
        assert_eq!(fine_detail.first, 0.5);
        assert_eq!(fine_detail.last, 0.25);
        assert_eq!(fine_detail.min, 0.25);
        assert_eq!(fine_detail.mean, 0.375);
        assert_eq!(fine_detail.max, 0.5);
        assert_eq!(
            summary
                .fine_detail_latent_skip_correction_l1_loss
                .unwrap()
                .first,
            0.75
        );
        assert_eq!(summary.reconstruction_loss.unwrap().last, 4.0);
        assert!(summary.waveform_l1_loss.is_none());
    }

    fn sample<const N: usize>(
        completed_steps: u64,
        scalars: [(TermName, f64); N],
    ) -> RunLossSample {
        RunLossSample {
            completed_steps,
            epoch: 1,
            epoch_step: completed_steps as usize,
            batch_index: 0,
            batches: 1,
            source: Some(TrainingBatchSource::waveform_window(0, 0, 0)),
            loss: 1.0,
            scalars: BTreeMap::from_iter(
                scalars
                    .into_iter()
                    .map(|(name, value)| (name.as_str().to_owned(), value)),
            ),
        }
    }
}
