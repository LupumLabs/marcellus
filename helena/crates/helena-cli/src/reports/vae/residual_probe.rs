use helena_train::vae::metrics::{
    RESIDUAL_PROBE_COMPLEX_STFT_LOSS, RESIDUAL_PROBE_RESIDUAL_L1_LOSS,
    RESIDUAL_PROBE_SPECTRAL_LOSS, RESIDUAL_PROBE_WAVEFORM_L1_LOSS,
};
use helena_train::{ResidualProbeCorpusRuntime, RunLossSample, TermName};
use serde::Serialize;

use super::{BestCheckpointReport, ReconstructionResponsivenessReport, ScalarSummaryReport};
use crate::reports::AudioInputDigestReport;

#[derive(Debug, Serialize)]
pub(crate) struct TrainResidualProbeReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub corpus_freeze: ResidualProbeCorpusFreezeReport,
    pub audio_files: usize,
    pub windows: usize,
    pub sample_rate: u32,
    pub channels: usize,
    pub source: ResidualProbeSourceReport,
    pub probe_config: serde_json::Value,
    pub max_windows: usize,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub max_steps: u64,
    pub steps: u64,
    pub final_loss: Option<f32>,
    pub best_checkpoint: Option<BestCheckpointReport>,
    pub loss_component_summary: Option<ResidualProbeLossComponentSummaryReport>,
    pub loss_samples: Vec<RunLossSample>,
    pub checkpoint_dir: String,
    pub experiment_config_hash: String,
    pub probe_config_hash: String,
    pub recipe_hash: String,
}

#[derive(Debug, Serialize)]
#[serde(tag = "strategy", rename_all = "snake_case")]
pub(crate) enum ResidualProbeCorpusFreezeReport {
    CpuParallel { seconds: f64 },
    WgpuBatched { batch_size: usize, seconds: f64 },
}

impl ResidualProbeCorpusFreezeReport {
    pub(crate) fn new(runtime: ResidualProbeCorpusRuntime, seconds: f64) -> Self {
        match runtime {
            ResidualProbeCorpusRuntime::CpuParallel => Self::CpuParallel { seconds },
            ResidualProbeCorpusRuntime::Wgpu { batch_size } => Self::WgpuBatched {
                batch_size: batch_size.get(),
                seconds,
            },
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeSourceReport {
    pub checkpoint_dir: String,
    pub recipe_hash: String,
    pub run_id: String,
    pub step: u64,
    pub weights_file: String,
    pub weights_fingerprint: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct EvaluateResidualProbeReport {
    pub project: String,
    pub experiment_name: String,
    pub backend: String,
    pub batch_size: usize,
    pub stream_block_frames: usize,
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
    pub source: ResidualProbeSourceReport,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub controls: Vec<ResidualProbeControlReport>,
    pub attribution: ResidualProbeAttributionReport,
    pub streaming: ResidualProbeStreamingReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeControlReport {
    pub control: String,
    pub definition: String,
    pub residual: ResidualProbeWaveformSummaryReport,
    pub residual_fit: ResidualProbeFitReport,
    pub reconstruction: ResidualProbeReconstructionSummaryReport,
    pub responsiveness: Option<ReconstructionResponsivenessReport>,
    pub pairs: Vec<ResidualProbePairReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbePairReport {
    pub index: usize,
    pub original_rms: f64,
    pub reconstruction_rms: f64,
    pub reconstruction_to_original_rms_ratio: Option<f64>,
    pub error_rms: f64,
    pub error_to_original_rms_ratio: Option<f64>,
    pub target_residual_rms: f64,
    pub predicted_residual_rms: f64,
    pub residual_fit_error_rms: f64,
    pub residual_fit_error_to_target_rms_ratio: Option<f64>,
    pub residual_zero_lag_correlation: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeWaveformSummaryReport {
    pub mean_rms: f64,
    pub min_rms: f64,
    pub max_rms: f64,
    pub relative_range: Option<f64>,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeFitReport {
    pub mean_target_residual_rms: f64,
    pub mean_error_rms: f64,
    pub normalized_error: Option<f64>,
    pub mean_zero_lag_correlation: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeReconstructionSummaryReport {
    pub mean_original_rms: f64,
    pub mean_reconstruction_rms: f64,
    pub mean_error_rms: f64,
    pub mean_reconstruction_to_original_rms_ratio: Option<f64>,
    pub mean_error_to_original_rms_ratio: Option<f64>,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeAttributionReport {
    pub bias_only: ResidualProbeAttributedComponentReport,
    pub weight_conditioned_effect: ResidualProbeAttributedComponentReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeAttributedComponentReport {
    pub waveform: ResidualProbeWaveformSummaryReport,
    pub residual_fit: ResidualProbeFitReport,
    pub target_residual_responsiveness: Option<ReconstructionResponsivenessReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeStreamingReport {
    pub block_frames: usize,
    pub max_abs_difference: f64,
    pub rms_difference: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct ResidualProbeLossComponentSummaryReport {
    pub samples: usize,
    pub first_completed_step: u64,
    pub last_completed_step: u64,
    pub total_loss: Option<ScalarSummaryReport>,
    pub spectral_loss: Option<ScalarSummaryReport>,
    pub waveform_l1_loss: Option<ScalarSummaryReport>,
    pub complex_stft_loss: Option<ScalarSummaryReport>,
    pub residual_l1_loss: Option<ScalarSummaryReport>,
}

impl ResidualProbeLossComponentSummaryReport {
    pub(crate) fn from_loss_samples(samples: &[RunLossSample]) -> Option<Self> {
        let mut summary = ResidualProbeLossAccumulator::default();
        for sample in samples {
            summary.observe(sample);
        }
        summary.finish()
    }
}

#[derive(Default)]
struct ResidualProbeLossAccumulator {
    samples: usize,
    first_completed_step: Option<u64>,
    last_completed_step: Option<u64>,
    total_loss: ScalarAccumulator,
    spectral_loss: ScalarAccumulator,
    waveform_l1_loss: ScalarAccumulator,
    complex_stft_loss: ScalarAccumulator,
    residual_l1_loss: ScalarAccumulator,
}

impl ResidualProbeLossAccumulator {
    fn observe(&mut self, sample: &RunLossSample) {
        self.samples += 1;
        self.first_completed_step
            .get_or_insert(sample.completed_steps);
        self.last_completed_step = Some(sample.completed_steps);
        self.total_loss.observe(Some(f64::from(sample.loss)));
        self.spectral_loss
            .observe(scalar(sample, RESIDUAL_PROBE_SPECTRAL_LOSS));
        self.waveform_l1_loss
            .observe(scalar(sample, RESIDUAL_PROBE_WAVEFORM_L1_LOSS));
        self.complex_stft_loss
            .observe(scalar(sample, RESIDUAL_PROBE_COMPLEX_STFT_LOSS));
        self.residual_l1_loss
            .observe(scalar(sample, RESIDUAL_PROBE_RESIDUAL_L1_LOSS));
    }

    fn finish(self) -> Option<ResidualProbeLossComponentSummaryReport> {
        let (Some(first_completed_step), Some(last_completed_step)) =
            (self.first_completed_step, self.last_completed_step)
        else {
            return None;
        };
        Some(ResidualProbeLossComponentSummaryReport {
            samples: self.samples,
            first_completed_step,
            last_completed_step,
            total_loss: self.total_loss.finish(),
            spectral_loss: self.spectral_loss.finish(),
            waveform_l1_loss: self.waveform_l1_loss.finish(),
            complex_stft_loss: self.complex_stft_loss.finish(),
            residual_l1_loss: self.residual_l1_loss.finish(),
        })
    }
}

fn scalar(sample: &RunLossSample, name: TermName) -> Option<f64> {
    sample.scalars.get(name.as_str()).copied()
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
    fn observe(&mut self, value: Option<f64>) {
        let Some(value) = value else {
            return;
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

    use helena_train::TrainingBatchSource;

    use super::*;

    #[test]
    fn summary_tracks_probe_vocabulary_without_vae_terms() {
        let samples = vec![sample(
            3,
            [
                (RESIDUAL_PROBE_SPECTRAL_LOSS, 2.0),
                (RESIDUAL_PROBE_RESIDUAL_L1_LOSS, 0.5),
            ],
        )];

        let summary = ResidualProbeLossComponentSummaryReport::from_loss_samples(&samples).unwrap();

        assert_eq!(summary.samples, 1);
        assert_eq!(summary.total_loss.unwrap().last, 3.0);
        assert_eq!(summary.spectral_loss.unwrap().last, 2.0);
        assert_eq!(summary.residual_l1_loss.unwrap().last, 0.5);
        assert!(summary.waveform_l1_loss.is_none());
    }

    fn sample<const N: usize>(
        completed_steps: u64,
        scalars: [(TermName, f64); N],
    ) -> RunLossSample {
        RunLossSample {
            completed_steps,
            epoch: 1,
            epoch_step: 1,
            batch_index: 0,
            batches: 1,
            source: Some(TrainingBatchSource::waveform_window(0, 0, 0)),
            loss: 3.0,
            scalars: BTreeMap::from_iter(
                scalars
                    .into_iter()
                    .map(|(name, value)| (name.as_str().to_owned(), value)),
            ),
        }
    }
}
