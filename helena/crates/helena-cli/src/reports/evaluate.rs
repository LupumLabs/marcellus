use helena::eval::WaveformQuality;
use helena_eval::SpectralDistance;
use serde::Serialize;

use super::{BootstrapReport, ConfidenceIntervalReport, SeedPolicyReport};

#[derive(Debug, Serialize)]
pub(crate) struct EvaluateReport {
    pub project: String,
    pub experiment_name: String,
    pub generator_kind: String,
    pub latent_dim: usize,
    pub cond_dim: usize,
    pub latent_hz: f32,
    /// Diffusion sampler steps used.
    pub steps: usize,
    pub duration_seconds: f32,
    pub seed_policy: SeedPolicyReport,
    pub items: usize,
    pub checkpoint: String,
    pub config_hash: String,
    pub aggregate: AggregateMetrics,
    pub outputs: Vec<EvaluatedItemReport>,
    /// Bootstrap configuration for `aggregate.spectral`.
    pub bootstrap: BootstrapReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct EvaluatedItemReport {
    pub item_id: String,
    /// Generated frames per channel.
    pub generated_frames: usize,
    /// Reference frames per channel after resampling to the config rate.
    pub reference_frames: usize,
    /// Common-prefix frames the spectral distance scored over.
    pub compared_frames: usize,
    pub channels: u16,
    pub generated: WaveformQualityReport,
    pub reference: WaveformQualityReport,
    /// Lowest per-window RMS of the generated clip.
    pub noise_floor: f32,
    /// Noise-floor window actually used.
    pub noise_window_frames: usize,
    /// `None` when the compared clip is too short for STFT.
    pub spectral: Option<SpectralReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformQualityReport {
    pub clipping_rate: f32,
    pub peak: f32,
    pub rms: f32,
    /// RMS of the per-channel sample means.
    pub dc_offset_rms: f32,
    /// Peak-to-RMS ratio; absent for exact silence.
    pub crest_factor: Option<f32>,
    /// Mean per-channel centered sign-transition rate; absent below two frames.
    pub zero_crossing_rate: Option<f32>,
    /// First-difference RMS relative to centered RMS.
    pub normalized_first_difference_rms: Option<f32>,
}

impl From<&WaveformQuality> for WaveformQualityReport {
    fn from(q: &WaveformQuality) -> Self {
        Self {
            clipping_rate: q.clipping_rate(),
            peak: q.peak(),
            rms: q.rms(),
            dc_offset_rms: q.dc_offset_rms(),
            crest_factor: q.crest_factor(),
            zero_crossing_rate: q.zero_crossing_rate(),
            normalized_first_difference_rms: q.normalized_first_difference_rms(),
        }
    }
}

/// MR-STFT distance of a generated clip from its reference.
#[derive(Debug, Serialize)]
pub(crate) struct SpectralReport {
    pub spectral_convergence: f32,
    pub log_magnitude: f32,
    pub total: f32,
    /// STFT window sizes scored.
    pub windows: Vec<usize>,
}

impl SpectralReport {
    pub(crate) fn new(distance: &SpectralDistance, windows: Vec<usize>) -> Self {
        Self {
            spectral_convergence: distance.spectral_convergence(),
            log_magnitude: distance.log_magnitude(),
            total: distance.total(),
            windows,
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct AggregateMetrics {
    /// MR-STFT faithfulness means with intervals.
    pub spectral: Option<SpectralAggregateReport>,
    pub mean_generated_rms: f32,
    pub mean_generated_clipping_rate: f32,
    pub mean_generated_dc_offset_rms: f32,
    pub generated_crest_factor: OptionalMetricAggregateReport,
    pub generated_zero_crossing_rate: OptionalMetricAggregateReport,
    pub generated_normalized_first_difference_rms: OptionalMetricAggregateReport,
    /// Mean `compared / reference` frame ratio.
    pub mean_reference_coverage: f32,
    /// Mean `compared / generated` frame ratio.
    pub mean_generated_coverage: f32,
}

/// Mean of a metric that is not defined for every waveform shape.
#[derive(Debug, Serialize)]
pub(crate) struct OptionalMetricAggregateReport {
    pub items_scored: usize,
    pub mean: Option<f32>,
}

#[derive(Debug, Serialize)]
pub(crate) struct SpectralAggregateReport {
    /// Items whose clip was long enough for the spectral arm.
    pub items_scored: usize,
    pub total: ConfidenceIntervalReport,
    pub spectral_convergence: ConfidenceIntervalReport,
    pub log_magnitude: ConfidenceIntervalReport,
}
