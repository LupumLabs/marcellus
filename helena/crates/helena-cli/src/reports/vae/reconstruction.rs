use helena_eval::{ReconstructionResponsiveness, ResponseAxis};
use helena_infer::{VaeEnergyEnvelopeStats, VaeFilmValueStats};
use serde::Serialize;

use super::super::{AudioInputDigestReport, SignalPreservationReport, SpectralReport};

#[derive(Debug, Serialize)]
pub(crate) struct VaeReconstructCliReport {
    pub checkpoint: String,
    pub recipe_hash: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub config: String,
    pub config_hash: String,
    pub sample_rate: u32,
    pub channels: usize,
    pub backend: String,
    pub batch_size: usize,
    pub audio_files: usize,
    pub windows: usize,
    pub max_windows: Option<usize>,
    pub exported_pairs: usize,
    /// `None` when the exported set cannot measure input variation.
    pub responsiveness: Option<ReconstructionResponsivenessReport>,
    /// Omitted for checkpoints without a FiLM conditioning placement.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub film_counterfactual_responsiveness: Option<VaeFilmCounterfactualResponsivenessReport>,
    /// `None` when the exported set cannot measure input variation.
    pub carrier_projection_responsiveness: Option<VaeCarrierProjectionResponsivenessReport>,
    pub input_audio: Vec<AudioInputDigestReport>,
    pub pairs: Vec<VaeReconstructPairReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeReconstructPairReport {
    pub index: usize,
    pub frames: usize,
    pub duration_seconds: f64,
    pub original_wav: String,
    pub reconstruction_wav: String,
    pub rms_error: f64,
    pub rms_original: f64,
    pub rms_reconstruction: f64,
    pub rms_error_to_original_ratio: Option<f64>,
    pub rms_reconstruction_to_original_ratio: Option<f64>,
    pub signal: SignalPreservationReport,
    /// `None` when the exported window is shorter than the smallest STFT window.
    pub spectral: Option<SpectralReport>,
    pub decoder_attribution: VaeDecoderAttributionReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeDecoderAttributionReport {
    pub waveform_rms: f64,
    pub carrier_rms: f64,
    pub carrier_to_waveform_rms_ratio: Option<f64>,
    pub carrier_projection: VaeCarrierProjectionAttributionReport,
    pub fine_detail_rms: Option<f64>,
    pub fine_detail_to_waveform_rms_ratio: Option<f64>,
    pub latent_skip: Option<VaeLatentSkipAttributionReport>,
    pub input_film: Option<VaeDecoderInputFilmAttributionReport>,
    pub body_film: Option<VaeDecoderBodyFilmAttributionReport>,
    pub additive_residual_rms: f64,
    pub energy_envelope: Option<VaeEnergyEnvelopeReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeCarrierProjectionAttributionReport {
    pub weight_only_rms: f64,
    pub weight_only_to_carrier_rms_ratio: Option<f64>,
    pub temporally_centered_weight_only_rms: f64,
    pub temporally_centered_weight_only_to_carrier_rms_ratio: Option<f64>,
    pub bias_only_rms: f64,
    pub bias_only_to_carrier_rms_ratio: Option<f64>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeCarrierProjectionResponsivenessReport {
    pub weight_only: Option<ReconstructionResponsivenessReport>,
    pub temporally_centered_weight_only: Option<ReconstructionResponsivenessReport>,
    pub bias_only: Option<ReconstructionResponsivenessReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeDecoderBodyFilmAttributionReport {
    pub waveform_without_body_film_rms: f64,
    pub waveform_without_body_film_to_waveform_rms_ratio: Option<f64>,
    pub waveform_with_zero_conditioning_rms: f64,
    pub waveform_with_zero_conditioning_to_waveform_rms_ratio: Option<f64>,
    pub total_effect_rms: f64,
    pub total_effect_to_waveform_rms_ratio: Option<f64>,
    pub zero_conditioning_effect_rms: f64,
    pub zero_conditioning_effect_to_waveform_rms_ratio: Option<f64>,
    pub zero_conditioning_effect_to_total_effect_rms_ratio: Option<f64>,
    pub feature_effect_rms: f64,
    pub feature_effect_to_waveform_rms_ratio: Option<f64>,
    pub feature_effect_to_total_effect_rms_ratio: Option<f64>,
    pub effect_additive_residual_rms: f64,
    pub modulation: VaeDecoderBodyFilmModulationReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeDecoderBodyFilmModulationReport {
    pub body_channels: usize,
    pub frames: usize,
    pub scale_delta: VaeFilmValueStatsReport,
    pub shift: VaeFilmValueStatsReport,
    pub zero_conditioning_scale_delta: VaeFilmValueStatsReport,
    pub zero_conditioning_shift: VaeFilmValueStatsReport,
    pub feature_scale_delta: VaeFilmValueStatsReport,
    pub feature_shift: VaeFilmValueStatsReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeDecoderInputFilmAttributionReport {
    pub waveform_without_input_film_rms: f64,
    pub waveform_without_input_film_to_waveform_rms_ratio: Option<f64>,
    pub waveform_with_zero_conditioning_rms: f64,
    pub waveform_with_zero_conditioning_to_waveform_rms_ratio: Option<f64>,
    pub total_effect_rms: f64,
    pub total_effect_to_waveform_rms_ratio: Option<f64>,
    pub zero_conditioning_effect_rms: f64,
    pub zero_conditioning_effect_to_waveform_rms_ratio: Option<f64>,
    pub zero_conditioning_effect_to_total_effect_rms_ratio: Option<f64>,
    pub feature_effect_rms: f64,
    pub feature_effect_to_waveform_rms_ratio: Option<f64>,
    pub feature_effect_to_total_effect_rms_ratio: Option<f64>,
    pub effect_additive_residual_rms: f64,
    pub modulation: VaeDecoderInputFilmModulationReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeDecoderInputFilmModulationReport {
    pub latent_dim: usize,
    pub frames: usize,
    pub scale_delta: VaeFilmValueStatsReport,
    pub shift: VaeFilmValueStatsReport,
    pub zero_conditioning_scale_delta: VaeFilmValueStatsReport,
    pub zero_conditioning_shift: VaeFilmValueStatsReport,
    pub feature_scale_delta: VaeFilmValueStatsReport,
    pub feature_shift: VaeFilmValueStatsReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeFilmValueStatsReport {
    pub min: f64,
    pub mean: f64,
    pub max: f64,
    pub rms: f64,
}

impl From<VaeFilmValueStats> for VaeFilmValueStatsReport {
    fn from(stats: VaeFilmValueStats) -> Self {
        Self {
            min: stats.min(),
            mean: stats.mean(),
            max: stats.max(),
            rms: stats.rms(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeLatentSkipAttributionReport {
    pub fine_detail_without_latent_skip_rms: f64,
    pub fine_detail_without_latent_skip_to_waveform_rms_ratio: Option<f64>,
    pub effect_rms: f64,
    pub effect_to_waveform_rms_ratio: Option<f64>,
    pub effect_to_fine_detail_rms_ratio: Option<f64>,
    pub bounded: Option<VaeBoundedLatentSkipAttributionReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeBoundedLatentSkipAttributionReport {
    pub gain: VaeBoundedLatentSkipGainReport,
    pub positive_maximum_effect_rms: f64,
    pub positive_maximum_effect_to_effect_rms_ratio: Option<f64>,
    pub negative_maximum_effect_rms: f64,
    pub negative_maximum_effect_to_effect_rms_ratio: Option<f64>,
    pub projection_decomposition: Option<VaeBoundedLatentSkipProjectionDecompositionReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeBoundedLatentSkipProjectionDecompositionReport {
    pub weight_only: VaeBoundedLatentSkipCounterfactualReport,
    pub temporally_centered_weight_only: VaeBoundedLatentSkipCounterfactualReport,
    pub bias_only: VaeBoundedLatentSkipCounterfactualReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeBoundedLatentSkipCounterfactualReport {
    pub positive_maximum_effect_rms: f64,
    pub positive_maximum_effect_to_effect_rms_ratio: Option<f64>,
    pub negative_maximum_effect_rms: f64,
    pub negative_maximum_effect_to_effect_rms_ratio: Option<f64>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeBoundedLatentSkipGainReport {
    pub maximum_absolute: f64,
    pub effective: f64,
    pub absolute_fraction_of_maximum: f64,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeEnergyEnvelopeReport {
    pub frames: usize,
    pub channels: Vec<VaeEnergyEnvelopeChannelReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct VaeEnergyEnvelopeChannelReport {
    pub channel: usize,
    pub min: f64,
    pub mean: f64,
    pub max: f64,
}

impl From<&VaeEnergyEnvelopeStats> for VaeEnergyEnvelopeReport {
    fn from(stats: &VaeEnergyEnvelopeStats) -> Self {
        Self {
            frames: stats.frames(),
            channels: stats
                .channels()
                .iter()
                .map(|channel| VaeEnergyEnvelopeChannelReport {
                    channel: channel.channel(),
                    min: channel.min(),
                    mean: channel.mean(),
                    max: channel.max(),
                })
                .collect(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct ReconstructionResponsivenessReport {
    pub energy: Option<ResponseAxisReport>,
    pub spectral: Option<ResponseAxisReport>,
}

#[derive(Debug, Serialize)]
#[serde(tag = "placement", rename_all = "snake_case")]
pub(crate) enum VaeFilmCounterfactualResponsivenessReport {
    InputFilm {
        identity: Option<ReconstructionResponsivenessReport>,
        zero_conditioning: Option<ReconstructionResponsivenessReport>,
    },
    BodyFilm {
        identity: Option<ReconstructionResponsivenessReport>,
        zero_conditioning: Option<ReconstructionResponsivenessReport>,
    },
}

#[derive(Debug, Serialize)]
pub(crate) struct ResponseAxisReport {
    pub tracking: f64,
    pub response: f64,
}

impl From<ReconstructionResponsiveness> for ReconstructionResponsivenessReport {
    fn from(responsiveness: ReconstructionResponsiveness) -> Self {
        Self {
            energy: responsiveness.energy().map(ResponseAxisReport::from),
            spectral: responsiveness.spectral().map(ResponseAxisReport::from),
        }
    }
}

impl From<ResponseAxis> for ResponseAxisReport {
    fn from(axis: ResponseAxis) -> Self {
        Self {
            tracking: axis.tracking(),
            response: axis.response(),
        }
    }
}
