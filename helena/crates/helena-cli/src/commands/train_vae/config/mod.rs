use helena::Result;
use helena_model::{
    VaeBetaSchedule, VaeConfig, VaeFreeBits, VaeLatentSpread, deserialize_present_logvar_clamp,
};
use helena_train::{
    ComplexStftLoss, FineDetailWaveformLoss, FrameEnergyVariationLoss,
    InterpolationConsistencySpec, VaeLogvarClamp, VaeLrSchedule, VaeStepDiagnostics,
    WaveformL1Loss,
};
use serde::{Deserialize, Serialize};

mod diagnostics;
mod loading;
mod model_defaults;
mod recipe;
mod reconstruction;
mod reports;
#[cfg(test)]
mod tests;
mod validation;

use diagnostics::{VaeDiagnosticsConfig, vae_step_diagnostics_from_env};
pub(super) use loading::load_vae_run_config;
pub(in crate::commands) use loading::load_vae_run_config_bytes;
pub(super) use recipe::vae_recipe_hash;
pub(in crate::commands) use recipe::vae_recipe_hash_from_reports;
use reconstruction::{
    FineDetailLossConfig, FrameEnergyVariationLossConfig, PhaseLossConfig, SmoothnessConfig,
    StftResolutionConfig, TimeDomainLossConfig, default_resolutions,
};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::commands) struct VaeRunConfig {
    pub(super) vae: VaeConfig,
    pub(super) beta: f64,
    #[serde(default, skip_serializing_if = "VaeBetaSchedule::is_constant")]
    pub(super) beta_schedule: VaeBetaSchedule,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) latent_spread: Option<VaeLatentSpread>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) free_bits: Option<VaeFreeBits>,
    #[serde(default = "default_resolutions")]
    reconstruction_resolutions: Vec<StftResolutionConfig>,
    #[serde(default, skip_serializing_if = "TimeDomainLossConfig::is_disabled")]
    time_domain_loss: TimeDomainLossConfig,
    #[serde(default, skip_serializing_if = "PhaseLossConfig::is_disabled")]
    phase_loss: PhaseLossConfig,
    #[serde(default, skip_serializing_if = "FineDetailLossConfig::is_disabled")]
    fine_detail_loss: FineDetailLossConfig,
    #[serde(
        default,
        skip_serializing_if = "FrameEnergyVariationLossConfig::is_disabled"
    )]
    frame_energy_variation_loss: FrameEnergyVariationLossConfig,
    #[serde(default)]
    smoothness: Option<SmoothnessConfig>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    diagnostics: Option<VaeDiagnosticsConfig>,
    #[serde(default, skip_serializing_if = "VaeLrSchedule::is_constant")]
    pub(super) lr_schedule: VaeLrSchedule,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "deserialize_present_logvar_clamp"
    )]
    pub(super) logvar_clamp: Option<VaeLogvarClamp>,
}

impl VaeRunConfig {
    pub(super) fn resolution_pairs(&self) -> Result<Vec<(usize, usize)>> {
        self.reconstruction_resolutions
            .iter()
            .map(|r| {
                r.validate()?;
                Ok((r.window(), r.hop()))
            })
            .collect()
    }

    pub(super) fn max_window(&self) -> usize {
        self.reconstruction_resolutions
            .iter()
            .map(|r| r.window())
            .max()
            .expect("validated resolutions are non-empty")
    }

    pub(super) fn smoothness_spec(&self) -> Option<InterpolationConsistencySpec> {
        self.smoothness.map(SmoothnessConfig::spec)
    }

    pub(super) fn waveform_l1_loss(&self) -> Result<WaveformL1Loss> {
        self.time_domain_loss.waveform_l1_loss()
    }

    pub(super) fn complex_stft_loss(&self) -> Result<ComplexStftLoss> {
        self.phase_loss.complex_stft_loss()
    }

    pub(super) fn fine_detail_waveform_l1_loss(&self) -> Result<FineDetailWaveformLoss> {
        let samples_per_frame = match self.vae.decoder.fine_detail {
            helena_model::DecoderFineDetailConfig::DirectWaveform {
                samples_per_frame, ..
            } => Some(samples_per_frame),
            _ => None,
        };
        self.fine_detail_loss
            .fine_detail_waveform_l1_loss(samples_per_frame)
    }

    pub(super) fn frame_energy_variation_loss(&self) -> Result<FrameEnergyVariationLoss> {
        self.frame_energy_variation_loss
            .loss(self.vae.encoder.total_stride())
    }

    pub(super) fn step_diagnostics(&self) -> Result<VaeStepDiagnostics> {
        self.diagnostics
            .map(VaeDiagnosticsConfig::step_diagnostics)
            .unwrap_or_else(|| Ok(vae_step_diagnostics_from_env()))
    }
}
