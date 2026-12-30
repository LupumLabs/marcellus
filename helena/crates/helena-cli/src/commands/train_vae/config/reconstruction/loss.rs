use helena::{Error, Result};
use helena_train::{
    ComplexStftLoss, FineDetailWaveformLoss, FrameEnergyVariationLoss, WaveformL1Loss,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::commands::train_vae::config) struct TimeDomainLossConfig {
    #[serde(default)]
    waveform_l1_weight: f64,
}

impl TimeDomainLossConfig {
    pub(in crate::commands::train_vae::config) fn is_disabled(&self) -> bool {
        self.waveform_l1_weight == 0.0
    }

    pub(in crate::commands::train_vae::config) fn is_enabled(&self) -> bool {
        self.waveform_l1_weight > 0.0
    }

    pub(in crate::commands::train_vae::config) fn waveform_l1_weight(self) -> f64 {
        self.waveform_l1_weight
    }

    pub(in crate::commands::train_vae::config) fn validate(&self) -> Result<()> {
        let _ = self.waveform_l1_loss()?;
        Ok(())
    }

    pub(in crate::commands::train_vae::config) fn waveform_l1_loss(
        &self,
    ) -> Result<WaveformL1Loss> {
        WaveformL1Loss::new(self.waveform_l1_weight).map_err(|err| match err {
            Error::Validation(message) => {
                Error::validation(format!("time_domain_loss.waveform_l1_weight: {message}"))
            }
            other => other,
        })
    }
}

impl Default for TimeDomainLossConfig {
    fn default() -> Self {
        Self {
            waveform_l1_weight: 0.0,
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::commands::train_vae::config) struct PhaseLossConfig {
    #[serde(default)]
    complex_stft_weight: f64,
}

impl PhaseLossConfig {
    pub(in crate::commands::train_vae::config) fn is_disabled(&self) -> bool {
        self.complex_stft_weight == 0.0
    }

    pub(in crate::commands::train_vae::config) fn is_enabled(&self) -> bool {
        self.complex_stft_weight > 0.0
    }

    pub(in crate::commands::train_vae::config) fn complex_stft_weight(self) -> f64 {
        self.complex_stft_weight
    }

    pub(in crate::commands::train_vae::config) fn validate(&self) -> Result<()> {
        let _ = self.complex_stft_loss()?;
        Ok(())
    }

    pub(in crate::commands::train_vae::config) fn complex_stft_loss(
        &self,
    ) -> Result<ComplexStftLoss> {
        ComplexStftLoss::new(self.complex_stft_weight).map_err(|err| match err {
            Error::Validation(message) => {
                Error::validation(format!("phase_loss.complex_stft_weight: {message}"))
            }
            other => other,
        })
    }
}

impl Default for PhaseLossConfig {
    fn default() -> Self {
        Self {
            complex_stft_weight: 0.0,
        }
    }
}

const fn default_frame_energy_rms_floor() -> f64 {
    1e-4
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::commands::train_vae::config) struct FrameEnergyVariationLossConfig {
    #[serde(default)]
    weight: f64,
    #[serde(default = "default_frame_energy_rms_floor")]
    rms_floor: f64,
}

impl FrameEnergyVariationLossConfig {
    pub(in crate::commands::train_vae::config) fn is_disabled(&self) -> bool {
        self.weight == 0.0
    }

    pub(in crate::commands::train_vae::config) fn is_enabled(&self) -> bool {
        self.weight > 0.0
    }

    pub(in crate::commands::train_vae::config) fn weight(self) -> f64 {
        self.weight
    }

    pub(in crate::commands::train_vae::config) fn rms_floor(self) -> f64 {
        self.rms_floor
    }

    pub(in crate::commands::train_vae::config) fn validate(&self) -> Result<()> {
        let _ = self.loss(1)?;
        Ok(())
    }

    pub(in crate::commands::train_vae::config) fn loss(
        self,
        samples_per_frame: usize,
    ) -> Result<FrameEnergyVariationLoss> {
        FrameEnergyVariationLoss::new(self.weight, samples_per_frame, self.rms_floor).map_err(
            |err| match err {
                Error::Validation(message) => {
                    Error::validation(format!("frame_energy_variation_loss: {message}"))
                }
                other => other,
            },
        )
    }
}

impl Default for FrameEnergyVariationLossConfig {
    fn default() -> Self {
        Self {
            weight: 0.0,
            rms_floor: default_frame_energy_rms_floor(),
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::commands::train_vae::config) struct FineDetailLossConfig {
    #[serde(default)]
    waveform_l1_weight: f64,
    #[serde(default, skip_serializing_if = "is_zero")]
    latent_skip_correction_l1_weight: f64,
    #[serde(default, skip_serializing_if = "is_zero")]
    latent_skip_frame_centered_correction_l1_weight: f64,
}

fn is_zero(value: &f64) -> bool {
    *value == 0.0
}

impl FineDetailLossConfig {
    pub(in crate::commands::train_vae::config) fn is_disabled(&self) -> bool {
        self.waveform_l1_weight == 0.0
            && self.latent_skip_correction_l1_weight == 0.0
            && self.latent_skip_frame_centered_correction_l1_weight == 0.0
    }

    pub(in crate::commands::train_vae::config) fn is_enabled(&self) -> bool {
        self.waveform_l1_weight > 0.0
            || self.latent_skip_correction_l1_weight > 0.0
            || self.latent_skip_frame_centered_correction_l1_weight > 0.0
    }

    pub(in crate::commands::train_vae::config) fn waveform_l1_weight(self) -> f64 {
        self.waveform_l1_weight
    }

    pub(in crate::commands::train_vae::config) fn latent_skip_correction_l1_weight(self) -> f64 {
        self.latent_skip_correction_l1_weight
    }

    pub(in crate::commands::train_vae::config) fn latent_skip_frame_centered_correction_l1_weight(
        self,
    ) -> f64 {
        self.latent_skip_frame_centered_correction_l1_weight
    }

    pub(in crate::commands::train_vae::config) fn requires_latent_skip(self) -> bool {
        self.latent_skip_correction_l1_weight > 0.0
            || self.latent_skip_frame_centered_correction_l1_weight > 0.0
    }

    pub(in crate::commands::train_vae::config) fn requires_direct_waveform(self) -> bool {
        self.latent_skip_frame_centered_correction_l1_weight > 0.0
    }

    pub(in crate::commands::train_vae::config) fn validate(&self) -> Result<()> {
        validate_l1_weight("waveform_l1_weight", self.waveform_l1_weight)?;
        validate_l1_weight(
            "latent_skip_correction_l1_weight",
            self.latent_skip_correction_l1_weight,
        )?;
        validate_l1_weight(
            "latent_skip_frame_centered_correction_l1_weight",
            self.latent_skip_frame_centered_correction_l1_weight,
        )?;
        if self.latent_skip_correction_l1_weight > 0.0
            && self.latent_skip_frame_centered_correction_l1_weight > 0.0
        {
            return Err(Error::validation(
                "fine_detail_loss latent-skip correction policies are mutually exclusive",
            ));
        }
        Ok(())
    }

    pub(in crate::commands::train_vae::config) fn fine_detail_waveform_l1_loss(
        &self,
        samples_per_frame: Option<usize>,
    ) -> Result<FineDetailWaveformLoss> {
        let loss =
            FineDetailWaveformLoss::new(self.waveform_l1_weight).map_err(|err| match err {
                Error::Validation(message) => {
                    Error::validation(format!("fine_detail_loss.waveform_l1_weight: {message}"))
                }
                other => other,
            })?;
        let loss = loss
            .with_latent_skip_correction_l1(self.latent_skip_correction_l1_weight)
            .map_err(|err| match err {
                Error::Validation(message) => Error::validation(format!(
                    "fine_detail_loss.latent_skip_correction_l1_weight: {message}"
                )),
                other => other,
            })?;
        let samples_per_frame = samples_per_frame.unwrap_or(0);
        loss.with_frame_centered_latent_skip_correction_l1(
            self.latent_skip_frame_centered_correction_l1_weight,
            samples_per_frame,
        )
        .map_err(|err| match err {
            Error::Validation(message) => Error::validation(format!(
                "fine_detail_loss.latent_skip_frame_centered_correction_l1_weight: {message}"
            )),
            other => other,
        })
    }
}

fn validate_l1_weight(field: &str, weight: f64) -> Result<()> {
    WaveformL1Loss::new(weight)
        .map(|_| ())
        .map_err(|err| match err {
            Error::Validation(message) => {
                Error::validation(format!("fine_detail_loss.{field}: {message}"))
            }
            other => other,
        })
}

impl Default for FineDetailLossConfig {
    fn default() -> Self {
        Self {
            waveform_l1_weight: 0.0,
            latent_skip_correction_l1_weight: 0.0,
            latent_skip_frame_centered_correction_l1_weight: 0.0,
        }
    }
}
