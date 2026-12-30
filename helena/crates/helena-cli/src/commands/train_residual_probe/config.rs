use std::fs;
use std::path::Path;

use helena::{Error, Fingerprint, Result};
use helena_model::{
    CausalResidualDecoderConfig, CausalResidualDecoderStageConfig, CausalWeightNormalization,
    ResidualMaximumAmplitude,
};
use helena_train::{
    ComplexStftLoss, FineDetailWaveformLoss, WaveformL1Loss, validate_mrstft_resolutions,
};
use serde::{Deserialize, Serialize};

use crate::commands::shared::parse_config_bytes;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ResidualProbeRunConfig {
    decoder: ResidualDecoderConfig,
    #[serde(default = "default_resolutions")]
    reconstruction_resolutions: Vec<StftResolutionConfig>,
    #[serde(default)]
    waveform_l1_weight: f64,
    #[serde(default)]
    complex_stft_weight: f64,
    #[serde(default)]
    residual_l1_weight: f64,
}

impl ResidualProbeRunConfig {
    pub(super) fn load(path: &Path) -> Result<Self> {
        let bytes = fs::read(path)?;
        let config: Self =
            parse_config_bytes(path, &bytes, "residual-probe config").map_err(|error| {
                Error::validation(format!(
                    "invalid residual-probe config {}: {error}",
                    path.display()
                ))
            })?;
        config.validate()?;
        Ok(config)
    }

    pub(super) fn validate(&self) -> Result<()> {
        let _ = self.decoder()?;
        if self.reconstruction_resolutions.is_empty() {
            return Err(Error::validation(
                "residual-probe reconstruction_resolutions needs at least one entry",
            ));
        }
        for resolution in &self.reconstruction_resolutions {
            resolution.validate()?;
        }
        validate_mrstft_resolutions(&self.resolution_pairs())?;
        let _ = self.waveform_l1()?;
        let _ = self.complex_stft()?;
        let _ = self.residual_l1()?;
        Ok(())
    }

    pub(super) fn fingerprint(&self) -> Result<Fingerprint> {
        Fingerprint::of(self)
    }

    pub(super) fn decoder(&self) -> Result<CausalResidualDecoderConfig> {
        self.decoder.to_core()
    }

    pub(super) fn max_window(&self) -> usize {
        self.reconstruction_resolutions
            .iter()
            .map(|resolution| resolution.window)
            .max()
            .expect("validated residual-probe resolutions are non-empty")
    }

    pub(super) fn resolution_pairs(&self) -> Vec<(usize, usize)> {
        self.reconstruction_resolutions
            .iter()
            .map(|resolution| (resolution.window, resolution.hop))
            .collect()
    }

    pub(super) fn waveform_l1(&self) -> Result<WaveformL1Loss> {
        WaveformL1Loss::new(self.waveform_l1_weight)
            .map_err(|error| Error::validation(format!("waveform_l1_weight: {error}")))
    }

    pub(super) fn complex_stft(&self) -> Result<ComplexStftLoss> {
        ComplexStftLoss::new(self.complex_stft_weight)
            .map_err(|error| Error::validation(format!("complex_stft_weight: {error}")))
    }

    pub(super) fn residual_l1(&self) -> Result<FineDetailWaveformLoss> {
        FineDetailWaveformLoss::new(self.residual_l1_weight)
            .map_err(|error| Error::validation(format!("residual_l1_weight: {error}")))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ResidualDecoderConfig {
    latent_dim: usize,
    stages: Vec<ResidualDecoderStageConfig>,
    channels: usize,
    samples_per_frame: usize,
    max_abs: f64,
    #[serde(default = "default_base_channels")]
    base_channels: usize,
    #[serde(default = "default_latent_dilations")]
    latent_dilations: Vec<usize>,
    #[serde(default = "default_stage_dilations")]
    stage_dilations: Vec<usize>,
    #[serde(default = "default_kernel_size")]
    kernel_size: usize,
    #[serde(default)]
    bias: bool,
    #[serde(default)]
    weight_normalization: CausalWeightNormalization,
}

impl ResidualDecoderConfig {
    fn to_core(&self) -> Result<CausalResidualDecoderConfig> {
        let max_abs = ResidualMaximumAmplitude::new(self.max_abs)?;
        let stages = self
            .stages
            .iter()
            .map(|stage| CausalResidualDecoderStageConfig::new(stage.out_channels, stage.ratio))
            .collect();
        let config = CausalResidualDecoderConfig::new(
            self.latent_dim,
            stages,
            self.channels,
            self.samples_per_frame,
            max_abs,
        )
        .with_base_channels(self.base_channels)
        .with_latent_dilations(self.latent_dilations.clone())
        .with_stage_dilations(self.stage_dilations.clone())
        .with_kernel_size(self.kernel_size)
        .with_bias(self.bias)
        .with_weight_normalization(self.weight_normalization);
        config.validate()?;
        Ok(config)
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ResidualDecoderStageConfig {
    out_channels: usize,
    ratio: usize,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StftResolutionConfig {
    window: usize,
    hop: usize,
}

impl StftResolutionConfig {
    fn validate(self) -> Result<()> {
        if self.window < 2 {
            return Err(Error::validation(format!(
                "STFT window must be at least 2 samples, got {}",
                self.window
            )));
        }
        if self.hop == 0 || self.hop >= self.window {
            return Err(Error::validation(format!(
                "STFT hop {} must be in 1..{}",
                self.hop, self.window
            )));
        }
        Ok(())
    }
}

const fn default_base_channels() -> usize {
    32
}

fn default_latent_dilations() -> Vec<usize> {
    vec![1]
}

fn default_stage_dilations() -> Vec<usize> {
    vec![1, 2, 4]
}

const fn default_kernel_size() -> usize {
    3
}

fn default_resolutions() -> Vec<StftResolutionConfig> {
    vec![
        StftResolutionConfig {
            window: 512,
            hop: 128,
        },
        StftResolutionConfig {
            window: 1024,
            hop: 256,
        },
        StftResolutionConfig {
            window: 2048,
            hop: 512,
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    const VALID: &str = r#"residual_l1_weight = 1.0

[[reconstruction_resolutions]]
window = 8
hop = 2

[decoder]
latent_dim = 4
channels = 1
samples_per_frame = 2
max_abs = 0.25

[[decoder.stages]]
out_channels = 8
ratio = 2
"#;

    #[test]
    fn loads_defaults_and_builds_validated_core_topology() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("probe.toml");
        fs::write(&path, VALID).unwrap();

        let config = ResidualProbeRunConfig::load(&path).unwrap();
        let decoder = config.decoder().unwrap();

        assert_eq!(decoder.base_channels, 32);
        assert_eq!(decoder.samples_out(1), 4);
        assert_eq!(config.resolution_pairs(), vec![(8, 2)]);
    }

    #[test]
    fn rejects_unknown_fields_with_config_path_context() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("probe.toml");
        fs::write(
            &path,
            VALID.replace("latent_dim = 4", "latent_dim = 4\nlatnet_dim = 9"),
        )
        .unwrap();

        let error = ResidualProbeRunConfig::load(&path).unwrap_err();

        assert!(matches!(error, Error::Validation(_)), "got {error:?}");
        assert!(error.to_string().contains("latnet_dim"));
        assert!(error.to_string().contains(path.to_str().unwrap()));
    }

    #[test]
    fn rejects_residual_clock_over_resource_cap() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("probe.toml");
        fs::write(&path, VALID.replace("ratio = 2", "ratio = 1048577")).unwrap();

        let error = ResidualProbeRunConfig::load(&path).unwrap_err();

        assert!(matches!(error, Error::Validation(_)), "got {error:?}");
        assert!(error.to_string().contains("total upsample"));
    }

    #[test]
    fn rejects_stft_basis_over_resource_cap() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("probe.toml");
        fs::write(&path, VALID.replace("window = 8", "window = 8192")).unwrap();

        let error = ResidualProbeRunConfig::load(&path).unwrap_err();

        assert!(matches!(error, Error::Validation(_)), "got {error:?}");
        assert!(error.to_string().contains("exceeding"));
    }
}
