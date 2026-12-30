use std::fs;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

use helena::provenance::sha256_hex;
use helena::{Error, Result};
use helena_infer::{
    ControlSweep, FrameEnergyConstantConditioning, GeneratedDecodeConditioning, OodKlWindowPolicy,
    ProbeAudioSpec, RawThresholdConfig, SensitivityProbe, ThresholdPolicy,
};
use helena_model::{VaeCheckpointMeta, VaeConditioningConfig};
use serde::Deserialize;

use crate::commands::shared::parse_config_bytes;

mod controls;
mod ood_kl;
mod runtime;

use controls::{SensitivityConfig, SweepConfig};
use ood_kl::OodKlConfig;
use runtime::RuntimeConfig;
pub(in crate::commands::synth_acceptance) use runtime::RuntimePlan;

pub(super) fn load_acceptance_config(path: &Path) -> Result<(SynthAcceptanceConfig, String)> {
    let bytes = fs::read(path)?;
    let config_hash = sha256_hex(&bytes);
    let config = parse_config_bytes(path, &bytes, "synth acceptance config")?;
    Ok((config, config_hash))
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SynthAcceptanceConfig {
    active_rank: PathBuf,
    #[serde(default)]
    descriptor: DescriptorChoice,
    sweeps: Vec<SweepConfig>,
    sensitivity: SensitivityConfig,
    runtime: RuntimeConfig,
    ood_kl: OodKlConfig,
    #[serde(default)]
    generated_conditioning: Option<GeneratedConditioningConfig>,
    #[serde(default)]
    thresholds: Option<RawThresholdConfig>,
}

impl SynthAcceptanceConfig {
    pub(super) fn active_rank(&self) -> &Path {
        &self.active_rank
    }

    pub(super) fn descriptor(&self) -> DescriptorChoice {
        self.descriptor
    }

    pub(super) fn in_domain_audio(&self) -> &[PathBuf] {
        self.ood_kl.in_domain_audio()
    }

    pub(super) fn probe_audio(&self) -> &[PathBuf] {
        self.ood_kl.probe_audio()
    }

    pub(super) fn sweeps(&self) -> Result<Vec<ControlSweep>> {
        if self.sweeps.is_empty() {
            return Err(Error::validation(
                "synth acceptance config needs at least one sweep",
            ));
        }
        self.sweeps
            .iter()
            .enumerate()
            .map(|(index, sweep)| sweep.build(index))
            .collect()
    }

    pub(super) fn sensitivity(&self) -> Result<SensitivityProbe> {
        self.sensitivity.build()
    }

    pub(super) fn runtime(&self) -> Result<RuntimePlan> {
        self.runtime.build()
    }

    pub(super) fn generated_conditioning_plan(
        &self,
        checkpoint: &VaeCheckpointMeta,
    ) -> Result<GeneratedConditioningPlan> {
        match (checkpoint.config.conditioning, self.generated_conditioning) {
            (VaeConditioningConfig::Disabled, None) => Ok(GeneratedConditioningPlan::LatentOnly),
            (VaeConditioningConfig::Disabled, Some(_)) => Err(Error::validation(
                "unconditioned VAE checkpoint does not accept generated_conditioning",
            )),
            (
                VaeConditioningConfig::FrameEnergy { .. }
                | VaeConditioningConfig::FrameEnergyFilm { .. }
                | VaeConditioningConfig::FrameEnergyBodyFilm { .. },
                None,
            ) => Err(Error::validation(
                "frame_energy VAE synth acceptance requires [generated_conditioning] \
                 type = \"frame_energy_constant\" or \"frame_energy_from_in_domain\"",
            )),
            (
                VaeConditioningConfig::FrameEnergy { channels }
                | VaeConditioningConfig::FrameEnergyFilm { channels }
                | VaeConditioningConfig::FrameEnergyBodyFilm { channels },
                Some(GeneratedConditioningConfig::FrameEnergyConstant { value }),
            ) => FrameEnergyConstantConditioning::new(channels, value)
                .map(GeneratedConditioningPlan::FrameEnergyConstant),
            (
                VaeConditioningConfig::FrameEnergy { channels }
                | VaeConditioningConfig::FrameEnergyFilm { channels }
                | VaeConditioningConfig::FrameEnergyBodyFilm { channels },
                Some(GeneratedConditioningConfig::FrameEnergyFromInDomain),
            ) => Ok(GeneratedConditioningPlan::FrameEnergyFromInDomain { channels }),
        }
    }

    pub(super) fn ood_kl_window_policy(&self, spec: ProbeAudioSpec) -> Result<OodKlWindowPolicy> {
        self.ood_kl.window_policy(spec)
    }

    pub(super) fn threshold_policy(&self) -> Result<Option<ThresholdPolicy>> {
        ThresholdPolicy::from_config(self.thresholds.as_ref())
    }
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
enum GeneratedConditioningConfig {
    FrameEnergyConstant { value: f32 },
    FrameEnergyFromInDomain,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum GeneratedConditioningPlan {
    LatentOnly,
    FrameEnergyConstant(FrameEnergyConstantConditioning),
    FrameEnergyFromInDomain { channels: usize },
}

impl GeneratedConditioningPlan {
    pub(super) fn resolve_without_calibration(self) -> Result<GeneratedDecodeConditioning> {
        match self {
            Self::LatentOnly => Ok(GeneratedDecodeConditioning::latent_only()),
            Self::FrameEnergyConstant(conditioning) => Ok(
                GeneratedDecodeConditioning::FrameEnergyConstant(conditioning),
            ),
            Self::FrameEnergyFromInDomain { .. } => Err(Error::validation(
                "frame_energy_from_in_domain needs in-domain frame-energy calibration",
            )),
        }
    }

    pub(super) fn resolve(
        self,
        in_domain_frame_energy_rms: f32,
    ) -> Result<GeneratedDecodeConditioning> {
        match self {
            Self::LatentOnly | Self::FrameEnergyConstant(_) => self.resolve_without_calibration(),
            Self::FrameEnergyFromInDomain { channels } => {
                GeneratedDecodeConditioning::frame_energy_constant(
                    channels,
                    in_domain_frame_energy_rms,
                )
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum DescriptorChoice {
    #[default]
    WaveformSummary,
}

impl DescriptorChoice {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::WaveformSummary => "waveform-summary",
        }
    }
}

pub(super) fn nonzero(value: usize, label: &str) -> Result<NonZeroUsize> {
    NonZeroUsize::new(value).ok_or_else(|| Error::validation(format!("{label} must be at least 1")))
}
