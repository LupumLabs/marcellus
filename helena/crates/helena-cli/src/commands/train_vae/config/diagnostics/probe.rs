use std::num::NonZeroU64;

use helena::{Error, Result};
use helena_train::VaeDiagnosticProbe;
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(untagged)]
pub(super) enum VaeProbeConfig {
    Mode(VaeProbeMode),
    Policy(VaeProbePolicyConfig),
}

impl VaeProbeConfig {
    pub(super) const fn is_disabled(&self) -> bool {
        matches!(self, Self::Mode(VaeProbeMode::Disabled))
    }

    pub(super) fn validate(self, name: &str) -> Result<()> {
        let _ = self.probe(name)?;
        Ok(())
    }

    pub(super) fn probe(self, name: &str) -> Result<VaeDiagnosticProbe> {
        match self {
            Self::Mode(VaeProbeMode::Disabled) => Ok(VaeDiagnosticProbe::disabled()),
            Self::Mode(VaeProbeMode::EveryStep) => Ok(VaeDiagnosticProbe::every_step()),
            Self::Policy(policy) => policy.probe(name),
        }
    }
}

impl Default for VaeProbeConfig {
    fn default() -> Self {
        Self::Mode(VaeProbeMode::Disabled)
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum VaeProbeMode {
    Disabled,
    EveryStep,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct VaeProbePolicyConfig {
    every_steps: Option<NonZeroU64>,
    #[serde(default)]
    loss_spikes: bool,
}

impl VaeProbePolicyConfig {
    fn probe(self, name: &str) -> Result<VaeDiagnosticProbe> {
        if self.every_steps.is_none() && !self.loss_spikes {
            return Err(Error::validation(format!(
                "diagnostics.{name} must set every_steps or loss_spikes"
            )));
        }
        let probe = self
            .every_steps
            .map(VaeDiagnosticProbe::every)
            .unwrap_or_else(VaeDiagnosticProbe::disabled)
            .with_loss_spikes(self.loss_spikes);
        Ok(probe)
    }
}
