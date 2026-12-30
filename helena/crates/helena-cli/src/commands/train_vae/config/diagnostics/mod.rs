use helena::Result;
use helena_train::VaeStepDiagnostics;
use serde::{Deserialize, Serialize};

mod probe;

use probe::VaeProbeConfig;

const VAE_COMPONENTS_ENV: &str = "HELENA_VAE_COMPONENTS";
const VAE_POSTERIOR_STATS_ENV: &str = "HELENA_VAE_POSTERIOR_STATS";
const VAE_GRADIENT_NORM_ENV: &str = "HELENA_VAE_GRADIENT_NORM";

pub(super) fn vae_step_diagnostics_from_env() -> VaeStepDiagnostics {
    VaeStepDiagnostics::none()
        .with_objective_components(std::env::var_os(VAE_COMPONENTS_ENV).is_some())
        .with_posterior_stats(std::env::var_os(VAE_POSTERIOR_STATS_ENV).is_some())
        .with_gradient_l2_norm(std::env::var_os(VAE_GRADIENT_NORM_ENV).is_some())
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct VaeDiagnosticsConfig {
    #[serde(default, skip_serializing_if = "VaeProbeConfig::is_disabled")]
    objective_components: VaeProbeConfig,
    #[serde(default, skip_serializing_if = "VaeProbeConfig::is_disabled")]
    posterior_stats: VaeProbeConfig,
    #[serde(default, skip_serializing_if = "VaeProbeConfig::is_disabled")]
    gradient_l2_norm: VaeProbeConfig,
}

impl VaeDiagnosticsConfig {
    pub(super) fn validate(self) -> Result<()> {
        self.objective_components.validate("objective_components")?;
        self.posterior_stats.validate("posterior_stats")?;
        self.gradient_l2_norm.validate("gradient_l2_norm")?;
        Ok(())
    }

    pub(super) fn step_diagnostics(self) -> Result<VaeStepDiagnostics> {
        self.validate()?;
        Ok(VaeStepDiagnostics::none()
            .with_objective_component_probe(
                self.objective_components.probe("objective_components")?,
            )
            .with_posterior_stats_probe(self.posterior_stats.probe("posterior_stats")?)
            .with_gradient_l2_norm_probe(self.gradient_l2_norm.probe("gradient_l2_norm")?))
    }
}
