use helena::{Error, Result};
use helena_infer::{ActiveLatentParts, LatentControlSurface};
use helena_model::VaeCheckpointMeta;
use helena_train::ActiveRankLatentLayout;
use serde::Deserialize;

use super::checkpoint::ActiveRankCheckpointArtifact;
use super::validation::{validate_kl_rank_order, validate_rank_vector};

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ActiveRankArtifact {
    checkpoint: Option<ActiveRankCheckpointArtifact>,
    observation_count: usize,
    latent_dim: usize,
    #[serde(default)]
    energy_fraction: Option<f64>,
    active_rank: usize,
    mean: Vec<f64>,
    singular_values: Vec<f64>,
    #[serde(default)]
    explained_variance: Option<Vec<f64>>,
    #[serde(default)]
    cumulative_explained_variance: Option<Vec<f64>>,
    components: Vec<Vec<f64>>,
    mean_kl: Vec<f64>,
    #[serde(default)]
    kl_rank_order: Option<Vec<usize>>,
    #[serde(default)]
    posterior_mean_variance: Option<Vec<f64>>,
    #[serde(default)]
    mean_posterior_variance: Option<Vec<f64>>,
    #[serde(default)]
    latent_layout: Option<ActiveRankLatentLayout>,
}

impl ActiveRankArtifact {
    pub(super) fn into_parts(
        self,
        expected: &VaeCheckpointMeta,
    ) -> Result<(ActiveLatentParts, LatentControlSurface)> {
        let Some(checkpoint) = self.checkpoint else {
            return Err(Error::validation(
                "active-rank artifact is missing checkpoint provenance; run the checkpoint-backed active-rank analysis before synth acceptance or VAE preview",
            ));
        };
        checkpoint.matches(expected)?;
        if let Some(energy_fraction) = self
            .energy_fraction
            .filter(|value| !value.is_finite() || *value <= 0.0 || *value > 1.0)
        {
            return Err(Error::validation(format!(
                "active-rank energy_fraction must be finite and in (0, 1], got {energy_fraction}"
            )));
        }
        if self.mean.len() != self.latent_dim {
            return Err(Error::validation(format!(
                "active-rank mean has {} value(s), expected latent_dim {}",
                self.mean.len(),
                self.latent_dim
            )));
        }
        if self.active_rank > self.components.len() {
            return Err(Error::validation(format!(
                "active_rank {} exceeds active-rank component count {}",
                self.active_rank,
                self.components.len()
            )));
        }
        if let Some(explained) = &self.explained_variance {
            validate_rank_vector(explained, self.components.len(), "explained_variance")?;
        }
        if let Some(cumulative) = &self.cumulative_explained_variance {
            validate_rank_vector(
                cumulative,
                self.components.len(),
                "cumulative_explained_variance",
            )?;
        }
        if let Some(order) = &self.kl_rank_order {
            validate_kl_rank_order(order, self.latent_dim)?;
        }
        let posterior_diagnostic_fields = usize::from(self.posterior_mean_variance.is_some())
            + usize::from(self.mean_posterior_variance.is_some())
            + usize::from(self.latent_layout.is_some());
        if posterior_diagnostic_fields != 0 && posterior_diagnostic_fields != 3 {
            return Err(Error::validation(
                "active-rank posterior diagnostics must include posterior_mean_variance, mean_posterior_variance, and latent_layout together",
            ));
        }
        if let Some(values) = &self.posterior_mean_variance {
            validate_non_negative_latent_vector(
                values,
                self.latent_dim,
                "posterior_mean_variance",
            )?;
        }
        if let Some(values) = &self.mean_posterior_variance {
            validate_non_negative_latent_vector(
                values,
                self.latent_dim,
                "mean_posterior_variance",
            )?;
        }
        if let Some(layout) = &self.latent_layout {
            layout.validate(self.latent_dim)?;
        }
        let active = ActiveLatentParts::new(
            self.observation_count,
            self.latent_dim,
            self.active_rank,
            self.mean_kl,
        )?;
        let surface = LatentControlSurface::from_active_rank_parts(
            &self.mean,
            &self.components[..self.active_rank],
            &self.singular_values,
            self.observation_count,
        )?;
        Ok((active, surface))
    }
}

fn validate_non_negative_latent_vector(
    values: &[f64],
    latent_dim: usize,
    label: &str,
) -> Result<()> {
    if values.len() != latent_dim {
        return Err(Error::validation(format!(
            "active-rank {label} has {} value(s), expected latent_dim {latent_dim}",
            values.len()
        )));
    }
    if let Some((index, _)) = values
        .iter()
        .enumerate()
        .find(|(_, value)| !value.is_finite() || **value < 0.0)
    {
        return Err(Error::validation(format!(
            "active-rank {label} value {index} must be finite and non-negative"
        )));
    }
    Ok(())
}
