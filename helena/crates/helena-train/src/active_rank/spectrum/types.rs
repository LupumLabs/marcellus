use std::ops::Range;

use helena::{Error, Result};
use serde::{Deserialize, Serialize};

const DEFAULT_ENERGY_FRACTION: f64 = 0.99;

/// Energy threshold for selecting the exposed latent subspace.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ActiveRankConfig {
    energy_fraction: f64,
}

impl ActiveRankConfig {
    /// Build a config whose active rank is the shortest principal-axis prefix whose
    /// cumulative explained variance reaches `energy_fraction`.
    ///
    /// `energy_fraction` must be finite and in `(0, 1]`; `1.0` means keep every
    /// non-zero-variance axis.
    pub fn new(energy_fraction: f64) -> Result<Self> {
        if !energy_fraction.is_finite() || energy_fraction <= 0.0 || energy_fraction > 1.0 {
            return Err(Error::validation(format!(
                "active-rank energy fraction must be finite and in (0, 1], got \
                 {energy_fraction}"
            )));
        }
        Ok(Self { energy_fraction })
    }

    /// The default "expose narrow" threshold: keep enough axes for 99% variance.
    pub fn standard() -> Self {
        Self {
            energy_fraction: DEFAULT_ENERGY_FRACTION,
        }
    }

    /// Cumulative explained variance target.
    pub fn energy_fraction(&self) -> f64 {
        self.energy_fraction
    }
}

impl Default for ActiveRankConfig {
    fn default() -> Self {
        Self::standard()
    }
}

/// The train-wide latent subspace report.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ActiveRankReport {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) checkpoint: Option<ActiveRankCheckpoint>,
    pub(super) observation_count: usize,
    pub(super) latent_dim: usize,
    pub(super) energy_fraction: f64,
    pub(super) active_rank: usize,
    pub(super) mean: Vec<f64>,
    pub(super) singular_values: Vec<f64>,
    pub(super) explained_variance: Vec<f64>,
    pub(super) cumulative_explained_variance: Vec<f64>,
    pub(super) components: Vec<Vec<f64>>,
    pub(super) mean_kl: Vec<f64>,
    pub(super) kl_rank_order: Vec<usize>,
    pub(super) posterior_mean_variance: Vec<f64>,
    pub(super) mean_posterior_variance: Vec<f64>,
    pub(super) latent_layout: ActiveRankLatentLayout,
}

/// Posterior diagnostics aligned with the encoder's semantic latent layout.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum ActiveRankLatentLayout {
    /// Every posterior coordinate is shared by all decoder paths.
    Shared {
        /// Diagnostics for the complete posterior.
        latent: ActiveRankSubspaceReport,
    },
    /// A decoder-body prefix followed by a residual-only suffix.
    ResidualSplit {
        /// Diagnostics for coordinates admitted to the decoder body.
        body: ActiveRankSubspaceReport,
        /// Diagnostics for coordinates admitted only to the residual path.
        residual: ActiveRankSubspaceReport,
    },
}

/// Signal, noise, and local-rank diagnostics for one semantic latent partition.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ActiveRankSubspaceReport {
    pub(super) start_dim: usize,
    pub(super) latent_dim: usize,
    pub(super) active_rank: usize,
    pub(super) posterior_mean_variance: f64,
    pub(super) mean_posterior_variance: f64,
    pub(super) signal_to_noise_ratio: Option<f64>,
    pub(super) variance_fraction: Option<f64>,
    pub(super) dominant_component_mass: Option<f64>,
    pub(super) mean_kl: f64,
}

/// Checkpoint identity bound to a checkpoint-backed active-rank report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ActiveRankCheckpoint {
    run_id: String,
    step: u64,
    recipe_hash: String,
}

impl ActiveRankCheckpoint {
    /// Build checkpoint provenance for an active-rank report.
    pub fn new(run_id: impl Into<String>, step: u64, recipe_hash: impl Into<String>) -> Self {
        Self {
            run_id: run_id.into(),
            step,
            recipe_hash: recipe_hash.into(),
        }
    }

    /// Run identifier recorded in the VAE checkpoint.
    pub fn run_id(&self) -> &str {
        &self.run_id
    }

    /// Training step recorded in the VAE checkpoint.
    pub fn step(&self) -> u64 {
        self.step
    }

    /// Recipe hash recorded in the VAE checkpoint.
    pub fn recipe_hash(&self) -> &str {
        &self.recipe_hash
    }
}

impl ActiveRankReport {
    /// Checkpoint provenance, present when produced through the checkpoint-backed
    /// runtime path.
    pub fn checkpoint(&self) -> Option<&ActiveRankCheckpoint> {
        self.checkpoint.as_ref()
    }

    /// Encoded latent frames folded into the SVD.
    pub fn observation_count(&self) -> usize {
        self.observation_count
    }

    /// Width of the trained latent.
    pub fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Configured cumulative explained-variance target.
    pub fn energy_fraction(&self) -> f64 {
        self.energy_fraction
    }

    /// Number of principal axes to expose for control.
    pub fn active_rank(&self) -> usize {
        self.active_rank
    }

    /// Mean latent vector used to center observations before projection.
    pub fn mean(&self) -> &[f64] {
        &self.mean
    }

    /// Singular values of the centered latent-frame matrix, descending.
    pub fn singular_values(&self) -> &[f64] {
        &self.singular_values
    }

    /// Per-axis explained variance fractions, descending with
    /// [`singular_values`](Self::singular_values).
    pub fn explained_variance(&self) -> &[f64] {
        &self.explained_variance
    }

    /// Cumulative explained variance of the ordered axes.
    pub fn cumulative_explained_variance(&self) -> &[f64] {
        &self.cumulative_explained_variance
    }

    /// Principal axes in latent-coordinate space, ordered by descending variance.
    pub fn components(&self) -> &[Vec<f64>] {
        &self.components
    }

    /// The prefix of [`components`](Self::components) selected for the exposed control
    /// surface.
    pub fn active_components(&self) -> &[Vec<f64>] {
        &self.components[..self.active_rank]
    }

    /// Mean analytic KL per original latent dimension, weighted by latent frame count.
    pub fn mean_kl(&self) -> &[f64] {
        &self.mean_kl
    }

    /// Original latent-dimension indices ordered by descending mean KL.
    pub fn kl_rank_order(&self) -> &[usize] {
        &self.kl_rank_order
    }

    /// Per-coordinate variance of the posterior mean across encoded observations.
    pub fn posterior_mean_variance(&self) -> &[f64] {
        &self.posterior_mean_variance
    }

    /// Per-coordinate expected posterior sampling variance.
    pub fn mean_posterior_variance(&self) -> &[f64] {
        &self.mean_posterior_variance
    }

    /// Signal, noise, and local-rank diagnostics aligned with decoder routing.
    pub fn latent_layout(&self) -> &ActiveRankLatentLayout {
        &self.latent_layout
    }

    /// Attach checkpoint provenance to this report.
    pub fn with_checkpoint(mut self, checkpoint: ActiveRankCheckpoint) -> Self {
        self.checkpoint = Some(checkpoint);
        self
    }
}

impl ActiveRankSubspaceReport {
    /// First coordinate in the full posterior.
    pub fn start_dim(&self) -> usize {
        self.start_dim
    }

    /// Width of this partition.
    pub fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Local rank needed to reach the report's global energy threshold.
    pub fn active_rank(&self) -> usize {
        self.active_rank
    }

    /// Total input-dependent variance of the posterior mean in this partition.
    pub fn posterior_mean_variance(&self) -> f64 {
        self.posterior_mean_variance
    }

    /// Total expected sampling variance in this partition.
    pub fn mean_posterior_variance(&self) -> f64 {
        self.mean_posterior_variance
    }

    /// Ratio of posterior-mean signal variance to expected sampling variance.
    pub fn signal_to_noise_ratio(&self) -> Option<f64> {
        self.signal_to_noise_ratio
    }

    /// Fraction of global posterior-mean variance carried by this partition.
    pub fn variance_fraction(&self) -> Option<f64> {
        self.variance_fraction
    }

    /// Squared loading mass of the dominant global component in this partition.
    pub fn dominant_component_mass(&self) -> Option<f64> {
        self.dominant_component_mass
    }

    /// Sum of per-coordinate mean KL within this partition.
    pub fn mean_kl(&self) -> f64 {
        self.mean_kl
    }

    fn validate(&self, expected: Range<usize>, label: &str) -> Result<()> {
        if self.start_dim != expected.start || self.latent_dim != expected.len() {
            return Err(Error::validation(format!(
                "active-rank {label} partition is {}..{}, expected {}..{}",
                self.start_dim,
                self.start_dim.saturating_add(self.latent_dim),
                expected.start,
                expected.end,
            )));
        }
        if self.active_rank > self.latent_dim {
            return Err(Error::validation(format!(
                "active-rank {label} local rank {} exceeds partition width {}",
                self.active_rank, self.latent_dim,
            )));
        }
        let non_negative = [
            self.posterior_mean_variance,
            self.mean_posterior_variance,
            self.mean_kl,
        ];
        if non_negative
            .iter()
            .any(|value| !value.is_finite() || *value < 0.0)
        {
            return Err(Error::validation(format!(
                "active-rank {label} variances and mean KL must be finite and non-negative"
            )));
        }
        if self
            .signal_to_noise_ratio
            .is_some_and(|value| !value.is_finite() || value < 0.0)
        {
            return Err(Error::validation(format!(
                "active-rank {label} signal_to_noise_ratio must be finite and non-negative"
            )));
        }
        let expected_signal_to_noise = (self.mean_posterior_variance > 0.0)
            .then_some(self.posterior_mean_variance / self.mean_posterior_variance);
        if !optional_metric_matches(self.signal_to_noise_ratio, expected_signal_to_noise) {
            return Err(Error::validation(format!(
                "active-rank {label} signal_to_noise_ratio does not match its signal and noise variances"
            )));
        }
        for (name, fraction) in [
            ("variance_fraction", self.variance_fraction),
            ("dominant_component_mass", self.dominant_component_mass),
        ] {
            if fraction.is_some_and(|value| !value.is_finite() || !(0.0..=1.0).contains(&value)) {
                return Err(Error::validation(format!(
                    "active-rank {label} {name} must be finite and in [0, 1]"
                )));
            }
        }
        Ok(())
    }
}

impl ActiveRankLatentLayout {
    /// Validate partition shape and bounded diagnostic values against `latent_dim`.
    pub fn validate(&self, latent_dim: usize) -> Result<()> {
        match self {
            Self::Shared { latent } => {
                latent.validate(0..latent_dim, "shared")?;
                let expected_fraction = (latent.posterior_mean_variance > 0.0).then_some(1.0);
                if !optional_metric_matches(latent.variance_fraction, expected_fraction)
                    || latent
                        .dominant_component_mass
                        .is_some_and(|mass| !metric_matches(mass, 1.0))
                {
                    return Err(Error::validation(
                        "active-rank shared partition fractions must describe the complete latent",
                    ));
                }
                Ok(())
            }
            Self::ResidualSplit { body, residual } => {
                if body.latent_dim == 0 || residual.latent_dim == 0 {
                    return Err(Error::validation(
                        "active-rank residual_split partitions must both be non-empty",
                    ));
                }
                body.validate(0..body.latent_dim, "body")?;
                let residual_start = body.latent_dim;
                let residual_end = residual_start
                    .checked_add(residual.latent_dim)
                    .ok_or_else(|| Error::validation("active-rank partition width overflows"))?;
                if residual_end != latent_dim {
                    return Err(Error::validation(format!(
                        "active-rank residual_split partitions cover {residual_end} coordinate(s), expected {latent_dim}"
                    )));
                }
                residual.validate(residual_start..residual_end, "residual")?;
                validate_partition_fraction_pair(
                    body.variance_fraction,
                    residual.variance_fraction,
                    "variance_fraction",
                )?;
                validate_partition_fraction_pair(
                    body.dominant_component_mass,
                    residual.dominant_component_mass,
                    "dominant_component_mass",
                )
            }
        }
    }
}

fn validate_partition_fraction_pair(
    body: Option<f64>,
    residual: Option<f64>,
    label: &str,
) -> Result<()> {
    match (body, residual) {
        (None, None) => Ok(()),
        (Some(body), Some(residual)) if metric_matches(body + residual, 1.0) => Ok(()),
        _ => Err(Error::validation(format!(
            "active-rank residual_split {label} values must both be absent or sum to one"
        ))),
    }
}

fn optional_metric_matches(actual: Option<f64>, expected: Option<f64>) -> bool {
    match (actual, expected) {
        (None, None) => true,
        (Some(actual), Some(expected)) => metric_matches(actual, expected),
        _ => false,
    }
}

fn metric_matches(actual: f64, expected: f64) -> bool {
    (actual - expected).abs() <= 1.0e-9 * expected.abs().max(1.0)
}
