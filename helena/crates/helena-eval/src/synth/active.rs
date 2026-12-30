use helena::{Error, Result};

use super::validation::{finite_metric, validate_nonnegative};

/// Compactness read for the trained VAE latent surface.
///
/// `active_rank` comes from the post-hoc PCA/SVD report, while `mean_kl`
/// preserves the per-original-coordinate KL signal. The two are intentionally
/// reported together but not conflated: PCA axes are deployment controls, KL
/// coordinates are encoder diagnostics.
#[derive(Clone, Debug, PartialEq)]
pub struct ActiveLatentDiagnostic {
    observation_count: usize,
    latent_dim: usize,
    active_rank: usize,
    active_rank_fraction: f64,
    mean_kl: Vec<f64>,
    total_mean_kl: f64,
    kl_rank_order: Vec<usize>,
    top_active_kl_fraction: Option<f64>,
}

impl ActiveLatentDiagnostic {
    /// Summarize an active-rank report and per-dimension mean KL values.
    pub fn from_parts(
        observation_count: usize,
        latent_dim: usize,
        active_rank: usize,
        mean_kl: impl Into<Vec<f64>>,
    ) -> Result<Self> {
        if observation_count < 2 {
            return Err(Error::validation(
                "active-latent diagnostic needs at least two observations",
            ));
        }
        if latent_dim == 0 {
            return Err(Error::validation(
                "active-latent latent_dim must be non-zero",
            ));
        }
        if active_rank > latent_dim {
            return Err(Error::validation(format!(
                "active rank {active_rank} exceeds latent_dim {latent_dim}"
            )));
        }

        let mean_kl = mean_kl.into();
        if mean_kl.len() != latent_dim {
            return Err(Error::validation(format!(
                "active-latent mean_kl has {} value(s), expected latent_dim {latent_dim}",
                mean_kl.len()
            )));
        }
        validate_nonnegative(&mean_kl, "active-latent mean KL")?;

        let total_mean_kl =
            finite_metric(mean_kl.iter().sum::<f64>(), "active-latent total mean KL")?;
        let mut kl_rank_order: Vec<usize> = (0..latent_dim).collect();
        kl_rank_order.sort_by(|&a, &b| {
            mean_kl[b]
                .partial_cmp(&mean_kl[a])
                .expect("mean_kl is finite")
                .then_with(|| a.cmp(&b))
        });
        let top_active_kl = finite_metric(
            kl_rank_order
                .iter()
                .take(active_rank)
                .map(|&idx| mean_kl[idx])
                .sum::<f64>(),
            "active-latent top active KL",
        )?;
        let top_active_kl_fraction = if total_mean_kl > 0.0 {
            Some(finite_metric(
                top_active_kl / total_mean_kl,
                "active-latent top active KL fraction",
            )?)
        } else {
            None
        };

        Ok(Self {
            observation_count,
            latent_dim,
            active_rank,
            active_rank_fraction: active_rank as f64 / latent_dim as f64,
            mean_kl,
            total_mean_kl,
            kl_rank_order,
            top_active_kl_fraction,
        })
    }

    /// Encoded latent frames summarized by the source active-rank report.
    pub fn observation_count(&self) -> usize {
        self.observation_count
    }

    /// Nominal latent width of the trained VAE.
    pub fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Number of principal axes selected for the exposed control surface.
    pub fn active_rank(&self) -> usize {
        self.active_rank
    }

    /// `active_rank / latent_dim`.
    pub fn active_rank_fraction(&self) -> f64 {
        self.active_rank_fraction
    }

    /// Mean analytic KL per original latent coordinate.
    pub fn mean_kl(&self) -> &[f64] {
        &self.mean_kl
    }

    /// Sum of per-coordinate mean KL values.
    pub fn total_mean_kl(&self) -> f64 {
        self.total_mean_kl
    }

    /// Original latent-coordinate indices ordered by descending mean KL.
    pub fn kl_rank_order(&self) -> &[usize] {
        &self.kl_rank_order
    }

    /// Fraction of total KL mass in the top `active_rank` original coordinates.
    ///
    /// Returns `None` when the report has zero KL mass, since a ratio would make
    /// an all-inactive encoder look more informative than it is.
    pub fn top_active_kl_fraction(&self) -> Option<f64> {
        self.top_active_kl_fraction
    }
}
