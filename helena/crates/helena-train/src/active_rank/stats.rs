use helena::{Error, Result};

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ActiveRankStats {
    pub(super) observation_count: usize,
    pub(super) mean: Vec<f64>,
    pub(super) centered_scatter: Vec<f64>,
    pub(super) weighted_kl_sum: Vec<f64>,
    pub(super) posterior_variance_sum: Vec<f64>,
}

impl ActiveRankStats {
    pub(super) fn zero(latent_dim: usize) -> Result<Self> {
        let scatter_len = active_rank_scatter_len(latent_dim)?;
        Ok(Self {
            observation_count: 0,
            mean: vec![0.0; latent_dim],
            centered_scatter: vec![0.0; scatter_len],
            weighted_kl_sum: vec![0.0; latent_dim],
            posterior_variance_sum: vec![0.0; latent_dim],
        })
    }

    pub(super) fn from_parts(
        observation_count: usize,
        mean: Vec<f64>,
        centered_scatter: Vec<f64>,
        weighted_kl_sum: Vec<f64>,
        posterior_variance_sum: Vec<f64>,
        latent_dim: usize,
        context: &str,
    ) -> Result<Self> {
        validate_active_rank_stats_parts(
            &mean,
            &centered_scatter,
            &weighted_kl_sum,
            &posterior_variance_sum,
            latent_dim,
            context,
        )?;
        Ok(Self {
            observation_count,
            mean,
            centered_scatter,
            weighted_kl_sum,
            posterior_variance_sum,
        })
    }

    pub(super) fn add_assign(&mut self, rhs: Self, latent_dim: usize) -> Result<()> {
        validate_active_rank_stats_parts(
            &rhs.mean,
            &rhs.centered_scatter,
            &rhs.weighted_kl_sum,
            &rhs.posterior_variance_sum,
            latent_dim,
            "active-rank backend stats",
        )?;
        if rhs.observation_count == 0 {
            return Ok(());
        }
        if self.observation_count == 0 {
            *self = rhs;
            return Ok(());
        }

        let total_count = self
            .observation_count
            .checked_add(rhs.observation_count)
            .ok_or_else(|| Error::validation("active-rank observation count overflows usize"))?;
        let lhs_count = self.observation_count as f64;
        let rhs_count = rhs.observation_count as f64;
        let total = total_count as f64;

        let mut delta = vec![0.0f64; latent_dim];
        let mut mean = vec![0.0f64; latent_dim];
        for dim in 0..latent_dim {
            delta[dim] = rhs.mean[dim] - self.mean[dim];
            mean[dim] = self.mean[dim] + delta[dim] * (rhs_count / total);
            if !mean[dim].is_finite() {
                return Err(Error::validation("active-rank merged mean overflowed"));
            }
        }

        let between_scale = lhs_count * rhs_count / total;
        let mut centered_scatter = vec![0.0f64; self.centered_scatter.len()];
        for i in 0..latent_dim {
            for j in 0..latent_dim {
                let idx = i * latent_dim + j;
                let value = self.centered_scatter[idx]
                    + rhs.centered_scatter[idx]
                    + delta[i] * delta[j] * between_scale;
                if !value.is_finite() {
                    return Err(Error::validation("active-rank scatter merge overflowed"));
                }
                centered_scatter[idx] = value;
            }
        }

        let mut weighted_kl_sum = self.weighted_kl_sum.clone();
        add_finite_vecs(
            &mut weighted_kl_sum,
            rhs.weighted_kl_sum,
            "active-rank KL sum overflowed",
        )?;
        let mut posterior_variance_sum = self.posterior_variance_sum.clone();
        add_finite_vecs(
            &mut posterior_variance_sum,
            rhs.posterior_variance_sum,
            "active-rank posterior variance sum overflowed",
        )?;
        *self = Self {
            observation_count: total_count,
            mean,
            centered_scatter,
            weighted_kl_sum,
            posterior_variance_sum,
        };
        Ok(())
    }
}

pub(super) fn validate_active_rank_stats_parts(
    mean: &[f64],
    centered_scatter: &[f64],
    weighted_kl_sum: &[f64],
    posterior_variance_sum: &[f64],
    latent_dim: usize,
    context: &str,
) -> Result<()> {
    if mean.len() != latent_dim {
        return Err(Error::validation(format!(
            "{context} mean has {} value(s), expected {latent_dim}",
            mean.len()
        )));
    }
    let expected_scatter = active_rank_scatter_len(latent_dim)?;
    if centered_scatter.len() != expected_scatter {
        return Err(Error::validation(format!(
            "{context} centered scatter has {} value(s), expected {expected_scatter}",
            centered_scatter.len()
        )));
    }
    if weighted_kl_sum.len() != latent_dim {
        return Err(Error::validation(format!(
            "{context} weighted KL sum has {} value(s), expected {latent_dim}",
            weighted_kl_sum.len()
        )));
    }
    if posterior_variance_sum.len() != latent_dim {
        return Err(Error::validation(format!(
            "{context} posterior variance sum has {} value(s), expected {latent_dim}",
            posterior_variance_sum.len()
        )));
    }
    if mean.iter().any(|v| !v.is_finite())
        || centered_scatter.iter().any(|v| !v.is_finite())
        || weighted_kl_sum.iter().any(|v| !v.is_finite() || *v < 0.0)
        || posterior_variance_sum
            .iter()
            .any(|v| !v.is_finite() || *v < 0.0)
    {
        return Err(Error::validation(format!(
            "{context} must be finite, and KL and posterior variance sums must be non-negative"
        )));
    }
    Ok(())
}

pub(super) fn active_rank_scatter_len(latent_dim: usize) -> Result<usize> {
    latent_dim
        .checked_mul(latent_dim)
        .ok_or_else(|| Error::validation("active-rank latent_dim overflows scatter shape"))
}

fn add_finite_vecs(target: &mut [f64], rhs: Vec<f64>, error: &str) -> Result<()> {
    if target.len() != rhs.len() {
        return Err(Error::validation("active-rank stats shape mismatch"));
    }
    for (dst, value) in target.iter_mut().zip(rhs) {
        let next = *dst + value;
        if !next.is_finite() {
            return Err(Error::validation(error));
        }
        *dst = next;
    }
    Ok(())
}
