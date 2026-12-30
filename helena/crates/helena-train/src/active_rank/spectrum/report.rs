use std::ops::Range;

use helena::{Error, Result};
use helena_model::EncoderLatentLayout;

use super::EIGEN_EPS;
use super::eigen::sorted_eigenpairs;
use super::types::{
    ActiveRankConfig, ActiveRankLatentLayout, ActiveRankReport, ActiveRankSubspaceReport,
};
use crate::active_rank::stats::{
    ActiveRankStats, active_rank_scatter_len, validate_active_rank_stats_parts,
};

struct PosteriorDiagnostics {
    mean_kl: Vec<f64>,
    mean_posterior_variance: Vec<f64>,
    latent_layout: EncoderLatentLayout,
}

#[derive(Clone, Copy)]
struct SubspaceContext<'a> {
    scatter: &'a [f64],
    latent_dim: usize,
    posterior_mean_variance: &'a [f64],
    mean_posterior_variance: &'a [f64],
    mean_kl: &'a [f64],
    global_signal_variance: f64,
    global_spectrum_energy: f64,
    dominant_component: Option<&'a [f64]>,
    config: ActiveRankConfig,
}

pub(in crate::active_rank) fn report_from_observations(
    observations: &[f64],
    observation_count: usize,
    latent_dim: usize,
    mean_kl: Vec<f64>,
    mean_posterior_variance: Vec<f64>,
    latent_layout: EncoderLatentLayout,
    config: ActiveRankConfig,
) -> Result<ActiveRankReport> {
    if latent_dim == 0 {
        return Err(Error::validation("active-rank latent_dim must be non-zero"));
    }
    if observation_count < 2 {
        return Err(Error::validation(
            "active-rank analysis needs at least two latent observations",
        ));
    }
    let expected_observations = observation_count
        .checked_mul(latent_dim)
        .ok_or_else(|| Error::validation("active-rank observation matrix shape overflows usize"))?;
    if observations.len() != expected_observations {
        return Err(Error::validation(format!(
            "active-rank observation matrix shape mismatch: {} values for \
             {observation_count}x{latent_dim}",
            observations.len()
        )));
    }
    if mean_kl.len() != latent_dim || mean_kl.iter().any(|v| !v.is_finite()) {
        return Err(Error::validation(
            "active-rank mean KL must be finite and match latent_dim",
        ));
    }
    validate_mean_posterior_variance(&mean_posterior_variance, latent_dim)?;

    let mut mean = vec![0.0f64; latent_dim];
    for row in observations.chunks_exact(latent_dim) {
        for (sum, value) in mean.iter_mut().zip(row) {
            if !value.is_finite() {
                return Err(Error::validation(
                    "active-rank observations must all be finite",
                ));
            }
            *sum += *value;
        }
    }
    for value in &mut mean {
        *value /= observation_count as f64;
    }

    let mut scatter = vec![0.0f64; active_rank_scatter_len(latent_dim)?];
    for row in observations.chunks_exact(latent_dim) {
        for i in 0..latent_dim {
            let di = row[i] - mean[i];
            for j in i..latent_dim {
                scatter[i * latent_dim + j] += di * (row[j] - mean[j]);
            }
        }
    }
    for i in 0..latent_dim {
        for j in 0..i {
            scatter[i * latent_dim + j] = scatter[j * latent_dim + i];
        }
    }

    report_from_centered_scatter(
        mean,
        scatter,
        observation_count,
        latent_dim,
        PosteriorDiagnostics {
            mean_kl,
            mean_posterior_variance,
            latent_layout,
        },
        config,
    )
}

pub(in crate::active_rank) fn report_from_sufficient_stats(
    stats: ActiveRankStats,
    latent_dim: usize,
    latent_layout: EncoderLatentLayout,
    config: ActiveRankConfig,
) -> Result<ActiveRankReport> {
    validate_active_rank_stats_parts(
        &stats.mean,
        &stats.centered_scatter,
        &stats.weighted_kl_sum,
        &stats.posterior_variance_sum,
        latent_dim,
        "active-rank sufficient stats",
    )?;
    if latent_dim == 0 {
        return Err(Error::validation("active-rank latent_dim must be non-zero"));
    }
    if stats.observation_count < 2 {
        return Err(Error::validation(
            "active-rank analysis needs at least two latent observations",
        ));
    }

    let inv_count = 1.0 / stats.observation_count as f64;
    let mean_kl: Vec<f64> = stats
        .weighted_kl_sum
        .iter()
        .map(|sum| sum * inv_count)
        .collect();
    let mean_posterior_variance: Vec<f64> = stats
        .posterior_variance_sum
        .iter()
        .map(|sum| sum * inv_count)
        .collect();
    let mut scatter = stats.centered_scatter;
    for i in 0..latent_dim {
        for j in 0..i {
            let avg = 0.5 * (scatter[i * latent_dim + j] + scatter[j * latent_dim + i]);
            scatter[i * latent_dim + j] = avg;
            scatter[j * latent_dim + i] = avg;
        }
    }

    report_from_centered_scatter(
        stats.mean,
        scatter,
        stats.observation_count,
        latent_dim,
        PosteriorDiagnostics {
            mean_kl,
            mean_posterior_variance,
            latent_layout,
        },
        config,
    )
}

fn report_from_centered_scatter(
    mean: Vec<f64>,
    scatter: Vec<f64>,
    observation_count: usize,
    latent_dim: usize,
    diagnostics: PosteriorDiagnostics,
    config: ActiveRankConfig,
) -> Result<ActiveRankReport> {
    let PosteriorDiagnostics {
        mean_kl,
        mean_posterior_variance,
        latent_layout,
    } = diagnostics;
    if mean.len() != latent_dim || mean.iter().any(|v| !v.is_finite()) {
        return Err(Error::validation(
            "active-rank mean must be finite and match latent_dim",
        ));
    }
    let expected_scatter = active_rank_scatter_len(latent_dim)?;
    if scatter.len() != expected_scatter || scatter.iter().any(|v| !v.is_finite()) {
        return Err(Error::validation(
            "active-rank scatter must be finite and match latent_dim",
        ));
    }
    if mean_kl.len() != latent_dim || mean_kl.iter().any(|v| !v.is_finite()) {
        return Err(Error::validation(
            "active-rank mean KL must be finite and match latent_dim",
        ));
    }
    validate_mean_posterior_variance(&mean_posterior_variance, latent_dim)?;
    latent_layout.validate(latent_dim)?;

    let inv_count = 1.0 / observation_count as f64;
    let posterior_mean_variance: Vec<f64> = (0..latent_dim)
        .map(|dim| (scatter[dim * latent_dim + dim] * inv_count).max(0.0))
        .collect();

    let eigenpairs = sorted_eigenpairs(scatter.clone(), latent_dim)?;
    let eigenvalues: Vec<f64> = eigenpairs
        .iter()
        .map(|(value, _)| if *value > EIGEN_EPS { *value } else { 0.0 })
        .collect();
    let total_energy: f64 = eigenvalues.iter().sum();
    let singular_values: Vec<f64> = eigenvalues.iter().map(|value| value.sqrt()).collect();
    let explained_variance: Vec<f64> = if total_energy > 0.0 {
        eigenvalues
            .iter()
            .map(|value| value / total_energy)
            .collect()
    } else {
        vec![0.0; latent_dim]
    };
    let mut cumulative_explained_variance = Vec::with_capacity(latent_dim);
    let mut cumulative = 0.0;
    for fraction in &explained_variance {
        cumulative += *fraction;
        cumulative_explained_variance.push(cumulative.min(1.0));
    }
    let active_rank = if total_energy == 0.0 {
        0
    } else {
        cumulative_explained_variance
            .iter()
            .position(|value| *value + EIGEN_EPS >= config.energy_fraction())
            .map_or(latent_dim, |idx| idx + 1)
    };
    let components: Vec<Vec<f64>> = eigenpairs
        .into_iter()
        .map(|(_, component)| component)
        .collect();
    let latent_layout = build_latent_layout_report(
        latent_layout,
        SubspaceContext {
            scatter: &scatter,
            latent_dim,
            posterior_mean_variance: &posterior_mean_variance,
            mean_posterior_variance: &mean_posterior_variance,
            mean_kl: &mean_kl,
            global_signal_variance: posterior_mean_variance.iter().sum(),
            global_spectrum_energy: total_energy,
            dominant_component: components.first().map(Vec::as_slice),
            config,
        },
    )?;
    let mut kl_rank_order: Vec<usize> = (0..latent_dim).collect();
    kl_rank_order.sort_by(|&a, &b| {
        mean_kl[b]
            .partial_cmp(&mean_kl[a])
            .expect("mean_kl finite")
            .then_with(|| a.cmp(&b))
    });

    Ok(ActiveRankReport {
        checkpoint: None,
        observation_count,
        latent_dim,
        energy_fraction: config.energy_fraction(),
        active_rank,
        mean,
        singular_values,
        explained_variance,
        cumulative_explained_variance,
        components,
        mean_kl,
        kl_rank_order,
        posterior_mean_variance,
        mean_posterior_variance,
        latent_layout,
    })
}

fn validate_mean_posterior_variance(values: &[f64], latent_dim: usize) -> Result<()> {
    if values.len() != latent_dim
        || values
            .iter()
            .any(|value| !value.is_finite() || *value < 0.0)
    {
        return Err(Error::validation(
            "active-rank mean posterior variance must be finite, non-negative, and match latent_dim",
        ));
    }
    Ok(())
}

fn build_latent_layout_report(
    layout: EncoderLatentLayout,
    context: SubspaceContext<'_>,
) -> Result<ActiveRankLatentLayout> {
    let partition = |range: Range<usize>| build_subspace_report(range, context);
    Ok(match layout {
        EncoderLatentLayout::Shared => ActiveRankLatentLayout::Shared {
            latent: partition(0..context.latent_dim)?,
        },
        EncoderLatentLayout::ResidualSplit { residual_dim } => {
            let body_dim = context.latent_dim - residual_dim;
            ActiveRankLatentLayout::ResidualSplit {
                body: partition(0..body_dim)?,
                residual: partition(body_dim..context.latent_dim)?,
            }
        }
    })
}

fn build_subspace_report(
    range: Range<usize>,
    context: SubspaceContext<'_>,
) -> Result<ActiveRankSubspaceReport> {
    let start_dim = range.start;
    let partition_dim = range.len();
    let mut partition_scatter = vec![0.0; active_rank_scatter_len(partition_dim)?];
    for (local_row, row) in range.clone().enumerate() {
        for (local_col, col) in range.clone().enumerate() {
            partition_scatter[local_row * partition_dim + local_col] =
                context.scatter[row * context.latent_dim + col];
        }
    }
    let eigenpairs = sorted_eigenpairs(partition_scatter, partition_dim)?;
    let eigenvalues: Vec<f64> = eigenpairs
        .iter()
        .map(|(value, _)| if *value > EIGEN_EPS { *value } else { 0.0 })
        .collect();
    let local_energy: f64 = eigenvalues.iter().sum();
    let active_rank = active_rank_for_energy(&eigenvalues, local_energy, context.config);
    let signal_variance: f64 = context.posterior_mean_variance[range.clone()].iter().sum();
    let noise_variance: f64 = context.mean_posterior_variance[range.clone()].iter().sum();
    let dominant_component_mass = if context.global_spectrum_energy > 0.0 {
        context.dominant_component.map(|component| {
            component[range.clone()]
                .iter()
                .map(|loading| loading * loading)
                .sum::<f64>()
                .clamp(0.0, 1.0)
        })
    } else {
        None
    };

    Ok(ActiveRankSubspaceReport {
        start_dim,
        latent_dim: partition_dim,
        active_rank,
        posterior_mean_variance: signal_variance,
        mean_posterior_variance: noise_variance,
        signal_to_noise_ratio: (noise_variance > 0.0).then_some(signal_variance / noise_variance),
        variance_fraction: (context.global_signal_variance > 0.0)
            .then_some((signal_variance / context.global_signal_variance).clamp(0.0, 1.0)),
        dominant_component_mass,
        mean_kl: context.mean_kl[range].iter().sum(),
    })
}

fn active_rank_for_energy(
    eigenvalues: &[f64],
    total_energy: f64,
    config: ActiveRankConfig,
) -> usize {
    if total_energy == 0.0 {
        return 0;
    }
    let mut cumulative = 0.0;
    for (index, eigenvalue) in eigenvalues.iter().enumerate() {
        cumulative += eigenvalue / total_energy;
        if cumulative + EIGEN_EPS >= config.energy_fraction() {
            return index + 1;
        }
    }
    eigenvalues.len()
}
