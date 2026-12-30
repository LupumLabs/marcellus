mod batch;
mod tensor;
mod validation;

use std::num::NonZeroUsize;

use burn::tensor::Device;
use helena::{Error, Result};
use helena_model::Vae;

use crate::vae::WaveformBatch;

use super::spectrum::{
    ActiveRankConfig, ActiveRankReport, report_from_observations, report_from_sufficient_stats,
};
use super::stats::ActiveRankStats;
use super::{ActiveRankProgress, NoActiveRankProgress};

use batch::ActiveRankObservations;
pub(super) use batch::{
    EncodedActiveRankBatch, combine_active_rank_batches, encode_active_rank_batches,
    encode_active_rank_stats_batched,
};
#[cfg(test)]
pub(super) use batch::{encode_active_rank_batches_batched, encode_active_rank_batches_serial};
#[cfg(test)]
pub(super) use tensor::tensor_kl_vec_exact;
#[cfg(test)]
pub(super) use validation::validate_active_rank_batches;
use validation::validate_active_rank_inputs;

/// Encode `data` with `vae` and measure the train-wide active latent subspace.
pub fn analyze_vae_active_rank(
    vae: &Vae,
    data: &[WaveformBatch],
    config: ActiveRankConfig,
    device: &Device,
) -> Result<ActiveRankReport> {
    analyze_vae_active_rank_with_progress(vae, data, config, device, &NoActiveRankProgress)
}

/// Encode `data` with progress callbacks and measure the train-wide active subspace.
pub fn analyze_vae_active_rank_with_progress(
    vae: &Vae,
    data: &[WaveformBatch],
    config: ActiveRankConfig,
    device: &Device,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankReport> {
    let latent_dim = validate_active_rank_inputs(vae, data, device)?;
    progress.encoding_started(data.len());
    let batches = encode_active_rank_batches(vae, data, latent_dim, device, progress)?;
    finish_active_rank_report(
        batches,
        latent_dim,
        vae.encoder().latent_layout(),
        config,
        progress,
    )
}

/// Encode `data` in same-shaped chunks and measure the active subspace.
///
/// This path is intentionally serial at the chunk level: it is used by backends such as
/// WGPU where one larger device tensor is preferable to Rayon fan-out over one-window
/// tensors. The rank decision remains host-side and deterministic.
pub fn analyze_vae_active_rank_batched_with_progress(
    vae: &Vae,
    data: &[WaveformBatch],
    config: ActiveRankConfig,
    batch_size: NonZeroUsize,
    device: &Device,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankReport> {
    let latent_dim = validate_active_rank_inputs(vae, data, device)?;
    progress.encoding_started(data.len());
    let stats =
        encode_active_rank_stats_batched(vae, data, latent_dim, batch_size, device, progress)?;
    finish_active_rank_report_from_stats(
        stats,
        latent_dim,
        vae.encoder().latent_layout(),
        config,
        progress,
    )
}

pub(super) fn finish_active_rank_report(
    batches: Vec<EncodedActiveRankBatch>,
    latent_dim: usize,
    latent_layout: helena_model::EncoderLatentLayout,
    config: ActiveRankConfig,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankReport> {
    let ActiveRankObservations {
        observations,
        observation_count,
        weighted_kl_sum,
        posterior_variance_sum,
    } = combine_active_rank_batches(batches, latent_dim);

    if observation_count < 2 {
        return Err(Error::validation(
            "active-rank analysis needs at least two encoded latent frames",
        ));
    }
    progress.spectrum_started(observation_count, latent_dim);
    let mean_kl: Vec<f64> = weighted_kl_sum
        .into_iter()
        .map(|sum| sum / observation_count as f64)
        .collect();
    let mean_posterior_variance: Vec<f64> = posterior_variance_sum
        .into_iter()
        .map(|sum| sum / observation_count as f64)
        .collect();
    let report = report_from_observations(
        &observations,
        observation_count,
        latent_dim,
        mean_kl,
        mean_posterior_variance,
        latent_layout,
        config,
    )?;
    progress.finished(report.active_rank(), report.latent_dim());
    Ok(report)
}

fn finish_active_rank_report_from_stats(
    stats: ActiveRankStats,
    latent_dim: usize,
    latent_layout: helena_model::EncoderLatentLayout,
    config: ActiveRankConfig,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankReport> {
    if stats.observation_count < 2 {
        return Err(Error::validation(
            "active-rank analysis needs at least two encoded latent frames",
        ));
    }
    progress.spectrum_started(stats.observation_count, latent_dim);
    let report = report_from_sufficient_stats(stats, latent_dim, latent_layout, config)?;
    progress.finished(report.active_rank(), report.latent_dim());
    Ok(report)
}
