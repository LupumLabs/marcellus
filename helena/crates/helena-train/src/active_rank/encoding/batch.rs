use std::num::NonZeroUsize;

use burn::tensor::{Device, Tensor, TensorData};
use helena::{Error, Result};
use helena_model::Vae;
use rayon::prelude::*;

use crate::vae::WaveformBatch;

use super::super::ActiveRankProgress;
use super::super::stats::{ActiveRankStats, active_rank_scatter_len};
use super::tensor::{tensor_f64_vec_exact, tensor_kl_vec_exact, tensor_vec};
use super::validation::validate_active_rank_posterior_shape;

#[derive(Clone, Debug, PartialEq)]
pub(in crate::active_rank) struct EncodedActiveRankBatch {
    pub(in crate::active_rank) observations: Vec<f64>,
    pub(in crate::active_rank) observation_count: usize,
    pub(in crate::active_rank) weighted_kl_sum: Vec<f64>,
    pub(in crate::active_rank) posterior_variance_sum: Vec<f64>,
}

#[derive(Clone, Debug, PartialEq)]
pub(in crate::active_rank) struct ActiveRankObservations {
    pub(in crate::active_rank) observations: Vec<f64>,
    pub(in crate::active_rank) observation_count: usize,
    pub(in crate::active_rank) weighted_kl_sum: Vec<f64>,
    pub(in crate::active_rank) posterior_variance_sum: Vec<f64>,
}

pub(in crate::active_rank) fn encode_active_rank_batches(
    vae: &Vae,
    data: &[WaveformBatch],
    latent_dim: usize,
    device: &Device,
    progress: &dyn ActiveRankProgress,
) -> Result<Vec<EncodedActiveRankBatch>> {
    let completed = std::sync::atomic::AtomicUsize::new(0);
    let total = data.len();
    data.par_iter()
        .enumerate()
        .map(|(batch_index, batch)| {
            let result = encode_active_rank_batch(vae, batch, batch_index, latent_dim, device);
            if result.is_ok() {
                let done = completed.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
                progress.batch_encoded(done, total);
            }
            result
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect()
}

pub(in crate::active_rank) fn encode_active_rank_stats_batched(
    vae: &Vae,
    data: &[WaveformBatch],
    latent_dim: usize,
    batch_size: NonZeroUsize,
    device: &Device,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankStats> {
    let mut stats = ActiveRankStats::zero(latent_dim)?;
    let mut start = 0usize;
    let mut completed = 0usize;
    while start < data.len() {
        let first = &data[start];
        let channels = first.channels();
        let frames = first.frames();
        let limit = start.saturating_add(batch_size.get()).min(data.len());
        let mut end = start + 1;
        while end < limit && data[end].channels() == channels && data[end].frames() == frames {
            end += 1;
        }
        let group_stats = encode_active_rank_batch_group_stats(
            vae,
            &data[start..end],
            start,
            latent_dim,
            device,
        )?;
        stats.add_assign(group_stats, latent_dim)?;
        completed += end - start;
        progress.batch_encoded(completed, data.len());
        start = end;
    }
    Ok(stats)
}

#[cfg(test)]
pub(in crate::active_rank) fn encode_active_rank_batches_batched(
    vae: &Vae,
    data: &[WaveformBatch],
    latent_dim: usize,
    batch_size: NonZeroUsize,
    device: &Device,
    progress: &dyn ActiveRankProgress,
) -> Result<Vec<EncodedActiveRankBatch>> {
    let mut encoded = Vec::new();
    let mut start = 0usize;
    let mut completed = 0usize;
    while start < data.len() {
        let first = &data[start];
        let channels = first.channels();
        let frames = first.frames();
        let limit = start.saturating_add(batch_size.get()).min(data.len());
        let mut end = start + 1;
        while end < limit && data[end].channels() == channels && data[end].frames() == frames {
            end += 1;
        }
        encoded.extend(encode_active_rank_batch_group(
            vae,
            &data[start..end],
            start,
            latent_dim,
            device,
        )?);
        completed += end - start;
        progress.batch_encoded(completed, data.len());
        start = end;
    }
    Ok(encoded)
}

#[cfg(test)]
pub(in crate::active_rank) fn encode_active_rank_batches_serial(
    vae: &Vae,
    data: &[WaveformBatch],
    latent_dim: usize,
    device: &Device,
) -> Result<Vec<EncodedActiveRankBatch>> {
    data.iter()
        .enumerate()
        .map(|(batch_index, batch)| {
            encode_active_rank_batch(vae, batch, batch_index, latent_dim, device)
        })
        .collect()
}

fn encode_active_rank_batch(
    vae: &Vae,
    batch: &WaveformBatch,
    batch_index: usize,
    latent_dim: usize,
    device: &Device,
) -> Result<EncodedActiveRankBatch> {
    let mut encoded = encode_active_rank_batch_group(
        vae,
        std::slice::from_ref(batch),
        batch_index,
        latent_dim,
        device,
    )?;
    debug_assert_eq!(encoded.len(), 1);
    encoded.pop().ok_or_else(|| {
        Error::validation("active-rank single-batch encode returned no encoded fragment")
    })
}

fn active_rank_group_input(
    batches: &[WaveformBatch],
    first_batch_index: usize,
    device: &Device,
) -> Result<(Tensor<3>, usize)> {
    let Some(first) = batches.first() else {
        return Err(Error::validation(
            "active-rank encode group needs at least one waveform batch",
        ));
    };
    let batch_count = batches.len();
    let channels = first.channels() as usize;
    let len = first.frames();
    let input_len = batch_count
        .checked_mul(channels)
        .and_then(|value| value.checked_mul(len))
        .ok_or_else(|| Error::validation("active-rank encode batch size overflows usize"))?;
    let mut channel_major = Vec::with_capacity(input_len);
    for (offset, batch) in batches.iter().enumerate() {
        let batch_index = first_batch_index + offset;
        if batch.channels() as usize != channels || batch.frames() != len {
            return Err(Error::validation(format!(
                "active-rank batch {batch_index} shape does not match the current encode group"
            )));
        }
        channel_major.extend(batch.channel_major_samples());
    }
    let input = Tensor::<3>::from_data(
        TensorData::new(channel_major, [batch_count, channels, len]),
        device,
    );
    Ok((input, batch_count))
}

fn encode_active_rank_batch_group(
    vae: &Vae,
    batches: &[WaveformBatch],
    first_batch_index: usize,
    latent_dim: usize,
    device: &Device,
) -> Result<Vec<EncodedActiveRankBatch>> {
    let (input, batch_count) = active_rank_group_input(batches, first_batch_index, device)?;
    let posterior = vae.encode(input)?;
    let frames =
        validate_active_rank_posterior_shape(posterior.mean.dims(), batch_count, latent_dim)?;

    let means = tensor_vec(posterior.mean.into_data())?;
    let logvars = tensor_vec(posterior.logvar.into_data())?;
    let expected_means = batch_count
        .checked_mul(latent_dim)
        .and_then(|value| value.checked_mul(frames))
        .ok_or_else(|| Error::validation("active-rank latent observation count overflows usize"))?;
    if means.len() != expected_means {
        return Err(Error::validation(format!(
            "active-rank encoder emitted {} latent mean value(s), expected {expected_means}",
            means.len()
        )));
    }
    if logvars.len() != expected_means {
        return Err(Error::validation(format!(
            "active-rank encoder emitted {} latent log-variance value(s), expected \
             {expected_means}",
            logvars.len()
        )));
    }
    let observation_values = frames
        .checked_mul(latent_dim)
        .ok_or_else(|| Error::validation("active-rank observation count overflows usize"))?;
    let mut encoded = Vec::with_capacity(batch_count);
    for batch in 0..batch_count {
        let mut weighted_kl_sum = vec![0.0f64; latent_dim];
        let mut posterior_variance_sum = vec![0.0f64; latent_dim];
        let mut observations = Vec::with_capacity(observation_values);
        for frame in 0..frames {
            for dim in 0..latent_dim {
                let index = batch * latent_dim * frames + dim * frames + frame;
                let value = means[index];
                let logvar = logvars[index];
                if !value.is_finite() {
                    return Err(Error::validation(format!(
                        "active-rank batch {} produced a non-finite latent mean",
                        first_batch_index + batch
                    )));
                }
                if !logvar.is_finite() {
                    return Err(Error::validation(format!(
                        "active-rank batch {} produced a non-finite latent log-variance",
                        first_batch_index + batch
                    )));
                }
                let mean = value as f64;
                let logvar = logvar as f64;
                let posterior_variance = logvar.exp();
                if !posterior_variance.is_finite() {
                    return Err(Error::validation(format!(
                        "active-rank batch {} produced an invalid posterior variance",
                        first_batch_index + batch
                    )));
                }
                let kl = 0.5 * (mean * mean + posterior_variance - 1.0 - logvar);
                if !kl.is_finite() || kl < 0.0 {
                    return Err(Error::validation(format!(
                        "active-rank batch {} produced an invalid KL value",
                        first_batch_index + batch
                    )));
                }
                weighted_kl_sum[dim] += kl;
                posterior_variance_sum[dim] += posterior_variance;
                observations.push(value as f64);
            }
        }
        encoded.push(EncodedActiveRankBatch {
            observations,
            observation_count: frames,
            weighted_kl_sum,
            posterior_variance_sum,
        });
    }
    Ok(encoded)
}

fn encode_active_rank_batch_group_stats(
    vae: &Vae,
    batches: &[WaveformBatch],
    first_batch_index: usize,
    latent_dim: usize,
    device: &Device,
) -> Result<ActiveRankStats> {
    let (input, batch_count) = active_rank_group_input(batches, first_batch_index, device)?;
    let posterior = vae.encode(input)?;
    let frames =
        validate_active_rank_posterior_shape(posterior.mean.dims(), batch_count, latent_dim)?;
    let observation_count = batch_count
        .checked_mul(frames)
        .ok_or_else(|| Error::validation("active-rank observation count overflows usize"))?;
    let scatter_len = active_rank_scatter_len(latent_dim)?;

    let kl_sum = posterior
        .kl_divergence()?
        .mul_scalar(observation_count as f64)
        .reshape([latent_dim]);
    let posterior_variance_sum = posterior
        .logvar
        .clone()
        .exp()
        .sum_dim(0)
        .sum_dim(2)
        .reshape([latent_dim]);
    let posterior_mean = posterior.mean;
    let group_mean = posterior_mean
        .clone()
        .sum_dim(0)
        .sum_dim(2)
        .reshape([latent_dim])
        .mul_scalar(1.0 / observation_count as f64);
    let centered = posterior_mean.sub(group_mean.clone().reshape([1, latent_dim, 1]));
    let flat = centered
        .swap_dims(1, 2)
        .reshape([observation_count, latent_dim]);
    let centered_scatter = flat
        .clone()
        .swap_dims(0, 1)
        .matmul(flat)
        .reshape([scatter_len]);

    let mean = tensor_f64_vec_exact(
        group_mean.into_data(),
        latent_dim,
        "active-rank backend group mean",
    )?;
    let centered_scatter = tensor_f64_vec_exact(
        centered_scatter.into_data(),
        scatter_len,
        "active-rank backend centered scatter",
    )?;
    let weighted_kl_sum = tensor_kl_vec_exact(
        kl_sum.into_data(),
        latent_dim,
        "active-rank backend weighted KL sum",
        observation_count,
    )?;
    let posterior_variance_sum = tensor_f64_vec_exact(
        posterior_variance_sum.into_data(),
        latent_dim,
        "active-rank backend posterior variance sum",
    )?;
    ActiveRankStats::from_parts(
        observation_count,
        mean,
        centered_scatter,
        weighted_kl_sum,
        posterior_variance_sum,
        latent_dim,
        "active-rank backend stats",
    )
}

pub(in crate::active_rank) fn combine_active_rank_batches(
    batches: Vec<EncodedActiveRankBatch>,
    latent_dim: usize,
) -> ActiveRankObservations {
    let observation_count: usize = batches.iter().map(|batch| batch.observation_count).sum();
    let total_values = observation_count.saturating_mul(latent_dim);
    let mut observations = Vec::with_capacity(total_values);
    let mut kl_sum = vec![0.0f64; latent_dim];
    let mut posterior_variance_sum = vec![0.0f64; latent_dim];

    for batch in batches {
        observations.extend(batch.observations);
        for (sum, value) in kl_sum.iter_mut().zip(batch.weighted_kl_sum) {
            *sum += value;
        }
        for (sum, value) in posterior_variance_sum
            .iter_mut()
            .zip(batch.posterior_variance_sum)
        {
            *sum += value;
        }
    }
    ActiveRankObservations {
        observations,
        observation_count,
        weighted_kl_sum: kl_sum,
        posterior_variance_sum,
    }
}
