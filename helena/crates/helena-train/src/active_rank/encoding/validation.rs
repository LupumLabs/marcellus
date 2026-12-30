use burn::tensor::{DType, Device};
use helena::{Error, Result};
use helena_model::Vae;

use crate::vae::WaveformBatch;

pub(super) fn validate_active_rank_inputs(
    vae: &Vae,
    data: &[WaveformBatch],
    device: &Device,
) -> Result<usize> {
    if data.is_empty() {
        return Err(Error::validation(
            "active-rank analysis needs at least one VAE waveform batch",
        ));
    }

    let latent_dim = vae.encoder().latent_dim();
    let input_channels = vae.encoder().in_channels();
    let total_stride = vae.encoder().total_stride();
    validate_active_rank_batches(data, input_channels, total_stride)?;
    helena_model::validate_module_placement(vae.encoder(), device, DType::F32)?;
    Ok(latent_dim)
}

pub(in crate::active_rank) fn validate_active_rank_batches(
    data: &[WaveformBatch],
    input_channels: usize,
    total_stride: usize,
) -> Result<()> {
    for (batch_index, batch) in data.iter().enumerate() {
        let channels = batch.channels() as usize;
        if channels != input_channels {
            return Err(Error::validation(format!(
                "active-rank batch {batch_index} has {channels} channel(s), but the VAE \
                 encoder expects {input_channels}"
            )));
        }
        let len = batch.frames();
        if !len.is_multiple_of(total_stride) {
            return Err(Error::validation(format!(
                "active-rank batch {batch_index} length {len} must be a multiple of encoder \
                 total stride {total_stride}"
            )));
        }
        if let Some(pos) = batch.samples().iter().position(|x| !x.is_finite()) {
            return Err(Error::validation(format!(
                "active-rank batch {batch_index} contains a non-finite sample at index {pos}"
            )));
        }
    }
    Ok(())
}

pub(super) fn validate_active_rank_posterior_shape(
    dims: [usize; 3],
    batch_count: usize,
    latent_dim: usize,
) -> Result<usize> {
    let [batch_size, observed_dim, frames] = dims;
    if observed_dim != latent_dim {
        return Err(Error::validation(format!(
            "VAE encoder reported latent_dim {latent_dim} but emitted {observed_dim} \
             channels"
        )));
    }
    if batch_size != batch_count {
        return Err(Error::validation(format!(
            "active-rank encode group expected {batch_count} waveform(s), got {batch_size}"
        )));
    }
    Ok(frames)
}
