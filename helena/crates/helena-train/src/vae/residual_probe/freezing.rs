use burn::prelude::*;
use helena::{Error, Result};
use helena_model::vae::{Vae, VaeConditioningConfig};

use super::super::WaveformBatch;
use super::ResidualProbeBatch;

/// Materialize the deterministic posterior mean and carrier-only render for one clip.
///
/// The returned batch contains values, not model handles. Once this function
/// returns, residual-probe training has no capability to mutate the checkpoint.
pub fn freeze_residual_probe_batch(
    vae: &Vae,
    batch: &WaveformBatch,
    device: &Device,
) -> Result<ResidualProbeBatch> {
    let mut frozen = freeze_residual_probe_batches(vae, std::slice::from_ref(batch), device)?;
    frozen
        .pop()
        .ok_or_else(|| Error::validation("residual probe single-batch freeze returned no batch"))
}

/// Materialize an equal-shaped group with one encoder and carrier forward pass.
pub fn freeze_residual_probe_batches(
    vae: &Vae,
    batches: &[WaveformBatch],
    device: &Device,
) -> Result<Vec<ResidualProbeBatch>> {
    let Some(first) = batches.first() else {
        return Err(Error::validation(
            "residual probe freeze group needs at least one waveform batch",
        ));
    };
    let batch_count = batches.len();
    let channels = first.channels() as usize;
    let frames = first.frames();
    if channels != vae.encoder().in_channels() {
        return Err(Error::shape(
            vec![vae.encoder().in_channels()],
            vec![channels],
        ));
    }
    let stride = vae.encoder().total_stride();
    if !frames.is_multiple_of(stride) {
        return Err(Error::validation(format!(
            "residual probe source length {frames} must be a multiple of frozen encoder stride {stride}"
        )));
    }

    let input_len = batch_count
        .checked_mul(channels)
        .and_then(|value| value.checked_mul(frames))
        .ok_or_else(|| Error::validation("residual probe freeze group size overflows usize"))?;
    let mut channel_major = Vec::with_capacity(input_len);
    for (index, batch) in batches.iter().enumerate() {
        if batch.channels() as usize != channels || batch.frames() != frames {
            return Err(Error::validation(format!(
                "residual probe batch {index} shape does not match the current freeze group"
            )));
        }
        channel_major.extend(batch.channel_major_samples());
    }
    helena_model::validate_module_placement(vae.encoder(), device, burn::tensor::DType::F32)?;
    helena_model::validate_module_placement(vae.decoder(), device, burn::tensor::DType::F32)?;
    let input = Tensor::<3>::from_data(
        TensorData::new(channel_major, [batch_count, channels, frames]),
        device,
    );
    let posterior = vae.encode(input)?;
    let [posterior_batch, latent_dim, latent_frames] = posterior.mean.dims();
    if posterior_batch != batch_count || latent_dim != vae.encoder().latent_dim() {
        return Err(Error::shape(
            vec![batch_count, vae.encoder().latent_dim(), frames / stride],
            vec![posterior_batch, latent_dim, latent_frames],
        ));
    }
    let conditioning = match vae.conditioning() {
        VaeConditioningConfig::Disabled => None,
        VaeConditioningConfig::FrameEnergy { .. }
        | VaeConditioningConfig::FrameEnergyFilm { .. }
        | VaeConditioningConfig::FrameEnergyBodyFilm { .. } => {
            let conditioning_len = batch_count
                .checked_mul(channels)
                .and_then(|value| value.checked_mul(latent_frames))
                .ok_or_else(|| {
                    Error::validation("residual probe conditioning group size overflows usize")
                })?;
            let mut values = Vec::with_capacity(conditioning_len);
            for batch in batches {
                let features = batch.frame_energy_conditioning(stride)?;
                if features.feature_dim() != channels || features.frames() != latent_frames {
                    return Err(Error::shape(
                        vec![channels, latent_frames],
                        vec![features.feature_dim(), features.frames()],
                    ));
                }
                values.extend_from_slice(features.values());
            }
            Some(Tensor::<3>::from_data(
                TensorData::new(values, [batch_count, channels, latent_frames]),
                &posterior.mean.device(),
            ))
        }
    };
    let decoder_input = vae.decoder_input(posterior.mean.clone(), conditioning)?;
    let carrier = vae
        .decoder()
        .forward_input(decoder_input)?
        .render_carrier(vae.synth())?;
    let [carrier_batch, carrier_channels, carrier_frames] = carrier.dims();
    if carrier_batch != batch_count || carrier_channels != channels || carrier_frames != frames {
        return Err(Error::shape(
            vec![batch_count, channels, frames],
            vec![carrier_batch, carrier_channels, carrier_frames],
        ));
    }
    let carrier_values = carrier.into_data().try_to_vec::<f32>().map_err(|error| {
        Error::validation(format!("residual probe carrier export is not f32: {error}"))
    })?;
    let latent_values = posterior
        .mean
        .into_data()
        .try_to_vec::<f32>()
        .map_err(|error| {
            Error::validation(format!("residual probe latent export is not f32: {error}"))
        })?;
    let latent_batch_len = latent_dim
        .checked_mul(latent_frames)
        .ok_or_else(|| Error::validation("residual probe latent batch size overflows usize"))?;
    let carrier_batch_len = channels
        .checked_mul(frames)
        .ok_or_else(|| Error::validation("residual probe carrier batch size overflows usize"))?;
    let mut frozen = Vec::with_capacity(batch_count);
    for (index, batch) in batches.iter().enumerate() {
        let latent_start = index * latent_batch_len;
        let carrier_start = index * carrier_batch_len;
        let carrier_channel_major =
            &carrier_values[carrier_start..carrier_start + carrier_batch_len];
        let mut carrier_interleaved = vec![0.0; carrier_batch_len];
        for channel in 0..channels {
            for frame in 0..frames {
                carrier_interleaved[frame * channels + channel] =
                    carrier_channel_major[channel * frames + frame];
            }
        }
        let batch_frozen = ResidualProbeBatch::new(
            latent_dim,
            latent_frames,
            latent_values[latent_start..latent_start + latent_batch_len].to_vec(),
            batch.channels(),
            carrier_interleaved,
            batch.samples().to_vec(),
        )?;
        frozen.push(match batch.source() {
            Some(source) => batch_frozen.with_source(source),
            None => batch_frozen,
        });
    }
    Ok(frozen)
}
