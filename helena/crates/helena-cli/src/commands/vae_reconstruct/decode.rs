use std::num::NonZeroUsize;

use helena::{Continuous, Error, Latent, Pcm, Result};
use helena_infer::{VaeCodec, VaeDecodeAttribution, VaeDecodeInput};
use helena_model::{VaeConditioningConfig, VaeFrameConditioning};

pub(in crate::commands) fn decode_attribution_same_shape_batches(
    codec: &VaeCodec,
    latents: &[Latent<Continuous>],
    originals: &[Pcm],
    conditioning: VaeConditioningConfig,
    batch_size: NonZeroUsize,
) -> Result<Vec<VaeDecodeAttribution>> {
    if latents.len() != originals.len() {
        return Err(Error::validation(format!(
            "VAE reconstruction decode has {} latent(s) and {} original waveform(s)",
            latents.len(),
            originals.len()
        )));
    }
    let mut out = Vec::with_capacity(latents.len());
    let mut start = 0;
    while start < latents.len() {
        let end = start.saturating_add(batch_size.get()).min(latents.len());
        let frame_conditioning =
            decoder_conditioning_batch(conditioning, &latents[start..end], &originals[start..end])?;
        let inputs = match &frame_conditioning {
            None => latents[start..end]
                .iter()
                .map(VaeDecodeInput::latent_only)
                .collect::<Vec<_>>(),
            Some(features) => latents[start..end]
                .iter()
                .zip(features)
                .map(|(latent, conditioning)| {
                    VaeDecodeInput::frame_conditioned(latent, conditioning)
                })
                .collect(),
        };
        out.extend(codec.decode_attribution_conditioned_batch(&inputs)?);
        start = end;
    }
    Ok(out)
}

fn decoder_conditioning_batch(
    config: VaeConditioningConfig,
    latents: &[Latent<Continuous>],
    originals: &[Pcm],
) -> Result<Option<Vec<VaeFrameConditioning>>> {
    match config {
        VaeConditioningConfig::Disabled => Ok(None),
        VaeConditioningConfig::FrameEnergy { channels }
        | VaeConditioningConfig::FrameEnergyFilm { channels }
        | VaeConditioningConfig::FrameEnergyBodyFilm { channels } => latents
            .iter()
            .zip(originals)
            .map(|(latent, original)| frame_energy_conditioning(channels, latent, original))
            .collect::<Result<Vec<_>>>()
            .map(Some),
    }
}

fn frame_energy_conditioning(
    channels: usize,
    latent: &Latent<Continuous>,
    original: &Pcm,
) -> Result<VaeFrameConditioning> {
    if original.channels() != channels {
        return Err(Error::validation(format!(
            "frame_energy reconstruction conditioning expected {channels} channel(s), got {}",
            original.channels()
        )));
    }
    if original.rate() != latent.time_base().sample_rate() {
        return Err(Error::validation(format!(
            "frame_energy reconstruction conditioning rate {} does not match latent rate {}",
            original.rate(),
            latent.time_base().sample_rate()
        )));
    }
    let samples_per_frame = usize::try_from(latent.time_base().stride().get()).map_err(|_| {
        Error::validation("frame_energy reconstruction conditioning stride does not fit usize")
    })?;
    let conditioning =
        VaeFrameConditioning::frame_energy(channels, original.samples(), samples_per_frame)?;
    if conditioning.frames() != latent.repr().frames() {
        return Err(Error::shape(
            vec![channels, latent.repr().frames()],
            vec![conditioning.feature_dim(), conditioning.frames()],
        ));
    }
    Ok(conditioning)
}
