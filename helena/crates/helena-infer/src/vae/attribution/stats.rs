use burn::tensor::Tensor as BurnTensor;
use helena::{Error, Result};
use helena_model::{
    DecoderBodyFilmModulation, DecoderEnergyEnvelopeOutput, DecoderInputFilmModulation,
};

use super::{
    VaeDecoderBodyFilmModulationStats, VaeDecoderInputFilmModulationStats,
    VaeEnergyEnvelopeChannelStats, VaeEnergyEnvelopeStats, VaeFilmValueStats,
};
use crate::vae::tensor_vec;

pub(in crate::vae) fn input_film_modulation_stats_batch(
    modulation: &DecoderInputFilmModulation,
    batch_size: usize,
) -> Result<Vec<VaeDecoderInputFilmModulationStats>> {
    let expected = modulation.scale_delta().dims();
    let [observed_batch, latent_dim, frames] = expected;
    if observed_batch != batch_size {
        return Err(Error::validation(format!(
            "VAE input FiLM emitted batch {observed_batch}, expected {batch_size}"
        )));
    }
    if latent_dim == 0 || frames == 0 {
        return Err(Error::validation(
            "VAE input FiLM attribution requires non-empty latent and frame axes",
        ));
    }
    for (label, tensor) in [
        ("shift", modulation.shift()),
        (
            "zero-conditioning scale delta",
            modulation.zero_conditioning_scale_delta(),
        ),
        (
            "zero-conditioning shift",
            modulation.zero_conditioning_shift(),
        ),
    ] {
        if tensor.dims() != expected {
            return Err(Error::validation(format!(
                "VAE input FiLM {label} shape {:?} must equal scale-delta shape {expected:?}",
                tensor.dims()
            )));
        }
    }

    let values = tensor_vec(
        BurnTensor::cat(
            vec![
                modulation.scale_delta().clone(),
                modulation.shift().clone(),
                modulation.zero_conditioning_scale_delta().clone(),
                modulation.zero_conditioning_shift().clone(),
            ],
            1,
        ),
        "decoded VAE input FiLM modulation",
    )?;
    let component_len = latent_dim
        .checked_mul(frames)
        .ok_or_else(|| Error::validation("VAE input FiLM shape overflows usize"))?;
    let item_len = component_len
        .checked_mul(4)
        .ok_or_else(|| Error::validation("VAE input FiLM summary shape overflows usize"))?;
    let expected_len = batch_size
        .checked_mul(item_len)
        .ok_or_else(|| Error::validation("VAE input FiLM batch shape overflows usize"))?;
    if values.len() != expected_len {
        return Err(Error::validation(format!(
            "VAE input FiLM emitted {} modulation value(s), expected {expected_len}",
            values.len()
        )));
    }

    let mut out = Vec::with_capacity(batch_size);
    for batch in 0..batch_size {
        let start = batch * item_len;
        let scale_delta = &values[start..start + component_len];
        let shift = &values[start + component_len..start + 2 * component_len];
        let zero_scale = &values[start + 2 * component_len..start + 3 * component_len];
        let zero_shift = &values[start + 3 * component_len..start + 4 * component_len];
        out.push(VaeDecoderInputFilmModulationStats {
            latent_dim,
            frames,
            scale_delta: film_value_stats(scale_delta.iter().copied())?,
            shift: film_value_stats(shift.iter().copied())?,
            zero_conditioning_scale_delta: film_value_stats(zero_scale.iter().copied())?,
            zero_conditioning_shift: film_value_stats(zero_shift.iter().copied())?,
            feature_scale_delta: film_value_stats(
                scale_delta
                    .iter()
                    .zip(zero_scale)
                    .map(|(&value, &zero)| value - zero),
            )?,
            feature_shift: film_value_stats(
                shift
                    .iter()
                    .zip(zero_shift)
                    .map(|(&value, &zero)| value - zero),
            )?,
        });
    }
    Ok(out)
}

pub(in crate::vae) fn body_film_modulation_stats_batch(
    modulation: &DecoderBodyFilmModulation,
    batch_size: usize,
) -> Result<Vec<VaeDecoderBodyFilmModulationStats>> {
    let expected = modulation.scale_delta().dims();
    let [observed_batch, body_channels, frames] = expected;
    if observed_batch != batch_size {
        return Err(Error::validation(format!(
            "VAE body FiLM emitted batch {observed_batch}, expected {batch_size}"
        )));
    }
    if body_channels == 0 || frames == 0 {
        return Err(Error::validation(
            "VAE body FiLM attribution requires non-empty channel and frame axes",
        ));
    }
    for (label, tensor) in [
        ("shift", modulation.shift()),
        (
            "zero-conditioning scale delta",
            modulation.zero_conditioning_scale_delta(),
        ),
        (
            "zero-conditioning shift",
            modulation.zero_conditioning_shift(),
        ),
    ] {
        if tensor.dims() != expected {
            return Err(Error::validation(format!(
                "VAE body FiLM {label} shape {:?} must equal scale-delta shape {expected:?}",
                tensor.dims()
            )));
        }
    }

    let values = tensor_vec(
        BurnTensor::cat(
            vec![
                modulation.scale_delta().clone(),
                modulation.shift().clone(),
                modulation.zero_conditioning_scale_delta().clone(),
                modulation.zero_conditioning_shift().clone(),
            ],
            1,
        ),
        "decoded VAE body FiLM modulation",
    )?;
    let component_len = body_channels
        .checked_mul(frames)
        .ok_or_else(|| Error::validation("VAE body FiLM shape overflows usize"))?;
    let item_len = component_len
        .checked_mul(4)
        .ok_or_else(|| Error::validation("VAE body FiLM summary shape overflows usize"))?;
    let expected_len = batch_size
        .checked_mul(item_len)
        .ok_or_else(|| Error::validation("VAE body FiLM batch shape overflows usize"))?;
    if values.len() != expected_len {
        return Err(Error::validation(format!(
            "VAE body FiLM emitted {} modulation value(s), expected {expected_len}",
            values.len()
        )));
    }

    let mut out = Vec::with_capacity(batch_size);
    for batch in 0..batch_size {
        let start = batch * item_len;
        let scale_delta = &values[start..start + component_len];
        let shift = &values[start + component_len..start + 2 * component_len];
        let zero_scale = &values[start + 2 * component_len..start + 3 * component_len];
        let zero_shift = &values[start + 3 * component_len..start + 4 * component_len];
        out.push(VaeDecoderBodyFilmModulationStats {
            body_channels,
            frames,
            scale_delta: film_value_stats(scale_delta.iter().copied())?,
            shift: film_value_stats(shift.iter().copied())?,
            zero_conditioning_scale_delta: film_value_stats(zero_scale.iter().copied())?,
            zero_conditioning_shift: film_value_stats(zero_shift.iter().copied())?,
            feature_scale_delta: film_value_stats(
                scale_delta
                    .iter()
                    .zip(zero_scale)
                    .map(|(&value, &zero)| value - zero),
            )?,
            feature_shift: film_value_stats(
                shift
                    .iter()
                    .zip(zero_shift)
                    .map(|(&value, &zero)| value - zero),
            )?,
        });
    }
    Ok(out)
}

fn film_value_stats(values: impl IntoIterator<Item = f32>) -> Result<VaeFilmValueStats> {
    let mut count = 0usize;
    let mut min = f64::INFINITY;
    let mut max = f64::NEG_INFINITY;
    let mut sum = 0.0f64;
    let mut sum_squares = 0.0f64;
    for value in values {
        let value = f64::from(value);
        if !value.is_finite() {
            return Err(Error::validation("VAE FiLM emitted non-finite modulation"));
        }
        count += 1;
        min = min.min(value);
        max = max.max(value);
        sum += value;
        sum_squares += value * value;
    }
    if count == 0 {
        return Err(Error::validation(
            "VAE FiLM modulation summary requires at least one value",
        ));
    }
    Ok(VaeFilmValueStats {
        min,
        mean: sum / count as f64,
        max,
        rms: (sum_squares / count as f64).sqrt(),
    })
}

pub(in crate::vae) fn energy_envelope_stats_batch(
    energy: &DecoderEnergyEnvelopeOutput,
    batch_size: usize,
) -> Result<Vec<Option<VaeEnergyEnvelopeStats>>> {
    let Some(gains) = energy.per_channel() else {
        return Ok(vec![None; batch_size]);
    };
    let [observed_batch, channels, frames] = gains.dims();
    if observed_batch != batch_size {
        return Err(Error::validation(format!(
            "VAE energy envelope emitted batch {observed_batch}, expected {batch_size}"
        )));
    }
    if channels == 0 || frames == 0 {
        return Err(Error::validation(
            "VAE energy envelope attribution requires non-empty channel and frame axes",
        ));
    }
    let values = tensor_vec(gains.clone(), "decoded VAE energy envelope")?;
    let per_item = channels
        .checked_mul(frames)
        .ok_or_else(|| Error::validation("VAE energy envelope shape overflows usize"))?;
    let expected_len = batch_size
        .checked_mul(per_item)
        .ok_or_else(|| Error::validation("VAE energy envelope batch shape overflows usize"))?;
    if values.len() != expected_len {
        return Err(Error::validation(format!(
            "VAE energy envelope emitted {} value(s), expected {expected_len}",
            values.len()
        )));
    }

    let mut out = Vec::with_capacity(batch_size);
    for batch in 0..batch_size {
        let mut channel_stats = Vec::with_capacity(channels);
        for channel in 0..channels {
            let start = batch * per_item + channel * frames;
            let samples = &values[start..start + frames];
            let mut min = f64::INFINITY;
            let mut max = f64::NEG_INFINITY;
            let mut sum = 0.0f64;
            for &gain in samples {
                let gain = f64::from(gain);
                min = min.min(gain);
                max = max.max(gain);
                sum += gain;
            }
            channel_stats.push(VaeEnergyEnvelopeChannelStats::new(
                channel,
                min,
                sum / frames as f64,
                max,
            )?);
        }
        out.push(Some(VaeEnergyEnvelopeStats::new(frames, channel_stats)?));
    }
    Ok(out)
}
