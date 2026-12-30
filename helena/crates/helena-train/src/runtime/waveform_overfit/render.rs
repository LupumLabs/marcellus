use burn::tensor::{Tensor, TensorData};

use helena::{ChannelLayout, Error, Pcm, Result, SampleRate};

use crate::vae::WaveformBatch;
use crate::waveform::{
    WaveformAutoDecoder, WaveformAutoDecoderFrameContext, WaveformAutoDecoderTrainer,
    WaveformLatentFitTrainer, WaveformMlpFrameContext, WaveformMlpTrainer,
};

const WAVEFORM_MLP_RENDER_CHUNK_FRAMES: usize = 65_536;

pub(super) fn render_waveform_mlp(
    trainer: &WaveformMlpTrainer,
    target: &WaveformBatch,
    frame_context: Option<&WaveformMlpFrameContext>,
    sample_rate: SampleRate,
) -> Result<Pcm> {
    let channels = trainer.model().channels();
    if usize::from(target.channels()) != channels {
        return Err(Error::validation(format!(
            "waveform_mlp render target has {} channel(s), but the model emits {channels}",
            target.channels()
        )));
    }
    let values = match frame_context {
        Some(frame_context) => {
            validate_waveform_mlp_render_context(target, frame_context)?;
            render_waveform_mlp_context(trainer, frame_context)?
        }
        None => tensor_vec(
            trainer.model().forward_frames(target.frames())?.into_data(),
            "waveform_mlp reconstruction",
        )?,
    };
    let layout = ChannelLayout::from_channels(usize::from(target.channels()))?;
    Pcm::new(sample_rate, layout, values)
}

fn validate_waveform_mlp_render_context(
    target: &WaveformBatch,
    frame_context: &WaveformMlpFrameContext,
) -> Result<()> {
    if frame_context.frames() != target.frames() {
        return Err(Error::validation(format!(
            "waveform_mlp frame context has {} frame(s), but the render target has {}",
            frame_context.frames(),
            target.frames()
        )));
    }
    Ok(())
}

fn render_waveform_mlp_context(
    trainer: &WaveformMlpTrainer,
    frame_context: &WaveformMlpFrameContext,
) -> Result<Vec<f32>> {
    let channels = trainer.model().channels();
    let capacity = frame_context
        .frames()
        .checked_mul(channels)
        .ok_or_else(|| {
            Error::validation("waveform_mlp render output sample count overflows usize")
        })?;
    let mut values = Vec::with_capacity(capacity);
    for chunk in frame_context
        .coordinates()
        .chunks(WAVEFORM_MLP_RENDER_CHUNK_FRAMES)
    {
        values.extend(tensor_vec(
            trainer.model().forward_coordinates(chunk)?.into_data(),
            "waveform_mlp reconstruction",
        )?);
    }
    Ok(values)
}

pub(super) fn render_waveform_auto_decoder(
    trainer: &WaveformAutoDecoderTrainer,
    target: &WaveformBatch,
    frame_context: &WaveformAutoDecoderFrameContext,
    sample_rate: SampleRate,
) -> Result<Pcm> {
    let channels = trainer.model().decoder().channels();
    if usize::from(target.channels()) != channels {
        return Err(Error::validation(format!(
            "waveform_auto_decoder render target has {} channel(s), but the model emits {channels}",
            target.channels()
        )));
    }
    validate_waveform_auto_decoder_render_context(target, frame_context)?;
    let values = render_waveform_auto_decoder_context(trainer.model(), frame_context)?;
    let layout = ChannelLayout::from_channels(usize::from(target.channels()))?;
    Pcm::new(sample_rate, layout, values)
}

pub(super) fn render_waveform_auto_decoder_zero_latents(
    model: &WaveformAutoDecoder,
    target: &WaveformBatch,
    frame_context: &WaveformAutoDecoderFrameContext,
    sample_rate: SampleRate,
) -> Result<Pcm> {
    let channels = model.decoder().channels();
    if usize::from(target.channels()) != channels {
        return Err(Error::validation(format!(
            "waveform_auto_decoder zero-latent render target has {} channel(s), but the model emits {channels}",
            target.channels()
        )));
    }
    validate_waveform_auto_decoder_render_context(target, frame_context)?;
    let values = render_waveform_auto_decoder_zero_latent_context(model, frame_context)?;
    let layout = ChannelLayout::from_channels(usize::from(target.channels()))?;
    Pcm::new(sample_rate, layout, values)
}

pub(super) fn render_waveform_auto_decoder_permuted_latents(
    model: &WaveformAutoDecoder,
    target: &WaveformBatch,
    frame_context: &WaveformAutoDecoderFrameContext,
    sample_rate: SampleRate,
) -> Result<Pcm> {
    let channels = model.decoder().channels();
    if usize::from(target.channels()) != channels {
        return Err(Error::validation(format!(
            "waveform_auto_decoder permuted-latent render target has {} channel(s), but the model emits {channels}",
            target.channels()
        )));
    }
    validate_waveform_auto_decoder_render_context(target, frame_context)?;
    let values = render_waveform_auto_decoder_permuted_latent_context(model, frame_context)?;
    let layout = ChannelLayout::from_channels(usize::from(target.channels()))?;
    Pcm::new(sample_rate, layout, values)
}

pub(super) fn render_waveform_latent_fit(
    trainer: &WaveformLatentFitTrainer<'_>,
    target: &WaveformBatch,
    frame_context: &WaveformAutoDecoderFrameContext,
    sample_rate: SampleRate,
) -> Result<Pcm> {
    validate_waveform_auto_decoder_render_context(target, frame_context)?;
    let channels = usize::from(target.channels());
    let capacity = frame_context
        .frames()
        .checked_mul(channels)
        .ok_or_else(|| {
            Error::validation("waveform_auto_decoder render output sample count overflows usize")
        })?;
    let mut values = Vec::with_capacity(capacity);
    for (coord_chunk, index_chunk) in frame_context
        .coordinates()
        .chunks(WAVEFORM_MLP_RENDER_CHUNK_FRAMES)
        .zip(
            frame_context
                .latent_indices()
                .chunks(WAVEFORM_MLP_RENDER_CHUNK_FRAMES),
        )
    {
        let chunk_context = WaveformAutoDecoderFrameContext::new(
            coord_chunk.to_vec(),
            index_chunk.to_vec(),
            frame_context.latent_count(),
        )?;
        values.extend(tensor_vec(
            trainer.render(&chunk_context)?.into_data(),
            "waveform_auto_decoder latent-fit reconstruction",
        )?);
    }
    let layout = ChannelLayout::from_channels(channels)?;
    Pcm::new(sample_rate, layout, values)
}

fn validate_waveform_auto_decoder_render_context(
    target: &WaveformBatch,
    frame_context: &WaveformAutoDecoderFrameContext,
) -> Result<()> {
    if frame_context.frames() != target.frames() {
        return Err(Error::validation(format!(
            "waveform_auto_decoder frame context has {} frame(s), but the render target has {}",
            frame_context.frames(),
            target.frames()
        )));
    }
    Ok(())
}

fn render_waveform_auto_decoder_context(
    model: &WaveformAutoDecoder,
    frame_context: &WaveformAutoDecoderFrameContext,
) -> Result<Vec<f32>> {
    let channels = model.decoder().channels();
    let capacity = frame_context
        .frames()
        .checked_mul(channels)
        .ok_or_else(|| {
            Error::validation("waveform_auto_decoder render output sample count overflows usize")
        })?;
    let mut values = Vec::with_capacity(capacity);
    for (coord_chunk, index_chunk) in frame_context
        .coordinates()
        .chunks(WAVEFORM_MLP_RENDER_CHUNK_FRAMES)
        .zip(
            frame_context
                .latent_indices()
                .chunks(WAVEFORM_MLP_RENDER_CHUNK_FRAMES),
        )
    {
        values.extend(tensor_vec(
            model.forward_context(coord_chunk, index_chunk)?.into_data(),
            "waveform_auto_decoder reconstruction",
        )?);
    }
    Ok(values)
}

fn render_waveform_auto_decoder_zero_latent_context(
    model: &WaveformAutoDecoder,
    frame_context: &WaveformAutoDecoderFrameContext,
) -> Result<Vec<f32>> {
    let channels = model.decoder().channels();
    let capacity = frame_context
        .frames()
        .checked_mul(channels)
        .ok_or_else(|| {
            Error::validation("waveform_auto_decoder render output sample count overflows usize")
        })?;
    let mut values = Vec::with_capacity(capacity);
    for coord_chunk in frame_context
        .coordinates()
        .chunks(WAVEFORM_MLP_RENDER_CHUNK_FRAMES)
    {
        let latents = Tensor::<2>::zeros(
            [coord_chunk.len(), model.decoder().latent_dim()],
            &model.decoder().device(),
        );
        values.extend(tensor_vec(
            model
                .decoder()
                .forward_coordinate_latents(coord_chunk, latents)?
                .into_data(),
            "waveform_auto_decoder zero-latent reconstruction",
        )?);
    }
    Ok(values)
}

fn render_waveform_auto_decoder_permuted_latent_context(
    model: &WaveformAutoDecoder,
    frame_context: &WaveformAutoDecoderFrameContext,
) -> Result<Vec<f32>> {
    let channels = model.decoder().channels();
    let latent_count = frame_context.latent_count();
    if latent_count < 2 {
        return Err(Error::validation(
            "waveform_auto_decoder permuted-latent render requires at least two latents",
        ));
    }
    let capacity = frame_context
        .frames()
        .checked_mul(channels)
        .ok_or_else(|| {
            Error::validation("waveform_auto_decoder render output sample count overflows usize")
        })?;
    let mut values = Vec::with_capacity(capacity);
    for (coord_chunk, index_chunk) in frame_context
        .coordinates()
        .chunks(WAVEFORM_MLP_RENDER_CHUNK_FRAMES)
        .zip(
            frame_context
                .latent_indices()
                .chunks(WAVEFORM_MLP_RENDER_CHUNK_FRAMES),
        )
    {
        let permuted_indices = index_chunk
            .iter()
            .map(|&index| (index + 1) % latent_count)
            .collect::<Vec<_>>();
        values.extend(tensor_vec(
            model
                .forward_context(coord_chunk, &permuted_indices)?
                .into_data(),
            "waveform_auto_decoder permuted-latent reconstruction",
        )?);
    }
    Ok(values)
}

fn tensor_vec(data: TensorData, label: &str) -> Result<Vec<f32>> {
    data.try_to_vec::<f32>().map_err(|err| {
        Error::validation(format!(
            "expected an f32 tensor while collecting {label}: {err}"
        ))
    })
}
