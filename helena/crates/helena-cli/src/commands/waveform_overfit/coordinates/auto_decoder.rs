use helena::{Error, Result};
use helena_model::WaveformFrameCoordinate;
use helena_train::{WaveformAutoDecoderFrameContext, WaveformBatch};

use super::WaveformSourceTimeline;
use super::mode::WaveformAutoDecoderCoordinateMode;

pub(in crate::commands::waveform_overfit) fn auto_decoder_frame_context(
    mode: WaveformAutoDecoderCoordinateMode,
    windows: &[WaveformBatch],
    timeline: Option<&WaveformSourceTimeline>,
) -> Result<WaveformAutoDecoderFrameContext> {
    match mode {
        WaveformAutoDecoderCoordinateMode::Local => local_auto_decoder_frame_context(windows),
        WaveformAutoDecoderCoordinateMode::LocalGlobal => {
            let timeline = timeline.ok_or_else(|| {
                Error::validation(
                    "waveform-overfit local-global auto-decoder requires a source timeline",
                )
            })?;
            local_global_auto_decoder_frame_context(windows, timeline)
        }
    }
}

fn local_auto_decoder_frame_context(
    windows: &[WaveformBatch],
) -> Result<WaveformAutoDecoderFrameContext> {
    let target_frames = windows.iter().try_fold(0usize, |acc, window| {
        acc.checked_add(window.frames()).ok_or_else(|| {
            Error::validation("waveform-overfit auto-decoder target frame count overflows")
        })
    })?;
    let mut coordinates = Vec::with_capacity(target_frames);
    let mut latent_indices = Vec::with_capacity(target_frames);
    for (latent_index, window) in windows.iter().enumerate() {
        let local_frames = window.frames();
        for local_frame in 0..local_frames {
            coordinates.push(WaveformFrameCoordinate::global(local_frames, local_frame)?);
            latent_indices.push(latent_index);
        }
    }
    WaveformAutoDecoderFrameContext::new(coordinates, latent_indices, windows.len())
}

fn local_global_auto_decoder_frame_context(
    windows: &[WaveformBatch],
    timeline: &WaveformSourceTimeline,
) -> Result<WaveformAutoDecoderFrameContext> {
    let target_frames = windows.iter().try_fold(0usize, |acc, window| {
        acc.checked_add(window.frames()).ok_or_else(|| {
            Error::validation("waveform-overfit auto-decoder target frame count overflows")
        })
    })?;
    let mut coordinates = Vec::with_capacity(target_frames);
    let mut latent_indices = Vec::with_capacity(target_frames);
    for (latent_index, window) in windows.iter().enumerate() {
        let source = window.source().ok_or_else(|| {
            Error::validation(
                "waveform-overfit auto-decoder coordinates require source window coordinates",
            )
        })?;
        let local_frames = window.frames();
        for local_frame in 0..local_frames {
            let source_frame = source.start_frame.checked_add(local_frame).ok_or_else(|| {
                Error::validation("waveform-overfit auto-decoder source frame overflows")
            })?;
            let global_frame = timeline.global_frame(source.item_index, source_frame)?;
            coordinates.push(WaveformFrameCoordinate::new(
                local_frame,
                local_frames,
                global_frame,
                timeline.global_frames,
            )?);
            latent_indices.push(latent_index);
        }
    }
    WaveformAutoDecoderFrameContext::new(coordinates, latent_indices, windows.len())
}
