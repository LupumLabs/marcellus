use std::collections::BTreeMap;

use helena::{Error, Pcm, Result};
use helena_train::WaveformBatch;

mod item;

use item::StitchedItem;

pub(in crate::commands::waveform_overfit) fn stitch_window_pcm(
    windows: &[WaveformBatch],
    concatenated: &Pcm,
) -> Result<Pcm> {
    let channels = concatenated.channels();
    let mut frame_offset = 0usize;
    let mut by_item = BTreeMap::<usize, StitchedItem>::new();
    let item_start_frames = stitched_item_start_frames(windows)?;

    for window in windows {
        if usize::from(window.channels()) != channels {
            return Err(Error::validation(format!(
                "waveform-overfit cannot stitch a {}-channel window into a {channels}-channel PCM",
                window.channels()
            )));
        }
        let source = window.source().ok_or_else(|| {
            Error::validation("waveform-overfit cannot stitch windows without source coordinates")
        })?;
        let frames = window.frames();
        let next_offset = frame_offset
            .checked_add(frames)
            .ok_or_else(|| Error::validation("waveform-overfit stitched frame offset overflows"))?;
        let start_sample = frame_offset.checked_mul(channels).ok_or_else(|| {
            Error::validation("waveform-overfit stitched sample offset overflows")
        })?;
        let end_sample = next_offset.checked_mul(channels).ok_or_else(|| {
            Error::validation("waveform-overfit stitched sample offset overflows")
        })?;
        let samples = concatenated
            .samples()
            .get(start_sample..end_sample)
            .ok_or_else(|| {
                Error::validation(
                    "waveform-overfit stitched source exceeds concatenated PCM length",
                )
            })?;
        let item_start = *item_start_frames.get(&source.item_index).ok_or_else(|| {
            Error::validation("waveform-overfit stitched source item is missing a start frame")
        })?;
        let output_start_frame = source.start_frame.checked_sub(item_start).ok_or_else(|| {
            Error::validation("waveform-overfit stitched window starts before item origin")
        })?;

        by_item.entry(source.item_index).or_default().add_window(
            output_start_frame,
            frames,
            channels,
            samples,
        )?;
        frame_offset = next_offset;
    }

    if frame_offset != concatenated.frames() {
        return Err(Error::validation(format!(
            "waveform-overfit stitched {frame_offset} frame(s), but concatenated PCM has {}",
            concatenated.frames()
        )));
    }

    let total_frames = by_item.values().try_fold(0usize, |acc, item| {
        acc.checked_add(item.frames())
            .ok_or_else(|| Error::validation("waveform-overfit stitched output overflows usize"))
    })?;
    let capacity = total_frames
        .checked_mul(channels)
        .ok_or_else(|| Error::validation("waveform-overfit stitched output overflows usize"))?;
    let mut samples = Vec::with_capacity(capacity);
    for item in by_item.values() {
        item.append_averaged(channels, &mut samples)?;
    }
    Pcm::new(concatenated.rate(), concatenated.layout(), samples)
}

fn stitched_item_start_frames(windows: &[WaveformBatch]) -> Result<BTreeMap<usize, usize>> {
    let mut starts = BTreeMap::<usize, usize>::new();
    for window in windows {
        let source = window.source().ok_or_else(|| {
            Error::validation("waveform-overfit cannot stitch windows without source coordinates")
        })?;
        starts
            .entry(source.item_index)
            .and_modify(|start| *start = (*start).min(source.start_frame))
            .or_insert(source.start_frame);
    }
    Ok(starts)
}
