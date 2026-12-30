use std::collections::BTreeMap;

use helena::{Error, Result};
use helena_model::WaveformFrameCoordinate;
use helena_train::{WaveformBatch, WaveformMlpFrameContext};

pub(in crate::commands::waveform_overfit) struct WaveformSourceTimeline {
    item_offsets: BTreeMap<usize, usize>,
    pub(in crate::commands::waveform_overfit) global_frames: usize,
}

impl WaveformSourceTimeline {
    pub(in crate::commands::waveform_overfit) fn new(windows: &[WaveformBatch]) -> Result<Self> {
        if windows.is_empty() {
            return Err(Error::validation(
                "waveform-overfit source timeline needs at least one window",
            ));
        }
        let mut item_frames = BTreeMap::<usize, usize>::new();
        for window in windows {
            let source = window.source().ok_or_else(|| {
                Error::validation(
                    "waveform-overfit local-global coordinates require source window coordinates",
                )
            })?;
            let end_frame = source
                .start_frame
                .checked_add(window.frames())
                .ok_or_else(|| {
                    Error::validation("waveform-overfit local-global source frame overflows")
                })?;
            item_frames
                .entry(source.item_index)
                .and_modify(|frames| *frames = (*frames).max(end_frame))
                .or_insert(end_frame);
        }

        let mut item_offsets = BTreeMap::<usize, usize>::new();
        let mut global_frames = 0usize;
        for (&item_index, &frames) in &item_frames {
            item_offsets.insert(item_index, global_frames);
            global_frames = global_frames.checked_add(frames).ok_or_else(|| {
                Error::validation("waveform-overfit local-global source timeline overflows")
            })?;
        }
        Ok(Self {
            item_offsets,
            global_frames,
        })
    }

    pub(in crate::commands::waveform_overfit) fn global_frame(
        &self,
        item_index: usize,
        source_frame: usize,
    ) -> Result<usize> {
        let item_offset = *self.item_offsets.get(&item_index).ok_or_else(|| {
            Error::validation("waveform-overfit local-global source item is missing an offset")
        })?;
        item_offset.checked_add(source_frame).ok_or_else(|| {
            Error::validation("waveform-overfit local-global source frame overflows")
        })
    }
}

pub(in crate::commands::waveform_overfit) fn local_global_frame_context(
    windows: &[WaveformBatch],
    timeline: &WaveformSourceTimeline,
) -> Result<WaveformMlpFrameContext> {
    let target_frames = windows.iter().try_fold(0usize, |acc, window| {
        acc.checked_add(window.frames()).ok_or_else(|| {
            Error::validation("waveform-overfit local-global target frame count overflows")
        })
    })?;
    let mut coordinates = Vec::with_capacity(target_frames);
    for window in windows {
        let source = window.source().ok_or_else(|| {
            Error::validation(
                "waveform-overfit local-global coordinates require source window coordinates",
            )
        })?;
        let local_frames = window.frames();
        for local_frame in 0..local_frames {
            let source_frame = source.start_frame.checked_add(local_frame).ok_or_else(|| {
                Error::validation("waveform-overfit local-global source frame overflows")
            })?;
            let global_frame = timeline.global_frame(source.item_index, source_frame)?;
            coordinates.push(WaveformFrameCoordinate::new(
                local_frame,
                local_frames,
                global_frame,
                timeline.global_frames,
            )?);
        }
    }
    WaveformMlpFrameContext::new(coordinates)
}
