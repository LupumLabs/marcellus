use std::collections::BTreeMap;

use helena::{Error, Result};
use helena_train::WaveformBatch;

use crate::reports::{WaveformOverfitSourceCoverageReport, WaveformOverfitSourceSpanReport};

pub(in crate::commands::waveform_overfit) fn source_coverage_report(
    windows: &[WaveformBatch],
) -> Result<WaveformOverfitSourceCoverageReport> {
    let mut spans = BTreeMap::<usize, SourceCoverageSpan>::new();
    let mut concatenated_frames = 0usize;
    for window in windows {
        concatenated_frames = concatenated_frames
            .checked_add(window.frames())
            .ok_or_else(|| {
                Error::validation("waveform-overfit source coverage frame count overflows")
            })?;
        let source = window.source().ok_or_else(|| {
            Error::validation("waveform-overfit source coverage requires source window coordinates")
        })?;
        let end_frame = source
            .start_frame
            .checked_add(window.frames())
            .ok_or_else(|| Error::validation("waveform-overfit source coverage overflows"))?;
        if let Some(span) = spans.get_mut(&source.item_index) {
            span.add(source.window_index, source.start_frame, end_frame)?;
        } else {
            spans.insert(
                source.item_index,
                SourceCoverageSpan::new(
                    source.item_index,
                    source.window_index,
                    source.start_frame,
                    end_frame,
                ),
            );
        }
    }

    let mut stitched_frames = 0usize;
    let mut reports = Vec::with_capacity(spans.len());
    for span in spans.into_values() {
        stitched_frames = stitched_frames
            .checked_add(span.frames())
            .ok_or_else(|| Error::validation("waveform-overfit source coverage overflows"))?;
        reports.push(span.into_report());
    }
    Ok(WaveformOverfitSourceCoverageReport {
        windows: windows.len(),
        concatenated_frames,
        stitched_frames,
        spans: reports,
    })
}

struct SourceCoverageSpan {
    item_index: usize,
    windows: usize,
    first_window_index: usize,
    last_window_index: usize,
    start_frame: usize,
    end_frame_exclusive: usize,
}

impl SourceCoverageSpan {
    fn new(
        item_index: usize,
        window_index: usize,
        start_frame: usize,
        end_frame_exclusive: usize,
    ) -> Self {
        Self {
            item_index,
            windows: 1,
            first_window_index: window_index,
            last_window_index: window_index,
            start_frame,
            end_frame_exclusive,
        }
    }

    fn add(
        &mut self,
        window_index: usize,
        start_frame: usize,
        end_frame_exclusive: usize,
    ) -> Result<()> {
        self.windows = self
            .windows
            .checked_add(1)
            .ok_or_else(|| Error::validation("waveform-overfit source window count overflows"))?;
        self.first_window_index = self.first_window_index.min(window_index);
        self.last_window_index = self.last_window_index.max(window_index);
        self.start_frame = self.start_frame.min(start_frame);
        self.end_frame_exclusive = self.end_frame_exclusive.max(end_frame_exclusive);
        Ok(())
    }

    fn frames(&self) -> usize {
        self.end_frame_exclusive - self.start_frame
    }

    fn into_report(self) -> WaveformOverfitSourceSpanReport {
        WaveformOverfitSourceSpanReport {
            item_index: self.item_index,
            windows: self.windows,
            first_window_index: self.first_window_index,
            last_window_index: self.last_window_index,
            start_frame: self.start_frame,
            end_frame_exclusive: self.end_frame_exclusive,
            frames: self.frames(),
        }
    }
}
