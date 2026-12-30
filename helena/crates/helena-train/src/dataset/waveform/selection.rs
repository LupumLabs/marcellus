use std::num::NonZeroUsize;

use helena::{Error, Result};

/// Window selection policy for self-supervised VAE waveform batches.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WaveformBatchSelection {
    /// Emit every valid window in manifest order.
    All,
    /// Emit at most this many windows, spread deterministically over items.
    Bounded(NonZeroUsize),
}

impl WaveformBatchSelection {
    /// Convert a CLI cap into the corresponding selection policy.
    pub fn from_max_windows(max_windows: Option<NonZeroUsize>) -> Self {
        match max_windows {
            Some(limit) => Self::Bounded(limit),
            None => Self::All,
        }
    }
}

/// Half-open source-frame interval eligible for waveform window materialization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WaveformFrameRange {
    start_frame: usize,
    end_frame: usize,
}

impl WaveformFrameRange {
    /// Create a non-empty `[start_frame, end_frame)` interval.
    pub fn new(start_frame: usize, end_frame: usize) -> Result<Self> {
        if start_frame >= end_frame {
            return Err(Error::validation(format!(
                "waveform frame range start {start_frame} must precede end {end_frame}"
            )));
        }
        Ok(Self {
            start_frame,
            end_frame,
        })
    }

    /// Inclusive source-frame start.
    pub const fn start_frame(self) -> usize {
        self.start_frame
    }

    /// Exclusive source-frame end.
    pub const fn end_frame(self) -> usize {
        self.end_frame
    }

    pub(super) fn contains(self, start_frame: usize, end_frame: usize) -> bool {
        self.start_frame <= start_frame && end_frame <= self.end_frame
    }
}

/// Validated per-item frame regions used to select sample-disjoint windows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WaveformFrameRegions {
    by_item: Vec<Vec<WaveformFrameRange>>,
}

impl WaveformFrameRegions {
    /// Require ordered, disjoint eligible regions for every source item.
    pub fn new(by_item: Vec<Vec<WaveformFrameRange>>) -> Result<Self> {
        if by_item.is_empty() {
            return Err(Error::validation(
                "waveform frame regions need at least one source item",
            ));
        }
        for (item_index, ranges) in by_item.iter().enumerate() {
            if ranges.is_empty() {
                return Err(Error::validation(format!(
                    "waveform frame regions need at least one range for item {item_index}"
                )));
            }
            for pair in ranges.windows(2) {
                if pair[0].end_frame > pair[1].start_frame {
                    return Err(Error::validation(format!(
                        "waveform frame ranges overlap or are out of order for item {item_index}"
                    )));
                }
            }
        }
        Ok(Self { by_item })
    }

    /// Number of source items described by the region set.
    pub fn item_count(&self) -> usize {
        self.by_item.len()
    }

    /// Ordered eligible regions for one source item.
    pub fn ranges_for_item(&self, item_index: usize) -> Option<&[WaveformFrameRange]> {
        self.by_item.get(item_index).map(Vec::as_slice)
    }
}

pub(super) fn select_waveform_window_order(
    window_counts: &[usize],
    limit: NonZeroUsize,
) -> Vec<(usize, usize)> {
    let total = window_counts.iter().sum::<usize>();
    let capacity = total.min(limit.get());
    let mut selected = Vec::with_capacity(capacity);
    let mut window_index = 0usize;
    while selected.len() < capacity {
        let mut advanced = false;
        for (item_index, &windows) in window_counts.iter().enumerate() {
            if window_index < windows {
                selected.push((item_index, window_index));
                advanced = true;
                if selected.len() == capacity {
                    break;
                }
            }
        }
        if !advanced {
            break;
        }
        window_index += 1;
    }
    selected
}

pub(super) fn select_eligible_waveform_window_order(
    eligible_by_item: &[Vec<Vec<usize>>],
    limit: NonZeroUsize,
) -> Vec<(usize, usize)> {
    let total = eligible_by_item
        .iter()
        .flatten()
        .map(Vec::len)
        .sum::<usize>();
    let capacity = total.min(limit.get());
    let mut selected = Vec::with_capacity(capacity);
    let mut region_cursor = vec![0usize; eligible_by_item.len()];
    let mut region_offsets = eligible_by_item
        .iter()
        .map(|regions| vec![0usize; regions.len()])
        .collect::<Vec<_>>();
    while selected.len() < capacity {
        let mut advanced = false;
        for (item_index, regions) in eligible_by_item.iter().enumerate() {
            for _ in 0..regions.len() {
                let region_index = region_cursor[item_index] % regions.len();
                region_cursor[item_index] += 1;
                let offset = &mut region_offsets[item_index][region_index];
                if let Some(&window_index) = regions[region_index].get(*offset) {
                    *offset += 1;
                    selected.push((item_index, window_index));
                    advanced = true;
                    break;
                }
            }
            if selected.len() == capacity {
                break;
            }
        }
        if !advanced {
            break;
        }
    }
    selected
}
