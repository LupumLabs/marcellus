use std::num::NonZeroUsize;

use helena::{Error, Result};
use helena_train::WaveformBatch;

use super::super::coordinates::WaveformOverfitWindowSplit;

pub(super) struct SelectedWaveformWindows {
    windows: Vec<WaveformBatch>,
    split: WaveformOverfitWindowSplit,
}

impl SelectedWaveformWindows {
    pub(super) fn new(
        windows: Vec<WaveformBatch>,
        max_windows: Option<NonZeroUsize>,
        heldout_windows: Option<NonZeroUsize>,
    ) -> Result<Self> {
        if windows.is_empty() {
            return Err(Error::validation(
                "waveform-overfit assembled no waveform windows; increase \
                 target_audio.segmentation.window_seconds coverage or provide longer audio",
            ));
        }
        let split = WaveformOverfitWindowSplit::new(windows.len(), max_windows, heldout_windows)?;
        Ok(Self { windows, split })
    }

    pub(super) fn train(&self) -> &[WaveformBatch] {
        &self.windows[..self.split.train_windows]
    }

    pub(super) fn heldout(&self) -> &[WaveformBatch] {
        let start = self.split.train_windows;
        &self.windows[start..start + self.split.heldout_windows]
    }

    pub(super) fn selected(&self) -> &[WaveformBatch] {
        &self.windows[..self.split.train_windows + self.split.heldout_windows]
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use super::SelectedWaveformWindows;

    fn batch() -> helena_train::WaveformBatch {
        helena_train::WaveformBatch::new(1, vec![0.0]).unwrap()
    }

    #[test]
    fn selected_windows_reject_empty_input() {
        assert!(SelectedWaveformWindows::new(Vec::new(), None, None).is_err());
    }

    #[test]
    fn selected_windows_own_train_and_heldout_slices() {
        let windows = SelectedWaveformWindows::new(
            vec![batch(), batch(), batch()],
            NonZeroUsize::new(2),
            NonZeroUsize::new(1),
        )
        .unwrap();

        assert_eq!(windows.train().len(), 2);
        assert_eq!(windows.heldout().len(), 1);
        assert_eq!(windows.selected().len(), 3);
    }
}
