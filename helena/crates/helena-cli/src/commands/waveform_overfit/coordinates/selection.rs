use std::num::NonZeroUsize;

use helena::{Error, Result};

use crate::commands::WaveformOverfitCoordinateMode;

pub(in crate::commands::waveform_overfit) fn waveform_overfit_window_limit(
    max_windows: Option<NonZeroUsize>,
    heldout_windows: Option<NonZeroUsize>,
    coordinate_mode: WaveformOverfitCoordinateMode,
) -> Result<Option<NonZeroUsize>> {
    match (max_windows, heldout_windows) {
        (None, Some(_)) => Err(Error::validation(
            "waveform-overfit --heldout-windows requires --max-windows to define the training split",
        )),
        (Some(_), Some(_)) if coordinate_mode == WaveformOverfitCoordinateMode::Global => {
            Err(Error::validation(
                "waveform-overfit held-out evaluation requires --coordinate-mode local or \
                 local-global",
            ))
        }
        (Some(train), Some(heldout)) => train
            .get()
            .checked_add(heldout.get())
            .and_then(NonZeroUsize::new)
            .map(Some)
            .ok_or_else(|| Error::validation("waveform-overfit window selection overflows usize")),
        (limit, None) => Ok(limit),
    }
}

pub(in crate::commands::waveform_overfit) struct WaveformOverfitWindowSplit {
    pub(in crate::commands::waveform_overfit) train_windows: usize,
    pub(in crate::commands::waveform_overfit) heldout_windows: usize,
}

impl WaveformOverfitWindowSplit {
    pub(in crate::commands::waveform_overfit) fn new(
        total_windows: usize,
        max_windows: Option<NonZeroUsize>,
        heldout_windows: Option<NonZeroUsize>,
    ) -> Result<Self> {
        let train_windows = max_windows
            .map(|limit| limit.get().min(total_windows))
            .unwrap_or(total_windows);
        if train_windows == 0 {
            return Err(Error::validation(
                "waveform-overfit needs at least one training window",
            ));
        }
        let requested_heldout = heldout_windows.map(NonZeroUsize::get).unwrap_or(0);
        let actual_heldout = total_windows
            .saturating_sub(train_windows)
            .min(requested_heldout);
        if requested_heldout > 0 && actual_heldout == 0 {
            return Err(Error::validation(
                "waveform-overfit selected no held-out windows after the training split",
            ));
        }
        Ok(Self {
            train_windows,
            heldout_windows: actual_heldout,
        })
    }
}
