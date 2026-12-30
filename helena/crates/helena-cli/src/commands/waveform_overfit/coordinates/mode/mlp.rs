use crate::commands::WaveformOverfitCoordinateMode;

use super::coordinate_mode_name;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::commands::waveform_overfit) struct WaveformMlpCoordinatePlan {
    pub(super) mode: WaveformMlpCoordinateMode,
    pub(super) global_fourier_bands: usize,
}

impl WaveformMlpCoordinatePlan {
    pub(in crate::commands::waveform_overfit) const fn mode(self) -> WaveformMlpCoordinateMode {
        self.mode
    }

    pub(in crate::commands::waveform_overfit) const fn coordinate_mode(
        self,
    ) -> WaveformOverfitCoordinateMode {
        match self.mode {
            WaveformMlpCoordinateMode::Global => WaveformOverfitCoordinateMode::Global,
            WaveformMlpCoordinateMode::LocalGlobal => WaveformOverfitCoordinateMode::LocalGlobal,
        }
    }

    pub(in crate::commands::waveform_overfit) const fn coordinate_mode_name(self) -> &'static str {
        coordinate_mode_name(self.coordinate_mode())
    }

    pub(in crate::commands::waveform_overfit) const fn global_fourier_bands(self) -> usize {
        self.global_fourier_bands
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::commands::waveform_overfit) enum WaveformMlpCoordinateMode {
    Global,
    LocalGlobal,
}
