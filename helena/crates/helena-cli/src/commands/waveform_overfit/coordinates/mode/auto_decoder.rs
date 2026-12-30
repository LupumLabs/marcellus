use std::num::NonZeroUsize;

use crate::commands::WaveformOverfitCoordinateMode;

use super::coordinate_mode_name;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::commands::waveform_overfit) struct WaveformAutoDecoderCoordinatePlan {
    pub(super) mode: WaveformAutoDecoderCoordinateMode,
    pub(super) latent_dim: NonZeroUsize,
    pub(super) global_fourier_bands: usize,
}

impl WaveformAutoDecoderCoordinatePlan {
    pub(in crate::commands::waveform_overfit) const fn mode(
        self,
    ) -> WaveformAutoDecoderCoordinateMode {
        self.mode
    }

    pub(in crate::commands::waveform_overfit) const fn coordinate_mode(
        self,
    ) -> WaveformOverfitCoordinateMode {
        match self.mode {
            WaveformAutoDecoderCoordinateMode::Local => WaveformOverfitCoordinateMode::Local,
            WaveformAutoDecoderCoordinateMode::LocalGlobal => {
                WaveformOverfitCoordinateMode::LocalGlobal
            }
        }
    }

    pub(in crate::commands::waveform_overfit) const fn coordinate_mode_name(self) -> &'static str {
        coordinate_mode_name(self.coordinate_mode())
    }

    pub(in crate::commands::waveform_overfit) const fn global_fourier_bands(self) -> usize {
        self.global_fourier_bands
    }

    pub(in crate::commands::waveform_overfit) const fn latent_dim(self) -> NonZeroUsize {
        self.latent_dim
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::commands::waveform_overfit) enum WaveformAutoDecoderCoordinateMode {
    Local,
    LocalGlobal,
}
