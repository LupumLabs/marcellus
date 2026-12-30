use helena::{Error, Result};

use crate::commands::{WaveformOverfitArgs, WaveformOverfitCoordinateMode};

mod auto_decoder;
mod mlp;

#[cfg(test)]
mod tests;

pub(in crate::commands::waveform_overfit) use auto_decoder::{
    WaveformAutoDecoderCoordinateMode, WaveformAutoDecoderCoordinatePlan,
};
pub(in crate::commands::waveform_overfit) use mlp::{
    WaveformMlpCoordinateMode, WaveformMlpCoordinatePlan,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::commands::waveform_overfit) enum WaveformOverfitModePlan {
    Mlp(WaveformMlpCoordinatePlan),
    AutoDecoder(WaveformAutoDecoderCoordinatePlan),
}

impl WaveformOverfitModePlan {
    pub(in crate::commands::waveform_overfit) fn new(args: &WaveformOverfitArgs) -> Result<Self> {
        let latent_dim = args.auto_decoder_latent_dim;
        if latent_dim.is_none() && args.heldout_latent_fit_steps.is_some() {
            return Err(Error::validation(
                "waveform-overfit --heldout-latent-fit-steps requires --auto-decoder-latent-dim",
            ));
        }
        if latent_dim.is_none() && args.train_latent_fit_steps.is_some() {
            return Err(Error::validation(
                "waveform-overfit --train-latent-fit-steps requires --auto-decoder-latent-dim",
            ));
        }

        match (args.coordinate_mode, latent_dim) {
            (WaveformOverfitCoordinateMode::Global, None) => {
                Ok(Self::Mlp(WaveformMlpCoordinatePlan {
                    mode: WaveformMlpCoordinateMode::Global,
                    global_fourier_bands: 0,
                }))
            }
            (WaveformOverfitCoordinateMode::Global, Some(_)) => Err(Error::validation(
                "waveform-overfit auto-decoder mode requires --coordinate-mode local or local-global",
            )),
            (WaveformOverfitCoordinateMode::Local, None) => Err(Error::validation(
                "waveform-overfit local coordinate mode requires --auto-decoder-latent-dim; \
                 local-only coordinates cannot distinguish windows without per-window latents",
            )),
            (WaveformOverfitCoordinateMode::Local, Some(latent_dim)) => {
                Ok(Self::AutoDecoder(WaveformAutoDecoderCoordinatePlan {
                    mode: WaveformAutoDecoderCoordinateMode::Local,
                    latent_dim,
                    global_fourier_bands: 0,
                }))
            }
            (WaveformOverfitCoordinateMode::LocalGlobal, None) => {
                Ok(Self::Mlp(WaveformMlpCoordinatePlan {
                    mode: WaveformMlpCoordinateMode::LocalGlobal,
                    global_fourier_bands: resolve_local_global_bands(args.global_fourier_bands)?,
                }))
            }
            (WaveformOverfitCoordinateMode::LocalGlobal, Some(latent_dim)) => {
                Ok(Self::AutoDecoder(WaveformAutoDecoderCoordinatePlan {
                    mode: WaveformAutoDecoderCoordinateMode::LocalGlobal,
                    latent_dim,
                    global_fourier_bands: resolve_local_global_bands(args.global_fourier_bands)?,
                }))
            }
        }
    }

    pub(in crate::commands::waveform_overfit) fn coordinate_mode(
        self,
    ) -> WaveformOverfitCoordinateMode {
        match self {
            Self::Mlp(plan) => plan.coordinate_mode(),
            Self::AutoDecoder(plan) => plan.coordinate_mode(),
        }
    }
}

fn resolve_local_global_bands(global_fourier_bands: usize) -> Result<usize> {
    if global_fourier_bands == 0 {
        Err(Error::validation(
            "waveform-overfit local-global coordinate mode requires --global-fourier-bands > 0",
        ))
    } else {
        Ok(global_fourier_bands)
    }
}

pub(super) const fn coordinate_mode_name(mode: WaveformOverfitCoordinateMode) -> &'static str {
    match mode {
        WaveformOverfitCoordinateMode::Global => "global",
        WaveformOverfitCoordinateMode::Local => "local",
        WaveformOverfitCoordinateMode::LocalGlobal => "local_global",
    }
}
