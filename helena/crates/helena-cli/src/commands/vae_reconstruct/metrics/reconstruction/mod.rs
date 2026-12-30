use helena::eval::SignalPreservation;
use helena::{Error, Pcm, Result};

use crate::reports::SpectralReport;

use super::spectral::spectral_metrics;

pub(in crate::commands::vae_reconstruct) struct ReconstructionMetrics {
    pub(in crate::commands::vae_reconstruct) rms_error: f64,
    pub(in crate::commands::vae_reconstruct) rms_original: f64,
    pub(in crate::commands::vae_reconstruct) rms_reconstruction: f64,
    pub(in crate::commands::vae_reconstruct) rms_error_to_original_ratio: Option<f64>,
    pub(in crate::commands::vae_reconstruct) rms_reconstruction_to_original_ratio: Option<f64>,
    pub(in crate::commands::vae_reconstruct) signal: SignalPreservation,
    pub(in crate::commands::vae_reconstruct) spectral: Option<SpectralReport>,
}

pub(in crate::commands::vae_reconstruct) fn reconstruction_metrics(
    original: &Pcm,
    reconstruction: &Pcm,
) -> Result<ReconstructionMetrics> {
    if original.rate() != reconstruction.rate()
        || original.channels() != reconstruction.channels()
        || original.frames() != reconstruction.frames()
    {
        return Err(Error::validation(
            "VAE reconstruction must preserve sample rate, channels, and frame count",
        ));
    }
    let mut error_sq = 0.0f64;
    let mut original_sq = 0.0f64;
    let mut reconstruction_sq = 0.0f64;
    for (&original, &reconstruction) in original.samples().iter().zip(reconstruction.samples()) {
        let original = f64::from(original);
        let reconstruction = f64::from(reconstruction);
        let error = original - reconstruction;
        error_sq += error * error;
        original_sq += original * original;
        reconstruction_sq += reconstruction * reconstruction;
    }
    let samples = original.samples().len() as f64;
    let signal = SignalPreservation::measure(original, reconstruction)?;
    let spectral = spectral_metrics(original, reconstruction)?;
    let rms_error = (error_sq / samples).sqrt();
    let rms_original = (original_sq / samples).sqrt();
    let rms_reconstruction = (reconstruction_sq / samples).sqrt();
    Ok(ReconstructionMetrics {
        rms_error,
        rms_original,
        rms_reconstruction,
        rms_error_to_original_ratio: finite_ratio(rms_error, rms_original),
        rms_reconstruction_to_original_ratio: finite_ratio(rms_reconstruction, rms_original),
        signal,
        spectral,
    })
}

pub(in crate::commands::vae_reconstruct) fn finite_ratio(
    numerator: f64,
    denominator: f64,
) -> Option<f64> {
    (denominator > 0.0).then_some(numerator / denominator)
}

#[cfg(test)]
mod tests;
