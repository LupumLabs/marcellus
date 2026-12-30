use std::fs;
use std::path::Path;

use helena::{Error, Pcm, Result};
use helena_infer::{VaeDecodeAttribution, write_wav};

use crate::commands::shared::path_string;
use crate::reports::VaeReconstructPairReport;

use super::metrics::{decoder_attribution_report, reconstruction_metrics};

pub(super) fn export_reconstruction_pairs(
    out_dir: &Path,
    originals: &[Pcm],
    reconstructions: &[Pcm],
    attributions: &[VaeDecodeAttribution],
) -> Result<Vec<VaeReconstructPairReport>> {
    if originals.len() != reconstructions.len() || originals.len() != attributions.len() {
        return Err(Error::validation(format!(
            "VAE reconstruction export has {} original(s), {} reconstruction(s), and {} attribution(s)",
            originals.len(),
            reconstructions.len(),
            attributions.len()
        )));
    }

    fs::create_dir_all(out_dir)?;
    let mut pairs = Vec::with_capacity(originals.len());
    for (index, ((original, reconstruction), attribution)) in originals
        .iter()
        .zip(reconstructions)
        .zip(attributions)
        .enumerate()
    {
        let original_wav = out_dir.join(format!("original-{index:06}.wav"));
        let reconstruction_wav = out_dir.join(format!("reconstruction-{index:06}.wav"));
        write_wav(original, &original_wav)?;
        write_wav(reconstruction, &reconstruction_wav)?;
        let metrics = reconstruction_metrics(original, reconstruction)?;
        pairs.push(VaeReconstructPairReport {
            index,
            frames: original.frames(),
            duration_seconds: original.frames() as f64 / f64::from(original.rate().get()),
            original_wav: path_string(&original_wav),
            reconstruction_wav: path_string(&reconstruction_wav),
            rms_error: metrics.rms_error,
            rms_original: metrics.rms_original,
            rms_reconstruction: metrics.rms_reconstruction,
            rms_error_to_original_ratio: metrics.rms_error_to_original_ratio,
            rms_reconstruction_to_original_ratio: metrics.rms_reconstruction_to_original_ratio,
            signal: metrics.signal.into(),
            spectral: metrics.spectral,
            decoder_attribution: decoder_attribution_report(attribution)?,
        });
    }
    Ok(pairs)
}
