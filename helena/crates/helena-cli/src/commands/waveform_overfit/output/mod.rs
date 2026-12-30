use helena::{Error, Pcm, Result};

mod audits;
mod coverage;
mod export;
mod heldout;
mod stitching;

pub(super) use audits::auto_decoder_audit_reports;
pub(super) use coverage::source_coverage_report;
pub(super) use export::{WaveformOverfitExport, WaveformOverfitExportSpec, export_training_output};
pub(super) use heldout::{heldout_evaluation_reports, heldout_generalization_report};
pub(super) use stitching::stitch_window_pcm;

pub(super) fn rms_error(reference: &Pcm, reconstruction: &Pcm) -> Result<f64> {
    if reference.rate() != reconstruction.rate()
        || reference.layout() != reconstruction.layout()
        || reference.frames() != reconstruction.frames()
    {
        return Err(Error::validation(
            "rms-error waveforms must share sample rate, layout, and frame count",
        ));
    }
    let sum_sq = reference
        .samples()
        .iter()
        .zip(reconstruction.samples())
        .map(|(&a, &b)| {
            let diff = f64::from(a) - f64::from(b);
            diff * diff
        })
        .sum::<f64>();
    Ok((sum_sq / reference.samples().len().max(1) as f64).sqrt())
}
