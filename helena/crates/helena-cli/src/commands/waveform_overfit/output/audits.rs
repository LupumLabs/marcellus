use std::path::Path;

use helena::eval::{SignalPreservation, WaveformQuality};
use helena::{Pcm, Result};
use helena_infer::write_wav;
use helena_train::{WaveformAutoDecoderLatentAudits, WaveformBatch};

use super::{rms_error, stitch_window_pcm};
use crate::commands::shared::path_string;
use crate::reports::{
    SignalPreservationReport, WaveformAutoDecoderAuditReport, WaveformAutoDecoderLatentFitReport,
    WaveformQualityReport,
};

struct AutoDecoderAuditContext<'a> {
    target: &'a Pcm,
    target_wav: &'a Path,
    train_windows: &'a [WaveformBatch],
    out_dir: &'a Path,
}

enum AutoDecoderAuditInput<'a> {
    ZeroLatents(&'a Pcm),
    PermutedLatents(&'a Pcm),
    TrainLatentRefit {
        reconstruction: &'a Pcm,
        fit: WaveformAutoDecoderLatentFitReport,
    },
}

impl AutoDecoderAuditInput<'_> {
    const fn label(&self) -> &'static str {
        match self {
            Self::ZeroLatents(_) => "zero_latents",
            Self::PermutedLatents(_) => "permuted_latents",
            Self::TrainLatentRefit { .. } => "train_latent_refit",
        }
    }

    const fn file_name(&self) -> &'static str {
        match self {
            Self::ZeroLatents(_) => "zero_latents_reconstruction.wav",
            Self::PermutedLatents(_) => "permuted_latents_reconstruction.wav",
            Self::TrainLatentRefit { .. } => "train_latent_refit_reconstruction.wav",
        }
    }

    const fn rendered(&self) -> &Pcm {
        match self {
            Self::ZeroLatents(rendered) | Self::PermutedLatents(rendered) => rendered,
            Self::TrainLatentRefit { reconstruction, .. } => reconstruction,
        }
    }

    fn latent_fit(self) -> Option<WaveformAutoDecoderLatentFitReport> {
        match self {
            Self::ZeroLatents(_) | Self::PermutedLatents(_) => None,
            Self::TrainLatentRefit { fit, .. } => Some(fit),
        }
    }
}

pub(in crate::commands::waveform_overfit) fn auto_decoder_audit_reports(
    target: &Pcm,
    target_wav: &Path,
    train_windows: &[WaveformBatch],
    audits: &WaveformAutoDecoderLatentAudits,
    out_dir: &Path,
) -> Result<Vec<WaveformAutoDecoderAuditReport>> {
    let context = AutoDecoderAuditContext {
        target,
        target_wav,
        train_windows,
        out_dir,
    };
    let mut reports = Vec::new();
    reports.push(context.report(AutoDecoderAuditInput::ZeroLatents(&audits.zero_latents))?);
    if let Some(permuted_latents) = &audits.permuted_latents {
        reports.push(context.report(AutoDecoderAuditInput::PermutedLatents(permuted_latents))?);
    }
    if let Some(train_latent_fit) = &audits.train_latent_fit {
        reports.push(
            context.report(AutoDecoderAuditInput::TrainLatentRefit {
                reconstruction: &train_latent_fit.reconstruction,
                fit: WaveformAutoDecoderLatentFitReport {
                    steps: train_latent_fit.metrics.steps,
                    final_loss: train_latent_fit
                        .metrics
                        .loss_curve
                        .last()
                        .map(|&(_, loss)| loss),
                    loss_samples: train_latent_fit.metrics.loss_samples.clone(),
                },
            })?,
        );
    }
    Ok(reports)
}

impl AutoDecoderAuditContext<'_> {
    fn report(&self, input: AutoDecoderAuditInput<'_>) -> Result<WaveformAutoDecoderAuditReport> {
        let reconstruction = stitch_window_pcm(self.train_windows, input.rendered())?;
        let reconstruction_wav = self.out_dir.join(input.file_name());
        write_wav(&reconstruction, &reconstruction_wav)?;

        let signal = SignalPreservation::measure(self.target, &reconstruction)?;
        let reconstruction_quality = WaveformQuality::measure(&reconstruction)?;
        Ok(WaveformAutoDecoderAuditReport {
            label: input.label().to_owned(),
            target_wav: path_string(self.target_wav),
            reconstruction_wav: path_string(&reconstruction_wav),
            rms_error: rms_error(self.target, &reconstruction)?,
            reconstruction: WaveformQualityReport::from(&reconstruction_quality),
            signal: SignalPreservationReport::from(signal),
            latent_fit: input.latent_fit(),
        })
    }
}
