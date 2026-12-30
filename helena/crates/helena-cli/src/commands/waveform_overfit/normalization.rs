use helena::{Error, Result};
use helena_train::WaveformBatch;

use crate::reports::WaveformOverfitTargetNormalizationReport;

pub(super) struct WaveformTargetNormalization {
    gain: f32,
    report: Option<WaveformOverfitTargetNormalizationReport>,
}

impl WaveformTargetNormalization {
    pub(super) fn new(requested_rms: Option<f32>, target: &WaveformBatch) -> Result<Self> {
        let Some(requested_rms) = requested_rms else {
            return Ok(Self {
                gain: 1.0,
                report: None,
            });
        };
        if !requested_rms.is_finite() || requested_rms <= 0.0 {
            return Err(Error::validation(
                "waveform-overfit --normalize-target-rms must be finite and positive",
            ));
        }
        let training_rms_before = sample_rms(target.samples())?;
        if training_rms_before <= 0.0 {
            return Err(Error::validation(
                "waveform-overfit cannot normalize a silent training target",
            ));
        }
        let gain = f64::from(requested_rms) / training_rms_before;
        if !gain.is_finite() || gain > f64::from(f32::MAX) {
            return Err(Error::validation(
                "waveform-overfit normalization gain is not representable",
            ));
        }
        let gain = gain as f32;
        Ok(Self {
            gain,
            report: Some(WaveformOverfitTargetNormalizationReport {
                mode: "rms".to_owned(),
                requested_rms,
                training_rms_before: training_rms_before as f32,
                gain,
            }),
        })
    }

    pub(super) fn report(&self) -> Option<&WaveformOverfitTargetNormalizationReport> {
        self.report.as_ref()
    }

    pub(super) fn apply_to_batch(&self, batch: WaveformBatch) -> Result<WaveformBatch> {
        if self.report.is_none() {
            return Ok(batch);
        }
        let mut samples = Vec::with_capacity(batch.samples().len());
        for &sample in batch.samples() {
            let scaled = sample * self.gain;
            if !scaled.is_finite() {
                return Err(Error::validation(
                    "waveform-overfit normalized target contains non-finite samples",
                ));
            }
            samples.push(scaled);
        }
        WaveformBatch::new(batch.channels(), samples)
    }
}

fn sample_rms(samples: &[f32]) -> Result<f64> {
    if samples.is_empty() {
        return Err(Error::validation(
            "waveform-overfit cannot measure RMS of an empty target",
        ));
    }
    let sum_sq = samples.iter().try_fold(0.0f64, |acc, &sample| {
        if !sample.is_finite() {
            return Err(Error::validation(
                "waveform-overfit target contains non-finite samples",
            ));
        }
        let sample = f64::from(sample);
        Ok(acc + sample * sample)
    })?;
    Ok((sum_sq / samples.len() as f64).sqrt())
}
