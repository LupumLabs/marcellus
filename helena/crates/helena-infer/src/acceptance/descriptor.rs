use helena::{Error, Pcm, Result};

use super::finite_f64;

/// One finite, non-empty descriptor vector extracted from a decoded waveform.
#[derive(Clone, Debug, PartialEq)]
pub struct DescriptorFrame {
    values: Vec<f64>,
}

impl DescriptorFrame {
    /// Build a descriptor vector.
    pub fn new(values: impl Into<Vec<f64>>) -> Result<Self> {
        let values = values.into();
        if values.is_empty() {
            return Err(Error::validation(
                "waveform descriptor needs at least one value",
            ));
        }
        for (index, value) in values.iter().enumerate() {
            if !value.is_finite() {
                return Err(Error::validation(format!(
                    "waveform descriptor value {index} must be finite"
                )));
            }
        }
        Ok(Self { values })
    }

    /// Descriptor width.
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether the descriptor has no values. Always false for constructed frames.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// Descriptor values.
    pub fn values(&self) -> &[f64] {
        &self.values
    }

    pub(super) fn into_values(self) -> Vec<f64> {
        self.values
    }
}

/// Extracts a descriptor vector from one decoded waveform chunk.
pub trait WaveformDescriptor {
    /// Describe `pcm` as one finite descriptor frame.
    fn describe(&self, pcm: &Pcm) -> Result<DescriptorFrame>;
}

/// Dependency-free waveform descriptor for early acceptance runs.
///
/// The vector is `[rms, mean_abs, peak_abs, dc_offset, crest_factor]`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WaveformSummaryDescriptor;

impl WaveformDescriptor for WaveformSummaryDescriptor {
    fn describe(&self, pcm: &Pcm) -> Result<DescriptorFrame> {
        if pcm.frames() == 0 {
            return Err(Error::validation(
                "waveform descriptor needs at least one audio frame",
            ));
        }
        let samples = pcm.samples();
        let mut sum = 0.0f64;
        let mut sum_abs = 0.0f64;
        let mut sum_sq = 0.0f64;
        let mut peak = 0.0f64;
        // Finiteness is the `Pcm` invariant, so no per-sample NaN scan is needed.
        for sample in samples {
            let value = *sample as f64;
            let abs = value.abs();
            sum += value;
            sum_abs += abs;
            sum_sq += value * value;
            peak = peak.max(abs);
        }
        let count = samples.len() as f64;
        let rms = finite_f64((sum_sq / count).sqrt(), "waveform descriptor RMS")?;
        let mean_abs = finite_f64(sum_abs / count, "waveform descriptor mean abs")?;
        let dc_offset = finite_f64(sum / count, "waveform descriptor DC offset")?;
        let crest_factor = if rms > 0.0 {
            finite_f64(peak / rms, "waveform descriptor crest factor")?
        } else {
            0.0
        };
        DescriptorFrame::new([rms, mean_abs, peak, dc_offset, crest_factor])
    }
}
