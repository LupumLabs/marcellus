use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::{
    HAAR_BANDS, HAAR_DECIMATION, HaarBand, HaarBands, HaarFilterbank, HaarNormalization,
    HaarNormalizationFingerprint, HaarNormalizationFitter,
};
use helena_model::{
    BandSignalSet, HaarDetailProbeConfig, HighBand, HighMidBand, LowBand, LowMidBand,
    OwnedBandTensor,
};

use crate::trainer::{PoolMetrics, TrainingBatchSource};

/// One signed residual waveform rendered from the frozen accepted carrier.
#[derive(Clone, Debug)]
pub struct HaarDetailResidualBatch {
    channels: u16,
    interleaved: Vec<f32>,
    source: Option<TrainingBatchSource>,
}

impl HaarDetailResidualBatch {
    /// Validate a non-empty, finite, 16-sample-aligned residual window.
    pub fn new(channels: u16, interleaved: Vec<f32>) -> Result<Self> {
        if channels == 0
            || interleaved.is_empty()
            || !interleaved.len().is_multiple_of(usize::from(channels))
        {
            return Err(Error::validation(
                "a Haar detail residual needs positive channels and non-empty whole frames",
            ));
        }
        let samples = interleaved.len() / usize::from(channels);
        if !samples.is_multiple_of(HaarDetailProbeConfig::default().block_samples()) {
            return Err(Error::validation(format!(
                "Haar detail residual length {samples} must be a multiple of {} samples",
                HaarDetailProbeConfig::default().block_samples()
            )));
        }
        if let Some(index) = interleaved.iter().position(|value| !value.is_finite()) {
            return Err(Error::validation(format!(
                "Haar detail residual contains a non-finite sample at index {index}"
            )));
        }
        Ok(Self {
            channels,
            interleaved,
            source: None,
        })
    }

    /// Attach stable source coordinates for training observability.
    pub fn with_source(mut self, source: TrainingBatchSource) -> Self {
        self.source = Some(source);
        self
    }

    /// Waveform channels.
    pub const fn channels(&self) -> u16 {
        self.channels
    }

    /// Samples per channel.
    pub fn samples_per_channel(&self) -> usize {
        self.interleaved.len() / usize::from(self.channels)
    }

    /// Signed interleaved residual samples.
    pub fn interleaved(&self) -> &[f32] {
        &self.interleaved
    }

    fn channel(&self, channel: usize) -> Vec<f32> {
        let channels = usize::from(self.channels);
        self.interleaved[channel..]
            .iter()
            .step_by(channels)
            .copied()
            .collect()
    }
}

/// Training-only corpus after normalization has been fitted and frozen.
pub struct HaarDetailTrainingCorpus {
    normalization: HaarNormalization,
    batches: Vec<HaarDetailProbeBatch>,
}

impl HaarDetailTrainingCorpus {
    /// Consume raw training residuals, fit normalization, and freeze batches.
    pub fn fit(residuals: Vec<HaarDetailResidualBatch>) -> Result<Self> {
        if residuals.is_empty() {
            return Err(Error::validation(
                "a Haar detail training corpus needs at least one residual window",
            ));
        }
        let mut analyzed = Vec::with_capacity(residuals.len());
        let mut total_frames = 0usize;
        for residual in residuals {
            let mut channels = Vec::with_capacity(usize::from(residual.channels));
            for channel in 0..usize::from(residual.channels) {
                let bands = HaarFilterbank::analyze(&residual.channel(channel));
                total_frames = total_frames.checked_add(bands.frames()).ok_or_else(|| {
                    Error::validation("Haar detail normalization frame count overflows usize")
                })?;
                channels.push(bands);
            }
            analyzed.push((residual, channels));
        }
        let mut fitter = HaarNormalizationFitter::new(total_frames).map_err(|error| {
            Error::validation(format!("Haar detail normalization setup failed: {error}"))
        })?;
        for (_, channels) in &analyzed {
            for bands in channels {
                fitter.push(bands).map_err(|error| {
                    Error::validation(format!("Haar detail normalization fit failed: {error}"))
                })?;
            }
        }
        let normalization = fitter.finish().map_err(|error| {
            Error::validation(format!(
                "Haar detail normalization finalization failed: {error}"
            ))
        })?;
        let batches = analyzed
            .into_iter()
            .map(|(residual, channels)| {
                HaarDetailProbeBatch::from_analyzed(residual, channels, &normalization)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Self {
            normalization,
            batches,
        })
    }

    /// Immutable fitted normalization artifact.
    pub const fn normalization(&self) -> &HaarNormalization {
        &self.normalization
    }

    /// Normalized training batches.
    pub fn batches(&self) -> &[HaarDetailProbeBatch] {
        &self.batches
    }
}

/// One normalized four-band training example.
#[derive(Clone, Debug)]
pub struct HaarDetailProbeBatch {
    channels: usize,
    original_len: usize,
    normalization: HaarNormalizationFingerprint,
    bands: [Vec<f32>; HAAR_BANDS],
    source: Option<TrainingBatchSource>,
}

impl HaarDetailProbeBatch {
    /// Analyze and normalize one residual with an existing fitted artifact.
    pub fn from_residual(
        residual: HaarDetailResidualBatch,
        normalization: &HaarNormalization,
    ) -> Result<Self> {
        let channels = (0..usize::from(residual.channels))
            .map(|channel| HaarFilterbank::analyze(&residual.channel(channel)))
            .collect();
        Self::from_analyzed(residual, channels, normalization)
    }

    fn from_analyzed(
        residual: HaarDetailResidualBatch,
        channels: Vec<HaarBands>,
        normalization: &HaarNormalization,
    ) -> Result<Self> {
        if channels.len() != usize::from(residual.channels) {
            return Err(Error::shape(
                vec![usize::from(residual.channels)],
                vec![channels.len()],
            ));
        }
        let original_len = residual.samples_per_channel();
        let frames = original_len / HAAR_DECIMATION;
        let mut values =
            std::array::from_fn(|_| Vec::with_capacity(usize::from(residual.channels) * frames));
        for channel in channels {
            if channel.original_len() != original_len || channel.frames() != frames {
                return Err(Error::shape(
                    vec![original_len, frames],
                    vec![channel.original_len(), channel.frames()],
                ));
            }
            let normalized = normalization.normalize(&channel).map_err(|error| {
                Error::validation(format!("Haar detail batch normalization failed: {error}"))
            })?;
            for band in [
                HaarBand::Low,
                HaarBand::LowMid,
                HaarBand::HighMid,
                HaarBand::High,
            ] {
                values[band.index()].extend_from_slice(normalized.band(band));
            }
        }
        Ok(Self {
            channels: usize::from(residual.channels),
            original_len,
            normalization: normalization.fingerprint(),
            bands: values,
            source: residual.source,
        })
    }

    /// Waveform channels, represented as independent model batch lanes.
    pub const fn channels(&self) -> usize {
        self.channels
    }

    /// Exact waveform samples per channel.
    pub const fn original_len(&self) -> usize {
        self.original_len
    }

    /// Shared normalization identity.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Quarter-rate frames in every band.
    pub const fn frames(&self) -> usize {
        self.original_len / HAAR_DECIMATION
    }

    pub(super) fn tensors(&self, device: &Device) -> Result<BandSignalSet> {
        let shape = [self.channels, 1, self.frames()];
        BandSignalSet::new(
            self.original_len,
            self.normalization,
            OwnedBandTensor::<LowBand>::new(Tensor::from_data(
                TensorData::new(self.bands[0].clone(), shape),
                device,
            )),
            OwnedBandTensor::<LowMidBand>::new(Tensor::from_data(
                TensorData::new(self.bands[1].clone(), shape),
                device,
            )),
            OwnedBandTensor::<HighMidBand>::new(Tensor::from_data(
                TensorData::new(self.bands[2].clone(), shape),
                device,
            )),
            OwnedBandTensor::<HighBand>::new(Tensor::from_data(
                TensorData::new(self.bands[3].clone(), shape),
                device,
            )),
        )
    }
}

impl PoolMetrics for HaarDetailProbeBatch {
    fn batch_source(&self) -> Option<TrainingBatchSource> {
        self.source
    }
}
