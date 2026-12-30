//! Four-band perfect-reconstruction Haar wavelet packet.
//!
//! [`HaarFilterbank`] transforms each aligned group of four samples from one
//! channel into four
//! orthonormal subband coefficients ordered by increasing Walsh sequency. It is a
//! two-level Haar wavelet packet with critical decimation: every frame consumes
//! four waveform samples and emits one coefficient per band. Applying the same
//! transform to a frame reconstructs its samples.
//!
//! [`HaarAnalyzer`] is the chunked analysis boundary. It retains at most three
//! samples between calls and emits complete [`HaarFrame`] values immediately.
//! [`HaarAnalyzer::finish`] consumes the analyzer and zero-pads at most one final
//! frame, so use after flush is not representable. Chunk boundaries cannot change
//! frame alignment or coefficients.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fmt;

use crate::error::{DspError, Result};

/// Number of subbands in the Haar packet.
pub const HAAR_BANDS: usize = 4;

/// Input samples represented by one frame of subband coefficients.
pub const HAAR_DECIMATION: usize = 4;

/// Maximum input lookahead before a complete frame can be emitted.
pub const HAAR_ANALYSIS_DELAY: usize = HAAR_DECIMATION - 1;

const SCALE: f32 = 0.5;
const NORMALIZATION_FINGERPRINT_SCHEMA: &[u8] = b"helena-haar-normalization-v1";
const MIN_NORMALIZATION_SCALE: f64 = 1e-12;

/// Maximum coefficient frames a normalization fit may observe.
pub const MAX_HAAR_NORMALIZATION_FRAMES: usize = 1 << 24;

/// A subband in increasing Walsh-sequency order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[non_exhaustive]
pub enum HaarBand {
    /// Block average, the lowest-sequency component.
    Low,
    /// One sign transition per four-sample block.
    LowMid,
    /// Two sign transitions per four-sample block.
    HighMid,
    /// Alternating signs, the highest-sequency component.
    High,
}

impl HaarBand {
    /// Zero-based coefficient index in a [`HaarFrame`].
    pub const fn index(self) -> usize {
        match self {
            Self::Low => 0,
            Self::LowMid => 1,
            Self::HighMid => 2,
            Self::High => 3,
        }
    }
}

/// One critically sampled frame with one coefficient per band.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HaarFrame {
    coefficients: [f32; HAAR_BANDS],
}

impl HaarFrame {
    /// Build a frame from coefficients in [`HaarBand`] order.
    pub const fn new(coefficients: [f32; HAAR_BANDS]) -> Self {
        Self { coefficients }
    }

    /// The coefficient owned by `band`.
    pub const fn coefficient(self, band: HaarBand) -> f32 {
        self.coefficients[band.index()]
    }

    /// Coefficients in [`HaarBand`] order.
    pub const fn coefficients(self) -> [f32; HAAR_BANDS] {
        self.coefficients
    }
}

/// Band-major coefficients paired with the exact waveform length they represent.
///
/// Construction validates that every band contains `ceil(original_len / 4)`
/// frames. The final frame represents zero padding when `original_len` is not a
/// multiple of four; synthesis truncates that padding.
#[derive(Clone, Debug, PartialEq)]
pub struct HaarBands {
    original_len: usize,
    bands: [Vec<f32>; HAAR_BANDS],
}

impl HaarBands {
    /// Validate band-major coefficients for an original waveform length.
    ///
    /// # Errors
    /// Returns [`DspError::SubbandLengthMismatch`] for the first band whose frame
    /// count differs from `ceil(original_len / 4)`.
    pub fn new(original_len: usize, bands: [Vec<f32>; HAAR_BANDS]) -> Result<Self> {
        let expected = original_len.div_ceil(HAAR_DECIMATION);
        for (band, values) in bands.iter().enumerate() {
            if values.len() != expected {
                return Err(DspError::SubbandLengthMismatch {
                    band,
                    expected,
                    actual: values.len(),
                });
            }
        }
        Ok(Self {
            original_len,
            bands,
        })
    }

    /// Number of waveform samples represented, excluding final zero padding.
    pub const fn original_len(&self) -> usize {
        self.original_len
    }

    /// Number of critically sampled frames in every band.
    pub fn frames(&self) -> usize {
        self.bands[0].len()
    }

    /// Coefficient sequence owned by `band`.
    pub fn band(&self, band: HaarBand) -> &[f32] {
        &self.bands[band.index()]
    }

    /// Consume the value and return its band-major coefficient buffers.
    pub fn into_bands(self) -> [Vec<f32>; HAAR_BANDS] {
        self.bands
    }

    fn frame(&self, index: usize) -> HaarFrame {
        HaarFrame::new([
            self.bands[0][index],
            self.bands[1][index],
            self.bands[2][index],
            self.bands[3][index],
        ])
    }
}

/// Fitted location and scale for one Haar band.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(
    try_from = "HaarBandNormalizationWire",
    into = "HaarBandNormalizationWire"
)]
pub struct HaarBandNormalization {
    mean: f64,
    scale: f64,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarBandNormalizationWire {
    mean_bits: u64,
    scale_bits: u64,
}

impl HaarBandNormalization {
    fn new(mean: f64, scale: f64) -> Result<Self> {
        if !mean.is_finite() {
            return Err(DspError::validation(
                "Haar normalization mean must be finite",
            ));
        }
        if !scale.is_finite() || scale < MIN_NORMALIZATION_SCALE {
            return Err(DspError::validation(format!(
                "Haar normalization scale must be finite and >= {MIN_NORMALIZATION_SCALE}"
            )));
        }
        let mean = if mean == 0.0 { 0.0 } else { mean };
        Ok(Self { mean, scale })
    }

    /// Fitted arithmetic mean.
    pub const fn mean(self) -> f64 {
        self.mean
    }

    /// Fitted population standard deviation.
    pub const fn scale(self) -> f64 {
        self.scale
    }
}

impl TryFrom<HaarBandNormalizationWire> for HaarBandNormalization {
    type Error = DspError;

    fn try_from(value: HaarBandNormalizationWire) -> Result<Self> {
        Self::new(
            f64::from_bits(value.mean_bits),
            f64::from_bits(value.scale_bits),
        )
    }
}

impl From<HaarBandNormalization> for HaarBandNormalizationWire {
    fn from(value: HaarBandNormalization) -> Self {
        Self {
            mean_bits: value.mean.to_bits(),
            scale_bits: value.scale.to_bits(),
        }
    }
}

/// Stable identity of exact fitted Haar normalization statistics.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HaarNormalizationFingerprint([u8; 32]);

impl fmt::Display for HaarNormalizationFingerprint {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("sha256:")?;
        for byte in self.0 {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// Immutable per-band normalization fitted only from a training split.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "HaarNormalizationWire")]
pub struct HaarNormalization {
    observations: u64,
    bands: [HaarBandNormalization; HAAR_BANDS],
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarNormalizationWire {
    observations: u64,
    bands: [HaarBandNormalization; HAAR_BANDS],
}

impl HaarNormalization {
    fn new(observations: u64, bands: [HaarBandNormalization; HAAR_BANDS]) -> Result<Self> {
        if observations < 2 {
            return Err(DspError::validation(
                "Haar normalization requires at least two coefficient frames",
            ));
        }
        Ok(Self {
            observations,
            bands,
        })
    }

    /// Coefficient frames used to fit every band.
    pub const fn observations(&self) -> u64 {
        self.observations
    }

    /// Statistics owned by `band`.
    pub const fn band(&self, band: HaarBand) -> HaarBandNormalization {
        self.bands[band.index()]
    }

    /// Stable SHA-256 identity of the fit count and exact floating-point values.
    pub fn fingerprint(&self) -> HaarNormalizationFingerprint {
        let mut digest = Sha256::new();
        digest.update(NORMALIZATION_FINGERPRINT_SCHEMA);
        digest.update(self.observations.to_be_bytes());
        for band in self.bands {
            digest.update(band.mean.to_bits().to_be_bytes());
            digest.update(band.scale.to_bits().to_be_bytes());
        }
        HaarNormalizationFingerprint(digest.finalize().into())
    }

    /// Normalize each band independently while preserving length and layout.
    pub fn normalize(&self, input: &HaarBands) -> Result<HaarBands> {
        self.map(input, |value, stats| {
            (f64::from(value) - stats.mean) / stats.scale
        })
    }

    /// Undo [`normalize`](Self::normalize) with the same fitted artifact.
    pub fn denormalize(&self, input: &HaarBands) -> Result<HaarBands> {
        self.map(input, |value, stats| {
            f64::from(value) * stats.scale + stats.mean
        })
    }

    fn map(
        &self,
        input: &HaarBands,
        transform: impl Fn(f32, HaarBandNormalization) -> f64,
    ) -> Result<HaarBands> {
        let mut output = std::array::from_fn(|_| Vec::with_capacity(input.frames()));
        for band in [
            HaarBand::Low,
            HaarBand::LowMid,
            HaarBand::HighMid,
            HaarBand::High,
        ] {
            for &value in input.band(band) {
                if !value.is_finite() {
                    return Err(DspError::validation(format!(
                        "Haar band {} contains a non-finite coefficient",
                        band.index()
                    )));
                }
                let mapped = transform(value, self.band(band));
                let mapped = mapped as f32;
                if !mapped.is_finite() {
                    return Err(DspError::validation(format!(
                        "Haar band {} normalization produced a non-finite coefficient",
                        band.index()
                    )));
                }
                output[band.index()].push(mapped);
            }
        }
        HaarBands::new(input.original_len(), output)
    }
}

impl TryFrom<HaarNormalizationWire> for HaarNormalization {
    type Error = DspError;

    fn try_from(value: HaarNormalizationWire) -> Result<Self> {
        Self::new(value.observations, value.bands)
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct RunningMoments {
    count: u64,
    mean: f64,
    m2: f64,
}

impl RunningMoments {
    fn push(&mut self, value: f64) {
        self.count += 1;
        let delta = value - self.mean;
        self.mean += delta / self.count as f64;
        self.m2 += delta * (value - self.mean);
    }

    fn finish(self) -> Result<HaarBandNormalization> {
        if self.count < 2 {
            return Err(DspError::validation(
                "Haar normalization requires at least two coefficient frames",
            ));
        }
        HaarBandNormalization::new(self.mean, (self.m2 / self.count as f64).sqrt())
    }
}

/// Bounded transactional fitter for per-band normalization.
///
/// [`push`](Self::push) validates an entire band set and the resulting resource
/// count before updating any moments. [`finish`](Self::finish) consumes the
/// fitter, so a finalized training-split artifact cannot admit evaluation data.
#[derive(Clone, Debug)]
pub struct HaarNormalizationFitter {
    moments: [RunningMoments; HAAR_BANDS],
    max_frames: usize,
    frames: usize,
}

impl HaarNormalizationFitter {
    /// Create a fitter with an explicit coefficient-frame budget.
    pub fn new(max_frames: usize) -> Result<Self> {
        if !(2..=MAX_HAAR_NORMALIZATION_FRAMES).contains(&max_frames) {
            return Err(DspError::validation(format!(
                "Haar normalization max_frames must be in 2..={MAX_HAAR_NORMALIZATION_FRAMES}"
            )));
        }
        Ok(Self {
            moments: [RunningMoments::default(); HAAR_BANDS],
            max_frames,
            frames: 0,
        })
    }

    /// Add one complete band set after validating its coefficients and budget.
    pub fn push(&mut self, input: &HaarBands) -> Result<()> {
        let next_frames = self.frames.checked_add(input.frames()).ok_or_else(|| {
            DspError::validation("Haar normalization observation count overflows usize")
        })?;
        if next_frames > self.max_frames {
            return Err(DspError::validation(format!(
                "Haar normalization fit would exceed its {max} frame budget",
                max = self.max_frames
            )));
        }
        for band in [
            HaarBand::Low,
            HaarBand::LowMid,
            HaarBand::HighMid,
            HaarBand::High,
        ] {
            if input.band(band).iter().any(|value| !value.is_finite()) {
                return Err(DspError::validation(format!(
                    "Haar band {} contains a non-finite coefficient",
                    band.index()
                )));
            }
        }

        for band in [
            HaarBand::Low,
            HaarBand::LowMid,
            HaarBand::HighMid,
            HaarBand::High,
        ] {
            for &value in input.band(band) {
                self.moments[band.index()].push(f64::from(value));
            }
        }
        self.frames = next_frames;
        Ok(())
    }

    /// Finalize immutable statistics. Constant bands are rejected.
    pub fn finish(self) -> Result<HaarNormalization> {
        let observations = u64::try_from(self.frames).map_err(|_| {
            DspError::validation("Haar normalization observation count does not fit u64")
        })?;
        let mut bands = [HaarBandNormalization {
            mean: 0.0,
            scale: 1.0,
        }; HAAR_BANDS];
        for (output, moments) in bands.iter_mut().zip(self.moments) {
            *output = moments.finish()?;
        }
        HaarNormalization::new(observations, bands)
    }
}

/// The optional zero-padded frame produced when chunked analysis is flushed.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HaarAnalysisTail {
    frame: Option<HaarFrame>,
    valid_samples: usize,
}

impl HaarAnalysisTail {
    /// The padded final frame, or `None` when analysis ended on a frame boundary.
    pub const fn frame(self) -> Option<HaarFrame> {
        self.frame
    }

    /// Original samples represented by the final frame, in `0..=3`.
    pub const fn valid_samples(self) -> usize {
        self.valid_samples
    }
}

/// Bounded state for chunk-independent Haar analysis.
#[derive(Clone, Debug, Default)]
pub struct HaarAnalyzer {
    pending: [f32; HAAR_DECIMATION],
    pending_len: usize,
}

impl HaarAnalyzer {
    /// Start an empty analyzer aligned to the beginning of a signal.
    pub const fn new() -> Self {
        Self {
            pending: [0.0; HAAR_DECIMATION],
            pending_len: 0,
        }
    }

    /// Analyze a chunk and emit every complete frame it makes available.
    ///
    /// Empty chunks are inert. At most three trailing samples remain in the
    /// analyzer after the call.
    pub fn push(&mut self, samples: &[f32]) -> Vec<HaarFrame> {
        let complete_pending = usize::from(
            self.pending_len != 0
                && self.pending_len + samples.len().min(HAAR_DECIMATION) >= HAAR_DECIMATION,
        );
        let mut frames = Vec::with_capacity(samples.len() / HAAR_DECIMATION + complete_pending);
        let mut consumed = 0;

        if self.pending_len != 0 {
            let needed = HAAR_DECIMATION - self.pending_len;
            let copied = needed.min(samples.len());
            self.pending[self.pending_len..self.pending_len + copied]
                .copy_from_slice(&samples[..copied]);
            self.pending_len += copied;
            consumed += copied;
            if self.pending_len == HAAR_DECIMATION {
                frames.push(HaarFilterbank::analyze_frame(self.pending));
                self.pending_len = 0;
            } else {
                return frames;
            }
        }

        let complete = (samples.len() - consumed) / HAAR_DECIMATION;
        for &frame in samples[consumed..consumed + complete * HAAR_DECIMATION]
            .as_chunks::<HAAR_DECIMATION>()
            .0
        {
            frames.push(HaarFilterbank::analyze_frame(frame));
        }
        consumed += complete * HAAR_DECIMATION;

        let remainder = &samples[consumed..];
        self.pending[..remainder.len()].copy_from_slice(remainder);
        self.pending_len = remainder.len();
        frames
    }

    /// Flush a possible partial frame and consume the analyzer.
    ///
    /// A partial frame is padded with zeros. [`HaarAnalysisTail::valid_samples`]
    /// records how many reconstructed samples belong to the original signal.
    pub fn finish(mut self) -> HaarAnalysisTail {
        if self.pending_len == 0 {
            return HaarAnalysisTail {
                frame: None,
                valid_samples: 0,
            };
        }
        self.pending[self.pending_len..].fill(0.0);
        HaarAnalysisTail {
            frame: Some(HaarFilterbank::analyze_frame(self.pending)),
            valid_samples: self.pending_len,
        }
    }
}

/// Fixed four-band Haar analysis and synthesis.
#[derive(Clone, Copy, Debug, Default)]
pub struct HaarFilterbank;

impl HaarFilterbank {
    /// Analyze a waveform into four quarter-rate subbands.
    pub fn analyze(signal: &[f32]) -> HaarBands {
        let mut analyzer = HaarAnalyzer::new();
        let mut frames = analyzer.push(signal);
        if let Some(frame) = analyzer.finish().frame() {
            frames.push(frame);
        }

        let mut bands = std::array::from_fn(|_| Vec::with_capacity(frames.len()));
        for frame in frames {
            for (band, coefficient) in frame.coefficients().into_iter().enumerate() {
                bands[band].push(coefficient);
            }
        }
        HaarBands {
            original_len: signal.len(),
            bands,
        }
    }

    /// Synthesize the exact waveform length carried by `bands`.
    pub fn synthesize(bands: &HaarBands) -> Vec<f32> {
        let mut signal = Vec::with_capacity(bands.frames() * HAAR_DECIMATION);
        for index in 0..bands.frames() {
            signal.extend_from_slice(&Self::synthesize_frame(bands.frame(index)));
        }
        signal.truncate(bands.original_len);
        signal
    }

    /// Analyze one aligned four-sample block.
    pub fn analyze_frame(samples: [f32; HAAR_DECIMATION]) -> HaarFrame {
        let [x0, x1, x2, x3] = samples;
        HaarFrame::new([
            (x0 + x1 + x2 + x3) * SCALE,
            (x0 + x1 - x2 - x3) * SCALE,
            (x0 - x1 - x2 + x3) * SCALE,
            (x0 - x1 + x2 - x3) * SCALE,
        ])
    }

    /// Synthesize one aligned four-sample block.
    pub fn synthesize_frame(frame: HaarFrame) -> [f32; HAAR_DECIMATION] {
        let [low, low_mid, high_mid, high] = frame.coefficients();
        [
            (low + low_mid + high_mid + high) * SCALE,
            (low + low_mid - high_mid - high) * SCALE,
            (low - low_mid - high_mid + high) * SCALE,
            (low - low_mid + high_mid - high) * SCALE,
        ]
    }
}

#[cfg(test)]
mod tests;
