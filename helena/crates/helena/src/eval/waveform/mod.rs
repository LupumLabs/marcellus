//! Dependency-free time-domain quality metrics for decoded waveforms.
//!
//! These operate on [`Pcm`], whose invariants (a nonzero [`SampleRate`], whole
//! interleaved frames, and *finite samples*) already hold from construction.
//! So the non-finite-sample rejections the previous `Waveform`-based metrics
//! carried are gone here. A NaN or infinite sample is unrepresentable in a
//! [`Pcm`], not something these folds re-scan for, and the old zero-`sample_rate`
//! special cases die with the sentinel. Only the metrics' own preconditions
//! (a non-empty clip, matching shapes for a pair) remain to check.

use std::num::NonZeroUsize;

use crate::{Error, Pcm, Result};

/// Full-scale magnitude for `f32` PCM.
const FULL_SCALE: f32 = 1.0;
const MAX_CHANNELS: usize = crate::ChannelLayout::Stereo.channels();
const ENERGY_EPS: f64 = 1e-20;
const SI_SNR_DB_CAP: f64 = 120.0;

/// Parameter-free time-domain quality statistics of a decoded [`Pcm`] clip
/// (PRD §16.2 audio-quality metrics).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct WaveformQuality {
    clipping_rate: f32,
    peak: f32,
    rms: f32,
    dc_offset_rms: f32,
    crest_factor: Option<f32>,
    zero_crossing_rate: Option<f32>,
    normalized_first_difference_rms: Option<f32>,
}

impl WaveformQuality {
    /// Measure `pcm`. Requires a non-empty clip; finiteness is a [`Pcm`]
    /// invariant, so it is not re-checked here.
    pub fn measure(pcm: &Pcm) -> Result<Self> {
        let samples = non_empty_samples(pcm)?;
        let channels = pcm.channels();
        let frames = pcm.frames();
        let n = samples.len() as f64;
        let mut clipped = 0usize;
        let mut peak = 0.0f32;
        let mut sum_sq = 0.0f64;
        let mut channel_sums = [0.0f64; MAX_CHANNELS];
        for (index, &s) in samples.iter().enumerate() {
            let mag = s.abs();
            if mag >= FULL_SCALE {
                clipped += 1;
            }
            peak = peak.max(mag);
            sum_sq += (s as f64) * (s as f64);
            channel_sums[index % channels] += f64::from(s);
        }
        let rms = (sum_sq / n).sqrt();
        let channel_means = channel_sums.map(|sum| sum / frames as f64);
        let dc_offset_rms = (channel_means[..channels]
            .iter()
            .map(|mean| mean * mean)
            .sum::<f64>()
            / channels as f64)
            .sqrt();

        let (zero_crossing_rate, normalized_first_difference_rms) =
            temporal_quality(samples, channels, frames, &channel_means);
        Ok(Self {
            clipping_rate: (clipped as f64 / n) as f32,
            peak,
            rms: rms as f32,
            dc_offset_rms: dc_offset_rms as f32,
            crest_factor: (rms > 0.0).then(|| (f64::from(peak) / rms) as f32),
            zero_crossing_rate,
            normalized_first_difference_rms,
        })
    }

    /// Fraction of samples at or beyond full scale (`|s| >= 1.0`).
    pub fn clipping_rate(&self) -> f32 {
        self.clipping_rate
    }

    /// Largest sample magnitude.
    pub fn peak(&self) -> f32 {
        self.peak
    }

    /// Root-mean-square amplitude over all samples.
    pub fn rms(&self) -> f32 {
        self.rms
    }

    /// RMS of the per-channel sample means.
    ///
    /// Measuring channels independently prevents opposite stereo biases from
    /// cancelling each other.
    pub fn dc_offset_rms(&self) -> f32 {
        self.dc_offset_rms
    }

    /// Peak-to-RMS ratio, or `None` for exact silence.
    pub fn crest_factor(&self) -> Option<f32> {
        self.crest_factor
    }

    /// Mean per-channel sign-transition rate over adjacent centered frames.
    ///
    /// Zero belongs to the non-negative half-plane, matching the experiment
    /// diagnostics. `None` means the clip has fewer than two frames.
    pub fn zero_crossing_rate(&self) -> Option<f32> {
        self.zero_crossing_rate
    }

    /// First-difference RMS divided by centered waveform RMS.
    ///
    /// `None` means the clip has fewer than two frames or no centered energy.
    pub fn normalized_first_difference_rms(&self) -> Option<f32> {
        self.normalized_first_difference_rms
    }
}

fn temporal_quality(
    samples: &[f32],
    channels: usize,
    frames: usize,
    channel_means: &[f64; MAX_CHANNELS],
) -> (Option<f32>, Option<f32>) {
    if frames < 2 {
        return (None, None);
    }

    let mut centered_energy = 0.0f64;
    let mut first_difference_energy = 0.0f64;
    let mut zero_crossings = 0usize;
    for channel in 0..channels {
        let mean = channel_means[channel];
        let mut previous = f64::from(samples[channel]) - mean;
        centered_energy += previous * previous;
        for frame in 1..frames {
            let current = f64::from(samples[frame * channels + channel]) - mean;
            centered_energy += current * current;
            let difference = current - previous;
            first_difference_energy += difference * difference;
            if (previous < 0.0) != (current < 0.0) {
                zero_crossings += 1;
            }
            previous = current;
        }
    }

    let transitions = (frames - 1) * channels;
    let zero_crossing_rate = zero_crossings as f64 / transitions as f64;
    let normalized_first_difference_rms = if centered_energy > 0.0 {
        let centered_rms = (centered_energy / samples.len() as f64).sqrt();
        let first_difference_rms = (first_difference_energy / transitions as f64).sqrt();
        Some((first_difference_rms / centered_rms) as f32)
    } else {
        None
    };
    (
        Some(zero_crossing_rate as f32),
        normalized_first_difference_rms,
    )
}

/// Noise floor: the lowest per-window RMS amplitude over consecutive,
/// non-overlapping `window_frames`-frame windows (PRD §16.2).
pub fn noise_floor(pcm: &Pcm, window_frames: NonZeroUsize) -> Result<f32> {
    let samples = non_empty_samples(pcm)?;
    let channels = pcm.channels();
    let window = window_frames.get();
    let frames = samples.len() / channels;
    if frames < window {
        return Err(Error::validation(format!(
            "noise-floor window of {window} frames exceeds the clip's {frames} frames"
        )));
    }
    let stride = window * channels;
    let mut floor = f64::INFINITY;
    for w in 0..frames / window {
        let block = &samples[w * stride..(w + 1) * stride];
        let sum_sq: f64 = block.iter().map(|&s| (s as f64) * (s as f64)).sum();
        floor = floor.min((sum_sq / stride as f64).sqrt());
    }
    Ok(floor as f32)
}

/// Time-domain signal preservation between a reference and reconstruction.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SignalPreservation {
    zero_lag_correlation: f64,
    max_abs_correlation: f64,
    max_abs_correlation_lag_frames: i64,
    scale_invariant_snr_db: Option<f64>,
}

impl SignalPreservation {
    /// Measure same-shaped clips with a default ±5ms correlation search window.
    pub fn measure(reference: &Pcm, candidate: &Pcm) -> Result<Self> {
        let frames = validate_pair(reference, candidate)?;
        let max_lag_frames = (reference.rate().get() as usize / 200)
            .max(1)
            .min(frames.saturating_sub(1));
        Self::measure_with_max_lag_frames(reference, candidate, max_lag_frames)
    }

    /// Pearson correlation at zero lag.
    pub fn zero_lag_correlation(self) -> f64 {
        self.zero_lag_correlation
    }

    /// Largest absolute Pearson correlation over the bounded lag search.
    pub fn max_abs_correlation(self) -> f64 {
        self.max_abs_correlation
    }

    /// Lag in frames at which [`Self::max_abs_correlation`] was observed.
    pub fn max_abs_correlation_lag_frames(self) -> i64 {
        self.max_abs_correlation_lag_frames
    }

    /// Scale-invariant SNR in dB, capped to ±120 dB.
    pub fn scale_invariant_snr_db(self) -> Option<f64> {
        self.scale_invariant_snr_db
    }

    fn measure_with_max_lag_frames(
        reference: &Pcm,
        candidate: &Pcm,
        max_lag_frames: usize,
    ) -> Result<Self> {
        let frames = validate_pair(reference, candidate)?;
        let channels = reference.channels();
        let max_lag_frames = max_lag_frames.min(frames.saturating_sub(1));
        let zero_lag_correlation = correlation_at_lag(reference, candidate, channels, frames, 0);
        let mut best_abs = zero_lag_correlation.abs();
        let mut best_lag = 0i64;
        for lag in -(max_lag_frames as i64)..=(max_lag_frames as i64) {
            let corr = correlation_at_lag(reference, candidate, channels, frames, lag);
            let abs = corr.abs();
            if abs > best_abs || (abs == best_abs && lag.abs() < best_lag.abs()) {
                best_abs = abs;
                best_lag = lag;
            }
        }
        Ok(Self {
            zero_lag_correlation,
            max_abs_correlation: best_abs,
            max_abs_correlation_lag_frames: best_lag,
            scale_invariant_snr_db: scale_invariant_snr_db(reference, candidate),
        })
    }
}

/// A [`Pcm`] is finite and whole-framed by construction; only the metric's own
/// non-empty precondition remains (RMS and correlation over zero samples are
/// undefined). A silent clip of zero frames is representable, so this stays a
/// runtime check rather than a type invariant.
fn non_empty_samples(pcm: &Pcm) -> Result<&[f32]> {
    if pcm.samples().is_empty() {
        return Err(Error::validation("waveform has no samples"));
    }
    Ok(pcm.samples())
}

fn validate_pair(reference: &Pcm, candidate: &Pcm) -> Result<usize> {
    let reference_samples = non_empty_samples(reference)?;
    let candidate_samples = non_empty_samples(candidate)?;
    if reference.rate() != candidate.rate()
        || reference.channels() != candidate.channels()
        || reference.frames() != candidate.frames()
    {
        return Err(Error::validation(
            "signal-preservation waveforms must share sample rate, channels, and frame count",
        ));
    }
    if reference_samples.len() != candidate_samples.len() {
        return Err(Error::validation(
            "signal-preservation waveforms must have equal sample counts",
        ));
    }
    Ok(reference.frames())
}

fn correlation_at_lag(
    reference: &Pcm,
    candidate: &Pcm,
    channels: usize,
    frames: usize,
    lag_frames: i64,
) -> f64 {
    let lag_abs = lag_frames.unsigned_abs() as usize;
    if lag_abs >= frames {
        return 0.0;
    }
    let overlap_frames = frames - lag_abs;
    let (reference_start, candidate_start) = if lag_frames >= 0 {
        (lag_abs, 0)
    } else {
        (0, lag_abs)
    };
    let samples = overlap_frames * channels;
    let mut reference_sum = 0.0f64;
    let mut candidate_sum = 0.0f64;
    for offset in 0..overlap_frames {
        let reference_base = (reference_start + offset) * channels;
        let candidate_base = (candidate_start + offset) * channels;
        for channel in 0..channels {
            reference_sum += f64::from(reference.samples()[reference_base + channel]);
            candidate_sum += f64::from(candidate.samples()[candidate_base + channel]);
        }
    }

    let reference_mean = reference_sum / samples as f64;
    let candidate_mean = candidate_sum / samples as f64;
    let mut dot = 0.0f64;
    let mut reference_energy = 0.0f64;
    let mut candidate_energy = 0.0f64;
    for offset in 0..overlap_frames {
        let reference_base = (reference_start + offset) * channels;
        let candidate_base = (candidate_start + offset) * channels;
        for channel in 0..channels {
            let reference =
                f64::from(reference.samples()[reference_base + channel]) - reference_mean;
            let candidate =
                f64::from(candidate.samples()[candidate_base + channel]) - candidate_mean;
            dot += reference * candidate;
            reference_energy += reference * reference;
            candidate_energy += candidate * candidate;
        }
    }
    normalized_dot(dot, reference_energy, candidate_energy)
}

fn scale_invariant_snr_db(reference: &Pcm, candidate: &Pcm) -> Option<f64> {
    let (dot, reference_energy, candidate_energy) =
        centered_pair_stats(reference.samples(), candidate.samples());
    if reference_energy <= ENERGY_EPS {
        return None;
    }
    if candidate_energy <= ENERGY_EPS {
        return Some(-SI_SNR_DB_CAP);
    }

    let projection_power = (dot * dot) / reference_energy;
    let residual_power = (candidate_energy - projection_power).max(0.0);
    if projection_power <= ENERGY_EPS {
        return Some(-SI_SNR_DB_CAP);
    }
    if residual_power <= ENERGY_EPS {
        return Some(SI_SNR_DB_CAP);
    }
    let db = 10.0 * (projection_power / residual_power).log10();
    Some(db.clamp(-SI_SNR_DB_CAP, SI_SNR_DB_CAP))
}

fn centered_pair_stats(reference: &[f32], candidate: &[f32]) -> (f64, f64, f64) {
    let n = reference.len() as f64;
    let reference_mean = reference.iter().map(|&s| f64::from(s)).sum::<f64>() / n;
    let candidate_mean = candidate.iter().map(|&s| f64::from(s)).sum::<f64>() / n;
    let mut dot = 0.0f64;
    let mut reference_energy = 0.0f64;
    let mut candidate_energy = 0.0f64;
    for (&reference, &candidate) in reference.iter().zip(candidate) {
        let reference = f64::from(reference) - reference_mean;
        let candidate = f64::from(candidate) - candidate_mean;
        dot += reference * candidate;
        reference_energy += reference * reference;
        candidate_energy += candidate * candidate;
    }
    (dot, reference_energy, candidate_energy)
}

fn normalized_dot(dot: f64, reference_energy: f64, candidate_energy: f64) -> f64 {
    if reference_energy <= ENERGY_EPS || candidate_energy <= ENERGY_EPS {
        0.0
    } else {
        (dot / (reference_energy * candidate_energy).sqrt()).clamp(-1.0, 1.0)
    }
}

#[cfg(test)]
mod tests;
