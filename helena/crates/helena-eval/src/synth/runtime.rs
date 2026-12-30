use std::num::{NonZeroU32, NonZeroUsize};

use helena::{Error, Result};

use super::validation::{finite_metric, mean, population_stddev};

/// One runtime timing observation for a decoded audio block.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RuntimeObservation {
    audio_frames: NonZeroUsize,
    elapsed_seconds: f64,
}

impl RuntimeObservation {
    /// Record the elapsed wall-clock time for a non-empty decoded block.
    pub fn new(audio_frames: NonZeroUsize, elapsed_seconds: f64) -> Result<Self> {
        if !elapsed_seconds.is_finite() || elapsed_seconds < 0.0 {
            return Err(Error::validation(format!(
                "runtime elapsed seconds must be finite and non-negative, got {elapsed_seconds}"
            )));
        }
        Ok(Self {
            audio_frames,
            elapsed_seconds,
        })
    }

    /// Audio frames emitted by this observation.
    pub fn audio_frames(&self) -> NonZeroUsize {
        self.audio_frames
    }

    /// Wall-clock decode time in seconds.
    pub fn elapsed_seconds(&self) -> f64 {
        self.elapsed_seconds
    }
}

/// Runtime real-time-factor and jitter report.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RuntimePerformance {
    observation_count: usize,
    total_audio_seconds: f64,
    total_elapsed_seconds: f64,
    aggregate_real_time_factor: f64,
    mean_chunk_real_time_factor: f64,
    max_chunk_real_time_factor: f64,
    mean_elapsed_seconds: f64,
    max_elapsed_seconds: f64,
    elapsed_jitter_seconds: f64,
    chunk_rtf_jitter: f64,
}

impl RuntimePerformance {
    /// Measure runtime behavior over decoded chunks at `sample_rate`.
    pub fn measure(sample_rate: NonZeroU32, observations: &[RuntimeObservation]) -> Result<Self> {
        if observations.is_empty() {
            return Err(Error::validation(
                "runtime diagnostic needs at least one observation",
            ));
        }

        let mut total_frames = 0usize;
        let mut elapsed = Vec::with_capacity(observations.len());
        let mut rtfs = Vec::with_capacity(observations.len());
        for observation in observations {
            total_frames = total_frames
                .checked_add(observation.audio_frames.get())
                .ok_or_else(|| Error::validation("runtime audio frame count overflows usize"))?;
            let audio_seconds = finite_metric(
                observation.audio_frames.get() as f64 / sample_rate.get() as f64,
                "runtime chunk audio seconds",
            )?;
            elapsed.push(observation.elapsed_seconds);
            rtfs.push(finite_metric(
                observation.elapsed_seconds / audio_seconds,
                "runtime chunk real-time factor",
            )?);
        }

        let total_elapsed_seconds =
            finite_metric(elapsed.iter().sum::<f64>(), "runtime total elapsed seconds")?;
        let total_audio_seconds = finite_metric(
            total_frames as f64 / sample_rate.get() as f64,
            "runtime total audio seconds",
        )?;
        let aggregate_real_time_factor = finite_metric(
            total_elapsed_seconds / total_audio_seconds,
            "runtime aggregate real-time factor",
        )?;
        let mean_elapsed_seconds = finite_metric(mean(&elapsed), "runtime mean elapsed seconds")?;
        let mean_chunk_real_time_factor =
            finite_metric(mean(&rtfs), "runtime mean chunk real-time factor")?;
        let max_chunk_real_time_factor = finite_metric(
            rtfs.iter().copied().fold(0.0, f64::max),
            "runtime max chunk real-time factor",
        )?;
        let max_elapsed_seconds = finite_metric(
            elapsed.iter().copied().fold(0.0, f64::max),
            "runtime max elapsed seconds",
        )?;
        let elapsed_jitter_seconds = finite_metric(
            population_stddev(&elapsed, mean_elapsed_seconds),
            "runtime elapsed jitter seconds",
        )?;
        let chunk_rtf_jitter = finite_metric(
            population_stddev(&rtfs, mean_chunk_real_time_factor),
            "runtime chunk RTF jitter",
        )?;
        Ok(Self {
            observation_count: observations.len(),
            total_audio_seconds,
            total_elapsed_seconds,
            aggregate_real_time_factor,
            mean_chunk_real_time_factor,
            max_chunk_real_time_factor,
            mean_elapsed_seconds,
            max_elapsed_seconds,
            elapsed_jitter_seconds,
            chunk_rtf_jitter,
        })
    }

    /// Number of measured chunks.
    pub fn observation_count(&self) -> usize {
        self.observation_count
    }

    /// Total decoded audio duration.
    pub fn total_audio_seconds(&self) -> f64 {
        self.total_audio_seconds
    }

    /// Total elapsed runtime.
    pub fn total_elapsed_seconds(&self) -> f64 {
        self.total_elapsed_seconds
    }

    /// Total elapsed runtime divided by total audio duration.
    pub fn aggregate_real_time_factor(&self) -> f64 {
        self.aggregate_real_time_factor
    }

    /// Mean per-chunk real-time factor.
    pub fn mean_chunk_real_time_factor(&self) -> f64 {
        self.mean_chunk_real_time_factor
    }

    /// Worst per-chunk real-time factor.
    pub fn max_chunk_real_time_factor(&self) -> f64 {
        self.max_chunk_real_time_factor
    }

    /// Mean chunk elapsed time.
    pub fn mean_elapsed_seconds(&self) -> f64 {
        self.mean_elapsed_seconds
    }

    /// Worst chunk elapsed time.
    pub fn max_elapsed_seconds(&self) -> f64 {
        self.max_elapsed_seconds
    }

    /// Population standard deviation of chunk elapsed times.
    pub fn elapsed_jitter_seconds(&self) -> f64 {
        self.elapsed_jitter_seconds
    }

    /// Population standard deviation of per-chunk real-time factors.
    pub fn chunk_rtf_jitter(&self) -> f64 {
        self.chunk_rtf_jitter
    }
}
