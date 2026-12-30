use helena::{SampleRate, Samples};

use super::ControlObservationError;

/// An absolute PCM frame position, distinct from a sample count or latent position.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PcmPosition(u64);

impl PcmPosition {
    /// Identify a position on the rate supplied by the containing window.
    pub const fn new(value: u64) -> Self {
        Self(value)
    }

    /// The absolute PCM frame index, counting samples per channel.
    pub const fn get(self) -> u64 {
        self.0
    }
}

/// A checked nonempty, half-open observation interval on one PCM rate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ObservationWindow {
    rate: SampleRate,
    start: PcmPosition,
    end: PcmPosition,
}

impl ObservationWindow {
    /// Admit an absolute interval without truncation, padding, or wrapping.
    pub fn new(
        rate: SampleRate,
        start: PcmPosition,
        frames: Samples,
    ) -> Result<Self, ControlObservationError> {
        if frames.get() == 0 {
            return Err(ControlObservationError::EmptyWindow);
        }
        let end = start
            .get()
            .checked_add(frames.get())
            .ok_or(ControlObservationError::WindowEndpointOverflow { start, frames })?;
        Ok(Self {
            rate,
            start,
            end: PcmPosition::new(end),
        })
    }

    /// The decoded waveform's rate.
    pub const fn rate(self) -> SampleRate {
        self.rate
    }

    /// Inclusive absolute PCM origin.
    pub const fn start(self) -> PcmPosition {
        self.start
    }

    /// Exclusive absolute PCM endpoint.
    pub const fn end(self) -> PcmPosition {
        self.end
    }

    /// Samples per channel in the window.
    pub const fn frames(self) -> Samples {
        Samples(self.end.get() - self.start.get())
    }
}
