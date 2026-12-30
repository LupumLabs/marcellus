use helena::{ChannelLayout, FramePosition, Pcm, SampleRate, Samples};

use super::{ObservationWindow, PcmPosition};

/// A signed mean predicate over equal, consecutive windows of finalized PCM.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ControlCueSpec {
    region: ObservationWindow,
    window_frames: Samples,
    channel: usize,
    threshold: f64,
}

impl ControlCueSpec {
    /// Tile the half-open region exactly with positive-length windows.
    ///
    /// Lengths count samples per channel. For each window, add samples of the
    /// zero-based channel in chronological order to an `f64` sum starting at
    /// zero. Divide that sum by the number of frames and compare the signed
    /// mean to the finite threshold. A mean equal to the threshold qualifies.
    pub fn new(
        region: ObservationWindow,
        window_frames: Samples,
        channel: usize,
        threshold: f64,
    ) -> Result<Self, ControlCueError> {
        if window_frames.get() == 0 {
            return Err(ControlCueError::EmptyWindow);
        }
        if !region.frames().get().is_multiple_of(window_frames.get()) {
            return Err(ControlCueError::UntiledRegion {
                region_frames: region.frames(),
                window_frames,
            });
        }
        if !threshold.is_finite() {
            return Err(ControlCueError::NonFiniteThreshold);
        }
        Ok(Self {
            region,
            window_frames,
            channel,
            threshold,
        })
    }

    pub(super) fn bind(
        self,
        rate: SampleRate,
        layout: ChannelLayout,
        latest: PcmPosition,
    ) -> Result<CueTracker, ControlCueError> {
        if self.region.rate() != rate {
            return Err(ControlCueError::RateMismatch {
                expected: rate,
                actual: self.region.rate(),
            });
        }
        if self.channel >= layout.channels() {
            return Err(ControlCueError::ChannelOutOfRange {
                channel: self.channel,
                layout,
            });
        }
        if self.region.end() > latest {
            return Err(ControlCueError::OutsideEditableHorizon {
                end: self.region.end(),
                latest,
            });
        }
        Ok(CueTracker {
            spec: self,
            state: CueState::Listening {
                window: self.window_at(self.region.start()),
                sum: 0.0,
            },
        })
    }

    fn window_at(self, start: PcmPosition) -> ObservationWindow {
        ObservationWindow::new(self.region.rate(), start, self.window_frames)
            .expect("cue windows tile the checked PCM region")
    }
}

/// Invalid cue geometry, threshold, or binding to a control runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ControlCueError {
    /// A cue window needs at least one sample per channel.
    #[error("a cue window must be nonempty")]
    EmptyWindow,
    /// Whole cue windows must exactly fill the region.
    #[error("cue region of {region_frames} does not tile into windows of {window_frames}")]
    UntiledRegion {
        /// Samples per channel in the complete region.
        region_frames: Samples,
        /// Requested samples per channel in each window.
        window_frames: Samples,
    },
    /// The signed mean must be compared to a finite threshold.
    #[error("cue threshold must be finite")]
    NonFiniteThreshold,
    /// The region must use the codec's exact PCM clock.
    #[error("cue PCM rate {actual} differs from {expected}")]
    RateMismatch {
        /// Codec rate.
        expected: SampleRate,
        /// Region rate.
        actual: SampleRate,
    },
    /// The chosen zero-based channel must exist in the codec's layout.
    #[error("cue channel {channel} is outside the {layout} layout")]
    ChannelOutOfRange {
        /// Requested channel index.
        channel: usize,
        /// Codec layout.
        layout: ChannelLayout,
    },
    /// The entire region must finalize while a suffix can still be edited.
    #[error("cue PCM endpoint {end:?} exceeds the editable horizon {latest:?}")]
    OutsideEditableHorizon {
        /// Region's exclusive PCM endpoint.
        end: PcmPosition,
        /// Latest finalized PCM endpoint with an editable suffix.
        latest: PcmPosition,
    },
}

/// Progress of a cue on a continuing control runtime.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ControlCueStatus {
    /// The region is still being observed.
    Listening,
    /// The first complete qualifying window and the push that observed it.
    Selected(ControlCue),
    /// The entire region was observed without a match.
    NoMatch,
}

/// Evidence from the accepted push that selected the first qualifying window.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ControlCue {
    window: ObservationWindow,
    signed_mean: f64,
    input_cut: FramePosition,
    finalized_pcm: PcmPosition,
}

impl ControlCue {
    /// Complete half-open PCM window that met the predicate.
    pub const fn window(self) -> ObservationWindow {
        self.window
    }

    /// Signed mean of the chosen channel over that window.
    pub const fn signed_mean(self) -> f64 {
        self.signed_mean
    }

    /// Exclusive latent input position accepted through the selecting push.
    pub const fn input_cut(self) -> FramePosition {
        self.input_cut
    }

    /// Exclusive endpoint of PCM finalized through the selecting push.
    pub const fn finalized_pcm(self) -> PcmPosition {
        self.finalized_pcm
    }
}

#[derive(Debug)]
pub(super) struct CueTracker {
    spec: ControlCueSpec,
    state: CueState,
}

#[derive(Debug)]
enum CueState {
    Listening { window: ObservationWindow, sum: f64 },
    Selected(ControlCue),
    NoMatch,
}

impl CueTracker {
    pub(super) fn first_window_end(&self) -> PcmPosition {
        PcmPosition::new(self.spec.region.start().get() + self.spec.window_frames.get())
    }

    pub(super) fn status(&self) -> ControlCueStatus {
        match self.state {
            CueState::Listening { .. } => ControlCueStatus::Listening,
            CueState::Selected(cue) => ControlCueStatus::Selected(cue),
            CueState::NoMatch => ControlCueStatus::NoMatch,
        }
    }

    /// Observe a validated contiguous emission within the admitted geometry.
    pub(super) fn observe(&mut self, pcm: &Pcm, pcm_start: PcmPosition, accepted: FramePosition) {
        let CueState::Listening { window, sum } = &mut self.state else {
            return;
        };
        let block_start = pcm_start.get();
        let block_end = block_start + pcm.len_samples().get();
        let mut start = block_start.max(window.start().get());
        let end = block_end.min(self.spec.region.end().get());
        let channels = pcm.channels();

        while start < end {
            let window_end = window.end().get();
            let stop = end.min(window_end);
            // Block-relative frame offsets fit the interleaved sample slice.
            let from = (start - block_start) as usize * channels;
            let to = (stop - block_start) as usize * channels;
            for frame in pcm.samples()[from..to].chunks_exact(channels) {
                // Preserve sample addition order across PCM block boundaries.
                *sum += f64::from(frame[self.spec.channel]);
            }
            if stop < window_end {
                return;
            }

            let signed_mean = *sum / self.spec.window_frames.get() as f64;
            if signed_mean >= self.spec.threshold {
                self.state = CueState::Selected(ControlCue {
                    window: *window,
                    signed_mean,
                    input_cut: accepted,
                    finalized_pcm: PcmPosition::new(block_end),
                });
                return;
            }
            if window.end() == self.spec.region.end() {
                self.state = CueState::NoMatch;
                return;
            }
            *window = self.spec.window_at(window.end());
            *sum = 0.0;
            start = stop;
        }
    }
}

#[cfg(test)]
mod tests;
