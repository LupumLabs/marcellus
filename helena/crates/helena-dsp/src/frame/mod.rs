//! Hop/window framing arithmetic, shared by both spectral halves.
//!
//! A [`FrameSpec`] pairs an analysis-window length with a hop, upholding the
//! invariants every short-time transform in the workspace assumes: the window is
//! at least [`MIN_WINDOW`] (a length-1 periodic Hann window has only a zero tap,
//! so it discards the signal), and the hop is at most the window so consecutive
//! Hann frames overlap. Both are checked once, in [`FrameSpec::new`]; the type
//! then carries them, so no downstream consumer re-validates.
//!
//! [`FrameSpec::frame_starts`] emits the frame origins for a signal of a given
//! length under a [`FramePolicy`]. The policy names how the signal boundary is
//! handled, the single decision on which the differentiable MR-STFT *loss*
//! (`helena-train`) and the FFT MR-STFT *metric* (`helena-eval`) must agree. Both
//! sources today use the same rule, [`FramePolicy::PeriodicHannBoundary`]: a left
//! boundary frame that observes sample zero at a non-zero Hann tap, hop-aligned
//! interior frames, and a trailing frame flush with the signal end. That rule is
//! this module's default, so unifying the two halves onto it is behavior-neutral;
//! the [`FramePolicy::Interior`] variant is the plain no-boundary alternative,
//! modeled explicitly so a caller who wants it says so rather than special-casing.
//!
//! Starts are returned in *signal coordinates* as `isize`: under
//! [`FramePolicy::PeriodicHannBoundary`] the boundary frame's origin is negative
//! (`1 - window`), and a windower zero-pads any tap that falls outside `0..len`.
//! [`FrameSpec::padded_frame_starts`] returns the same frames re-expressed in the
//! non-negative coordinates of a signal left-padded by `window - 1`, the form the
//! matmul-DFT half slices against.

use std::num::NonZeroUsize;

use serde::{Deserialize, Serialize};

use crate::error::{DspError, Result};

/// Smallest meaningful analysis window.
///
/// A length-1 periodic Hann window has only a zero tap, so it discards the signal
/// and cannot represent a spectrum.
pub const MIN_WINDOW: usize = 2;

/// How the signal boundary is handled when enumerating frame starts.
///
/// This is the one framing decision the loss and the metric must share. The
/// default, [`PeriodicHannBoundary`](FramePolicy::PeriodicHannBoundary), is the
/// rule both `helena-train`'s MR-STFT loss and `helena-eval`'s MR-STFT metric use
/// today, so it is the parity-preserving choice.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub enum FramePolicy {
    /// A left boundary frame, hop-aligned interior frames, and a flush trailing
    /// frame.
    ///
    /// The boundary frame starts at `1 - window`, so it observes sample zero at a
    /// non-zero periodic-Hann tap (the first tap of a periodic Hann window is
    /// zero, so a frame starting at sample zero would discard it). Interior frames
    /// advance by the hop while the window fits, and a final frame flush with the
    /// signal end is appended if the hop grid did not already land there. Taps
    /// falling outside `0..len` are zero. This is the rule both source halves use.
    #[default]
    PeriodicHannBoundary,

    /// Only hop-aligned interior frames whose window fits entirely inside the
    /// signal.
    ///
    /// No boundary or flush frames: the first start is `0` and starts advance by
    /// the hop while `start + window <= len`. Every emitted frame lies fully within
    /// the signal, so no tap is ever zero-padded. The plain alternative for callers
    /// that do not want boundary handling.
    Interior,
}

/// An analysis-window length paired with a hop.
///
/// Private fields with a validating constructor: `window >= MIN_WINDOW` and
/// `hop <= window`. The FFT size equals the window. Deserialization is routed
/// through [`FrameSpec::new`] by the `#[serde(try_from)]` gate, so a spec read
/// from a config file upholds the same invariants as one built in code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "FrameSpecRepr", into = "FrameSpecRepr")]
pub struct FrameSpec {
    window: NonZeroUsize,
    hop: NonZeroUsize,
}

impl FrameSpec {
    /// Build a frame specification with an explicit window and hop.
    ///
    /// # Errors
    /// Returns [`DspError::Validation`] if `window` is below [`MIN_WINDOW`], and
    /// [`DspError::HopExceedsWindow`] if `hop` exceeds `window` (which would leave
    /// adjacent Hann frames non-overlapping).
    pub fn new(window: NonZeroUsize, hop: NonZeroUsize) -> Result<Self> {
        if window.get() < MIN_WINDOW {
            return Err(DspError::validation(format!(
                "STFT window must be at least {MIN_WINDOW} samples; got {window}"
            )));
        }
        if hop > window {
            return Err(DspError::HopExceedsWindow {
                window: window.get(),
                hop: hop.get(),
            });
        }
        Ok(Self { window, hop })
    }

    /// Build a frame specification at the conventional 75% overlap.
    ///
    /// The hop is `max(1, window / 4)`, matching `helena-eval`'s
    /// `StftResolution::from_window`.
    ///
    /// # Errors
    /// Returns [`DspError::Validation`] if `window` is below [`MIN_WINDOW`]. The
    /// hop cannot exceed the window here, so [`DspError::HopExceedsWindow`] never
    /// arises from this constructor.
    pub fn from_window(window: NonZeroUsize) -> Result<Self> {
        let hop = NonZeroUsize::new(window.get() / 4).unwrap_or(NonZeroUsize::MIN);
        Self::new(window, hop)
    }

    /// The analysis-window length in samples, also the FFT size.
    pub const fn window(self) -> NonZeroUsize {
        self.window
    }

    /// The advance between consecutive frames in samples.
    pub const fn hop(self) -> NonZeroUsize {
        self.hop
    }

    /// The number of frequency bins a real transform of this window produces.
    ///
    /// `window / 2 + 1`: the non-redundant half of the spectrum plus the Nyquist
    /// bin.
    pub const fn bins(self) -> usize {
        self.window.get() / 2 + 1
    }

    /// Frame origins in signal coordinates for a signal of length `len` under
    /// `policy`.
    ///
    /// A total function: it returns whatever frames the policy defines, including
    /// none when the signal cannot host a single frame (an interior policy over a
    /// too-short signal, or a signal of length zero). Under
    /// [`FramePolicy::PeriodicHannBoundary`] the first origin is negative
    /// (`1 - window`); a windower zero-pads any tap outside `0..len`.
    pub fn frame_starts(self, len: usize, policy: FramePolicy) -> Vec<isize> {
        let window = self.window.get();
        let hop = self.hop.get();
        match policy {
            FramePolicy::Interior => {
                let mut starts = Vec::new();
                if len < window {
                    return starts;
                }
                let mut start = 0usize;
                while start + window <= len {
                    starts.push(start as isize);
                    start += hop;
                }
                starts
            }
            FramePolicy::PeriodicHannBoundary => {
                if len < window {
                    return Vec::new();
                }
                // The left boundary frame observes sample zero at a non-zero
                // periodic-Hann tap; interior frames advance by the hop while the
                // window fits; a flush trailing frame closes any gap at the end.
                let mut starts = vec![1isize - window as isize];
                let mut start = 0usize;
                while start + window <= len {
                    starts.push(start as isize);
                    start += hop;
                }
                let final_start = (len - window) as isize;
                if starts.last().copied() != Some(final_start) {
                    starts.push(final_start);
                }
                starts
            }
        }
    }

    /// Frame origins re-expressed in the coordinates of a signal left-padded by
    /// `window - 1` zeros, under `policy`.
    ///
    /// The matmul-DFT half slices frames from a left-padded signal so every origin
    /// is non-negative; this shifts [`frame_starts`](Self::frame_starts) by
    /// `window - 1` into that frame of reference. Each returned start indexes the
    /// padded signal directly, and the frames are numerically identical to the
    /// signal-coordinate ones.
    pub fn padded_frame_starts(self, len: usize, policy: FramePolicy) -> Vec<usize> {
        let shift = self.window.get() - 1;
        self.frame_starts(len, policy)
            .into_iter()
            .map(|start| (start + shift as isize) as usize)
            .collect()
    }

    /// The number of frames a signal of length `len` yields under `policy`.
    ///
    /// Equal to `self.frame_starts(len, policy).len()` but without allocating.
    pub fn frame_count(self, len: usize, policy: FramePolicy) -> usize {
        let window = self.window.get();
        let hop = self.hop.get();
        if len < window {
            return 0;
        }
        // Interior frames: origins 0, hop, 2·hop, … while `start + window <= len`,
        // i.e. `start <= len - window`, which is `(len - window) / hop + 1` frames.
        let interior = (len - window) / hop + 1;
        match policy {
            FramePolicy::Interior => interior,
            FramePolicy::PeriodicHannBoundary => {
                // One leading boundary frame always; one trailing flush frame only
                // when the last interior origin missed `len - window`.
                let last_interior = (interior - 1) * hop;
                let flush = usize::from(last_interior != len - window);
                interior + 1 + flush
            }
        }
    }
}

/// Deserialization mirror routed through [`FrameSpec::new`].
///
/// A plain window/hop pair; the `#[serde(deny_unknown_fields)]` gate rejects stray
/// keys, and [`TryFrom`] funnels it through the validating constructor.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct FrameSpecRepr {
    window: NonZeroUsize,
    hop: NonZeroUsize,
}

impl TryFrom<FrameSpecRepr> for FrameSpec {
    type Error = DspError;

    fn try_from(repr: FrameSpecRepr) -> Result<Self> {
        Self::new(repr.window, repr.hop)
    }
}

impl From<FrameSpec> for FrameSpecRepr {
    fn from(spec: FrameSpec) -> Self {
        Self {
            window: spec.window,
            hop: spec.hop,
        }
    }
}

#[cfg(test)]
mod tests;
