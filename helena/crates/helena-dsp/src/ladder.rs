//! The multi-resolution ladder — one set of rungs the loss and the metric share.
//!
//! A [`SpectralLadder`] is a non-empty, validated sequence of [`FrameSpec`] rungs.
//! Multi-resolution STFT analysis reads the same signal at several window sizes:
//! short windows resolve transients, long windows resolve tonal and textural
//! structure. Both `helena-train`'s MR-STFT *loss* and `helena-eval`'s MR-STFT
//! *metric* iterate such a set and average across it; making the set one shared,
//! serializable type is what turns "the loss and the metric happen to use the same
//! windows" (today a single cross-validation test) into a shared definition.
//!
//! [`SpectralLadder::standard`] is the conventional 512/1024/2048-at-75%-overlap
//! set. It is bit-identical to both source constants: `helena-train`'s
//! `STANDARD = [(512,128),(1024,256),(2048,512)]` and `helena-eval`'s
//! `StftResolution::standard_set` (each `from_window`, i.e. `hop = window / 4`)
//! resolve to the same three pairs, so there is no divergence to reconcile here.

use serde::{Deserialize, Serialize};
use std::num::NonZeroUsize;

use crate::error::{DspError, Result};
use crate::frame::FrameSpec;

/// The conventional multi-resolution window sizes: 512, 1024, and 2048 samples.
const STANDARD_WINDOWS: [usize; 3] = [512, 1024, 2048];

/// A non-empty, validated set of multi-resolution analysis rungs.
///
/// Private field with a validating constructor: at least one rung. Deserialization
/// is routed through [`SpectralLadder::new`] by the `#[serde(try_from)]` gate, so a
/// ladder read from a config upholds the non-empty invariant (and each rung upholds
/// its own via [`FrameSpec`]'s gate).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "SpectralLadderRepr", into = "SpectralLadderRepr")]
pub struct SpectralLadder {
    rungs: Vec<FrameSpec>,
}

impl SpectralLadder {
    /// Build a ladder from explicit rungs.
    ///
    /// # Errors
    /// Returns [`DspError::Validation`] if `rungs` is empty. Each rung is already a
    /// validated [`FrameSpec`], so no per-rung check is repeated here.
    pub fn new(rungs: Vec<FrameSpec>) -> Result<Self> {
        if rungs.is_empty() {
            return Err(DspError::validation(
                "a spectral ladder needs at least one resolution",
            ));
        }
        Ok(Self { rungs })
    }

    /// The standard 512/1024/2048 ladder at 75% overlap.
    ///
    /// Uses [`FrameSpec::from_window`] for each window, so the hops are
    /// `128/256/512`. This construction cannot fail (the windows are valid
    /// literals), so it is infallible.
    pub fn standard() -> Self {
        let rungs = STANDARD_WINDOWS
            .into_iter()
            .map(|w| {
                let window = NonZeroUsize::new(w).expect("standard window literal is non-zero");
                FrameSpec::from_window(window).expect("standard window is a valid frame spec")
            })
            .collect();
        Self { rungs }
    }

    /// The rungs, shortest-window first in construction order.
    pub fn rungs(&self) -> &[FrameSpec] {
        &self.rungs
    }

    /// The number of rungs (always at least one).
    pub fn len(&self) -> usize {
        self.rungs.len()
    }

    /// Always `false`: a ladder is non-empty by construction.
    ///
    /// Present because Clippy expects an `is_empty` beside a `len`; it lets generic
    /// callers query the ladder without a special case.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// The largest analysis window across the rungs.
    ///
    /// The minimum signal length that can frame every rung: a shorter signal cannot
    /// host the widest window. A caller validates clip lengths against this at its
    /// trust boundary.
    pub fn max_window(&self) -> NonZeroUsize {
        self.rungs
            .iter()
            .map(|rung| rung.window())
            .max()
            .expect("a ladder has at least one rung")
    }
}

/// Deserialization mirror routed through [`SpectralLadder::new`].
///
/// A bare list of rungs; [`TryFrom`] funnels it through the non-empty gate. Each
/// element deserializes through [`FrameSpec`]'s own validation.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(transparent)]
struct SpectralLadderRepr {
    rungs: Vec<FrameSpec>,
}

impl TryFrom<SpectralLadderRepr> for SpectralLadder {
    type Error = DspError;

    fn try_from(repr: SpectralLadderRepr) -> Result<Self> {
        Self::new(repr.rungs)
    }
}

impl From<SpectralLadder> for SpectralLadderRepr {
    fn from(ladder: SpectralLadder) -> Self {
        Self {
            rungs: ladder.rungs,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frame::FramePolicy;

    fn nz(n: usize) -> NonZeroUsize {
        NonZeroUsize::new(n).unwrap()
    }

    #[test]
    fn new_rejects_empty() {
        assert!(matches!(
            SpectralLadder::new(vec![]),
            Err(DspError::Validation(_))
        ));
    }

    #[test]
    fn standard_is_the_source_triple() {
        // Bit-identical to `helena-train`'s STANDARD and `helena-eval`'s
        // standard_set: windows 512/1024/2048 with quarter hops.
        let ladder = SpectralLadder::standard();
        let pairs: Vec<(usize, usize)> = ladder
            .rungs()
            .iter()
            .map(|r| (r.window().get(), r.hop().get()))
            .collect();
        assert_eq!(pairs, vec![(512, 128), (1024, 256), (2048, 512)]);
    }

    #[test]
    fn max_window_is_the_widest_rung() {
        let ladder = SpectralLadder::standard();
        assert_eq!(ladder.max_window().get(), 2048);
    }

    #[test]
    fn len_and_is_empty_agree() {
        let ladder = SpectralLadder::standard();
        assert_eq!(ladder.len(), 3);
        assert!(!ladder.is_empty());
    }

    #[test]
    fn serde_round_trips_through_constructor() {
        let ladder = SpectralLadder::standard();
        let json = serde_json::to_string(&ladder).unwrap();
        let back: SpectralLadder = serde_json::from_str(&json).unwrap();
        assert_eq!(ladder, back);
    }

    #[test]
    fn serde_rejects_empty_ladder() {
        assert!(serde_json::from_str::<SpectralLadder>("[]").is_err());
    }

    #[test]
    fn serde_rejects_invalid_rung() {
        // A rung with hop > window fails FrameSpec's own gate during deserialization.
        let bad = r#"[{"window":16,"hop":32}]"#;
        assert!(serde_json::from_str::<SpectralLadder>(bad).is_err());
    }

    #[test]
    fn custom_ladder_frames_consistently() {
        let ladder = SpectralLadder::new(vec![FrameSpec::new(nz(16), nz(4)).unwrap()]).unwrap();
        let spec = ladder.rungs()[0];
        assert_eq!(
            spec.frame_count(64, FramePolicy::PeriodicHannBoundary),
            spec.frame_starts(64, FramePolicy::PeriodicHannBoundary)
                .len()
        );
    }
}
