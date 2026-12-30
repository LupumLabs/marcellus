//! The crate's one closed error vocabulary.
//!
//! `DspError` covers configuration, signal dimensions and tensor placement.
//! Callers translate these errors at the crate boundary, keeping the spectral
//! vocabulary independent of `helena`.

use thiserror::Error;

/// The failure modes of the spectral vocabulary.
#[derive(Clone, Debug, Error, PartialEq, Eq)]
#[non_exhaustive]
pub enum DspError {
    /// A scalar, ordering or placement invariant was violated.
    ///
    /// Used where the failure is best explained in prose (for example a window
    /// smaller than [`crate::frame::MIN_WINDOW`] or a hop that would not overlap
    /// adjacent Hann frames).
    #[error("{0}")]
    Validation(String),

    /// A frame specification's hop exceeds its window, so adjacent Hann frames
    /// would not overlap.
    ///
    /// Structured so the offending pair is inspectable: `window` is the analysis
    /// length and `hop` the advance between frames.
    #[error("STFT hop {hop} must not exceed window {window}; Hann-windowed frames must overlap")]
    HopExceedsWindow {
        /// The analysis-window length in samples.
        window: usize,
        /// The advance between consecutive frames in samples.
        hop: usize,
    },

    /// A signal was shorter than the analysis window that must frame it.
    ///
    /// Structured so both lengths are inspectable: `window` is the analysis
    /// length and `len` the signal length that could not accommodate it.
    #[error("STFT window of {window} samples exceeds the signal length {len}")]
    WindowExceedsSignal {
        /// The analysis-window length in samples.
        window: usize,
        /// The signal length in samples.
        len: usize,
    },

    /// A band buffer does not contain the frame count implied by the signal.
    #[error("subband {band} has {actual} frames; expected {expected}")]
    SubbandLengthMismatch {
        /// Zero-based subband index.
        band: usize,
        /// Frame count implied by the original signal length.
        expected: usize,
        /// Frame count supplied by the caller.
        actual: usize,
    },
}

impl DspError {
    /// Build a [`DspError::Validation`] from anything displayable.
    ///
    /// The house shorthand for the prose-message arm, mirroring the core crate's
    /// `Error::validation`.
    pub fn validation(message: impl Into<String>) -> Self {
        Self::Validation(message.into())
    }
}

/// The crate's result alias.
pub type Result<T> = core::result::Result<T, DspError>;
