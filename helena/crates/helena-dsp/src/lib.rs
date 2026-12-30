//! # helena-dsp — one spectral vocabulary
//!
//! The single home for framing, filterbanks, windows, and the multi-resolution
//! ladder, so the loss a model trains on and the distance it is scored against
//! are the *same mathematics* (refoundation axiom A8). Two halves of the
//! workspace need a short-time spectral transform: `helena-train`'s
//! differentiable MR-STFT loss (a matmul DFT) and `helena-eval`'s
//! MR-STFT metric (which wants a fast `realfft`). Historically each carried its
//! own copy of the framing, window, and resolution ladder, and a single
//! cross-validation test stood between them and silent drift. This crate makes
//! the shared parts *one definition*.
//!
//! ## The two halves share host-side definitions
//! The host modules are the source of truth, and both halves are expressed over
//! them:
//! - [`frame`] — [`FrameSpec`] (validated window/hop) and the frame-start/count
//!   arithmetic, parameterized by a [`FramePolicy`] (the one boundary decision the
//!   two halves must agree on).
//! - [`window`] — the periodic [`hann`](window::hann) window, one `f64`-internal
//!   definition.
//! - [`dft`] — the host real-DFT cosine/sine bases and a reference host DFT, the
//!   exact numbers the differentiable half uploads.
//! - [`ladder`] — [`SpectralLadder`], the validated, serializable multi-resolution
//!   rungs (its [`standard`](SpectralLadder::standard) set is bit-identical to both
//!   source constants).
//! - [`haar`] — a concrete four-band perfect-reconstruction wavelet packet and
//!   its bounded streaming analyzer.
//!
//! The two feature-gated halves consume those definitions:
//! - `feature = "burn"` → [`diff`], the differentiable matmul-DFT transform
//!   [`DftBasis`] on a Burn device.
//! - `feature = "fft"` → [`fft`], the fast `realfft` [`StftAnalyzer`].
//!
//! ## What lives here, and what does not
//! Only the *transform vocabulary*: framing, windowing, and the DFT/FFT that turn a
//! signal into spectra. The *reductions* built on it stay with their owners — the
//! spectral-convergence and log-magnitude-L1 loss terms in `helena-train`, the
//! `SpectralDistance` metric in `helena-eval`. This crate is total, deterministic,
//! and I/O-free (A7): no filesystem, no clock, and no device in its host half. It
//! does not depend on the `helena` core crate, so it can sit between the core and
//! the model/eval layers without a cycle.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![deny(rustdoc::broken_intra_doc_links)]
#![warn(missing_debug_implementations)]

pub mod dft;
pub mod error;
pub mod frame;
pub mod haar;
pub mod ladder;
pub mod window;

#[cfg(feature = "burn")]
pub mod diff;
#[cfg(feature = "fft")]
pub mod fft;

pub use error::{DspError, Result};
pub use frame::{FramePolicy, FrameSpec, MIN_WINDOW};
pub use haar::{
    HAAR_ANALYSIS_DELAY, HAAR_BANDS, HAAR_DECIMATION, HaarAnalysisTail, HaarAnalyzer, HaarBand,
    HaarBandNormalization, HaarBands, HaarFilterbank, HaarFrame, HaarNormalization,
    HaarNormalizationFingerprint, HaarNormalizationFitter, MAX_HAAR_NORMALIZATION_FRAMES,
};
pub use ladder::SpectralLadder;

#[cfg(feature = "burn")]
pub use diff::DftBasis;
#[cfg(feature = "fft")]
pub use fft::StftAnalyzer;
