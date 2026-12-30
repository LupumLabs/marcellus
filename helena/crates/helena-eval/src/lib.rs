//! # helena-eval — objective evaluation metrics
//!
//! The home for evaluation metrics that carry eval-only dependencies, kept out of
//! the `helena` core vocabulary so the core stays backend- and FFT-free. The
//! dependency-free metrics (latent diagnostics, time-domain audio quality) live in
//! [`helena::eval`]; this crate owns the ones that need a spectral transform, which
//! it draws from [`helena_dsp`] — the *one spectral vocabulary* (refoundation axiom
//! A8), so the distance this crate measures and the loss the trainer optimizes are
//! the same mathematics.
//!
//! ## Crate map
//! - [`spectral`] — [`SpectralDistance`], the multi-resolution STFT (MR-STFT)
//!   reconstruction distance between a reference and a candidate [`Pcm`], and
//!   [`ReconstructionResponsiveness`], whether a decoder's outputs track their
//!   inputs (PRD §16.2 audio quality). Both drive `helena-dsp`'s
//!   [`StftAnalyzer`](helena_dsp::StftAnalyzer) over a shared
//!   [`SpectralLadder`](helena_dsp::SpectralLadder).
//! - [`fidelity`] — the *per-stratum fidelity profile*: axis-separated
//!   diagnostics of a reconstruction against a [`helena::Probe`]'s analytic
//!   structure (harmonic lines, beat onsets, formant bands, noise floor),
//!   reported separately, never blended.
//! - [`synth`] — host-side acceptance diagnostics for the trained continuous
//!   VAE control surface (`SYNTH-9`): active-rank summary, sweep continuity,
//!   OOD-KL shift, local finite-difference sensitivity, and runtime RTF/jitter.
//!
//! ## Scope
//! These are *host-side measurement* metrics: total, deterministic, I/O-free, no
//! gradients, no Burn. The MR-STFT *training objective* the research briefs discuss
//! (a decoded-audio auxiliary loss back through a differentiable frozen decoder) is
//! a separate, gated concern: it needs the STFT in Burn tensor space under autodiff
//! (`helena-dsp`'s `burn` feature), which this crate does not enable.
//!
//! [`Pcm`]: helena::Pcm

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![deny(rustdoc::broken_intra_doc_links)]
#![warn(missing_debug_implementations)]

pub mod fidelity;
pub mod spectral;
pub mod synth;

pub use fidelity::{FidelityProfile, LayerFidelity, StratumFidelity};
pub use spectral::{ReconstructionResponsiveness, ResponseAxis, SpectralDistance};
pub use synth::{
    ActiveLatentDiagnostic, LocalSensitivity, OodKlProbe, RuntimeObservation, RuntimePerformance,
    SweepContinuity,
};
