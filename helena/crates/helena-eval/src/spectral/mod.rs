//! Multi-resolution STFT reconstruction distance and responsiveness.
//!
//! This module is host-side measurement only: deterministic, I/O-free, no Burn,
//! and no gradients. The differentiable MR-STFT training objective is a separate
//! gated concern.
//!
//! Framing, windowing, and the multi-resolution ladder are **not** defined here:
//! they live once in [`helena_dsp`] (refoundation axiom A8, "one spectral
//! vocabulary"), so the loss the trainer optimizes and the distance this module
//! measures are the same mathematics. A [`SpectralLadder`](helena_dsp::SpectralLadder)
//! of [`FrameSpec`](helena_dsp::FrameSpec) rungs drives a
//! [`StftAnalyzer`](helena_dsp::StftAnalyzer) for every transform; this module
//! owns only the *reductions* on top of those magnitudes (spectral convergence,
//! log-magnitude L1, spectral centroid).

mod metric;
mod pcm;
mod responsiveness;

pub use metric::SpectralDistance;
pub use responsiveness::{ReconstructionResponsiveness, ResponseAxis};

#[cfg(test)]
mod tests;
