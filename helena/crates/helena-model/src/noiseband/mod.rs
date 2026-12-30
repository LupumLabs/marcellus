//! Filtered-noise synthesis: per-band amplitude envelopes to waveform.
//!
//! [`NoiseBandSynth`] is the decoder output stage of the streaming causal VAE: it
//! sums a bank of fixed, band-limited noises, each scaled by a time-varying
//! amplitude the decoder predicts. Output `= Σ_b a_b(t) · n_b(t)`. The log-spaced
//! FIR filterbank and the seeded noise excitation are *fixed* and gradient-free, so
//! synthesis is a deterministic, differentiable backend (gradients reach the
//! amplitudes, not the noise); it carries no trainable weights and is not a
//! [`Module`](burn::module::Module), the same shape as `helena-train`'s MR-STFT loss.
//!
//! Why filtered noise rather than a raw-waveform decoder: a NoiseBand decoder
//! interpolates textures more smoothly than a waveform autoencoder (DAFx25), and
//! smooth morphing is the product. See the `mod.adoc` design note for the DSP
//! rationale and `todos.adoc` `SYNTH~1` (SYNTH-4b) for where this sits in the epic.
//!
//! Reimplemented from the published method (NoiseBandNet / DDSP filtered noise),
//! never from CC-BY-NC weights or code.

mod amplitudes;
mod config;
mod filterbank;
mod synth;

pub use amplitudes::BandedAmplitudes;
pub use config::{NoiseBandExcitation, NoiseBandSynthConfig};
pub use synth::NoiseBandSynth;
