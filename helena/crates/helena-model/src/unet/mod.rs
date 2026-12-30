//! Conv-dominant 1D U-Net denoiser backbone.
//!
//! [`UNetDenoiser`] is the latent-field backbone behind the shared
//! [`crate::Denoiser`] contract. [`UNetDenoiserConfig`] validates the architecture
//! and builds a Burn module whose parameters remain plain weights for the shared
//! checkpoint format.
//!
//! See the `mod.adoc` design note in this directory for the rationale: why a
//! conv-dominant U-Net (not a DiT) for this regime, and how coarse-scale
//! cross-attention stays opt-in and byte-compatible.

mod attention;
mod blocks;
mod config;
mod layers;
mod model;

pub use config::UNetDenoiserConfig;
pub use model::UNetDenoiser;

#[cfg(test)]
mod tests;
