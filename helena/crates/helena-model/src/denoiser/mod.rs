//! Denoiser contracts and the minimal MLP diffusion backbone.
//!
//! A diffusion backbone predicts velocity `v` from a noised latent `x_t`, one
//! [`NoiseLevel`](helena::diffusion::NoiseLevel), and per-frame conditioning. The public surface is the
//! static-dispatch [`Denoiser`] contract plus [`DenoiserConfig`] for checkpoint
//! reload skeletons. [`MlpDenoiser`] is the small channel-mixing implementation
//! used to pin the objective and sampler wiring before stronger backbones.
//!
//! See the `mod.adoc` design note in this directory for the rationale: why this
//! earns a trait (real polymorphism, a test seam, an evolving boundary) under
//! static dispatch, why the contract is v-shaped, and how `temporal_dim` and
//! `check_attention_budget` keep conditioning and resources type-safe. (A
//! backbone is required only to be a Burn `Module`; the keyed
//! [`weights`](crate::weights) format checks exact parameter coverage on reload,
//! so the old `PlainWeights` marker is gone.)

mod contract;
mod embedding;
mod mlp;

pub use contract::{
    Conditioning, Denoiser, DenoiserConfig, TemporalConditioning, validate_velocity,
};
pub use embedding::noise_embedding;
pub use mlp::{MlpDenoiser, MlpDenoiserConfig};

#[cfg(test)]
mod tests;
