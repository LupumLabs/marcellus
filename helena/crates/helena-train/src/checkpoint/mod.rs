//! Checkpoint persistence for training artifacts.
//!
//! A checkpoint sidecar is the commit point. Weights are staged under a fresh
//! sibling filename first, and the JSON sidecar naming that blob is published
//! atomically last.

mod baseline;
mod diffusion;
mod vae;

pub use baseline::load_generator;
pub use diffusion::{
    DIFFUSION_META_FILE, DiffusionCheckpointMeta, load_diffusion_generator, load_diffusion_prior,
};
pub use helena_model::{
    CheckpointMeta, META_FILE, RESIDUAL_PROBE_META_FILE, ResidualProbeCheckpointMeta,
    VAE_META_FILE, VaeCheckpointMeta, load_residual_probe, load_vae,
};
pub(crate) use vae::{VaeCheckpointSaveSpec, save_vae_params};

#[cfg(test)]
mod tests;
