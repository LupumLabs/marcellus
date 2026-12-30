//! Few-step diffusion sampler for the continuous-latent prior.
//!
//! [`DiffusionGenerator`] wraps a trained [`crate::Denoiser`] backbone, the run's
//! frozen [`helena::LatentNorm`], and a
//! [`CosineSchedule`](helena::diffusion::CosineSchedule). It implements
//! [`helena::LatentGenerator<Continuous>`](helena::LatentGenerator) with
//! deterministic DDIM updates and classifier-free guidance in velocity space,
//! emitting a [`Latent<Continuous>`](helena::Latent) on the generator's
//! [`TimeBase`](helena::TimeBase).
//!
//! See the `mod.adoc` design note in this directory for the rationale: why step
//! count is independent of clip length, why the host owns the deterministic DDIM
//! chain, and how the CFG null pass stays truly unconditional yet is paid for
//! only when guidance is non-neutral.

mod generator;
mod runtime;

pub use generator::DiffusionGenerator;

#[cfg(test)]
mod tests;
