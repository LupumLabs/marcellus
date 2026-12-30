//! Baseline MLP models and generator adapter.
//!
//! The raw [`Mlp`] is a Burn module. [`MlpGenerator`] wraps it
//! as a [`helena::LatentGenerator<Continuous>`](helena::LatentGenerator) by
//! appending a normalized frame time to one clip-level conditioning vector; it
//! emits a [`Latent<Continuous>`](helena::Latent) (a [`FrameSeq`](helena::FrameSeq)
//! payload on the generator's [`TimeBase`](helena::TimeBase)).

mod generator;
mod model;

pub use generator::{
    MlpGenerator, MlpGeneratorConfig, TemporalSource, clip_conditioning, conditioning_vector,
    temporal_source, time_conditioned_input,
};
pub(crate) use generator::{frame_count, guidance_scale, seed_and_temperature};
pub use model::{Mlp, MlpConfig};

#[cfg(test)]
mod tests;
