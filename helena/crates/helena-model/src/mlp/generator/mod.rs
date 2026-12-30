//! Baseline MLP generator adapter.

mod config;
mod input;
mod runtime;

pub use config::MlpGeneratorConfig;
pub use input::{
    TemporalSource, clip_conditioning, conditioning_vector, temporal_source, time_conditioned_input,
};
pub use runtime::MlpGenerator;

pub(crate) use input::{frame_count, guidance_scale, seed_and_temperature};
