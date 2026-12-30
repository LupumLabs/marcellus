use std::num::{NonZeroU32, NonZeroUsize};
use std::path::Path;

use helena::diffusion::{CosineSchedule, GuidanceSchedule};
use helena::{
    ClipDuration, Conditioning, Error, GenerationParams, GlobalLatent, LatentGenerator, LatentNorm,
    RecipeFingerprint, SampleRate, Tensor as HostTensor, TimeBase,
};
use helena_model::{
    DiffusionGenerator, MAX_SIDECAR_BYTES, MlpConfig, MlpDenoiserConfig, MlpGenerator,
    MlpGeneratorConfig,
};

use super::*;

/// Deterministic generation parameters for a `seconds`-long clip (replayable baseline).
fn deterministic(seconds: f32) -> GenerationParams {
    GenerationParams::deterministic(ClipDuration::new(seconds).unwrap())
}

/// A single-item `z_global` conditioning.
fn conditioning(values: impl Into<Vec<f32>>) -> Conditioning {
    let values = values.into();
    let global = GlobalLatent::new(HostTensor::new([1, values.len()], values).unwrap()).unwrap();
    Conditioning::new().with_global(global)
}

fn identity_norm(dim: usize) -> LatentNorm {
    LatentNorm::new(vec![0.0; dim], vec![1.0; dim], LatentNorm::DEFAULT_EPS).unwrap()
}

fn steps() -> NonZeroUsize {
    NonZeroUsize::new(8).unwrap()
}

/// A test recipe fingerprint minted through serde (transparent `sha256:` form).
fn recipe(tag: &str) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(helena::provenance::sha256_hex(
        tag.as_bytes()
    )))
    .expect("valid sha256 fingerprint")
}

/// A latent clock at `frames_per_second = rate` (stride 1), for the reload paths that
/// used a bare `latent_hz`.
fn latent_clock(fps: u32) -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(fps).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

mod baseline;
mod diffusion;
mod safety;
mod vae;
