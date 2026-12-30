use burn::prelude::Tensor;
use burn::tensor::TensorData;
use helena::{ClipDuration, Error, GenerationParams, GuidanceScale, LatentGenerator, SeedPolicy};

use crate::testutil::{conditioning, deterministic, time_base_hz};

use super::*;

fn generator(cond_dim: usize, latent_dim: usize, latent_hz: u32) -> MlpGenerator {
    let device = crate::cpu_device();
    device.seed(0);
    MlpGeneratorConfig::new(cond_dim, 8, latent_dim, time_base_hz(latent_hz))
        .init(&device)
        .unwrap()
}

/// Deterministic params at a chosen guidance scale (the guidance knob applied to a
/// zero-noise canvas).
fn at_guidance(guidance_scale: f32) -> GenerationParams {
    GenerationParams {
        duration: ClipDuration::new(1.0).unwrap(),
        seed: SeedPolicy::Deterministic,
        guidance: GuidanceScale::new(guidance_scale).unwrap(),
    }
}

mod generation;
mod validation;
mod weights;
