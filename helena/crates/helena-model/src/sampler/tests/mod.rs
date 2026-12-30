use std::num::NonZeroUsize;

use burn::prelude::*;

use helena::diffusion::{CosineSchedule, GuidanceInterval, GuidanceSchedule, NoiseLevel};
use helena::{Conditioning, Error, LatentGenerator, LatentNorm};

use crate::denoiser::{
    Conditioning as DeviceConditioning, Denoiser, MlpDenoiser, MlpDenoiserConfig,
};
use crate::testutil::{conditioning, deterministic, time_base_hz};

use super::generator::MAX_STEPS;
use super::*;

fn steps() -> NonZeroUsize {
    NonZeroUsize::new(8).unwrap()
}

fn identity_norm(dim: usize) -> LatentNorm {
    LatentNorm::new(vec![0.0; dim], vec![1.0; dim], LatentNorm::DEFAULT_EPS).unwrap()
}

fn generator(latent_dim: usize, cond_dim: usize, latent_hz: u32) -> DiffusionGenerator {
    let device = crate::cpu_device();
    device.seed(0);
    let denoiser = MlpDenoiserConfig::new(latent_dim, cond_dim, 8, 16).init(&device);
    DiffusionGenerator::new(
        denoiser,
        identity_norm(latent_dim),
        CosineSchedule::default(),
        time_base_hz(latent_hz),
        steps(),
    )
    .unwrap()
}

mod backbone;
mod generation;
mod guidance;
mod validation;
