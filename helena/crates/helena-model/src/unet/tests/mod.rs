use std::num::NonZeroUsize;

use burn::prelude::*;
use burn::tensor::TensorData;

use helena::Error;
use helena::LatentGenerator;
use helena::diffusion::{CosineSchedule, NoiseLevel};

use crate::denoiser::{Conditioning, Denoiser, DenoiserConfig, TemporalConditioning};
use crate::sampler::DiffusionGenerator;

use super::config::MAX_WIDTH;
use super::*;

fn config(latent_dim: usize, cond_dim: usize, time_dim: usize) -> UNetDenoiserConfig {
    UNetDenoiserConfig::new(latent_dim, cond_dim, time_dim)
        .with_base_channels(8)
        .with_channel_mults(vec![1, 2])
        .with_blocks_per_stage(2)
        .with_emb_dim(16)
        .with_norm_groups(2)
}

fn denoiser(latent_dim: usize, cond_dim: usize, time_dim: usize) -> UNetDenoiser {
    let device = crate::cpu_device();
    device.seed(0);
    config(latent_dim, cond_dim, time_dim).init(&device)
}

fn tensor(shape: [usize; 2], data: Vec<f32>) -> Tensor<2> {
    Tensor::<2>::from_data(TensorData::new(data, shape), &crate::cpu_device())
}

fn ramp(shape: [usize; 2]) -> Tensor<2> {
    let [r, c] = shape;
    tensor(shape, (0..r * c).map(|i| i as f32 * 0.1 - 0.5).collect())
}

fn level(t: f32) -> NoiseLevel {
    CosineSchedule::default().level(t).unwrap()
}

mod attention;
mod forward;
mod integration;
mod validation;
