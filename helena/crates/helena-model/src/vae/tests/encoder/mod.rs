use burn::prelude::*;

use crate::vae::{EncoderConfig, EncoderLatentLayout, EncoderStageConfig};

fn seeded_encoder(
    in_channels: usize,
    base: usize,
    latent: usize,
    stages: &[(usize, usize)],
    dilations: Vec<usize>,
    kernel: usize,
) -> crate::vae::Encoder {
    let device = crate::cpu_device();
    device.seed(0);
    let stages = stages
        .iter()
        .map(|&(c, r)| EncoderStageConfig::new(c, r))
        .collect();
    EncoderConfig::new(latent, stages)
        .with_in_channels(in_channels)
        .with_base_channels(base)
        .with_dilations(dilations)
        .with_kernel_size(kernel)
        .try_init(&device)
        .unwrap()
}

use crate::testutil::{max_abs_diff, signal};

mod output;
mod plan;
mod posterior;
mod streaming;
mod validation;
