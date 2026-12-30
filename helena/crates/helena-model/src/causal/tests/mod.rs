use burn::prelude::*;
use burn::tensor::TensorData;

use super::config::{MAX_CHANNELS, MAX_DILATION, MAX_KERNEL, MAX_STRIDE};
use super::*;

fn seeded_conv(channels: usize, kernel: usize, dilation: usize) -> CausalConv1d {
    let device = crate::cpu_device();
    device.seed(0);
    CausalConv1dConfig::new(channels, channels, kernel)
        .with_dilation(dilation)
        .try_init(&device)
        .unwrap()
}

fn seeded_weight_norm_conv(channels: usize, kernel: usize, dilation: usize) -> CausalConv1d {
    let device = crate::cpu_device();
    device.seed(0);
    CausalConv1dConfig::new(channels, channels, kernel)
        .with_dilation(dilation)
        .with_weight_normalization(CausalWeightNormalization::PerOutputChannel)
        .try_init(&device)
        .unwrap()
}

fn seeded_strided_conv(
    channels: usize,
    kernel: usize,
    dilation: usize,
    stride: usize,
) -> CausalConv1d {
    let device = crate::cpu_device();
    device.seed(0);
    CausalConv1dConfig::new(channels, channels, kernel)
        .with_dilation(dilation)
        .with_stride(stride)
        .try_init(&device)
        .unwrap()
}

fn seeded_weight_norm_strided_conv(
    channels: usize,
    kernel: usize,
    dilation: usize,
    stride: usize,
) -> CausalConv1d {
    let device = crate::cpu_device();
    device.seed(0);
    CausalConv1dConfig::new(channels, channels, kernel)
        .with_dilation(dilation)
        .with_stride(stride)
        .with_weight_normalization(CausalWeightNormalization::PerOutputChannel)
        .try_init(&device)
        .unwrap()
}

fn seeded_up_conv(
    channels_in: usize,
    channels_out: usize,
    kernel: usize,
    stride: usize,
    dilation: usize,
) -> CausalConvUp1d {
    let device = crate::cpu_device();
    device.seed(0);
    CausalConvUp1dConfig::new(channels_in, channels_out, kernel, stride)
        .with_dilation(dilation)
        .try_init(&device)
        .unwrap()
}

fn seeded_weight_norm_up_conv(
    channels_in: usize,
    channels_out: usize,
    kernel: usize,
    stride: usize,
    dilation: usize,
) -> CausalConvUp1d {
    let device = crate::cpu_device();
    device.seed(0);
    CausalConvUp1dConfig::new(channels_in, channels_out, kernel, stride)
        .with_dilation(dilation)
        .with_weight_normalization(CausalWeightNormalization::PerOutputChannel)
        .try_init(&device)
        .unwrap()
}

pub(super) use crate::testutil::{max_abs_diff, signal};

mod equivalence;
mod gradient;
mod stack;
mod strided;
mod upsample;
mod validation;
