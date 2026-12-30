use burn::nn::PaddingConfig1d;
use burn::nn::conv::{Conv1d, Conv1dConfig, ConvTranspose1d, ConvTranspose1dConfig};
use burn::prelude::*;

pub(super) const RES_KERNEL: usize = 3;
const SAMPLE_KERNEL: usize = 4;

pub(super) fn same_conv(c_in: usize, c_out: usize, device: &Device) -> Conv1d {
    let pad = (RES_KERNEL - 1) / 2;
    Conv1dConfig::new(c_in, c_out, RES_KERNEL)
        .with_padding(PaddingConfig1d::Explicit(pad, pad))
        .init(device)
}

pub(super) fn one_by_one(c_in: usize, c_out: usize, device: &Device) -> Conv1d {
    Conv1dConfig::new(c_in, c_out, 1).init(device)
}

pub(super) fn strided_conv(c_in: usize, c_out: usize, device: &Device) -> Conv1d {
    Conv1dConfig::new(c_in, c_out, SAMPLE_KERNEL)
        .with_stride(2)
        .with_padding(PaddingConfig1d::Explicit(1, 1))
        .init(device)
}

pub(super) fn upsample_conv(c_in: usize, c_out: usize, device: &Device) -> ConvTranspose1d {
    ConvTranspose1dConfig::new([c_in, c_out], SAMPLE_KERNEL)
        .with_stride(2)
        .with_padding(1)
        .init(device)
}
