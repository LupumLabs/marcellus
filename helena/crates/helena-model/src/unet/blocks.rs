use burn::nn::conv::{Conv1d, ConvTranspose1d};
use burn::nn::{GroupNorm, GroupNormConfig, Linear, LinearConfig, PaddingConfig1d};
use burn::prelude::*;
use burn::tensor::activation::silu;

use super::layers::RES_KERNEL;

#[derive(Config, Debug)]
pub(super) struct ResBlockConfig {
    channels: usize,
    dilation: usize,
    emb_dim: usize,
    norm_groups: usize,
}

impl ResBlockConfig {
    pub(super) fn init(&self, device: &Device) -> ResBlock {
        let pad = self.dilation * (RES_KERNEL - 1) / 2;
        let conv = |dev: &Device| {
            burn::nn::conv::Conv1dConfig::new(self.channels, self.channels, RES_KERNEL)
                .with_dilation(self.dilation)
                .with_padding(PaddingConfig1d::Explicit(pad, pad))
                .init(dev)
        };
        ResBlock {
            norm1: GroupNormConfig::new(self.norm_groups, self.channels).init(device),
            conv1: conv(device),
            film: LinearConfig::new(self.emb_dim, 2 * self.channels).init(device),
            norm2: GroupNormConfig::new(self.norm_groups, self.channels).init(device),
            conv2: conv(device),
            channels: self.channels,
        }
    }
}

#[derive(Module, Debug)]
pub(super) struct ResBlock {
    norm1: GroupNorm,
    conv1: Conv1d,
    film: Linear,
    norm2: GroupNorm,
    conv2: Conv1d,
    channels: usize,
}

impl ResBlock {
    pub(super) fn forward(&self, x: Tensor<3>, emb: Tensor<2>) -> Tensor<3> {
        let h = silu(self.norm1.forward(x.clone()));
        let h = self.conv1.forward(h);

        let film = self.film.forward(emb);
        let scale = film
            .clone()
            .narrow(1, 0, self.channels)
            .reshape([1, self.channels, 1]);
        let shift = film
            .narrow(1, self.channels, self.channels)
            .reshape([1, self.channels, 1]);
        let h = h.mul(scale.add_scalar(1.0)).add(shift);

        let h = silu(self.norm2.forward(h));
        let h = self.conv2.forward(h);
        x + h
    }
}

#[derive(Module, Debug)]
pub(super) struct UNetEncoderStage {
    pub(super) blocks: Vec<ResBlock>,
    pub(super) downsample: Conv1d,
}

#[derive(Module, Debug)]
pub(super) struct UNetDecoderStage {
    pub(super) upsample: ConvTranspose1d,
    pub(super) merge: Conv1d,
    pub(super) blocks: Vec<ResBlock>,
}
