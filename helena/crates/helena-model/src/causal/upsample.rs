use burn::prelude::*;
use helena::Result;

use super::conv::{CausalConv1d, CausalConv1dCache};

/// A causal *upsampling* convolution: the synthesis counterpart to the strided
/// [`CausalConv1d`], expanding the temporal rate by `stride`.
///
/// Realized as a sub-pixel (polyphase) convolution rather than a
/// [`ConvTranspose1d`](burn::nn::conv::ConvTranspose1d). A stride-1
/// [`CausalConv1d`] fans the input out to `channels_out * stride` channels, then
/// a phase shuffle interleaves those channels into `stride` consecutive output
/// samples per input frame:
/// `out[.., c, t * stride + p] = inner[.., c * stride + p, t]`.
///
/// Two reasons this beats a transposed convolution here:
///
/// * The upsampling is a *stateless* reshape over the already-proven stride-1
///   primitive, so block-wise [`forward_streaming`](Self::forward_streaming) is a
///   bit-exact slice of the full-sequence [`forward`](Self::forward) for free,
///   inheriting the cached-convolution guarantee; the cache is just the inner
///   convolution's [`CausalConv1dCache`]. A transposed convolution would instead
///   need bespoke stride-phase cache bookkeeping.
/// * Sub-pixel upsampling avoids the checkerboard artifacts transposed
///   convolutions are prone to.
///
/// Unlike the strided downsampler, the input block length is unconstrained: the
/// input is at the low (latent) rate and each input frame expands to exactly
/// `stride` outputs, so a block never splits a stride period. See the `mod.adoc`.
#[derive(Module, Debug)]
pub struct CausalConvUp1d {
    /// `channels_in -> channels_out * stride`, stride 1: emits the `stride`
    /// polyphase phases of every output channel.
    inner: CausalConv1d,
    channels_out: usize,
    stride: usize,
}

impl CausalConvUp1d {
    pub(super) fn new(inner: CausalConv1d, channels_out: usize, stride: usize) -> Self {
        Self {
            inner,
            channels_out,
            stride,
        }
    }

    /// Past *input* frames each output depends on (at the pre-upsampling rate);
    /// the layer's algorithmic latency.
    pub fn left_context(&self) -> usize {
        self.inner.left_context()
    }

    /// Temporal upsampling factor.
    pub fn stride(&self) -> usize {
        self.stride
    }

    pub(super) fn addressable_streaming_output_frames(&self, frames: usize) -> Option<usize> {
        let frames = self.inner.addressable_streaming_output_frames(frames)?;
        // The phase shuffle preserves the inner output's checked element count.
        frames.checked_mul(self.stride)
    }

    /// Full-sequence causal forward (training). Maps `[batch, channels_in, time]`
    /// to `[batch, channels_out, time * stride]`; output `t * stride + p` depends
    /// only on inputs at frames `<= t`.
    pub fn forward(&self, x: Tensor<3>) -> Result<Tensor<3>> {
        Ok(self.shuffle(self.inner.forward(x)?))
    }

    pub(super) fn input_conv(&self) -> &CausalConv1d {
        &self.inner
    }

    pub(super) fn forward_prevalidated(&self, x: Tensor<3>) -> Tensor<3> {
        self.shuffle(self.inner.forward_prevalidated(x))
    }

    /// Mint a zeroed cache for `batch` independent streams; delegates to the inner
    /// convolution, so a fresh cache reproduces the full-sequence forward's zero
    /// left-pad.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> CausalConv1dCache {
        self.inner.empty_cache(batch, device)
    }

    /// Streaming causal forward (inference). Concatenating the outputs over any
    /// block decomposition of the input reproduces [`forward`](Self::forward) on
    /// the whole input. The input block length is unconstrained (each input frame
    /// yields exactly `stride` outputs, so blocks never split a stride period).
    pub fn forward_streaming(
        &self,
        cache: &mut CausalConv1dCache,
        x: Tensor<3>,
    ) -> Result<Tensor<3>> {
        Ok(self.shuffle(self.inner.forward_streaming(cache, x)?))
    }

    pub(super) fn forward_streaming_prevalidated(
        &self,
        cache: &mut CausalConv1dCache,
        x: Tensor<3>,
    ) -> Tensor<3> {
        self.shuffle(self.inner.forward_streaming_prevalidated(cache, x))
    }

    /// Interleave the fanned-out channels into the time axis:
    /// `[batch, channels_out * stride, frames] -> [batch, channels_out, frames * stride]`.
    /// The row-major reshape splits the channel axis into `(channels_out, stride)`;
    /// swapping `stride` past `frames` lays the `stride` phases consecutively in
    /// time. Every op is autodiff-backed, so gradients reach the inner weights.
    fn shuffle(&self, y: Tensor<3>) -> Tensor<3> {
        let [batch, _, frames] = y.dims();
        y.reshape([batch, self.channels_out, self.stride, frames])
            .swap_dims(2, 3)
            .reshape([batch, self.channels_out, frames * self.stride])
    }
}
