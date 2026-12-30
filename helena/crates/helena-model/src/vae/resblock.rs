use burn::prelude::*;
use burn::tensor::activation::silu;
use helena::{CausalLayer, Result};

use crate::causal::{
    CausalConv1d, CausalConv1dCache, CausalConv1dConfig, CausalWeightNormalization,
};

/// Configuration for a [`CausalResBlock`].
///
/// A RAVE-lineage residual unit: a dilated temporal convolution followed by a
/// pointwise channel mix, both causal, summed with the input. `channels` is a
/// single width (not separate in/out) because the residual add requires the block
/// to preserve channels, so a mismatched width is made unrepresentable.
///
/// Construct through [`new`](Self::new) and `with_*` setters; the struct is
/// non-exhaustive so additive config fields do not become downstream source
/// breaks. Direct cross-crate struct literals are intentionally not the
/// construction contract for this unpublished model crate.
#[derive(Config, Debug)]
#[non_exhaustive]
pub struct CausalResBlockConfig {
    /// Channel width, preserved across the block.
    pub channels: usize,
    /// Temporal kernel of the dilated convolution.
    #[config(default = 3)]
    pub kernel_size: usize,
    /// Dilation of the temporal convolution; grows across a stack (1, 3, 9, ...)
    /// to widen the receptive field cheaply.
    #[config(default = 1)]
    pub dilation: usize,
    /// Whether both convolutions carry bias terms. `false` yields a bias-free unit;
    /// applies uniformly so a stack built from this config has no silently-biased
    /// layers.
    #[config(default = true)]
    pub bias: bool,
    /// Streaming-safe weight reparameterization applied to both convs.
    #[config(default = "CausalWeightNormalization::None")]
    pub weight_normalization: CausalWeightNormalization,
}

impl CausalResBlockConfig {
    /// Number of learned elements across the temporal and pointwise paths.
    pub(super) fn parameter_elements(&self) -> Option<usize> {
        self.temporal_config()
            .parameter_elements()?
            .checked_add(self.pointwise_config().parameter_elements()?)
    }

    /// Past samples each output depends on: the dilated convolution's
    /// `(kernel_size - 1) * dilation` (the pointwise mix adds none).
    pub fn left_context(&self) -> usize {
        (self.kernel_size - 1) * self.dilation
    }

    /// Validate via the underlying [`CausalConv1dConfig`], reusing its resource
    /// caps rather than duplicating them. The pointwise mix is trivially valid
    /// once `channels` is.
    pub fn validate(&self) -> Result<()> {
        self.temporal_config().validate()
    }

    fn temporal_config(&self) -> CausalConv1dConfig {
        CausalConv1dConfig::new(self.channels, self.channels, self.kernel_size)
            .with_dilation(self.dilation)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    fn pointwise_config(&self) -> CausalConv1dConfig {
        CausalConv1dConfig::new(self.channels, self.channels, 1)
            .with_bias(self.bias)
            .with_weight_normalization(self.weight_normalization)
    }

    /// The two [`CausalLayer`] plan descriptors this residual unit contributes,
    /// its dilated temporal conv then its pointwise channel mix, are both stride-1,
    /// so they add receptive field but no downsampling to the enclosing plan.
    /// Returns [`Error::Validation`](helena::Error::Validation) if a geometry field
    /// exceeds `u32`.
    pub fn plan_layers(&self) -> Result<[CausalLayer; 2]> {
        Ok([
            self.temporal_config().plan_layer()?,
            self.pointwise_config().plan_layer()?,
        ])
    }

    /// Validate and initialize on `device` (no panic path).
    ///
    /// Check both projections together before normalization can initialize either.
    pub fn try_init(&self, device: &Device) -> Result<CausalResBlock> {
        self.validate()?;
        crate::causal::validate_weight_capacity(
            "causal residual block",
            self.parameter_elements(),
            self.weight_normalization,
            device.settings().float_dtype,
        )?
        .commit(device)?;
        Ok(CausalResBlock {
            conv1: self.temporal_config().try_init(device)?,
            conv2: self.pointwise_config().try_init(device)?,
        })
    }
}

/// A causal, streaming-equivalent RAVE-lineage residual unit.
///
/// `out = x + conv₂(silu(conv₁(silu(x))))`, where `conv₁` is a dilated causal
/// convolution (temporal mixing) and `conv₂` is a pointwise causal convolution
/// (channel mixing). Pre-activation [`silu`], the channel-preserving residual
/// add, and both causal convolutions are each streaming-equivalent (cached or
/// pointwise), so the block as a whole is streaming-equivalent: its block-wise
/// [`forward_streaming`](Self::forward_streaming) output is a bit-exact slice of
/// [`forward`](Self::forward).
///
/// # No activation-time normalization
///
/// The block deliberately carries *no* GroupNorm/BatchNorm/InstanceNorm. Any
/// normalization that pools statistics over the time axis would make a block's
/// output depend on the block's temporal extent, breaking the streaming
/// equivalence the causal VAE is built on. Weight normalization is available as
/// a weight reparameterization because it does not read input-time statistics.
#[derive(Module, Debug)]
pub struct CausalResBlock {
    /// Dilated temporal convolution.
    conv1: CausalConv1d,
    /// Pointwise (kernel 1) channel mix; stateless, but cached uniformly with
    /// `conv1` so a future non-pointwise change cannot silently break streaming.
    conv2: CausalConv1d,
}

impl CausalResBlock {
    /// Past samples each output depends on; the block's algorithmic latency.
    pub fn left_context(&self) -> usize {
        self.conv1.left_context() + self.conv2.left_context()
    }

    pub(crate) fn addressable_streaming_output_frames(&self, frames: usize) -> Option<usize> {
        // The two SiLU activations preserve the conv input shapes, and the
        // residual addition preserves the shared shape of both paths.
        let frames = self.conv1.addressable_streaming_output_frames(frames)?;
        self.conv2.addressable_streaming_output_frames(frames)
    }

    /// Full-sequence forward (training). Channel- and length-preserving; output
    /// `t` depends only on inputs `<= t`. Expects `[batch, channels, time]`.
    pub fn forward(&self, x: Tensor<3>) -> Result<Tensor<3>> {
        self.conv1.validate_input(&x)?;
        self.conv2.validate_input(&x)?;
        Ok(self.forward_prevalidated(x))
    }

    pub(crate) fn input_conv(&self) -> &CausalConv1d {
        &self.conv1
    }

    pub(crate) fn forward_prevalidated(&self, x: Tensor<3>) -> Tensor<3> {
        let h = self.conv1.forward_prevalidated(silu(x.clone()));
        let h = self.conv2.forward_prevalidated(silu(h));
        x + h
    }

    /// Mint a zeroed cache for `batch` independent streams.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> CausalResBlockCache {
        self.empty_cache_with_dtype(batch, device, self.conv1.cache_dtype(device))
    }

    pub(crate) fn empty_cache_with_dtype(
        &self,
        batch: usize,
        device: &Device,
        dtype: burn::tensor::DType,
    ) -> CausalResBlockCache {
        CausalResBlockCache {
            conv1: self.conv1.empty_cache_with_dtype(batch, device, dtype),
            conv2: self.conv2.empty_cache_with_dtype(batch, device, dtype),
        }
    }

    /// Streaming forward (inference). Concatenating the outputs over any block
    /// decomposition of a signal reproduces [`forward`](Self::forward) on the
    /// whole signal.
    pub fn forward_streaming(
        &self,
        cache: &mut CausalResBlockCache,
        x: Tensor<3>,
    ) -> Result<Tensor<3>> {
        // Both convolutions preserve shape. Check both before advancing either.
        self.conv1.validate_streaming_input(&cache.conv1, &x)?;
        self.conv2.validate_streaming_input(&cache.conv2, &x)?;
        Ok(self.forward_streaming_prevalidated(cache, x))
    }

    pub(crate) fn forward_streaming_prevalidated(
        &self,
        cache: &mut CausalResBlockCache,
        x: Tensor<3>,
    ) -> Tensor<3> {
        let h = self
            .conv1
            .forward_streaming_prevalidated(&mut cache.conv1, silu(x.clone()));
        let h = self
            .conv2
            .forward_streaming_prevalidated(&mut cache.conv2, silu(h));
        x + h
    }
}

/// Per-stream rolling memory for [`CausalResBlock::forward_streaming`], bundling
/// the two convolutions' caches.
///
/// Like [`CausalConv1dCache`], it is per-stream mutable state kept out of the
/// [`Module`](burn::module::Module), so one block drives many independent streams
/// and the cache never reaches a checkpoint.
#[derive(Debug, Clone)]
pub struct CausalResBlockCache {
    conv1: CausalConv1dCache,
    conv2: CausalConv1dCache,
}

impl CausalResBlockCache {
    /// Reset to a fresh-stream (zeroed) state, so the next block behaves as a
    /// stream start. Idempotent.
    pub fn reset(&mut self) {
        self.conv1.reset();
        self.conv2.reset();
    }
}
