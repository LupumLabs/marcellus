use burn::module::Param;
use burn::nn::conv::Conv1d;
use burn::prelude::*;
use burn::tensor::module::conv1d;
use burn::tensor::ops::ConvOptions;
use helena::{Error, Result};

use super::config::CausalWeightNormalization;

pub(super) const WEIGHT_NORM_EPS: f32 = 1e-8;

/// A causal 1D convolution with a streaming-equivalent cached forward.
///
/// The underlying [`Conv1d`] is `Valid` (no internal padding); both forward
/// paths supply the `left_context` past samples explicitly, the full-sequence
/// path as zeros and the streaming path from a [`CausalConv1dCache`]. Sharing one
/// padding discipline across both paths is what makes the streamed output a
/// bit-exact slice of the full-sequence output (the cached-convolution guarantee
/// this primitive exists to provide).
///
/// `stride` selects the role. With `stride == 1` (the residual-stack default)
/// output length equals input length. With `stride > 1` this is a causal
/// *downsampler*: output length is `time.div_ceil(stride)`, output `t` depends
/// only on inputs at positions `<= t * stride`, and streaming blocks must be a
/// multiple of `stride` so cumulative input stays on the global stride grid (see
/// [`forward_streaming`](Self::forward_streaming)). The strided conv reuses the
/// stride-1 streaming core unchanged: same prepended history, same `Valid`
/// convolution, same `left_context`-wide cache, just keeping every `stride`-th
/// window.
#[derive(Module, Debug)]
pub struct CausalConv1d {
    conv: Conv1d,
    log_gain: Option<Param<Tensor<1>>>,
    #[module(skip)]
    weight_normalization: CausalWeightNormalization,
    /// `(kernel_size - 1) * dilation`; see [`super::CausalConv1dConfig::left_context`].
    left_context: usize,
    channels_in: usize,
    /// Temporal decimation factor; `1` is length-preserving.
    stride: usize,
}

impl CausalConv1d {
    pub(super) fn new(
        conv: Conv1d,
        left_context: usize,
        channels_in: usize,
        stride: usize,
        weight_normalization: CausalWeightNormalization,
    ) -> Self {
        let log_gain = match weight_normalization {
            CausalWeightNormalization::None => None,
            CausalWeightNormalization::PerOutputChannel => Some(Param::from_tensor(
                initial_log_gain(&conv.weight.val()).detach(),
            )),
        };
        Self {
            conv,
            log_gain,
            weight_normalization,
            left_context,
            channels_in,
            stride,
        }
    }

    /// Past samples each output depends on; the layer's algorithmic latency.
    pub fn left_context(&self) -> usize {
        self.left_context
    }

    /// Input channel width this layer expects.
    pub fn channels_in(&self) -> usize {
        self.channels_in
    }

    /// Temporal decimation factor; `1` is length-preserving.
    pub fn stride(&self) -> usize {
        self.stride
    }

    /// Check a batch-one cached forward and return its output frame count.
    pub(crate) fn addressable_streaming_output_frames(&self, frames: usize) -> Option<usize> {
        use burn::tensor::DType;

        if frames == 0 || !frames.is_multiple_of(self.stride) {
            return None;
        }
        let padded_frames = frames.checked_add(self.left_context)?;
        let output_frames = frames / self.stride;
        let weight = self.conv.weight.lazy_shape().dims::<3>();
        let channels_out = weight[0];
        // The padded input also bounds the block, cache and sliced context.
        let fits = |bytes| {
            float_shape_is_addressable(&[self.channels_in, padded_frames], bytes)
                && float_shape_is_addressable(&[channels_out, output_frames], bytes)
                && (self.log_gain.is_none() || float_shape_is_addressable(&weight, bytes))
        };

        // Resolve a lazy weight only when the answer depends on its precision.
        if fits(DType::F64.size()) {
            return Some(output_frames);
        }
        if !fits(DType::F16.size()) {
            return None;
        }
        let dtype = self.conv.weight.dtype();
        (dtype.is_float() && fits(dtype.size())).then_some(output_frames)
    }

    /// Full-sequence causal forward (training). Output length is
    /// `time.div_ceil(stride)` for any non-empty `time` (the causal left-pad plus
    /// the `Valid` stride-`S` convolution round the anchor count up, not down);
    /// output `t` depends only on inputs `<= t * stride`. Expects
    /// `[batch, channels_in, time]`. Streaming reproduces this forward exactly
    /// when the total length is a multiple of `stride` (the streaming contract;
    /// see [`forward_streaming`](Self::forward_streaming)).
    pub fn forward(&self, x: Tensor<3>) -> Result<Tensor<3>> {
        self.validate_input(&x)?;
        Ok(self.forward_prevalidated(x))
    }

    pub(crate) fn validate_input(&self, x: &Tensor<3>) -> Result<()> {
        let [batch, channels, frames] = x.dims();
        if channels != self.channels_in || batch == 0 || frames == 0 {
            return Err(Error::validation(format!(
                "expected a non-empty causal input with {} channels, got {:?}",
                self.channels_in,
                x.dims()
            )));
        }
        self.validate_precision(x.dtype())?;
        crate::validate_module_placement(self, &x.device(), x.dtype())
    }

    pub(super) fn validate_precision(&self, dtype: burn::tensor::DType) -> Result<()> {
        self.weight_normalization.validate_precision(dtype)
    }

    // Composed layers validate the entire parameter set before evaluation.
    pub(crate) fn forward_prevalidated(&self, x: Tensor<3>) -> Tensor<3> {
        let [batch, _, _] = x.dims();
        let context = self.zero_context(batch, &x.device(), x.dtype());
        self.run(context, x).0
    }

    /// Full-sequence causal forward with the learned bias excluded.
    pub(crate) fn forward_without_bias(&self, x: Tensor<3>) -> Tensor<3> {
        let [batch, _, _] = x.dims();
        if self.left_context == 0 {
            return self.forward_conv_without_bias(x);
        }
        let padded = Tensor::cat(vec![self.zero_context(batch, &x.device(), x.dtype()), x], 2);
        self.forward_conv_without_bias(padded)
    }

    /// Mint a zeroed cache for `batch` independent streams. A fresh cache
    /// reproduces the full-sequence forward's zero left-pad, so the first
    /// streamed block matches [`forward`](Self::forward) on that block.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> CausalConv1dCache {
        self.empty_cache_with_dtype(batch, device, self.cache_dtype(device))
    }

    pub(crate) fn cache_dtype(&self, device: &Device) -> burn::tensor::DType {
        let weight = &self.conv.weight;
        // A lazy initializer need not use the device default. Resolve its
        // precision only when allocating on the parameter's own device.
        if crate::same_execution_device(&weight.lazy_device(), device) {
            weight.dtype()
        } else {
            device.settings().float_dtype.into()
        }
    }

    pub(crate) fn empty_cache_with_dtype(
        &self,
        batch: usize,
        device: &Device,
        dtype: burn::tensor::DType,
    ) -> CausalConv1dCache {
        CausalConv1dCache {
            buffer: self.zero_context(batch, device, dtype),
        }
    }

    /// Streaming causal forward (inference). Consumes the cache's stored
    /// left-context, convolves, and refreshes the cache with the block's tail.
    /// Concatenating the outputs over any block decomposition of a signal
    /// reproduces [`forward`](Self::forward) on the whole signal.
    ///
    /// Reject incompatible caches, placement or partial stride periods before
    /// replacing history. Each block must stay on the global stride grid.
    pub fn forward_streaming(
        &self,
        cache: &mut CausalConv1dCache,
        x: Tensor<3>,
    ) -> Result<Tensor<3>> {
        self.validate_streaming_input(cache, &x)?;
        Ok(self.forward_streaming_prevalidated(cache, x))
    }

    pub(crate) fn validate_streaming_input(
        &self,
        cache: &CausalConv1dCache,
        x: &Tensor<3>,
    ) -> Result<()> {
        self.validate_input(x)?;
        let [batch, _, len] = x.dims();
        if !len.is_multiple_of(self.stride) {
            return Err(Error::validation(format!(
                "streaming block length {len} must be a multiple of stride {}",
                self.stride
            )));
        }
        let expected = [batch, self.channels_in, self.left_context];
        if cache.buffer.dims() != expected {
            return Err(Error::shape(
                expected.to_vec(),
                cache.buffer.dims().to_vec(),
            ));
        }
        crate::validate_tensor_placement(&cache.buffer, &x.device(), x.dtype(), "causal cache")
    }

    pub(crate) fn forward_streaming_prevalidated(
        &self,
        cache: &mut CausalConv1dCache,
        x: Tensor<3>,
    ) -> Tensor<3> {
        let (out, next) = self.run(cache.buffer.clone(), x);
        cache.buffer = next;
        out
    }

    /// Shared core of both forward paths: prepend `context`, convolve `Valid`,
    /// and return the output alongside the refreshed context (the last
    /// `left_context` input samples). A pointwise kernel has no memory, so the
    /// context passes through untouched.
    fn run(&self, context: Tensor<3>, x: Tensor<3>) -> (Tensor<3>, Tensor<3>) {
        if self.left_context == 0 {
            return (self.forward_conv(x), context);
        }
        let padded = Tensor::cat(vec![context, x], 2);
        let len = padded.dims()[2];
        let next = padded
            .clone()
            .narrow(2, len - self.left_context, self.left_context);
        (self.forward_conv(padded), next)
    }

    fn zero_context(&self, batch: usize, device: &Device, dtype: burn::tensor::DType) -> Tensor<3> {
        Tensor::zeros(
            [batch, self.channels_in, self.left_context],
            (device, dtype),
        )
    }

    fn forward_conv(&self, x: Tensor<3>) -> Tensor<3> {
        if matches!(self.weight_normalization, CausalWeightNormalization::None) {
            return self.conv.forward(x);
        }
        self.forward_conv_with_bias(x, self.conv.bias.as_ref().map(|bias| bias.val()))
    }

    fn forward_conv_without_bias(&self, x: Tensor<3>) -> Tensor<3> {
        self.forward_conv_with_bias(x, None)
    }

    fn forward_conv_with_bias(&self, x: Tensor<3>, bias: Option<Tensor<1>>) -> Tensor<3> {
        let weight = match self.weight_normalization {
            CausalWeightNormalization::None => self.conv.weight.val(),
            CausalWeightNormalization::PerOutputChannel => {
                let log_gain = self
                    .log_gain
                    .as_ref()
                    .expect("weight-normalized conv owns log_gain")
                    .val();
                normalized_weight(self.conv.weight.val(), log_gain)
            }
        };
        let options = ConvOptions::new([self.stride], [0], [self.conv.dilation], self.conv.groups);
        conv1d(x, weight, bias, options)
    }

    #[cfg(test)]
    pub(crate) fn raw_weight(&self) -> Tensor<3> {
        self.conv.weight.val()
    }

    pub(crate) fn has_bias(&self) -> bool {
        self.conv.bias.is_some()
    }
}

fn float_shape_is_addressable(dims: &[usize], element_bytes: usize) -> bool {
    dims.iter()
        .copied()
        .try_fold(1usize, usize::checked_mul)
        .and_then(|elements| elements.checked_mul(element_bytes))
        .is_some_and(|bytes| bytes <= isize::MAX as usize)
}

fn output_channel_norm(weight: Tensor<3>) -> Tensor<1> {
    let channels_out = weight.dims()[0];
    weight
        .square()
        .sum_dim(1)
        .sum_dim(2)
        .sqrt()
        .reshape([channels_out])
}

fn initial_log_gain(weight: &Tensor<3>) -> Tensor<1> {
    output_channel_norm(weight.clone())
        .clamp_min(WEIGHT_NORM_EPS)
        .log()
}

fn normalized_weight(weight_v: Tensor<3>, log_gain: Tensor<1>) -> Tensor<3> {
    let [channels_out, _, _] = weight_v.dims();
    let norm = output_channel_norm(weight_v.clone())
        .clamp_min(WEIGHT_NORM_EPS)
        .reshape([channels_out, 1, 1]);
    let gain = log_gain.exp().reshape([channels_out, 1, 1]);
    weight_v.div(norm).mul(gain)
}

/// Per-stream rolling memory for [`CausalConv1d::forward_streaming`].
///
/// Holds the last `left_context` input samples as `[batch, channels_in,
/// left_context]`. Kept out of the [`Module`](burn::module::Module) on purpose:
/// weights are immutable and shared across concurrent streams, whereas this is
/// mutable per-stream state. One model therefore drives many independent streams,
/// each owning its own cache, and the cache never reaches a checkpoint.
#[derive(Debug, Clone)]
pub struct CausalConv1dCache {
    buffer: Tensor<3>,
}

impl CausalConv1dCache {
    /// Reset to a fresh-stream (zeroed) state, so the next block behaves as a
    /// stream start. Idempotent.
    pub fn reset(&mut self) {
        let device = self.buffer.device();
        self.buffer = Tensor::zeros(self.buffer.dims(), (&device, self.buffer.dtype()));
    }
}
