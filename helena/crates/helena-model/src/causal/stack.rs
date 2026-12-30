use std::sync::atomic::{AtomicU64, Ordering};

use burn::prelude::*;
use burn::tensor::DType;
use helena::{Error, Result};

use super::conv::{CausalConv1d, CausalConv1dCache};
use super::upsample::CausalConvUp1d;
use crate::vae::{CausalResBlock, CausalResBlockCache};

/// Process-global source of stack instance ids. Monotonic and side-effect-free
/// (no wall-clock, no RNG), so two separately built stacks — even topologically
/// identical twins — never share an id, while a *clone* of one stack keeps its
/// id (a clone is the same instance logically). This is the brand a
/// [`CausalStackCache`] carries so it cannot be replayed against a different
/// stack.
static NEXT_STACK_ID: AtomicU64 = AtomicU64::new(1);

fn next_stack_id() -> u64 {
    NEXT_STACK_ID.fetch_add(1, Ordering::Relaxed)
}

/// One layer of a [`CausalStack`]: any of the streaming-equivalent causal
/// primitives. A closed enum (not a `dyn` seam) so the streaming path stays
/// monomorphized and the cache type is derived structurally, one variant per
/// layer kind.
///
/// The variants are convolution modules of naturally different sizes (a residual
/// unit owns two convs); boxing the larger to equalize them would add heap
/// indirection on the hot streaming path the refoundation keeps monomorphized for
/// exactly that reason, so the size disparity is accepted deliberately.
#[derive(Module, Debug)]
#[allow(clippy::large_enum_variant)]
pub enum StackLayer {
    /// A stride-1 residual or strided downsampling convolution.
    Conv(CausalConv1d),
    /// A RAVE-lineage residual unit.
    ResBlock(CausalResBlock),
    /// A sub-pixel causal upsampler.
    Up(CausalConvUp1d),
}

impl StackLayer {
    fn input_conv(&self) -> &CausalConv1d {
        match self {
            Self::Conv(conv) => conv,
            Self::ResBlock(block) => block.input_conv(),
            Self::Up(up) => up.input_conv(),
        }
    }

    /// Temporal decimation this layer contributes to the stack's streaming
    /// block modulus. Only a strided [`CausalConv1d`] decimates; residual units
    /// and upsamplers keep or raise the rate and so contribute `1`.
    fn stride(&self) -> usize {
        match self {
            StackLayer::Conv(conv) => conv.stride(),
            StackLayer::ResBlock(_) | StackLayer::Up(_) => 1,
        }
    }

    fn empty_cache(&self, batch: usize, device: &Device, dtype: DType) -> CausalLayerCache {
        match self {
            StackLayer::Conv(conv) => {
                CausalLayerCache::Conv(conv.empty_cache_with_dtype(batch, device, dtype))
            }
            StackLayer::ResBlock(block) => {
                CausalLayerCache::ResBlock(block.empty_cache_with_dtype(batch, device, dtype))
            }
            StackLayer::Up(up) => {
                CausalLayerCache::Up(up.input_conv().empty_cache_with_dtype(batch, device, dtype))
            }
        }
    }

    fn forward(&self, x: Tensor<3>) -> Tensor<3> {
        match self {
            StackLayer::Conv(conv) => conv.forward_prevalidated(x),
            StackLayer::ResBlock(block) => block.forward_prevalidated(x),
            StackLayer::Up(up) => up.forward_prevalidated(x),
        }
    }

    /// Streaming forward through the matching cache slot. The slot's kind is
    /// checked against the layer's kind so a cache assembled by hand for the
    /// wrong layer cannot silently feed the wrong primitive.
    fn forward_streaming(&self, slot: &mut CausalLayerCache, x: Tensor<3>) -> Result<Tensor<3>> {
        match (self, slot) {
            (StackLayer::Conv(conv), CausalLayerCache::Conv(cache)) => {
                Ok(conv.forward_streaming_prevalidated(cache, x))
            }
            (StackLayer::ResBlock(block), CausalLayerCache::ResBlock(cache)) => {
                Ok(block.forward_streaming_prevalidated(cache, x))
            }
            (StackLayer::Up(up), CausalLayerCache::Up(cache)) => {
                Ok(up.forward_streaming_prevalidated(cache, x))
            }
            _ => Err(Error::validation(
                "streaming cache slot kind does not match its layer: the cache was not \
                 minted by `empty_cache` on this stack",
            )),
        }
    }
}

/// One layer's per-stream rolling memory, minted alongside its layer. Kept out
/// of the [`Module`](burn::module::Module) like every causal cache, so one stack
/// drives many independent streams and the cache never reaches a checkpoint.
#[derive(Debug, Clone)]
#[allow(
    clippy::large_enum_variant,
    reason = "Keep slots contiguous with no per-layer allocation when cloning a stream cache"
)]
enum CausalLayerCache {
    Conv(CausalConv1dCache),
    ResBlock(CausalResBlockCache),
    Up(CausalConv1dCache),
}

impl CausalLayerCache {
    fn reset(&mut self) {
        match self {
            CausalLayerCache::Conv(cache) | CausalLayerCache::Up(cache) => cache.reset(),
            CausalLayerCache::ResBlock(cache) => cache.reset(),
        }
    }
}

/// A sequential container over causal layers, streaming-correct by construction.
///
/// The refoundation's replacement for the old hand-zipped `Vec<Stage>` /
/// `Vec<StageCache>` plumbing (A4). The stack owns its ordered layers, *derives*
/// its [`CausalStackCache`] structurally (one internal slot per layer, all minted
/// together by [`empty_cache`](Self::empty_cache)), and *brands* every cache it
/// mints with a unique per-instance id.
/// [`forward_streaming`](Self::forward_streaming) rejects, with an
/// [`Error::Validation`](helena::Error::Validation) rather than a panic, a cache
/// from a different stack instance (including a topologically identical twin), a
/// block length that is not a multiple of the stack's stride modulus, or a cache
/// of the wrong topology — the desync classes the old count-assert design
/// admitted.
///
/// Because every layer's block-wise forward is a bit-exact slice of its
/// full-sequence forward, the stack composes that guarantee: streaming over any
/// block decomposition (into multiples of [`block_modulus`](Self::block_modulus))
/// reproduces [`forward`](Self::forward) to floating-point identity.
#[derive(Module, Debug)]
pub struct CausalStack {
    layers: Vec<StackLayer>,
    /// Brand identifying the stack instance that minted this stack's caches;
    /// preserved across clones, distinct per `new`.
    instance_id: u64,
    /// Product of the layers' conv strides: the streaming block-length modulus.
    block_modulus: usize,
}

impl CausalStack {
    /// Assemble an ordered layer sequence into a freshly branded stack. The
    /// stride modulus is the product of the layers' conv strides; it cannot
    /// overflow in practice (each stride is capped) but is computed saturating so
    /// a pathological composition yields `usize::MAX` (a block can never be a
    /// multiple of that, so streaming fails closed) rather than wrapping.
    pub(crate) fn new(layers: Vec<StackLayer>) -> Self {
        let block_modulus = layers
            .iter()
            .map(StackLayer::stride)
            .fold(1usize, usize::saturating_mul);
        Self {
            layers,
            instance_id: next_stack_id(),
            block_modulus,
        }
    }

    /// Number of layers in the stack.
    pub fn len(&self) -> usize {
        self.layers.len()
    }

    /// Whether the stack has no layers.
    pub fn is_empty(&self) -> bool {
        self.layers.is_empty()
    }

    /// The streaming block-length modulus (product of the conv strides). A
    /// streaming block must be a multiple of this so every strided downsample
    /// stays on its global stride grid with no sub-stride phase to carry.
    pub fn block_modulus(&self) -> usize {
        self.block_modulus
    }

    /// Check the batch-one cached forward shapes in execution order.
    pub(crate) fn streaming_block_is_addressable(&self, frames: usize) -> bool {
        self.layers
            .iter()
            .try_fold(frames, |frames, layer| match layer {
                StackLayer::Conv(conv) => conv.addressable_streaming_output_frames(frames),
                StackLayer::ResBlock(block) => block.addressable_streaming_output_frames(frames),
                StackLayer::Up(up) => up.addressable_streaming_output_frames(frames),
            })
            .is_some()
    }

    /// Full-sequence forward (training): run every layer in order. Expects and
    /// returns `[batch, channels, time]`.
    pub fn forward(&self, x: Tensor<3>) -> Result<Tensor<3>> {
        self.validate_input(&x)?;
        Ok(self.forward_prevalidated(x))
    }

    fn validate_input(&self, x: &Tensor<3>) -> Result<()> {
        let [batch, channels, frames] = x.dims();
        if batch == 0
            || frames == 0
            || self
                .layers
                .first()
                .is_some_and(|layer| layer.input_conv().channels_in() != channels)
        {
            return Err(Error::validation(format!(
                "invalid causal stack input shape {:?}",
                x.dims()
            )));
        }
        self.validate_placement(&x.device(), x.dtype())
    }

    pub(crate) fn forward_prevalidated(&self, x: Tensor<3>) -> Tensor<3> {
        let mut h = x;
        for layer in &self.layers {
            h = layer.forward(h);
        }
        h
    }

    /// Run the stack while retaining the tensor consumed by its final layer.
    ///
    /// `None` is the empty-stack case. The decoder uses this structural tap to feed
    /// a parallel pointwise output branch from its body without splitting the stack
    /// module, changing existing parameter keys, or duplicating the causal body.
    pub(crate) fn forward_with_input_to_last(
        &self,
        x: Tensor<3>,
    ) -> Option<(Tensor<3>, Tensor<3>)> {
        let (last, prefix) = self.layers.split_last()?;
        let mut h = x;
        for layer in prefix {
            h = layer.forward(h);
        }
        let output = last.forward(h.clone());
        Some((h, output))
    }

    /// Run the stack prefix, retaining the tensor consumed by the final layer.
    pub(crate) fn forward_to_last(&self, x: Tensor<3>) -> Option<Tensor<3>> {
        let (_, prefix) = self.layers.split_last()?;
        let mut h = x;
        for layer in prefix {
            h = layer.forward(h);
        }
        Some(h)
    }

    /// Run only the final layer. Callers obtain its input through
    /// [`forward_to_last`](Self::forward_to_last).
    pub(crate) fn forward_last(&self, x: Tensor<3>) -> Option<Tensor<3>> {
        self.layers.last().map(|layer| layer.forward(x))
    }

    /// Run the final convolution with its learned bias excluded.
    ///
    /// Returns `None` when the stack is empty or its final layer is not a
    /// convolution. Decoder construction pins the latter structurally; keeping
    /// it explicit here avoids widening the generic stack contract.
    pub(crate) fn forward_last_without_bias(&self, x: Tensor<3>) -> Option<Tensor<3>> {
        match self.layers.last()? {
            StackLayer::Conv(conv) => Some(conv.forward_without_bias(x)),
            StackLayer::ResBlock(_) | StackLayer::Up(_) => None,
        }
    }

    /// Mint a zeroed cache for `batch` independent streams, branded to this
    /// stack instance. A fresh cache reproduces the full-sequence forward's zero
    /// left-pad at every layer, so the first streamed block matches
    /// [`forward`](Self::forward) on that block.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> CausalStackCache {
        self.empty_cache_with_dtype(batch, device, self.cache_dtype(device))
    }

    pub(crate) fn cache_dtype(&self, device: &Device) -> DType {
        self.layers.first().map_or_else(
            || device.settings().float_dtype.into(),
            |layer| layer.input_conv().cache_dtype(device),
        )
    }

    // Mapped clones share a brand. A stream uses one precision across all
    // histories, including sibling stacks that advance together.
    pub(crate) fn empty_cache_with_dtype(
        &self,
        batch: usize,
        device: &Device,
        dtype: DType,
    ) -> CausalStackCache {
        CausalStackCache {
            slots: self
                .layers
                .iter()
                .map(|layer| layer.empty_cache(batch, device, dtype))
                .collect(),
            batch,
            owner_id: self.instance_id,
            block_modulus: self.block_modulus,
            device: device.clone(),
            dtype,
        }
    }

    /// Streaming forward (inference). Concatenating the outputs over any block
    /// decomposition into multiples of [`block_modulus`](Self::block_modulus)
    /// reproduces [`forward`](Self::forward) on the whole signal.
    ///
    /// Rejects a different stack instance, wrong slot count, misaligned block,
    /// or mismatched device, autodiff mode or dtype before advancing any slot.
    pub fn forward_streaming(
        &self,
        cache: &mut CausalStackCache,
        x: Tensor<3>,
    ) -> Result<Tensor<3>> {
        self.validate_streaming_input(cache, &x)?;
        let mut h = x;
        for (layer, slot) in self.layers.iter().zip(&mut cache.slots) {
            h = layer.forward_streaming(slot, h)?;
        }
        Ok(h)
    }

    /// Streaming counterpart to [`forward_with_input_to_last`](Self::forward_with_input_to_last).
    ///
    /// The tapped tensor and final output each preserve the stack's block-wise
    /// equivalence. `Ok(None)` is the empty-stack case.
    pub(crate) fn forward_streaming_with_input_to_last(
        &self,
        cache: &mut CausalStackCache,
        x: Tensor<3>,
    ) -> Result<Option<(Tensor<3>, Tensor<3>)>> {
        self.validate_streaming_input(cache, &x)?;
        let Some((last_layer, prefix_layers)) = self.layers.split_last() else {
            return Ok(None);
        };
        let Some((last_slot, prefix_slots)) = cache.slots.split_last_mut() else {
            return Ok(None);
        };

        let mut h = x;
        for (layer, slot) in prefix_layers.iter().zip(prefix_slots) {
            h = layer.forward_streaming(slot, h)?;
        }
        let output = last_layer.forward_streaming(last_slot, h.clone())?;
        Ok(Some((h, output)))
    }

    /// Stream the prefix, transform the final layer's input, then stream the final
    /// layer exactly once.
    pub(crate) fn forward_streaming_map_input_to_last(
        &self,
        cache: &mut CausalStackCache,
        x: Tensor<3>,
        map: impl FnOnce(Tensor<3>) -> Tensor<3>,
    ) -> Result<Option<(Tensor<3>, Tensor<3>)>> {
        self.validate_streaming_input(cache, &x)?;
        let Some((last_layer, prefix_layers)) = self.layers.split_last() else {
            return Ok(None);
        };
        let Some((last_slot, prefix_slots)) = cache.slots.split_last_mut() else {
            return Ok(None);
        };

        let mut h = x;
        for (layer, slot) in prefix_layers.iter().zip(prefix_slots) {
            h = layer.forward_streaming(slot, h)?;
        }
        let h = map(h);
        let output = last_layer.forward_streaming(last_slot, h.clone())?;
        Ok(Some((h, output)))
    }

    fn validate_streaming_input(&self, cache: &CausalStackCache, x: &Tensor<3>) -> Result<()> {
        if cache.owner_id != self.instance_id {
            return Err(Error::validation(format!(
                "streaming cache belongs to stack instance {} but this is instance {}: a cache \
                 must be minted by `empty_cache` on this same stack, not a topologically \
                 identical twin",
                cache.owner_id, self.instance_id
            )));
        }
        if cache.slots.len() != self.layers.len() {
            return Err(Error::validation(format!(
                "streaming cache has {} layer slots but this stack has {} layers: a cache must \
                 be minted by `empty_cache` on this same stack",
                cache.slots.len(),
                self.layers.len()
            )));
        }
        let [batch, _, len] = x.dims();
        if batch != cache.batch {
            return Err(Error::validation(
                "streaming input must match the cache batch",
            ));
        }
        if !len.is_multiple_of(self.block_modulus) {
            return Err(Error::validation(format!(
                "streaming block length {len} must be a multiple of the stack's stride modulus {}",
                self.block_modulus
            )));
        }
        crate::validate_tensor_placement(x, &cache.device, cache.dtype, "streaming input")?;
        self.validate_input(x)
    }

    pub(crate) fn validate_placement(&self, device: &Device, dtype: DType) -> Result<()> {
        // Module conversions preserve the stack ID. Visit each layer directly so
        // Burn's Vec visitor does not allocate an index string for every slot.
        for layer in &self.layers {
            // Both convolutions in a residual block share the same normalization.
            layer.input_conv().validate_precision(dtype)?;
            crate::validate_module_placement(layer, device, dtype)?;
        }
        Ok(())
    }
}

/// Per-stream rolling memory for [`CausalStack::forward_streaming`]: one slot per
/// layer, branded to the stack instance that minted it.
///
/// Like every causal cache, it is per-stream mutable state kept out of the
/// [`Module`](burn::module::Module), so one stack drives many independent streams
/// and the cache never reaches a checkpoint.
#[derive(Debug, Clone)]
pub struct CausalStackCache {
    slots: Vec<CausalLayerCache>,
    batch: usize,
    /// The [`CausalStack::instance_id`] that minted this cache; the brand
    /// `forward_streaming` checks.
    owner_id: u64,
    block_modulus: usize,
    device: Device,
    dtype: DType,
}

impl CausalStackCache {
    /// Reset every layer slot to a fresh-stream (zeroed) state, so the next block
    /// behaves as a stream start. Idempotent. Keeps the brand and modulus.
    pub fn reset(&mut self) {
        for slot in &mut self.slots {
            slot.reset();
        }
    }

    /// The streaming block-length modulus the minting stack fixed.
    pub fn block_modulus(&self) -> usize {
        self.block_modulus
    }
}
