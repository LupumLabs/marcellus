use std::collections::VecDeque;

use burn::prelude::*;
use helena::{Error, Result};

use super::{
    HaarMacroAttention, merge_heads, repack_codes, split_heads, streaming_age_bias, unpack_codes,
};
use crate::detail::BandCodeSet;

impl HaarMacroAttention {
    /// Mint bounded state for one or more independent streams.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> HaarMacroAttentionCache {
        // A foreign cache must remain allocatable on the requested device.
        let dtype = if crate::same_execution_device(&self.raw_gain.lazy_device(), device) {
            self.raw_gain.dtype()
        } else {
            device.settings().float_dtype.into()
        };
        HaarMacroAttentionCache {
            memory: VecDeque::with_capacity(self.shape.context_tokens),
            pending: Vec::new(),
            pending_frames: 0,
            next_context: Tensor::zeros([batch, self.shape.model_channels], (device, dtype)),
            owner_id: self.instance_id,
            batch,
            context_tokens: self.shape.context_tokens,
        }
    }

    /// Stream arbitrary positive code-frame chunks through the bounded macro memory.
    pub fn forward_streaming(
        &self,
        cache: &mut HaarMacroAttentionCache,
        codes: BandCodeSet,
    ) -> Result<BandCodeSet> {
        self.validate_codes(&codes)?;
        self.validate_cache(cache, codes.batch())?;
        let (identity, fine) = unpack_codes(codes);
        let frames = fine.dims()[2];
        let mut offset = 0usize;
        let mut corrected = Vec::new();
        while offset < frames {
            let available = self.shape.code_frames_per_token - cache.pending_frames;
            let take = available.min(frames - offset);
            let segment = fine.clone().narrow(2, offset, take);
            let context = cache
                .next_context
                .clone()
                .unsqueeze_dim::<3>(1)
                .repeat_dim(1, take);
            corrected.push(segment.clone() + self.fine_correction(segment.clone(), context));
            cache.pending.push(segment);
            cache.pending_frames += take;
            offset += take;
            if cache.pending_frames == self.shape.code_frames_per_token {
                let patch = Tensor::cat(std::mem::take(&mut cache.pending), 2);
                cache.pending_frames = 0;
                let token = self.encode_tokens(patch);
                if cache.memory.len() == cache.context_tokens {
                    cache.memory.pop_front();
                }
                let (attended, record) = self.attend_one(token, &cache.memory);
                cache.next_context = attended.reshape([cache.batch, self.shape.model_channels]);
                cache.memory.push_back(record);
            }
        }
        repack_codes(identity, Tensor::cat(corrected, 2))
    }

    fn validate_cache(&self, cache: &HaarMacroAttentionCache, batch: usize) -> Result<()> {
        if cache.owner_id != self.instance_id {
            return Err(Error::validation(
                "macro attention cache was not minted by this module instance",
            ));
        }
        if cache.batch != batch {
            return Err(Error::shape(vec![cache.batch], vec![batch]));
        }
        crate::detail::band::validate_placement(
            &self.raw_gain.base(),
            &cache.next_context,
            "macro attention and cache",
        )
    }

    pub(super) fn attend_one(
        &self,
        token: Tensor<3>,
        memory: &VecDeque<MacroMemoryRecord>,
    ) -> (Tensor<3>, MacroMemoryRecord) {
        let [batch, _, channels] = token.dims();
        let head_dim = channels / self.shape.heads;
        let q = split_heads(
            self.to_q.forward(self.query_norm.forward(token.clone())),
            batch,
            1,
            self.shape.heads,
            head_dim,
        );
        let record = MacroMemoryRecord {
            key: split_heads(
                self.to_k.forward(token.clone()),
                batch,
                1,
                self.shape.heads,
                head_dim,
            ),
            value: split_heads(
                self.to_v.forward(token.clone()),
                batch,
                1,
                self.shape.heads,
                head_dim,
            ),
        };
        let mut keys = memory
            .iter()
            .map(|record| record.key.clone())
            .collect::<Vec<_>>();
        keys.push(record.key.clone());
        let mut values = memory
            .iter()
            .map(|record| record.value.clone())
            .collect::<Vec<_>>();
        values.push(record.value.clone());
        let len = keys.len();
        let k = Tensor::cat(keys, 2);
        let v = Tensor::cat(values, 2);
        let scores = q
            .matmul(k.swap_dims(2, 3))
            .mul_scalar(1.0 / (head_dim as f32).sqrt())
            - streaming_age_bias(
                batch,
                self.shape.heads,
                len,
                &token.device(),
                token.dtype().into(),
            );
        let context = crate::index_safe_softmax(scores, 3).matmul(v);
        (
            self.finish_attention(token, merge_heads(context, batch, 1, channels)),
            record,
        )
    }
}

#[derive(Debug, Clone)]
pub(super) struct MacroMemoryRecord {
    key: Tensor<4>,
    value: Tensor<4>,
}

/// Bounded per-stream state for [`HaarMacroAttention`].
#[derive(Debug, Clone)]
pub struct HaarMacroAttentionCache {
    memory: VecDeque<MacroMemoryRecord>,
    pending: Vec<Tensor<3>>,
    pending_frames: usize,
    next_context: Tensor<2>,
    owner_id: u64,
    batch: usize,
    context_tokens: usize,
}

impl HaarMacroAttentionCache {
    /// Forget all prior audio while retaining the module brand and batch extent.
    pub fn reset(&mut self) {
        self.memory.clear();
        self.pending.clear();
        self.pending_frames = 0;
        self.next_context = self.next_context.zeros_like();
    }

    /// Number of sealed immutable records currently retained.
    pub fn records(&self) -> usize {
        self.memory.len()
    }

    /// Fine frames accumulated toward the next immutable record.
    pub const fn pending_frames(&self) -> usize {
        self.pending_frames
    }
}
