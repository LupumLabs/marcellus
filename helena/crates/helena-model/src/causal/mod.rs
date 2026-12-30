//! Causal, streaming-equivalent 1D convolutions.
//!
//! The load-bearing primitives for a streaming causal VAE: causal convolutions
//! whose block-wise [`forward_streaming`] output is a bit-exact slice of the
//! full-sequence [`forward`] output. That equivalence is what lets the same
//! weights train on whole clips and run real-time inference on audio blocks
//! without a quality gap (the cached-convolution guarantee from the streaming
//! RAVE lineage). The module owns three roles behind that one invariant:
//!
//! * [`CausalConv1d`] with `stride == 1` is the dilated, length-preserving
//!   residual-stack convolution that carries the bulk of a backbone's receptive
//!   field.
//! * [`CausalConv1d`] with `stride > 1` is the encoder's causal *downsampler*;
//!   downsampling is a parameter on the same type because it reuses the stride-1
//!   streaming core unchanged.
//! * [`CausalConvUp1d`] is the decoder's causal *upsampler*, a sub-pixel
//!   (polyphase) convolution; a distinct type because its phase shuffle is
//!   structural, but it composes a stride-1 [`CausalConv1d`] internally and so
//!   inherits the streaming guarantee.
//!
//! Learnable weights live in the [`Module`](burn::module::Module); the per-stream
//! rolling memory lives in a separate [`CausalConv1dCache`], so one model drives
//! many independent streams and the cache never reaches a checkpoint.
//!
//! [`CausalStack`] is the sequential combinator over these primitives: it owns an
//! ordered layer sequence, derives its cache type structurally, and brands each
//! cache to the stack instance that minted it, so a cache from a topologically
//! identical twin is rejected (with an [`Error`](helena::Error), not a panic).
//! The encoder and decoder are built on it.
//!
//! See the `mod.adoc` design note in this directory for the invariant, the
//! downsampling/upsampling asymmetry, and the deliberate weights/cache split, and
//! `todos.adoc` `SYNTH~1` for where this sits in the streaming-synthesis epic.
//!
//! [`forward`]: CausalConv1d::forward
//! [`forward_streaming`]: CausalConv1d::forward_streaming

mod config;
mod conv;
mod stack;
mod upsample;

pub(crate) use config::validate_weight_capacity;
pub use config::{CausalConv1dConfig, CausalConvUp1dConfig, CausalWeightNormalization};
pub use conv::{CausalConv1d, CausalConv1dCache};
pub use stack::{CausalStack, CausalStackCache, StackLayer};
pub use upsample::CausalConvUp1d;

#[cfg(test)]
mod tests;
