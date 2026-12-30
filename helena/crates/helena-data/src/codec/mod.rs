//! Built-in audio codecs.
//!
//! [`PcmCodec`] is the deterministic analytic baseline: continuous latents are
//! interleaved PCM reframed into fixed-width [`FrameSeq`](helena::FrameSeq)
//! rows. It implements the refounded waveform seams —
//! [`Clocked`](helena::Clocked), [`AudioEncoder<Continuous>`](helena::AudioEncoder)
//! and [`AudioDecoder<Continuous>`](helena::AudioDecoder) — and so is an
//! [`AudioCodec<Continuous>`](helena::AudioCodec) by the core's blanket impl.
//! [`BuiltinCodec`] is the closed first-party resolver from a validated
//! [`AudioCodecSpec`](helena::config::AudioCodecSpec).
//!
//! See the `mod.adoc` design note in this directory for the rationale: why the
//! frozen codec is a capability boundary the prior never learns through (so
//! there is no differentiable-decode seam), why the latent *kind* selects the
//! entire generator path, why `PcmCodec` is the reconstruction ceiling that
//! unblocks the continuous path before any neural codec exists, and what the
//! generator briefs already pin about the gated neural backend (`AUDIO-3`).
//!
//! Refoundation note: the codec's output kind is now the [`Continuous`] type
//! parameter, not a runtime `latent_kind()` method — a token generator wired to
//! this decoder is a type error, not a runtime discovery. The clock lives in
//! one place ([`Clocked::time_base`](helena::Clocked::time_base)), shared by
//! both directions, so encode and decode cannot disagree about it.
//!
//! [`Continuous`]: helena::Continuous

mod builtin;
mod pcm;
mod settings;

pub use builtin::BuiltinCodec;
pub use pcm::PcmCodec;

#[cfg(test)]
mod tests;
