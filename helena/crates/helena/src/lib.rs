//! # helena: the core vocabulary
//!
//! helena is a latent data-to-waveform generation platform (see
//! `docs/PRD.adoc`); its engine is a trained causal continuous-latent VAE
//! whose latent is a real-time control surface (PRD §9.2, resolved
//! 2026-06-30). This crate holds the vocabulary every other crate speaks:
//! the domain types that flow through the pipeline, the seams the swappable
//! components implement, and the laws their implementations must obey. The
//! design is `docs/target_arch/refoundation.adoc`; its axioms in one line:
//! **types carry axes, values carry numbers**.
//!
//! ```text
//! source data ──▶ SourceEncoder ──▶ Conditioning ──▶ LatentGenerator<K>
//!                                                          │
//!                                                     Latent<K>  (on a TimeBase)
//!                                                          │
//!                                              AudioDecoder<K> / StreamingDecoder<K>
//!                                                          ▼
//!                                                     Pcm / PcmBlock
//! ```
//!
//! ```
//! use helena::{SourceBatch, SourceFingerprint, Tensor};
//!
//! // The host-side vocabulary is serde-friendly and backend-free: assemble a
//! // batch of source features and stamp it with a typed provenance
//! // fingerprint (PRD NFR-010).
//! let batch = SourceBatch::new(vec![Tensor::vector([0.5, -0.5, 0.25])]);
//! let stamp = SourceFingerprint::of(&batch)?;
//! assert!(stamp.to_string().starts_with("sha256:"));
//! # Ok::<(), helena::Error>(())
//! ```
//!
//! ## The axes the types carry
//!
//! - **Latent kind** ([`latent`]): [`Latent<K>`] is generic over the sealed
//!   [`LatentKind`] markers [`Continuous`] / [`Tokens`], so kind mismatches
//!   don't type-check; the dynamic [`AnyLatent`] exists only at
//!   serialization edges with one checked gate back in.
//! - **Time base** ([`time`]): [`Pcm`] carries a nonzero [`SampleRate`];
//!   every [`Latent<K>`] carries a [`TimeBase`] (rate over stride, exact).
//!   [`Frames`] and [`Samples`] are distinct counts.
//! - **Causality** ([`plan`], [`stream`]): streaming decoders are built from
//!   a [`CausalPlan`] checked against a [`LatencyBudget`] *before weights
//!   exist*, and their sessions obey the bit-exactness law in [`laws`].
//! - **Lifecycle** ([`manifest`], [`config`], [`latent_norm`]): raw
//!   deserialized documents and validated specs are different types.
//! - **Provenance** ([`provenance`]): fingerprints are typed and composed;
//!   sidecars travel in versioned envelopes.
//!
//! [`Tensor`] stores host-side values and a checked shape. [`Pcm`],
//! [`FrameSeq`] and the [`Conditioning`] slots own rank, finiteness and axis
//! semantics. Model and training code convert to device tensors at their edges.
//!
//! ## Crate map
//! - [`time`]: clocks ([`SampleRate`], [`TimeBase`]) and counts.
//! - [`signal`]: time-domain audio ([`Pcm`], [`PcmBlock`]).
//! - [`tensor`]: the raw host-side carrier.
//! - [`latent`]: kinds, payloads ([`FrameSeq`], [`TokenGrid`]),
//!   [`Latent<K>`], [`AnyLatent`], and the [`Conditioning`] bundle.
//! - [`seams`]: the component contracts (PRD §13) and generation
//!   parameters ([`SeedPolicy`]).
//! - [`stream`]: the streaming contract (PRD NFR-004).
//! - [`plan`]: causal topology arithmetic, checked at construction.
//! - [`laws`]: the conformance laws implementations instantiate as tests.
//! - [`provenance`]: typed fingerprints and versioned sidecar envelopes.
//! - [`latent_norm`]: per-dimension standardization (GEN-8), fitted by
//!   construction.
//! - [`diffusion`]: the variance-preserving v-prediction kernel and levers
//!   (the §16.4 baseline posture's objective core).
//! - [`eval`]: dependency-free diagnostics and the feature-gated
//!   meta-evaluation arm.
//! - [`stats`]: streaming moment accumulation.
//! - [`config`] / [`manifest`] / [`artifact`]: the raw→validated document
//!   boundary and stamped artifact metadata.
//! - [`error`]: the shared [`Error`] / [`Result`].

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![deny(rustdoc::broken_intra_doc_links)]
#![warn(missing_debug_implementations)]

pub mod artifact;
pub mod config;
pub mod diffusion;
pub mod error;
pub mod eval;
pub mod latent;
pub mod latent_norm;
pub mod laws;
pub mod manifest;
pub mod plan;
pub mod probe;
pub mod provenance;
pub mod seams;
pub mod signal;
pub mod stats;
pub mod stream;
pub mod tensor;
pub mod time;

pub use artifact::{CodecInfo, GeneratedArtifact, GenerationRecord, Stamp};
pub use config::{
    ConfigFingerprint, ExperimentSpec, RawExperimentConfig, Recipe, RecipeFingerprint,
};
pub use error::{Error, Result};
pub use latent::{
    AnyLatent, Conditioning, Continuous, FrameSeq, Framed, GlobalLatent, KindTag, Latent,
    LatentBlock, LatentKind, Mask, Metadata, TemporalLatent, TokenGrid, Tokens,
};
pub use latent_norm::{LatentNorm, NormFitter};
pub use manifest::{ItemPath, Manifest, ManifestItem, RawDatasetManifest, SourceKind};
pub use plan::{CausalLayer, CausalPlan, CheckedPlan, LatencyBudget, MORPH_BAND_MAX_SECONDS};
pub use probe::{Formant, Layer, Partial, Probe, Stratum, Vibrato};
pub use provenance::{Fingerprint, SchemaVersion, SidecarEnvelope, SourceFingerprint};
pub use seams::{
    AudioCodec, AudioDecoder, AudioEncoder, ClipDuration, Clocked, GenerationParams, GuidanceScale,
    LatentGenerator, Seed, SeedPolicy, SourceBatch, SourceEncoder, Temperature,
};
/// The [`Metadata`] value type, re-exported so the whole public API is
/// nameable without a direct serde_json dependency.
pub use serde_json::Value;
pub use signal::{ChannelLayout, Pcm, PcmBlock};
pub use stream::{PushOutcome, StreamSession, StreamSpec, StreamingDecoder};
pub use tensor::Tensor;
pub use time::{
    FrameCursor, FramePosition, FrameSpan, FrameSpanError, Frames, PreparedFrameStep, SampleRate,
    Samples, TimeBase,
};
