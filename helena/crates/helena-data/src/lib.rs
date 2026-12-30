//! # helena-data — ingestion, preprocessing, encoders, and caching
//!
//! This crate is the front of the helena pipeline (see `docs/PRD.adoc`):
//! it loads dataset manifests (PRD §11.1), preprocesses audio into training
//! windows (PRD §11.2), provides baseline source-data encoders (PRD §11.3),
//! and caches encoded latents (PRD FR-013, NFR-003). It is Wave 2 of the
//! refoundation (`docs/target_arch/refoundation.adoc`): every boundary speaks
//! the core's domain vocabulary — validated [`Manifest`](helena::Manifest)s,
//! slot-typed [`Conditioning`](helena::Conditioning), kind-parameterized
//! [`Latent<K>`](helena::Latent) on a [`TimeBase`](helena::TimeBase) — so the
//! axes the types carry (latent kind, clock, raw→validated lifecycle) are not
//! re-checked here.
//!
//! ## Crate map
//! - [`manifest`] — load a raw manifest from disk (the caller validates it).
//! - [`source`] — read source-data files into
//!   [`SourceBatch`](helena::SourceBatch)es.
//! - [`profile`] — dataset profiling reports (PRD FR-005).
//! - [`audio`] — waveform segmentation / resampling onto
//!   [`Pcm`](helena::Pcm).
//! - [`codec`] — the analytic baseline codec, implementing the waveform seams
//!   ([`AudioEncoder`](helena::AudioEncoder) / [`AudioDecoder`](helena::AudioDecoder)).
//! - [`encoders`] — baseline [`SourceEncoder`](helena::SourceEncoder)s.
//! - [`cache`] — encoded-latent caches, keyed by a typed
//!   [`SidecarKey`].
//!
//! Per-module design notes live beside the modules that own major boundaries:
//! `source/mod.adoc`, `encoders/mod.adoc`, and `codec/mod.adoc`.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![deny(rustdoc::broken_intra_doc_links)]
#![warn(missing_debug_implementations)]

pub mod audio;
pub mod cache;
pub mod codec;
pub mod encoders;
pub mod manifest;
pub mod profile;
pub mod source;

pub use cache::{LatentCache, MemoryCache, SidecarKey};
pub use codec::{BuiltinCodec, PcmCodec};
pub use encoders::{
    BuiltinEncoder, CategoricalEncoder, ScalarEncoder, TemporalEncoder, VectorEncoder,
};
pub use manifest::load_manifest;
pub use profile::{
    AlignmentProfile, DatasetProfile, DurationProfile, EventDensityProfile, ShapeProfile, Summary,
    ValueProfile, profile_dataset,
};
pub use source::{BuiltinReader, SourceReader, read_source_batch, read_source_batch_with};
