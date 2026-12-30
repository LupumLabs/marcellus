//! Loading dataset manifests from disk (PRD FR-001).
//!
//! This module is the thin, effectful file-loading wrapper around the core
//! raw→validated manifest typestate (refoundation A5). Loading is deliberately
//! *parse-only*: [`load_manifest`] returns a [`RawDatasetManifest`], and the
//! caller is the one that must reach the validated [`Manifest`](helena::Manifest)
//! via [`RawDatasetManifest::validate`]. The crate's own consumers
//! ([`read_source_batch`], [`profile_dataset`]) take `&Manifest`, so an
//! unvalidated document cannot reach them — the "forgot to call `validate()`"
//! hole is closed by type, not by discipline.
//!
//! [`read_source_batch`]: crate::read_source_batch
//! [`profile_dataset`]: crate::profile_dataset

use std::path::Path;

use helena::{RawDatasetManifest, Result};

/// Load and parse a [`RawDatasetManifest`] from a JSON file.
///
/// Proves the *document shape* only — the field set, their types, and the
/// [`ItemPath`](helena::ItemPath) confinement gate the core applies on
/// deserialization. The dataset invariants (a nonzero sample rate, unique
/// non-empty ids, paired-audio completeness, positive durations) are
/// [`RawDatasetManifest::validate`]'s responsibility; the caller invokes it at
/// the trust boundary to obtain a [`Manifest`](helena::Manifest). A read
/// failure is an [`Error::Io`](helena::Error::Io); a parse failure an
/// [`Error::Json`](helena::Error::Json).
pub fn load_manifest(path: impl AsRef<Path>) -> Result<RawDatasetManifest> {
    let bytes = std::fs::read(path)?;
    RawDatasetManifest::from_json_slice(&bytes)
}
