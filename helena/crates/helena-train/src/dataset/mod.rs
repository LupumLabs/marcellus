//! Dataset preparation for a training run.
//!
//! Two responsibilities, both backend-free:
//!
//! - [`prepare`] is a thin bridge over `helena-data`: load and validate a dataset
//!   manifest before training (PRD FR-001, FR-004).
//! - [`assemble_batches`] pairs the windowed target latents (`encode-audio`
//!   sidecars) with their source items' clip-level conditioning (the source
//!   encoder output) into [`crate::TrainBatch`]es.
//!
//! The pairing is dictated by the data model, not a free choice: conditioning is
//! clip-level (one `z_global` row per manifest item; PRD §10.1), while a target is
//! windowed (one latent per `(item, window)`; `encode-audio` segments each item's
//! audio). So every window of an item shares that item's conditioning row. The
//! sidecar filename `{item:06}_{window:04}.latent.json` carries the manifest-order
//! `item_index` that selects the row, and the encoder emits `z_global` rows in
//! that same manifest order, so the two line up by construction.

use std::path::Path;

use helena::{Manifest, Result};
use helena_data::manifest::load_manifest;

pub use target::{TargetWindow, assemble_batches};
pub use waveform::{
    TargetWaveform, WaveformBatchConfig, WaveformBatchSelection, WaveformFrameRange,
    WaveformFrameRegions, assemble_waveform_batches, assemble_waveform_batches_in_regions,
    assemble_waveform_batches_selected,
};

mod target;
mod waveform;

/// Load and validate the dataset manifest for a training run.
///
/// The raw document is routed through its validating constructor, so the returned
/// [`Manifest`] is validated *by type* (there is no unvalidated manifest to act on).
pub fn prepare(manifest_path: impl AsRef<Path>) -> Result<Manifest> {
    load_manifest(manifest_path)?.validate()
}

#[cfg(test)]
mod tests;
