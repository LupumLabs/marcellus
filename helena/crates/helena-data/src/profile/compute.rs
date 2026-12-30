use std::path::Path;

use helena::stats::MomentAccumulator;
use helena::{Manifest, Result, SourceBatch};

use crate::source::read_source_batch;

use super::types::{
    AlignmentProfile, DatasetProfile, DurationProfile, EventDensityProfile, ShapeProfile, Summary,
    ValueProfile,
};

impl DatasetProfile {
    /// Profile a validated [`Manifest`] paired with the [`SourceBatch`] read
    /// from it.
    ///
    /// Total, deterministic, and I/O-free. Event density pairs the manifest and
    /// batch by index over their common prefix, so a length mismatch is reported
    /// in [`AlignmentProfile`] instead of panicking.
    pub fn compute(manifest: &Manifest, batch: &SourceBatch) -> Self {
        Self {
            dataset_id: manifest.dataset_id().to_string(),
            source_type: manifest.source_type().to_string(),
            durations: duration_profile(manifest),
            values: value_profile(batch),
            shapes: shape_profile(batch),
            event_density: event_density_profile(manifest, batch),
            alignment: alignment_profile(manifest, batch),
        }
    }
}

pub(super) fn duration_profile(manifest: &Manifest) -> DurationProfile {
    let mut declared = 0;
    let mut acc = MomentAccumulator::default();
    for item in manifest.items() {
        if let Some(d) = item.duration_seconds() {
            declared += 1;
            acc.push(d);
        }
    }
    DurationProfile {
        declared,
        missing: manifest.items().len() - declared,
        summary: Summary::from_moments(&acc),
    }
}

pub(super) fn value_profile(batch: &SourceBatch) -> ValueProfile {
    let mut acc = MomentAccumulator::default();
    let mut non_finite = 0;
    for item in batch.items() {
        for &v in item.data() {
            if !acc.push(v) {
                non_finite += 1;
            }
        }
    }
    ValueProfile {
        non_finite,
        summary: Summary::from_moments(&acc),
    }
}

pub(super) fn shape_profile(batch: &SourceBatch) -> ShapeProfile {
    let mut elements = MomentAccumulator::default();
    let mut shapes = batch.items().iter().map(|t| t.shape());
    let mut uniform = shapes.next().map(<[usize]>::to_vec);
    for shape in shapes {
        if uniform.as_deref() != Some(shape) {
            uniform = None;
            break;
        }
    }
    for item in batch.items() {
        elements.push(item.data().len() as f32);
    }
    ShapeProfile {
        items: batch.items().len(),
        uniform_shape: uniform,
        elements: Summary::from_moments(&elements),
    }
}

pub(super) fn event_density_profile(
    manifest: &Manifest,
    batch: &SourceBatch,
) -> EventDensityProfile {
    let mut acc = MomentAccumulator::default();
    let mut measured = 0;
    let mut skipped = 0;
    for (item, tensor) in manifest.items().iter().zip(batch.items()) {
        match (tensor.shape(), item.duration_seconds()) {
            ([steps, _channels], Some(d)) if d.is_finite() && d > 0.0 => {
                measured += 1;
                acc.push(*steps as f32 / d);
            }
            _ => skipped += 1,
        }
    }
    EventDensityProfile {
        measured,
        skipped,
        steps_per_second: Summary::from_moments(&acc),
    }
}

pub(super) fn alignment_profile(manifest: &Manifest, batch: &SourceBatch) -> AlignmentProfile {
    let mut with_audio_path = 0;
    let mut with_duration = 0;
    let mut missing_audio_when_paired = 0;
    for item in manifest.items() {
        if item.audio_path().is_some() {
            with_audio_path += 1;
        } else if manifest.paired_audio() {
            missing_audio_when_paired += 1;
        }
        if item.duration_seconds().is_some() {
            with_duration += 1;
        }
    }
    AlignmentProfile {
        manifest_items: manifest.items().len(),
        source_items: batch.items().len(),
        paired_audio: manifest.paired_audio(),
        with_audio_path,
        with_duration,
        missing_audio_when_paired,
    }
}

/// Read a manifest's source batch and profile it.
pub fn profile_dataset(manifest: &Manifest, root: impl AsRef<Path>) -> Result<DatasetProfile> {
    let batch = read_source_batch(manifest, root)?;
    Ok(DatasetProfile::compute(manifest, &batch))
}
