use helena::stats::MomentAccumulator;
use serde::{Deserialize, Serialize};

/// First- and second-order summary of finite `f32` samples.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Summary {
    /// Finite samples summarized.
    pub count: usize,
    /// Smallest finite sample.
    pub min: f32,
    /// Largest finite sample.
    pub max: f32,
    /// Arithmetic mean of the finite samples.
    pub mean: f64,
    /// Population standard deviation.
    pub std: f64,
}

impl Summary {
    /// Snapshot a folded accumulator, or `None` if it summarized no sample.
    pub(super) fn from_moments(acc: &MomentAccumulator) -> Option<Self> {
        (!acc.is_empty()).then(|| Self {
            count: acc.count() as usize,
            min: acc.min(),
            max: acc.max(),
            mean: acc.mean(),
            std: acc.std(),
        })
    }
}

/// Distribution of declared item durations.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct DurationProfile {
    /// Items carrying a `duration_seconds`.
    pub declared: usize,
    /// Items with no declared duration.
    pub missing: usize,
    /// Summary over finite declared durations.
    pub summary: Option<Summary>,
}

/// Distribution of source feature values pooled across the batch.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ValueProfile {
    /// Non-finite feature values, excluded from `summary`.
    pub non_finite: usize,
    /// Summary over finite values.
    pub summary: Option<Summary>,
}

/// Shape consistency across source items.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ShapeProfile {
    /// Source items inspected.
    pub items: usize,
    /// Shape shared by every item, if any.
    pub uniform_shape: Option<Vec<usize>>,
    /// Summary over flattened per-item element counts.
    pub elements: Option<Summary>,
}

/// Temporal event density proxy.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct EventDensityProfile {
    /// Items with a measured steps-per-second density.
    pub measured: usize,
    /// Items skipped because they were not temporal or lacked duration.
    pub skipped: usize,
    /// Summary of steps per second over measured items.
    pub steps_per_second: Option<Summary>,
}

/// Source/target alignment diagnostics.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct AlignmentProfile {
    /// Items declared in the manifest.
    pub manifest_items: usize,
    /// Source tensors in the batch.
    pub source_items: usize,
    /// The manifest's `paired_audio` flag.
    pub paired_audio: bool,
    /// Items carrying an `audio_path`.
    pub with_audio_path: usize,
    /// Items carrying a `duration_seconds`.
    pub with_duration: usize,
    /// Paired items missing an `audio_path`.
    pub missing_audio_when_paired: usize,
}

/// A dataset profiling report.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct DatasetProfile {
    /// The manifest's dataset identifier.
    pub dataset_id: String,
    /// The source modality, rendered from the manifest's
    /// [`SourceKind`](helena::SourceKind).
    pub source_type: String,
    /// Declared clip-duration distribution.
    pub durations: DurationProfile,
    /// Pooled source feature-value distribution.
    pub values: ValueProfile,
    /// Source-item shape consistency.
    pub shapes: ShapeProfile,
    /// Temporal event-density proxy.
    pub event_density: EventDensityProfile,
    /// Source/target alignment diagnostics.
    pub alignment: AlignmentProfile,
}
