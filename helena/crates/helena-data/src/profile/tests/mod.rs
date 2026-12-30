use helena::manifest::RawDatasetItem;
use helena::stats::MomentAccumulator;
use helena::{ItemPath, Manifest, RawDatasetManifest, SourceBatch, SourceKind, Tensor};

use super::compute::{
    alignment_profile, duration_profile, event_density_profile, shape_profile, value_profile,
};
use super::*;

fn source_kind(s: &str) -> SourceKind {
    match s {
        "tabular" => SourceKind::Tabular,
        "time_series" => SourceKind::TimeSeries,
        "embeddings" => SourceKind::Embeddings,
        other => panic!("unknown source kind {other:?}"),
    }
}

fn raw_item(id: &str, duration: Option<f32>, audio: bool) -> RawDatasetItem {
    RawDatasetItem {
        id: id.into(),
        source_path: ItemPath::new(format!("{id}.json")).unwrap(),
        audio_path: audio.then(|| ItemPath::new(format!("{id}.wav")).unwrap()),
        duration_seconds: duration,
        metadata: Default::default(),
    }
}

/// Build a *validated* [`Manifest`]. Because validation proves paired items
/// carry audio, callers pass audio-bearing items for any paired manifest — the
/// old ability to build a paired manifest with a missing-audio gap is gone with
/// the raw→validated typestate.
fn manifest(source_type: &str, paired: bool, items: Vec<RawDatasetItem>) -> Manifest {
    RawDatasetManifest {
        dataset_id: "d".into(),
        version: "1.0.0".into(),
        source_type: source_kind(source_type),
        paired_audio: paired,
        sample_rate: 44_100,
        items,
    }
    .validate()
    .expect("valid manifest")
}

mod alignment;
mod compute;
mod duration;
mod event_density;
mod properties;
mod shape;
mod value;
