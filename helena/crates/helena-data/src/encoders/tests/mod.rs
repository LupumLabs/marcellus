use std::num::NonZeroUsize;

use helena::config::DataEncoderSpec;
use helena::{Error, RawExperimentConfig, SourceBatch, SourceEncoder, Tensor};

use super::*;

fn classes(n: usize) -> NonZeroUsize {
    NonZeroUsize::new(n).expect("test cardinality is non-zero")
}

/// Build a validated [`DataEncoderSpec`] by resolving a minimal experiment
/// config whose `data_encoder` section is `value`.
///
/// `DataEncoderSpec` has no public constructor — it is reachable only through
/// `RawExperimentConfig::resolve` (the raw→validated typestate) — so a test that
/// wants one resolves a whole config and borrows the section. The surrounding
/// sections are fixed, valid boilerplate.
fn encoder_spec(value: serde_json::Value) -> DataEncoderSpec {
    let config = serde_json::json!({
        "project": "p",
        "experiment_name": "e",
        "sample_rate": 44_100,
        "clip_duration_seconds": 1.0,
        "source_data": { "type": "tabular", "path": "src" },
        "target_audio": { "path": "audio" },
        "data_encoder": value,
        "audio_codec": { "type": "pcm", "latent_type": "continuous", "frame_size": 1 },
        "conditional_generator": { "type": "identity" },
        "training": { "batch_size": 1, "learning_rate": 1.0e-3, "max_steps": 1 }
    });
    let raw: RawExperimentConfig =
        serde_json::from_value(config).expect("valid experiment config shape");
    raw.resolve()
        .expect("config resolves")
        .data_encoder()
        .clone()
}

mod categorical;
mod config;
mod properties;
mod simple;
mod temporal;
