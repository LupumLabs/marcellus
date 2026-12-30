use serde_json::{Value, json};

use helena::{Error, ExperimentSpec, RawExperimentConfig};

use super::BuiltinGenerator;

/// A resolved experiment spec carrying the generator and training sections.
///
/// `GeneratorSpec`/`TrainingSpec` are minted only by resolving a raw experiment
/// config, so tests assemble a minimal valid config and resolve it at the boundary.
fn spec(kind: &str, extra: &[(&str, Value)], learning_rate: f64, seed: u64) -> ExperimentSpec {
    let mut generator = serde_json::Map::new();
    generator.insert("type".into(), json!(kind));
    for (k, v) in extra {
        generator.insert((*k).into(), v.clone());
    }
    let config = json!({
        "project": "helena",
        "experiment_name": "gen_resolver_test",
        "sample_rate": 44100,
        "clip_duration_seconds": 10.0,
        "source_data": { "type": "time_series", "path": "data/source.parquet", "alignment": "paired" },
        "target_audio": { "path": "data/audio/", "segmentation": { "window_seconds": 10.0, "overlap_seconds": 2.0 } },
        "data_encoder": { "type": "temporal_transformer", "latent_dim": 256 },
        "audio_codec": { "type": "neural_codec", "latent_type": "continuous", "freeze": true },
        "conditional_generator": Value::Object(generator),
        "training": { "batch_size": 16, "learning_rate": learning_rate, "max_steps": 100000, "seed": seed }
    });
    RawExperimentConfig::from_json_str(&config.to_string())
        .expect("parse")
        .resolve()
        .expect("resolve")
}

/// Preserve the old direct-resolver call shape while proving the real manifest
/// parsing path that creates the generator and training specs.
fn from_config_via_spec(
    kind: &str,
    extra: &[(&str, Value)],
    latent_dim: usize,
    cond_dim: usize,
    learning_rate: f64,
    seed: u64,
) -> Result<BuiltinGenerator, Error> {
    let s = spec(kind, extra, learning_rate, seed);
    BuiltinGenerator::from_config(s.generator(), latent_dim, cond_dim, s.training())
}

mod extras;
mod resolution;
mod validation;
