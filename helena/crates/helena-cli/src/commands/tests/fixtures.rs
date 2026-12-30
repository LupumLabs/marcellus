use hound::{SampleFormat, WavSpec, WavWriter};

use super::*;

pub(super) fn write_fixture_config(
    dir: &Path,
    source_type: &str,
    encoder: &str,
    latent_dim: usize,
) -> PathBuf {
    write_fixture_config_with_generator(dir, source_type, encoder, latent_dim, "mlp")
}

pub(super) fn write_fixture_config_with_generator(
    dir: &Path,
    source_type: &str,
    encoder: &str,
    latent_dim: usize,
    generator: &str,
) -> PathBuf {
    let config = dir.join("config.toml");
    let extra = if encoder == "categorical" {
        "num_classes = 2\n"
    } else {
        ""
    };
    let text = format!(
        r#"project = "helena"
experiment_name = "fixture"
sample_rate = 8
clip_duration_seconds = 0.5

[source_data]
type = "{source_type}"
path = "manifest.json"
alignment = "paired"

[target_audio]
path = "audio"

[target_audio.segmentation]
window_seconds = 0.5
overlap_seconds = 0.0

[data_encoder]
type = "{encoder}"
latent_dim = {latent_dim}
{extra}

[audio_codec]
type = "pcm"
latent_type = "continuous"
frame_size = 2
channels = 1

[conditional_generator]
type = "{generator}"

[training]
batch_size = 1
learning_rate = 0.001
max_steps = 1
seed = 0

[generation]
temperature = 1.0
guidance_scale = 1.0
num_candidates = 1
"#
    );
    fs::write(&config, text).unwrap();
    config
}

pub(super) fn write_manifest(dir: &Path, source_type: &str) -> PathBuf {
    fs::create_dir_all(dir.join("source")).unwrap();
    fs::create_dir_all(dir.join("audio")).unwrap();
    fs::write(dir.join("source/a.json"), b"[1.0, 2.0]").unwrap();
    fs::write(dir.join("source/b.json"), b"[3.0, 4.0]").unwrap();
    let manifest = dir.join("manifest.json");
    fs::write(
        &manifest,
        format!(
            r#"{{
  "dataset_id": "fixture",
  "version": "0.1.0",
  "source_type": "{source_type}",
  "paired_audio": true,
  "sample_rate": 8,
  "items": [
    {{ "id": "a", "source_path": "source/a.json", "audio_path": "audio/a.wav", "duration_seconds": 1.0 }},
    {{ "id": "b", "source_path": "source/b.json", "audio_path": "audio/b.wav", "duration_seconds": 1.0 }}
  ]
}}"#
        ),
    )
    .unwrap();
    manifest
}

pub(super) fn write_wav(path: &Path, samples: &[f32]) {
    write_wav_at(path, 8, samples);
}

pub(super) fn write_wav_at(path: &Path, sample_rate: u32, samples: &[f32]) {
    let spec = WavSpec {
        channels: 1,
        sample_rate,
        bits_per_sample: 32,
        sample_format: SampleFormat::Float,
    };
    let mut writer = WavWriter::create(path, spec).unwrap();
    for &sample in samples {
        writer.write_sample(sample).unwrap();
    }
    writer.finalize().unwrap();
}

pub(super) fn fixture(dir: &Path, generator: &str) -> PathBuf {
    let config = write_fixture_config_with_generator(dir, "tabular", "vector", 2, generator);
    write_manifest(dir, "tabular");
    write_wav(
        &dir.join("audio/a.wav"),
        &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7],
    );
    write_wav(&dir.join("audio/b.wav"), &[0.0, -0.1, -0.2, -0.3]);
    config
}
