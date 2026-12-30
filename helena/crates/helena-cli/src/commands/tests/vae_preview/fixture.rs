use super::*;

fn write_vae_config(dir: &Path) -> PathBuf {
    let path = dir.join("vae.toml");
    fs::write(
        &path,
        r#"beta = 0.0

[[reconstruction_resolutions]]
window = 2
hop = 1

[vae.encoder]
latent_dim = 2
in_channels = 1
base_channels = 4
dilations = [1]
kernel_size = 3
bias = true

[[vae.encoder.stages]]
out_channels = 4
ratio = 2

[vae.decoder]
latent_dim = 2
bands = 4
base_channels = 4
dilations = [1]
kernel_size = 3
bias = true

[[vae.decoder.stages]]
out_channels = 4
ratio = 1

[vae.synth]
sample_rate = 8
channels = 1
bands = 4
filter_taps = 3
hop = 2
noise_len = 16
low_hz = 0.5
seed = 1
"#,
    )
    .unwrap();
    path
}

pub(super) fn train_tiny_vae(dir: &Path) -> (PathBuf, String) {
    let config = write_fixture_config(dir, "tabular", "vector", 2);
    let vae_config = write_vae_config(dir);
    let audio = dir.join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let checkpoint = dir.join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: checkpoint.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let recipe_hash = report["recipe_hash"].as_str().unwrap().to_owned();
    (checkpoint, recipe_hash)
}

pub(super) fn write_active_rank_with_recipe(dir: &Path, recipe_hash: &str) -> PathBuf {
    let path = dir.join("active-rank.json");
    fs::write(
        &path,
        format!(
            r#"{{
  "checkpoint": {{
    "run_id": "fixture",
    "step": 1,
    "recipe_hash": "{recipe_hash}"
  }},
  "observation_count": 4,
  "latent_dim": 2,
  "energy_fraction": 0.99,
  "active_rank": 1,
  "mean": [0.0, 0.0],
  "singular_values": [1.0, 0.0],
  "explained_variance": [1.0, 0.0],
  "cumulative_explained_variance": [1.0, 1.0],
  "components": [[1.0, 0.0], [0.0, 1.0]],
  "mean_kl": [1.0, 0.0],
  "kl_rank_order": [0, 1]
}}"#
        ),
    )
    .unwrap();
    path
}
