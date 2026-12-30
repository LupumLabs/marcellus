use super::*;

pub(super) fn train_tiny_vae(dir: &Path) -> (PathBuf, String) {
    train_tiny_vae_with_conditioning(dir, false)
}

pub(super) fn train_tiny_frame_conditioned_vae(dir: &Path) -> (PathBuf, String) {
    train_tiny_vae_with_conditioning(dir, true)
}

fn train_tiny_vae_with_conditioning(dir: &Path, frame_energy: bool) -> (PathBuf, String) {
    let config = write_fixture_config(dir, "tabular", "vector", 2);
    let vae_config = write_vae_config(dir, frame_energy);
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

fn write_vae_config(dir: &Path, frame_energy: bool) -> PathBuf {
    let path = dir.join("vae.toml");
    let conditioning = if frame_energy {
        r#"
[vae.conditioning]
type = "frame_energy"
channels = 1
"#
    } else {
        ""
    };
    let decoder_latent_dim = if frame_energy { 3 } else { 2 };
    fs::write(
        &path,
        format!(
            r#"beta = 0.0

[[reconstruction_resolutions]]
window = 2
hop = 1
{conditioning}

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
latent_dim = {decoder_latent_dim}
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
"#
        ),
    )
    .unwrap();
    path
}
