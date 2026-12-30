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

fn write_frame_conditioned_vae_config(dir: &Path) -> PathBuf {
    let path = write_vae_config(dir);
    let text = fs::read_to_string(&path)
        .unwrap()
        .replace("latent_dim = 2\nbands = 4", "latent_dim = 3\nbands = 4")
        .replace(
            "\n[vae.synth]",
            "\n[vae.conditioning]\ntype = \"frame_energy\"\nchannels = 1\n\n[vae.synth]",
        );
    fs::write(&path, text).unwrap();
    path
}

fn write_frame_film_vae_config(dir: &Path) -> PathBuf {
    let path = write_vae_config(dir);
    let text = fs::read_to_string(&path).unwrap().replace(
        "\n[vae.synth]",
        "\n[vae.conditioning]\ntype = \"frame_energy_film\"\nchannels = 1\n\n[vae.synth]",
    );
    fs::write(&path, text).unwrap();
    path
}

fn write_frame_body_film_vae_config(dir: &Path) -> PathBuf {
    let path = write_vae_config(dir);
    let text = fs::read_to_string(&path).unwrap().replace(
        "\n[vae.synth]",
        "\n[vae.conditioning]\ntype = \"frame_energy_body_film\"\nchannels = 1\n\n[vae.synth]",
    );
    fs::write(&path, text).unwrap();
    path
}

fn write_latent_skip_vae_config(dir: &Path) -> PathBuf {
    let path = write_vae_config(dir);
    let text = fs::read_to_string(&path).unwrap().replace(
        "\n[vae.synth]",
        r#"
[vae.decoder.fine_detail]
type = "direct_waveform"
channels = 1
samples_per_frame = 2
max_abs = 0.25

[vae.decoder.fine_detail_head]
type = "identity_latent_skip_mlp"
hidden = [4]

[vae.synth]"#,
    );
    fs::write(&path, text).unwrap();
    path
}

fn write_bounded_latent_skip_vae_config(dir: &Path) -> PathBuf {
    let path = write_latent_skip_vae_config(dir);
    let text = fs::read_to_string(&path).unwrap().replace(
        "type = \"identity_latent_skip_mlp\"\nhidden = [4]",
        "type = \"bounded_latent_skip_mlp\"\nhidden = [4]\nmax_gain = 0.25",
    );
    fs::write(&path, text).unwrap();
    path
}

fn write_residual_split_vae_config(dir: &Path) -> PathBuf {
    let path = write_vae_config(dir);
    let text = fs::read_to_string(&path)
        .unwrap()
        .replace(
            "[vae.encoder]\nlatent_dim = 2\n",
            "[vae.encoder]\nlatent_dim = 4\n",
        )
        .replace(
            "\n[[vae.encoder.stages]]",
            "\n[vae.encoder.latent_layout]\ntype = \"residual_split\"\nresidual_dim = 2\n\n[[vae.encoder.stages]]",
        )
        .replace(
            "[vae.decoder]\nlatent_dim = 2\n",
            "[vae.decoder]\nlatent_dim = 3\n",
        )
        .replace(
            "\n[vae.synth]",
            r#"
[vae.conditioning]
type = "frame_energy"
channels = 1

[vae.decoder.fine_detail]
type = "direct_waveform"
channels = 1
samples_per_frame = 2
max_abs = 0.25

[vae.decoder.fine_detail_head]
type = "bounded_latent_skip_mlp"
hidden = [4]
max_gain = 0.25

[vae.synth]"#,
        );
    fs::write(&path, text).unwrap();
    path
}

pub(in crate::commands::tests) fn train_tiny_vae(
    dir: &Path,
) -> (PathBuf, PathBuf, String, PathBuf) {
    train_tiny_vae_with_config(dir, write_vae_config(dir))
}

pub(super) fn train_tiny_frame_conditioned_vae(dir: &Path) -> (PathBuf, PathBuf, String, PathBuf) {
    train_tiny_vae_with_config(dir, write_frame_conditioned_vae_config(dir))
}

pub(super) fn train_tiny_frame_film_vae(dir: &Path) -> (PathBuf, PathBuf, String, PathBuf) {
    train_tiny_vae_with_config(dir, write_frame_film_vae_config(dir))
}

pub(super) fn train_tiny_frame_body_film_vae(dir: &Path) -> (PathBuf, PathBuf, String, PathBuf) {
    train_tiny_vae_with_config(dir, write_frame_body_film_vae_config(dir))
}

pub(super) fn train_tiny_latent_skip_vae(dir: &Path) -> (PathBuf, PathBuf, String, PathBuf) {
    train_tiny_vae_with_config(dir, write_latent_skip_vae_config(dir))
}

pub(super) fn train_tiny_bounded_latent_skip_vae(
    dir: &Path,
) -> (PathBuf, PathBuf, String, PathBuf) {
    train_tiny_vae_with_config(dir, write_bounded_latent_skip_vae_config(dir))
}

pub(in crate::commands::tests) fn train_tiny_residual_split_vae(
    dir: &Path,
) -> (PathBuf, PathBuf, String, PathBuf) {
    train_tiny_vae_with_config(dir, write_residual_split_vae_config(dir))
}

fn train_tiny_vae_with_config(
    dir: &Path,
    vae_config: PathBuf,
) -> (PathBuf, PathBuf, String, PathBuf) {
    let config = write_fixture_config(dir, "tabular", "vector", 2);
    let audio = dir.join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let checkpoint = dir.join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config.clone(),
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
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
    (config, checkpoint, recipe_hash, audio)
}
