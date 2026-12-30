use super::*;
use clap::Parser;

fn source_vae(dir: &Path, config: &Path, audio: &Path) -> (PathBuf, String) {
    let vae_config = super::train_vae::write_vae_config(dir, 8);
    let checkpoint = dir.join("source-vae");
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config.to_path_buf(),
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio.to_path_buf()],
                out: checkpoint.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut stdout,
    )
    .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    (
        checkpoint,
        report["recipe_hash"].as_str().unwrap().to_owned(),
    )
}

fn write_probe_config(dir: &Path) -> PathBuf {
    let path = dir.join("residual-probe.toml");
    fs::write(
        &path,
        r#"waveform_l1_weight = 0.5
complex_stft_weight = 0.25
residual_l1_weight = 1.0

[[reconstruction_resolutions]]
window = 2
hop = 1

[decoder]
latent_dim = 2
channels = 1
samples_per_frame = 2
max_abs = 0.5
base_channels = 4
latent_dilations = [1]
stage_dilations = [1]
kernel_size = 3
bias = true

[[decoder.stages]]
out_channels = 4
ratio = 1
"#,
    )
    .unwrap();
    path
}

#[test]
fn command_freezes_source_and_reports_probe_provenance() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, -0.1, 0.2, -0.2, 0.3, -0.3, 0.4]);
    let (source_checkpoint, source_recipe_hash) = source_vae(dir.path(), &config, &audio);
    let probe_config = write_probe_config(dir.path());
    let out = dir.path().join("residual-checkpoint");
    let mut stdout = Vec::new();

    run(
        Cli {
            command: Command::TrainResidualProbe(TrainResidualProbeArgs {
                config: config.clone(),
                probe_config,
                source_checkpoint: source_checkpoint.clone(),
                source_recipe_hash: source_recipe_hash.clone(),
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: out.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                freeze_batch_size: None,
                max_windows: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut stdout,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    assert_eq!(report["backend"], "cpu");
    assert_eq!(report["corpus_freeze"]["strategy"], "cpu_parallel");
    assert!(report["corpus_freeze"]["seconds"].as_f64().unwrap() >= 0.0);
    assert_eq!(report["windows"], 1);
    assert_eq!(
        report["source"]["checkpoint_dir"],
        source_checkpoint.display().to_string()
    );
    assert_eq!(report["source"]["recipe_hash"], source_recipe_hash);
    assert!(
        report["source"]["weights_fingerprint"]
            .as_str()
            .unwrap()
            .starts_with("sha256:")
    );
    assert_eq!(report["probe_config"]["decoder"]["latent_dim"], 2);
    assert_eq!(report["loss_component_summary"]["samples"], 1);
    assert!(
        report["loss_component_summary"]["residual_l1_loss"]["last"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    assert!(
        report["loss_component_summary"]
            .get("frame_energy_variation_loss")
            .is_none()
    );
    assert!(
        report["loss_samples"][0]["scalars"]
            .get("vae.residual_probe.frame_energy_variation_loss")
            .is_none()
    );
    assert!(
        report["recipe_hash"]
            .as_str()
            .unwrap()
            .starts_with("sha256:")
    );
    assert!(out.join(helena_model::RESIDUAL_PROBE_META_FILE).is_file());
    assert!(
        out.join("best")
            .join(helena_model::RESIDUAL_PROBE_META_FILE)
            .is_file()
    );
    let meta = helena_model::ResidualProbeCheckpointMeta::load_from_dir(&out).unwrap();
    meta.verify_source_checkpoint(&source_checkpoint).unwrap();

    let mut evaluation_stdout = Vec::new();
    run(
        Cli {
            command: Command::EvaluateResidualProbe(EvaluateResidualProbeArgs {
                config: config.clone(),
                checkpoint: out,
                recipe_hash: report["recipe_hash"].as_str().unwrap().to_owned(),
                source_checkpoint,
                manifest: None,
                root: None,
                audio: vec![audio],
                max_windows: std::num::NonZeroUsize::new(2).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(2).unwrap(),
                stream_block_frames: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut evaluation_stdout,
    )
    .unwrap();

    let evaluation: serde_json::Value = serde_json::from_slice(&evaluation_stdout).unwrap();
    assert_eq!(evaluation["backend"], "cpu");
    assert_eq!(evaluation["windows"], 2);
    assert_eq!(evaluation["controls"].as_array().unwrap().len(), 5);
    assert_eq!(evaluation["controls"][0]["control"], "identity");
    assert_eq!(evaluation["controls"][1]["control"], "zero");
    assert_eq!(
        evaluation["controls"][4]["control"],
        "mismatched_next_window"
    );
    assert!(evaluation["attribution"]["bias_only"].is_object());
    assert!(evaluation["attribution"]["weight_conditioned_effect"].is_object());
    assert!(
        evaluation["streaming"]["max_abs_difference"]
            .as_f64()
            .unwrap()
            <= 1e-5
    );
}

#[test]
fn command_rejects_wrong_source_recipe_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, -0.1, 0.2, -0.2, 0.3, -0.3, 0.4]);
    let (source_checkpoint, _) = source_vae(dir.path(), &config, &audio);

    let error = run(
        Cli {
            command: Command::TrainResidualProbe(TrainResidualProbeArgs {
                config,
                probe_config: write_probe_config(dir.path()),
                source_checkpoint,
                source_recipe_hash:
                    "sha256:0000000000000000000000000000000000000000000000000000000000000000"
                        .to_owned(),
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("residual-checkpoint"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                freeze_batch_size: None,
                max_windows: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        matches!(error, helena::Error::Checkpoint(_)),
        "got {error:?}"
    );
}

#[test]
fn cli_requires_an_explicit_frozen_corpus_bound() {
    let error = Cli::try_parse_from([
        "helena",
        "train-residual-probe",
        "--config",
        "experiment.toml",
        "--probe-config",
        "probe.toml",
        "--source-checkpoint",
        "source",
        "--source-recipe-hash",
        "sha256:0000000000000000000000000000000000000000000000000000000000000000",
        "--out",
        "probe",
    ])
    .unwrap_err();

    assert!(error.to_string().contains("--max-windows"));
}

#[test]
fn command_rejects_oversized_stft_before_audio_or_output_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, -0.1, 0.2, -0.2, 0.3, -0.3, 0.4]);
    let (source_checkpoint, source_recipe_hash) = source_vae(dir.path(), &config, &audio);
    let probe_config = write_probe_config(dir.path());
    fs::write(
        &probe_config,
        fs::read_to_string(&probe_config)
            .unwrap()
            .replace("window = 2", "window = 8192"),
    )
    .unwrap();
    let out = dir.path().join("residual-checkpoint");

    let error = run(
        Cli {
            command: Command::TrainResidualProbe(TrainResidualProbeArgs {
                config,
                probe_config,
                source_checkpoint,
                source_recipe_hash,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: out.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                freeze_batch_size: None,
                max_windows: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        matches!(error, helena::Error::Validation(_)),
        "got {error:?}"
    );
    assert!(error.to_string().contains("exceeding"));
    assert!(!out.exists());
}
