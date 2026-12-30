use super::*;

#[test]
fn train_vae_reports_encoder_downsample_kernels() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config)
            .unwrap()
            .replace("ratio = 2\n", "ratio = 2\ndownsample_kernel_size = 5\n"),
    )
    .unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir,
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
    assert_eq!(
        report["vae"]["encoder_downsample_kernels"],
        serde_json::json!([5])
    );
}

#[test]
fn train_vae_defaults_missing_downsample_kernel_to_the_model_default() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config)
            .unwrap()
            .replacen("kernel_size = 3", "kernel_size = 5", 1),
    )
    .unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir,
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
    assert_eq!(
        report["vae"]["encoder_downsample_kernels"],
        serde_json::json!([3])
    );
}

#[test]
fn train_vae_reports_and_trains_a_residual_split_latent() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let source = fs::read_to_string(&vae_config)
        .unwrap()
        .replace(
            "\n[[vae.encoder.stages]]",
            "\n[vae.encoder.latent_layout]\ntype = \"residual_split\"\nresidual_dim = 1\n\n[[vae.encoder.stages]]",
        )
        .replace("[vae.decoder]\nlatent_dim = 2", "[vae.decoder]\nlatent_dim = 1")
        .replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"direct_waveform\"\nchannels = 1\nsamples_per_frame = 2\nmax_abs = 0.25\n\n[vae.decoder.fine_detail_head]\ntype = \"bounded_latent_skip_mlp\"\nhidden = [8]\nmax_gain = 0.25\n\n[[vae.decoder.stages]]",
        );
    fs::write(&vae_config, source).unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: dir.path().join("vae-ckpt"),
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
    assert_eq!(report["vae"]["latent_dim"], 2);
    assert_eq!(report["vae"]["latent_layout"]["type"], "residual_split");
    assert_eq!(report["vae"]["latent_layout"]["residual_dim"], 1);
}
