use super::*;

#[test]
fn train_vae_audio_writes_checkpoint_and_report() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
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
                audio: vec![audio.clone()],
                out: out_dir.clone(),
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
    assert_eq!(report["backend"], "cpu");
    assert_eq!(report["audio_files"], 1);
    assert_eq!(report["windows"], 1);
    assert_eq!(report["max_windows"], 1);
    assert_eq!(report["input_audio"].as_array().unwrap().len(), 1);
    assert_eq!(
        report["input_audio"][0]["path"],
        audio.to_string_lossy().as_ref()
    );
    assert_eq!(report["sample_rate"], 8);
    assert_eq!(report["channels"], 1);
    assert_eq!(report["vae"]["latent_dim"], 2);
    assert_eq!(report["vae"]["encoder_stride"], 2);
    assert_eq!(
        report["vae"]["encoder_downsample_kernels"],
        serde_json::json!([3])
    );
    assert_eq!(report["vae"]["decoder_upsample"], 1);
    assert_eq!(report["vae"]["decoder_bands"], 4);
    assert_eq!(report["vae"]["decoder_amplitude_activation"], "linear");
    assert_eq!(report["vae"]["decoder_carrier"]["type"], "direct");
    assert_eq!(report["vae"]["decoder_fine_detail"]["type"], "disabled");
    assert_eq!(report["vae"]["decoder_energy_envelope"]["type"], "disabled");
    assert_eq!(report["vae"]["causal_weight_normalization"], "none");
    assert_eq!(report["vae"]["synth_bands"], 4);
    assert_eq!(report["vae"]["synth_hop"], 2);
    assert_eq!(report["vae"]["synth_filter_taps"], 3);
    assert_eq!(report["vae"]["synth_noise_len"], 16);
    assert_eq!(report["vae"]["synth_low_hz"], 0.5);
    assert_eq!(report["vae"]["synth_seed"], 1);
    assert_eq!(report["beta_schedule"]["type"], "constant");
    assert!(report["time_domain_loss"].is_null());
    assert!(report["fine_detail_loss"].is_null());
    assert!(report["frame_energy_variation_loss"].is_null());
    assert_eq!(report["steps"], 1);
    assert!(report["timing"].is_null());
    assert_eq!(report["loss_samples"].as_array().unwrap().len(), 1);
    assert_eq!(report["loss_samples"][0]["completed_steps"], 1);
    assert_eq!(report["loss_samples"][0]["source"]["item_index"], 0);
    assert_eq!(report["loss_samples"][0]["source"]["window_index"], 0);
    assert!(
        report["loss_samples"][0]["scalars"]["vae.input_rms"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    assert!(
        report["loss_samples"][0]["scalars"]
            .get("vae.reconstruction_loss")
            .is_none(),
        "backend-synchronizing component metrics are opt-in"
    );
    assert!(
        report["recipe_hash"]
            .as_str()
            .unwrap()
            .starts_with("sha256:")
    );
    assert_eq!(report["best_checkpoint"]["kind"], "best_epoch_mean_loss");
    assert_eq!(
        report["best_checkpoint"]["checkpoint_dir"],
        out_dir.join("best").display().to_string()
    );
    assert_eq!(report["best_checkpoint"]["completed_steps"], 1);
    assert_eq!(report["best_checkpoint"]["epoch"], 1);
    assert_eq!(report["best_checkpoint"]["score_name"], "epoch_mean_loss");
    assert_eq!(report["best_checkpoint"]["score_samples"], 1);
    assert!(
        report["best_checkpoint"]["score"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    assert!(out_dir.join(helena_train::VAE_META_FILE).is_file());
    assert!(
        out_dir
            .join("best")
            .join(helena_train::VAE_META_FILE)
            .is_file()
    );
}

#[test]
fn train_vae_reports_requested_optimizer_step_timing() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    fs::write(
        &config,
        fs::read_to_string(&config)
            .unwrap()
            .replace("max_steps = 1", "max_steps = 3"),
    )
    .unwrap();
    let vae_config = write_vae_config(dir.path(), 8);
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
                timing_warmup_steps: Some(std::num::NonZeroU64::new(1).unwrap()),
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let timing = &report["timing"];
    assert_eq!(timing["warmup_steps"], 1);
    assert_eq!(timing["steady_steps"], 2);
    assert!(timing["cold_step_seconds"].as_f64().unwrap() >= 0.0);
    assert!(timing["steady_seconds_per_step"].as_f64().unwrap() > 0.0);
    let partitioned =
        timing["warmup_seconds"].as_f64().unwrap() + timing["steady_seconds"].as_f64().unwrap();
    let total = timing["training_seconds"].as_f64().unwrap();
    assert!((partitioned - total).abs() < 1e-12);
}
