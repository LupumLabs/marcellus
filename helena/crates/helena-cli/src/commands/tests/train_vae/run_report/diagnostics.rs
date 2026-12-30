use super::*;

#[test]
fn train_vae_config_diagnostics_control_step_scalars() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[diagnostics]\nobjective_components = \"every_step\"\nposterior_stats = { every_steps = 1 }\ngradient_l2_norm = \"disabled\"",
        ),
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
    let scalars = &report["loss_samples"][0]["scalars"];
    assert!(
        scalars["vae.reconstruction_loss"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    assert!(
        scalars["vae.spectral_reconstruction_loss"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    assert_eq!(scalars["vae.waveform_l1_loss"], 0.0);
    assert!(scalars["vae.kl_loss"].as_f64().unwrap().is_finite());
    assert!(scalars["vae.mu_mean"].as_f64().unwrap().is_finite());
    assert!(scalars["vae.logvar_mean"].as_f64().unwrap().is_finite());
    assert!(
        scalars.get("vae.gradient_l2_norm").is_none(),
        "disabled gradient diagnostics should not walk parameter gradients"
    );
}

#[test]
fn train_vae_records_off_cadence_config_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    fs::write(
        &config,
        fs::read_to_string(&config)
            .unwrap()
            .replace("max_steps = 1", "max_steps = 5"),
    )
    .unwrap();
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[diagnostics]\nobjective_components = { every_steps = 2 }",
        ),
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
    let samples = report["loss_samples"].as_array().unwrap();
    let completed: Vec<u64> = samples
        .iter()
        .map(|sample| sample["completed_steps"].as_u64().unwrap())
        .collect();
    assert_eq!(completed, vec![1, 2, 4, 5]);
    assert!(
        samples[1]["scalars"]["vae.reconstruction_loss"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    assert!(
        samples[2]["scalars"]["vae.reconstruction_loss"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    assert!(
        samples[0]["scalars"]
            .get("vae.reconstruction_loss")
            .is_none()
            && samples[3]["scalars"]
                .get("vae.reconstruction_loss")
                .is_none()
    );
}
