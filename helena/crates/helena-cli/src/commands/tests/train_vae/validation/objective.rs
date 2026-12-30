use super::*;

#[test]
fn train_vae_rejects_invalid_latent_spread_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.1\n\n[latent_spread]\nmin_std = 0.0\nweight = 0.25",
        ),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        err.to_string().contains("latent_spread.min_std"),
        "error should name latent_spread.min_std before audio I/O: {err}"
    );
}

#[test]
fn train_vae_rejects_non_finite_and_oversized_covariance_weight_before_audio_io() {
    for raw_weight in ["nan", "inf", "1e80"] {
        let dir = tempfile::tempdir().unwrap();
        let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
        let vae_config = write_vae_config(dir.path(), 8);
        fs::write(
            &vae_config,
            fs::read_to_string(&vae_config).unwrap().replace(
                "beta = 0.0",
                &format!(
                    "beta = 0.1\n\n[latent_spread]\nmin_std = 0.25\nweight = 1.0\ncovariance_weight = {raw_weight}"
                ),
            ),
        )
        .unwrap();

        let err = run(
            Cli {
                command: Command::TrainVae(TrainVaeArgs {
                    config,
                    vae_config,
                    manifest: None,
                    root: None,
                    audio: vec![dir.path().join("missing.wav")],
                    out: dir.path().join("vae-ckpt"),
                    checkpoint_every: None,
                    backend: TrainVaeBackend::Cpu,
                    max_windows: None,
                    timing_warmup_steps: None,
                    resume_from: None,
                    resume_recipe_hash: None,
                }),
            },
            &mut Vec::new(),
        )
        .unwrap_err();

        let msg = err.to_string();
        assert!(
            matches!(err, helena::Error::Validation(_)),
            "invalid covariance_weight={raw_weight} must fail with Validation before audio I/O, got: {err:?}"
        );
        if raw_weight == "1e80" {
            assert!(
                msg.contains("latent_spread.covariance_weight"),
                "oversized covariance_weight error should name latent_spread.covariance_weight: {msg}"
            );
        } else {
            assert!(
                msg.contains("invalid VAE config"),
                "non-finite covariance_weight={raw_weight} should fail during VAE config parsing: {msg}"
            );
        }
    }
}

#[test]
fn train_vae_rejects_oversized_latent_dim_with_covariance_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let out = dir.path().join("vae-ckpt");
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config)
            .unwrap()
            .replace(
                "beta = 0.0",
                "beta = 0.1\n\n[latent_spread]\nmin_std = 0.25\nweight = 1.0\ncovariance_weight = 1.0",
            )
            .replace("latent_dim = 2", "latent_dim = 4097"),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: out.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        matches!(err, helena::Error::Validation(_)) && err.to_string().contains("workspace budget"),
        "latent_dim = 4097 with covariance must fail with workspace budget error before audio I/O: {err:?}"
    );
    assert!(
        !out.exists(),
        "output directory must not be created when run-config validation rejects covariance width"
    );

    // Valid width (512) with configured window yielding 256 latent frames (512 audio samples
    // at stride 2 -> 33.5M pairwise steps > 16.7M budget) must also fail before audio I/O.
    let dir2 = tempfile::tempdir().unwrap();
    let config2 = write_fixture_config(dir2.path(), "tabular", "vector", 2);
    // write_fixture_config uses sample_rate = 8, window_seconds = 0.5 (4 samples); set 64.0s
    // so window_frames = 512 samples -> 256 latent observations at stride 2.
    fs::write(
        &config2,
        fs::read_to_string(&config2)
            .unwrap()
            .replace("window_seconds = 0.5", "window_seconds = 64.0"),
    )
    .unwrap();
    let vae_config2 = write_vae_config(dir2.path(), 8);
    let out2 = dir2.path().join("vae-ckpt");
    fs::write(
        &vae_config2,
        fs::read_to_string(&vae_config2)
            .unwrap()
            .replace(
                "beta = 0.0",
                "beta = 0.1\n\n[latent_spread]\nmin_std = 0.25\nweight = 1.0\ncovariance_weight = 1.0",
            )
            .replace("latent_dim = 2", "latent_dim = 512"),
    )
    .unwrap();

    let err2 = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config2,
                vae_config: vae_config2,
                manifest: None,
                root: None,
                audio: vec![dir2.path().join("missing.wav")],
                out: out2.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        matches!(err2, helena::Error::Validation(_))
            && err2.to_string().contains("workspace budget"),
        "512x256 covariance workload must fail before audio I/O: {err2:?}"
    );
    assert!(
        !out2.exists(),
        "output directory must not be created when run-config rejects covariance workload"
    );

    // Single-observation window (window_seconds = 0.25 at sample_rate = 8 -> 2 samples /
    // stride 2 = 1 latent observation) with covariance enabled must fail before audio I/O.
    let dir3 = tempfile::tempdir().unwrap();
    let config3 = write_fixture_config(dir3.path(), "tabular", "vector", 2);
    fs::write(
        &config3,
        fs::read_to_string(&config3)
            .unwrap()
            .replace("window_seconds = 0.5", "window_seconds = 0.25"),
    )
    .unwrap();
    let vae_config3 = write_vae_config(dir3.path(), 8);
    let out3 = dir3.path().join("vae-ckpt");
    fs::write(
        &vae_config3,
        fs::read_to_string(&vae_config3).unwrap().replace(
            "beta = 0.0",
            "beta = 0.1\n\n[latent_spread]\nmin_std = 0.25\nweight = 1.0\ncovariance_weight = 1.0",
        ),
    )
    .unwrap();

    let err3 = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config3,
                vae_config: vae_config3,
                manifest: None,
                root: None,
                audio: vec![dir3.path().join("missing.wav")],
                out: out3.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        matches!(err3, helena::Error::Validation(_))
            && err3.to_string().contains("at least 2 latent observations"),
        "single-observation covariance window must fail before audio I/O: {err3:?}"
    );
    assert!(
        !out3.exists(),
        "output directory must not be created when run-config rejects single-observation covariance"
    );
}

#[test]
fn train_vae_rejects_invalid_time_domain_loss_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[time_domain_loss]\nwaveform_l1_weight = -0.1",
        ),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        err.to_string()
            .contains("time_domain_loss.waveform_l1_weight"),
        "error should name time_domain_loss.waveform_l1_weight before audio I/O: {err}"
    );
}

#[test]
fn train_vae_rejects_invalid_phase_loss_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[phase_loss]\ncomplex_stft_weight = -0.1",
        ),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        err.to_string().contains("phase_loss.complex_stft_weight"),
        "error should name phase_loss.complex_stft_weight before audio I/O: {err}"
    );
}

#[test]
fn train_vae_rejects_invalid_frame_energy_variation_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[frame_energy_variation_loss]\nweight = 0.5\nrms_floor = 0.0",
        ),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        err.to_string().contains("frame_energy_variation_loss"),
        "error should name frame_energy_variation_loss before audio I/O: {err}"
    );
}

#[test]
fn train_vae_rejects_invalid_fine_detail_loss_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[fine_detail_loss]\nwaveform_l1_weight = -0.1",
        ),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        err.to_string()
            .contains("fine_detail_loss.waveform_l1_weight"),
        "error should name fine_detail_loss.waveform_l1_weight before audio I/O: {err}"
    );
}

#[test]
fn train_vae_rejects_fine_detail_loss_without_fine_detail_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[fine_detail_loss]\nwaveform_l1_weight = 0.5",
        ),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        err.to_string()
            .contains("requires a non-disabled vae.decoder.fine_detail"),
        "error should reject fine_detail_loss without decoder fine_detail before audio I/O: {err}"
    );
}

#[test]
fn train_vae_rejects_latent_skip_correction_without_latent_skip_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let text = fs::read_to_string(&vae_config)
        .unwrap()
        .replace(
            "beta = 0.0",
            "beta = 0.0\n\n[fine_detail_loss]\nlatent_skip_correction_l1_weight = 0.5",
        )
        .replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"direct_waveform\"\nchannels = 1\nsamples_per_frame = 2\nmax_abs = 0.5\n\n[[vae.decoder.stages]]",
        );
    fs::write(&vae_config, text).unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(
        err.to_string()
            .contains("latent_skip_correction_l1_weight requires a latent-skip"),
        "error should reject correction supervision without a latent skip before audio I/O: {err}"
    );
}
