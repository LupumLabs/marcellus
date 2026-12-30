use super::*;

#[test]
fn vae_variant_writes_a_vae_checkpoint() {
    let dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();

    let metrics = train_vae(vae_spec(&config, &data, checkpoints(dir.path()))).unwrap();

    assert_eq!(metrics.steps, 1);
    assert!(dir.path().join(VAE_META_FILE).exists());
    assert!(!dir.path().join(META_FILE).exists());
    assert!(!dir.path().join(DIFFUSION_META_FILE).exists());
}

#[test]
fn same_step_vae_publication_keeps_prior_weights_immutable() {
    let dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(&config, &data, checkpoints(dir.path()))).unwrap();
    let first = helena_model::VaeCheckpointMeta::load_from_dir(dir.path()).unwrap();
    let first_path = first.provenance.resolve_weights(dir.path()).unwrap();
    let first_bytes = std::fs::read(&first_path).unwrap();

    let mut replacement = vae_spec(&config, &data, checkpoints(dir.path()));
    replacement.seed = 99;
    replacement.run_id = "replacement".into();
    train_vae(replacement).unwrap();
    let second = helena_model::VaeCheckpointMeta::load_from_dir(dir.path()).unwrap();

    assert_ne!(
        first.provenance.weights_file,
        second.provenance.weights_file
    );
    assert_eq!(std::fs::read(first_path).unwrap(), first_bytes);
    assert!(helena_model::load_vae(dir.path(), &recipe(), &helena_model::cpu_device(),).is_ok());
}

#[test]
fn vae_resume_initializes_from_checkpoint_and_writes_new_checkpoint() {
    let source_dir = tempdir().unwrap();
    let resumed_dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(&config, &data, checkpoints(source_dir.path()))).unwrap();

    let r = recipe();
    let mut resumed = vae_spec(&config, &data, checkpoints(resumed_dir.path()));
    resumed.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: source_dir.path(),
        recipe: &r,
    });
    resumed.run_id = "vae-resumed".into();

    let metrics = train_vae(resumed).unwrap();

    assert_eq!(metrics.steps, 1);
    assert!(resumed_dir.path().join(VAE_META_FILE).exists());
    let meta = helena_model::VaeCheckpointMeta::load_from_dir(resumed_dir.path()).unwrap();
    assert_eq!(meta.provenance.run_id, "vae-resumed");
    assert_eq!(meta.provenance.recipe, recipe());
}

#[test]
fn vae_resume_continues_beta_schedule_and_checkpoint_step() {
    let source_dir = tempdir().unwrap();
    let resumed_dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    let mut source = vae_spec(&config, &data, checkpoints(source_dir.path()));
    source.beta = 0.2;
    source.beta_schedule = VaeBetaSchedule::linear_warmup(nz(2));
    train_vae(source).unwrap();

    let r = recipe();
    let mut resumed = vae_spec(&config, &data, checkpoints(resumed_dir.path()));
    resumed.beta = 0.2;
    resumed.beta_schedule = VaeBetaSchedule::linear_warmup(nz(2));
    resumed.diagnostics =
        VaeStepDiagnostics::none().with_objective_component_probe(VaeDiagnosticProbe::every(nz(1)));
    resumed.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: source_dir.path(),
        recipe: &r,
    });

    let metrics = train_vae(resumed).unwrap();

    assert_eq!(metrics.loss_samples[0].scalars["vae.beta"], 0.2);
    let meta = helena_model::VaeCheckpointMeta::load_from_dir(resumed_dir.path()).unwrap();
    assert_eq!(meta.provenance.step, 2);
}

#[test]
fn vae_resume_rejects_recipe_mismatch_before_any_write() {
    let source_dir = tempdir().unwrap();
    let resumed_dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(&config, &data, checkpoints(source_dir.path()))).unwrap();

    let wrong = other_recipe();
    let mut resumed = vae_spec(&config, &data, checkpoints(resumed_dir.path()));
    resumed.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: source_dir.path(),
        recipe: &wrong,
    });

    let err = train_vae(resumed).unwrap_err();

    assert!(matches!(err, Error::Checkpoint(_)), "got {err:?}");
    assert!(!resumed_dir.path().join(VAE_META_FILE).exists());
}

#[test]
fn vae_resume_rejects_free_bits_mismatch_before_any_write() {
    let source_dir = tempdir().unwrap();
    let resumed_dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(&config, &data, checkpoints(source_dir.path()))).unwrap();

    let r = recipe();
    let mut resumed = vae_spec(&config, &data, checkpoints(resumed_dir.path()));
    resumed.free_bits = Some(VaeFreeBits::new(0.1).unwrap());
    resumed.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: source_dir.path(),
        recipe: &r,
    });

    let err = train_vae(resumed).unwrap_err();

    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    assert!(!resumed_dir.path().join(VAE_META_FILE).exists());
}

#[test]
fn vae_covariance_oversized_width_is_rejected_before_resume_io() {
    let dir = tempdir().unwrap();
    let mut config = vae_config();
    config.encoder.latent_dim = 4097;
    config.decoder.latent_dim = 4097;
    let data = vae_data();
    let r = recipe();
    let missing_resume = dir.path().join("missing-resume");
    let mut spec = vae_spec(&config, &data, checkpoints(dir.path()));
    spec.latent_spread = Some(
        helena_model::VaeLatentSpread::new(0.1, 1.0)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    spec.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: &missing_resume,
        recipe: &r,
    });

    let err = train_vae(spec).unwrap_err();

    assert!(
        matches!(err, Error::Validation(_)) && err.to_string().contains("workspace budget"),
        "expected workspace budget validation error before resume I/O, got {err:?}"
    );
    assert!(!dir.path().join(VAE_META_FILE).exists());

    // Valid width (512) with a valid first batch followed by an observation-oversized
    // second batch (256 latent frames -> 33.5M pairwise steps) must also fail before
    // resume I/O or any scheduled checkpoint write.
    let dir2 = tempdir().unwrap();
    let mut cfg2 = vae_config();
    cfg2.encoder.latent_dim = 512;
    cfg2.decoder.latent_dim = 512;
    let stride = cfg2.encoder.total_stride();
    let mixed_batches = vec![
        WaveformBatch::mono(vec![0.1; 4 * stride]).unwrap(),
        WaveformBatch::mono(vec![0.1; 256 * stride]).unwrap(),
    ];
    let mut spec2 = vae_spec(&cfg2, &mixed_batches, checkpoints(dir2.path()));
    spec2.latent_spread = Some(
        helena_model::VaeLatentSpread::new(0.1, 1.0)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    spec2.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: &missing_resume,
        recipe: &r,
    });

    let err2 = train_vae(spec2).unwrap_err();
    assert!(
        matches!(err2, Error::Validation(_)) && err2.to_string().contains("workspace budget"),
        "expected observation-dependent workspace budget error before resume/checkpoint effects, got {err2:?}"
    );
    assert!(!dir2.path().join(VAE_META_FILE).exists());

    // Valid first batch followed by a stride-aligned single-observation second batch
    // must also fail before resume I/O or any scheduled checkpoint write.
    let dir3 = tempdir().unwrap();
    let cfg3 = vae_config();
    let stride3 = cfg3.encoder.total_stride();
    let single_obs_batches = vec![
        WaveformBatch::mono(vec![0.1; 4 * stride3]).unwrap(),
        WaveformBatch::mono(vec![0.1; stride3]).unwrap(),
    ];
    let mut spec3 = vae_spec(&cfg3, &single_obs_batches, checkpoints(dir3.path()));
    spec3.latent_spread = Some(
        helena_model::VaeLatentSpread::new(0.1, 1.0)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    spec3.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: &missing_resume,
        recipe: &r,
    });

    let err3 = train_vae(spec3).unwrap_err();
    assert!(
        matches!(err3, Error::Validation(_))
            && err3.to_string().contains("at least 2 latent observations"),
        "expected single-observation covariance error before resume/checkpoint effects, got {err3:?}"
    );
    assert!(!dir3.path().join(VAE_META_FILE).exists());

    // Valid width (1500 <= 2048) with a 2-observation clip (16 samples at stride 8) whose
    // STFT window (32 samples -> min 4 observations -> 17.99M > 16.78M) makes every usable
    // step infeasible must fail before objective allocation or resume I/O.
    let dir4 = tempdir().unwrap();
    let mut cfg4 = vae_config();
    cfg4.encoder.latent_dim = 1500;
    cfg4.decoder.latent_dim = 1500;
    let stride4 = cfg4.encoder.total_stride();
    let short_batches = vec![WaveformBatch::mono(vec![0.1; 2 * stride4]).unwrap()];
    let mut spec4 = vae_spec(&cfg4, &short_batches, checkpoints(dir4.path()));
    let res4 = [(4 * stride4, stride4)];
    spec4.reconstruction = VaeReconstructionSpec::spectral(&res4);
    spec4.latent_spread = Some(
        helena_model::VaeLatentSpread::new(0.1, 1.0)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    spec4.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: &missing_resume,
        recipe: &r,
    });

    let err4 = train_vae(spec4).unwrap_err();
    assert!(
        matches!(err4, Error::Validation(_)) && err4.to_string().contains("workspace budget"),
        "expected infeasible minimum STFT covariance error before resume I/O, got {err4:?}"
    );
    assert!(!dir4.path().join(VAE_META_FILE).exists());
}

#[test]
fn vae_resume_preserves_and_checks_covariance_weight() {
    let source_dir = tempdir().unwrap();
    let resumed_dir = tempdir().unwrap();
    let mismatch_dir = tempdir().unwrap();
    let omitted_dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    let precise_weight = 1.0_f32.next_down();
    let precise_policy = helena_model::VaeLatentSpread::new(0.05, 0.25)
        .unwrap()
        .with_covariance_weight(precise_weight)
        .unwrap();

    let mut source = vae_spec(&config, &data, checkpoints(source_dir.path()));
    source.latent_spread = Some(precise_policy);
    train_vae(source).unwrap();

    // Resuming with the exact same precision-sensitive covariance weight must succeed.
    let r = recipe();
    let mut resumed = vae_spec(&config, &data, checkpoints(resumed_dir.path()));
    resumed.latent_spread = Some(precise_policy);
    resumed.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: source_dir.path(),
        recipe: &r,
    });
    train_vae(resumed).unwrap();
    let reloaded = helena_model::VaeCheckpointMeta::load_from_dir(resumed_dir.path()).unwrap();
    assert_eq!(reloaded.latent_spread, Some(precise_policy));
    assert_eq!(
        reloaded
            .latent_spread
            .unwrap()
            .covariance_weight()
            .unwrap()
            .to_bits(),
        precise_weight.to_bits()
    );

    // A 1-ULP change in covariance_weight must fail closed before writing anything.
    let mut mismatch = vae_spec(&config, &data, checkpoints(mismatch_dir.path()));
    mismatch.latent_spread = Some(
        helena_model::VaeLatentSpread::new(0.05, 0.25)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    mismatch.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: source_dir.path(),
        recipe: &r,
    });
    let err = train_vae(mismatch).unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    assert!(!mismatch_dir.path().join(VAE_META_FILE).exists());

    // Dropping covariance_weight on resume must also fail closed before writing anything.
    let mut omitted = vae_spec(&config, &data, checkpoints(omitted_dir.path()));
    omitted.latent_spread = Some(helena_model::VaeLatentSpread::new(0.05, 0.25).unwrap());
    omitted.resume_from = Some(VaeResumeSpec {
        checkpoint_dir: source_dir.path(),
        recipe: &r,
    });
    let err_omitted = train_vae(omitted).unwrap_err();
    assert!(
        matches!(err_omitted, Error::Validation(_)),
        "got {err_omitted:?}"
    );
    assert!(!omitted_dir.path().join(VAE_META_FILE).exists());
}

/// Opt-in because headless sessions may not expose a WGPU adapter.
#[test]
#[ignore = "requires a visible WGPU adapter"]
fn wgpu_vae_smoke_trains_checkpoint_and_reloads() {
    let dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    let mut spec = vae_spec(&config, &data, checkpoints(dir.path()));
    spec.backend = VaeTrainingBackend::Wgpu;

    let metrics = train_vae(spec).unwrap();

    assert_eq!(metrics.steps, 1);
    assert!(dir.path().join(VAE_META_FILE).exists());
    let report = analyze_trained_vae_active_rank_with_runtime(
        VaeActiveRankSpec {
            checkpoint_dir: dir.path(),
            recipe: &recipe(),
            data: &data,
            config: ActiveRankConfig::new(0.99).unwrap(),
        },
        VaeActiveRankRuntime::new(VaeInferenceBackend::Wgpu, NonZeroUsize::new(2).unwrap()),
    )
    .unwrap();
    assert_eq!(report.latent_dim(), 2);
    assert_eq!(
        report.checkpoint().unwrap().recipe_hash(),
        recipe_display(),
        "active-rank must reload the WGPU-written checkpoint"
    );
}

#[test]
fn vae_invalid_composition_is_rejected_before_any_write() {
    let dir = tempdir().unwrap();
    let mut config = vae_config();
    config.decoder.latent_dim = 3;
    let data = vae_data();

    let err = train_vae(vae_spec(&config, &data, checkpoints(dir.path()))).unwrap_err();

    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    assert!(!dir.path().join(VAE_META_FILE).exists());
}

#[test]
fn vae_channel_mismatch_is_rejected_before_any_write() {
    let dir = tempdir().unwrap();
    let config = vae_config();
    let samples: Vec<f32> = (0..32).map(|i| (i as f32 * 0.2).cos() * 0.25).collect();
    let data = vec![WaveformBatch::new(2, samples).unwrap()];

    let err = train_vae(vae_spec(&config, &data, checkpoints(dir.path()))).unwrap_err();

    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    assert!(!dir.path().join(VAE_META_FILE).exists());
}

#[test]
fn vae_frame_energy_variation_rate_mismatch_is_rejected_before_any_write() {
    let dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    let mut spec = vae_spec(&config, &data, checkpoints(dir.path()));
    spec.reconstruction = spec.reconstruction.with_frame_energy_variation(
        FrameEnergyVariationLoss::new(1.0, config.encoder.total_stride() + 1, 1e-4).unwrap(),
    );

    let err = train_vae(spec).unwrap_err();

    assert!(
        err.to_string().contains("must equal encoder total stride"),
        "got {err}"
    );
    assert!(!dir.path().join(VAE_META_FILE).exists());
}
