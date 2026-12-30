use super::*;

#[test]
fn save_then_load_reconstructs_identically() {
    let device = helena_model::cpu_device();
    let (trainer, stride) = trained(0.1);

    // Reference: the trainer's own in-memory inference projection, the route `load_vae`
    // mirrors from disk.
    let reference = trainer.trained_vae();

    let dir = tempfile::tempdir().unwrap();
    let saved = trainer
        .save_checkpoint(dir.path(), "run-5c", 20, &recipe("a"))
        .unwrap();
    // The digest in the name keeps already-published sidecars immutable across
    // repeated saves at the same step.
    let digest = saved.weights_fingerprint(dir.path()).unwrap().to_string();
    assert_eq!(
        saved.weights_file.to_str().unwrap(),
        format!(
            "vae-weights-20-{}.helw",
            digest.strip_prefix("sha256:").unwrap()
        ),
        "unexpected blob name"
    );

    let (meta, reloaded) = load_vae(dir.path(), &recipe("a"), &device).unwrap();
    assert_eq!(meta.provenance.run_id, "run-5c");
    assert_eq!(meta.provenance.step, 20);
    assert_eq!(
        meta.beta, 0.1,
        "the training beta is recorded for provenance"
    );
    assert_eq!(
        meta.beta_schedule,
        VaeBetaSchedule::Constant,
        "fixed-beta training records the constant schedule"
    );

    // Lossless weights + seed-regenerated synth + RNG-free mean decode yields bit identity.
    let x = mono(2 * stride);
    let a = reconstruct(&reference, x.clone());
    let b = reconstruct(&reloaded, x);
    assert_eq!(
        b.dims(),
        [1, 1, 2 * stride],
        "reload is a rate-consistent pipeline"
    );
    assert_eq!(
        max_abs_diff(a, b),
        0.0,
        "reloaded VAE must reconstruct bit-identically to the trained one"
    );
    let _ = tiny_time_base(); // documents the composite clock; not needed for the VAE path
}

#[test]
fn save_records_latent_spread_policy() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let policy = VaeLatentSpread::new(0.05, 0.25).unwrap();
    let trainer = VaeTrainerConfig::new()
        .with_learning_rate(1e-3)
        .init(
            &tiny_config(),
            objective(0.1).with_latent_spread(policy),
            VaeBetaSchedule::Constant,
            None,
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();
    let dir = tempfile::tempdir().unwrap();

    trainer
        .save_checkpoint(dir.path(), "run-spread", 1, &recipe("a"))
        .unwrap();

    let meta = VaeCheckpointMeta::load_from_dir(dir.path()).unwrap();
    assert_eq!(meta.latent_spread, Some(policy));
}

#[test]
fn save_then_load_weight_normalized_vae_reconstructs_identically() {
    let device = helena_model::cpu_device();
    let mut config = tiny_config();
    config.encoder.weight_normalization = CausalWeightNormalization::PerOutputChannel;
    config.decoder.weight_normalization = CausalWeightNormalization::PerOutputChannel;
    let (trainer, stride) = trained_with_config(config, 0.1);
    let reference = trainer.trained_vae();

    let dir = tempfile::tempdir().unwrap();
    trainer
        .save_checkpoint(dir.path(), "run-wn", 20, &recipe("a"))
        .unwrap();

    let (meta, reloaded) = load_vae(dir.path(), &recipe("a"), &device).unwrap();
    assert_eq!(
        meta.config.encoder.weight_normalization,
        CausalWeightNormalization::PerOutputChannel
    );
    assert_eq!(
        meta.config.decoder.weight_normalization,
        CausalWeightNormalization::PerOutputChannel
    );

    let x = mono(2 * stride);
    let a = reconstruct(&reference, x.clone());
    let b = reconstruct(&reloaded, x);
    assert_eq!(max_abs_diff(a, b), 0.0);
}

#[test]
fn save_then_load_direct_waveform_vae_reconstructs_identically() {
    let device = helena_model::cpu_device();
    let mut config = tiny_config();
    config.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);
    let (trainer, stride) = trained_with_config(config, 0.1);
    let reference = trainer.trained_vae();

    let dir = tempfile::tempdir().unwrap();
    trainer
        .save_checkpoint(dir.path(), "run-detail", 20, &recipe("a"))
        .unwrap();

    let (meta, reloaded) = load_vae(dir.path(), &recipe("a"), &device).unwrap();
    assert_eq!(
        meta.config.decoder.fine_detail,
        DecoderFineDetailConfig::direct_waveform(1, 2, 0.25)
    );

    let x = mono(2 * stride);
    let a = reconstruct(&reference, x.clone());
    let b = reconstruct(&reloaded, x);
    assert_eq!(max_abs_diff(a, b), 0.0);
}

#[test]
fn save_then_load_harmonic_source_vae_reconstructs_identically() {
    let device = helena_model::cpu_device();
    let mut config = tiny_config();
    config.decoder.fine_detail = DecoderFineDetailConfig::harmonic_source(1, 3, 2, 220.0, 1.0, 0.2);
    let (trainer, stride) = trained_with_config(config, 0.1);
    let reference = trainer.trained_vae();

    let dir = tempfile::tempdir().unwrap();
    trainer
        .save_checkpoint(dir.path(), "run-harmonic", 20, &recipe("a"))
        .unwrap();

    let (meta, reloaded) = load_vae(dir.path(), &recipe("a"), &device).unwrap();
    assert_eq!(
        meta.config.decoder.fine_detail,
        DecoderFineDetailConfig::harmonic_source(1, 3, 2, 220.0, 1.0, 0.2)
    );

    let x = mono(2 * stride);
    let a = reconstruct(&reference, x.clone());
    let b = reconstruct(&reloaded, x);
    assert_eq!(max_abs_diff(a, b), 0.0);
}

#[test]
fn save_then_load_energy_envelope_vae_reconstructs_identically() {
    let device = helena_model::cpu_device();
    let mut config = tiny_config();
    config.decoder.energy_envelope = DecoderEnergyEnvelopeConfig::per_channel(1, 4.0);
    let (trainer, stride) = trained_with_config(config, 0.1);
    let reference = trainer.trained_vae();

    let dir = tempfile::tempdir().unwrap();
    trainer
        .save_checkpoint(dir.path(), "run-energy", 20, &recipe("a"))
        .unwrap();

    let (meta, reloaded) = load_vae(dir.path(), &recipe("a"), &device).unwrap();
    assert_eq!(
        meta.config.decoder.energy_envelope,
        DecoderEnergyEnvelopeConfig::per_channel(1, 4.0)
    );

    let x = mono(2 * stride);
    let a = reconstruct(&reference, x.clone());
    let b = reconstruct(&reloaded, x);
    assert_eq!(max_abs_diff(a, b), 0.0);
}
