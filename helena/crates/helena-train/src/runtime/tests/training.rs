use super::*;

#[test]
fn mlp_variant_writes_a_baseline_checkpoint() {
    let dir = tempdir().unwrap();
    let generator = BuiltinGenerator::Mlp(MlpTrainerConfig::new(COND_DIM, 8, LATENT_DIM));
    let data = batch();

    let metrics = train(spec(&generator, &data, None, checkpoints(dir.path()))).unwrap();

    assert_eq!(metrics.steps, 3);
    assert!(dir.path().join(META_FILE).exists());
    assert!(!dir.path().join(DIFFUSION_META_FILE).exists());
}

#[test]
fn diffusion_mlp_variant_writes_a_diffusion_checkpoint() {
    let dir = tempdir().unwrap();
    let generator =
        BuiltinGenerator::DiffusionMlp(DiffusionTrainerConfig::new(LATENT_DIM, COND_DIM, 8, 16));
    let data = batch();

    let metrics = train(spec(
        &generator,
        &data,
        Some(identity_norm()),
        checkpoints(dir.path()),
    ))
    .unwrap();

    assert_eq!(metrics.steps, 3);
    assert!(dir.path().join(DIFFUSION_META_FILE).exists());
}

#[test]
fn diffusion_unet_variant_writes_a_diffusion_checkpoint() {
    let dir = tempdir().unwrap();
    let generator = BuiltinGenerator::Diffusion {
        trainer: DiffusionTrainerConfig::new(LATENT_DIM, COND_DIM, 8, 16),
        backbone: unet_backbone(),
    };
    let data = batch();

    let metrics = train(spec(
        &generator,
        &data,
        Some(identity_norm()),
        checkpoints(dir.path()),
    ))
    .unwrap();

    assert_eq!(metrics.steps, 3);
    assert!(dir.path().join(DIFFUSION_META_FILE).exists());
}

#[test]
fn diffusion_without_normalization_is_rejected_before_any_write() {
    let dir = tempdir().unwrap();
    let generator =
        BuiltinGenerator::DiffusionMlp(DiffusionTrainerConfig::new(LATENT_DIM, COND_DIM, 8, 16));
    let data = batch();

    let err = train(spec(&generator, &data, None, checkpoints(dir.path()))).unwrap_err();

    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    assert!(!dir.path().join(DIFFUSION_META_FILE).exists());
}

#[test]
fn invalid_unet_backbone_is_rejected_without_panicking() {
    let dir = tempdir().unwrap();
    let generator = BuiltinGenerator::Diffusion {
        trainer: DiffusionTrainerConfig::new(LATENT_DIM, COND_DIM, 8, 16),
        backbone: unet_backbone().with_channel_mults(Vec::new()),
    };
    let data = batch();

    let err = train(spec(
        &generator,
        &data,
        Some(identity_norm()),
        checkpoints(dir.path()),
    ))
    .unwrap_err();

    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    assert!(!dir.path().join(DIFFUSION_META_FILE).exists());
}
