use super::*;

fn variants() -> Vec<(&'static str, BuiltinGenerator, Option<LatentNorm>)> {
    vec![
        (
            "mlp",
            BuiltinGenerator::Mlp(MlpTrainerConfig::new(COND_DIM, 8, LATENT_DIM)),
            None,
        ),
        (
            "diffusion_mlp",
            BuiltinGenerator::DiffusionMlp(DiffusionTrainerConfig::new(
                LATENT_DIM, COND_DIM, 8, 16,
            )),
            Some(identity_norm()),
        ),
        (
            "diffusion",
            BuiltinGenerator::Diffusion {
                trainer: DiffusionTrainerConfig::new(LATENT_DIM, COND_DIM, 8, 16),
                backbone: unet_backbone(),
            },
            Some(identity_norm()),
        ),
    ]
}

#[test]
fn reloads_each_variant_and_generates_a_sized_latent() {
    let params = GenerationParams {
        duration: ClipDuration::new(FRAMES as f32 / 4.0).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(0),
            temperature: Temperature::new(1.0).unwrap(),
        },
        guidance: helena::GuidanceScale::NEUTRAL,
    };
    for (kind, generator, normalization) in variants() {
        let dir = tempdir().unwrap();
        let data = batch();
        train(spec(
            &generator,
            &data,
            normalization,
            checkpoints(dir.path()),
        ))
        .unwrap();

        let reloaded = reload(&generator, dir.path(), &recipe())
            .unwrap_or_else(|e| panic!("{kind} reload failed: {e:?}"));
        let latent = reloaded.generate(&conditioning(), &params).unwrap();
        let seq = latent.repr();
        assert_eq!(
            (seq.frames(), seq.dim()),
            (FRAMES, LATENT_DIM),
            "{kind} latent shape"
        );
    }
}

#[test]
fn reload_rejects_a_recipe_mismatch_before_loading_weights() {
    let (_, generator, normalization) = variants().swap_remove(2);
    let dir = tempdir().unwrap();
    let data = batch();
    train(spec(
        &generator,
        &data,
        normalization,
        checkpoints(dir.path()),
    ))
    .unwrap();

    assert!(matches!(
        reload(&generator, dir.path(), &other_recipe()),
        Err(Error::Checkpoint(_))
    ));
}

#[test]
fn guidance_schedule_reaches_the_reloaded_diffusion_generator() {
    let (_, generator, normalization) = variants().swap_remove(2);
    let dir = tempdir().unwrap();
    let data = batch();
    train(spec(
        &generator,
        &data,
        normalization,
        checkpoints(dir.path()),
    ))
    .unwrap();

    let params = GenerationParams {
        duration: ClipDuration::new(FRAMES as f32 / 4.0).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(7),
            temperature: Temperature::new(1.0).unwrap(),
        },
        guidance: helena::GuidanceScale::new(3.0).unwrap(),
    };
    let sample = |guidance| {
        values(
            reload_with_guidance(&generator, dir.path(), guidance)
                .unwrap()
                .generate(&conditioning(), &params)
                .unwrap(),
        )
    };

    let constant = sample(GuidanceSchedule::Constant);
    let covering = sample(GuidanceSchedule::Interval(
        GuidanceInterval::new(0.0, 1.0).unwrap(),
    ));
    let monotone = sample(GuidanceSchedule::Monotone);

    assert_eq!(
        covering, constant,
        "covering interval must equal constant CFG"
    );
    assert_ne!(
        monotone, constant,
        "monotone schedule must reshape the sampled latent"
    );
}
