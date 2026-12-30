use super::*;

#[test]
fn new_rejects_non_sibling_weights_file() {
    for bad in ["/abs/weights.helw", "../weights.helw", "nested/w.helw"] {
        assert!(
            matches!(
                CheckpointMeta::new("r", 0, recipe("a"), bad),
                Err(Error::Checkpoint(_))
            ),
            "expected rejection for {bad}"
        );
    }
}

#[test]
fn save_model_then_load_generator_round_trips() {
    let device = helena_model::cpu_device();
    device.seed(0);
    let (cond_dim, hidden_dim, latent_dim) = (2usize, 8usize, 2usize);
    let clock = latent_clock(4);

    let in_memory = MlpGenerator::from_model(
        MlpConfig::new(cond_dim + 1, hidden_dim, latent_dim).init(&device),
        clock,
    )
    .unwrap();

    let dir = tempfile::tempdir().unwrap();
    let meta = CheckpointMeta::save_model(dir.path(), in_memory.model(), "run-7", 42, recipe("a"))
        .unwrap();
    let name = meta.weights_file.to_str().unwrap();
    // The keyed format commits to a stable per-step name (the random suffix is on the
    // staged temp file, not the committed blob).
    assert_eq!(name, "weights-42.helw", "unexpected blob name");
    assert!(dir.path().join(&meta.weights_file).exists());
    assert!(dir.path().join(META_FILE).exists());

    let config = MlpGeneratorConfig::new(cond_dim, hidden_dim, latent_dim, clock);
    let (loaded_meta, restored) =
        load_generator(dir.path(), &config, &recipe("a"), &device).unwrap();
    assert_eq!(loaded_meta.run_id, "run-7");
    assert_eq!(loaded_meta.step, 42);

    let c = conditioning([0.3, -0.4]);
    let p = deterministic(1.0);
    // Both generators emit `Latent<Continuous>` (the kind is a type parameter now).
    assert_eq!(
        in_memory.generate(&c, &p).unwrap(),
        restored.generate(&c, &p).unwrap()
    );
}

#[test]
fn save_model_creates_missing_directory() {
    let device = helena_model::cpu_device();
    device.seed(1);
    let model = MlpConfig::new(3, 4, 2).init(&device);
    let root = tempfile::tempdir().unwrap();
    let dir = root.path().join("run").join("ckpt");
    let meta = CheckpointMeta::save_model(&dir, &model, "r", 0, recipe("a")).unwrap();
    assert!(dir.join(&meta.weights_file).exists());
    assert!(dir.join(META_FILE).exists());
}

#[test]
fn same_step_save_commits_to_the_stable_name_atomically() {
    // The keyed format commits every same-step write to the *stable* `weights-42.helw`
    // (the random suffix is on the staged temp file). A retry therefore reuses the name
    // and atomically replaces the blob via the temp-then-rename commit, so a reader
    // always finds a complete blob the sidecar resolves to.
    let device = helena_model::cpu_device();
    device.seed(2);
    let model = MlpConfig::new(3, 4, 2).init(&device);
    let dir = tempfile::tempdir().unwrap();

    let first = CheckpointMeta::save_model(dir.path(), &model, "run", 42, recipe("a")).unwrap();
    let second = CheckpointMeta::save_model(dir.path(), &model, "run", 42, recipe("a")).unwrap();

    assert_eq!(
        first.weights_file, second.weights_file,
        "a same-step retry commits to the stable per-step name"
    );
    assert!(dir.path().join(&second.weights_file).exists());
    assert_eq!(
        CheckpointMeta::load_from_dir(dir.path())
            .unwrap()
            .weights_file,
        second.weights_file
    );
}

#[test]
fn load_generator_rejects_legacy_unversioned_sidecar() {
    // A pre-refoundation sidecar (unversioned, bare `recipe_hash` string) no longer
    // parses: the versioned envelope names the missing schema as an error rather than
    // back-filling it, so reload fails closed. (The path-escape and symlink rejections
    // are covered by the model crate's own `CheckpointMeta` tests.)
    let dir = tempfile::tempdir().unwrap();
    let legacy = r#"{"run_id":"r","step":0,"recipe_hash":"h","weights_file":"w.helw"}"#;
    std::fs::write(dir.path().join(META_FILE), legacy).unwrap();

    let device = helena_model::cpu_device();
    let config = MlpGeneratorConfig::new(2, 8, 2, latent_clock(4));
    assert!(matches!(
        load_generator(dir.path(), &config, &recipe("h"), &device),
        Err(Error::Checkpoint(_))
    ));
}

#[test]
fn load_generator_rejects_recipe_mismatch() {
    let device = helena_model::cpu_device();
    device.seed(0);
    let model = MlpConfig::new(2 + 1, 8, 2).init(&device);
    let dir = tempfile::tempdir().unwrap();
    CheckpointMeta::save_model(dir.path(), &model, "r", 0, recipe("trained")).unwrap();

    let config = MlpGeneratorConfig::new(2, 8, 2, latent_clock(4));
    assert!(matches!(
        load_generator(dir.path(), &config, &recipe("other"), &device),
        Err(Error::Checkpoint(_))
    ));
    assert!(load_generator(dir.path(), &config, &recipe("trained"), &device).is_ok());
}

#[test]
fn meta_sidecar_round_trips_through_the_versioned_envelope() {
    let dir = tempfile::tempdir().unwrap();
    let meta = CheckpointMeta::new("run-1", 100, recipe("a"), "weights-100.helw").unwrap();
    meta.save(dir.path().join(META_FILE)).unwrap();
    let loaded = CheckpointMeta::load_from_dir(dir.path()).unwrap();
    assert_eq!(loaded.run_id, "run-1");
    assert_eq!(loaded.step, 100);
    assert_eq!(loaded.recipe, recipe("a"));
    assert_eq!(loaded.weights_file, Path::new("weights-100.helw"));
}

#[test]
fn verify_recipe_matches_and_mismatches() {
    let meta = CheckpointMeta::new("r", 0, recipe("good"), "weights-0.helw").unwrap();
    assert!(meta.verify_recipe(&recipe("good")).is_ok());
    assert!(matches!(
        meta.verify_recipe(&recipe("other")),
        Err(Error::Checkpoint(_))
    ));
}
