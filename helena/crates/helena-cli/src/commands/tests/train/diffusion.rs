use super::*;

fn diffusion_prelude(dir: &Path) -> (PathBuf, PathBuf, PathBuf) {
    let config = write_fixture_config_with_generator(dir, "tabular", "vector", 2, "diffusion_mlp");
    write_manifest(dir, "tabular");
    write_wav(&dir.join("audio/a.wav"), &[0.0, 0.1, 0.2, 0.3]);
    write_wav(&dir.join("audio/b.wav"), &[0.0, -0.1, -0.2, -0.3]);
    let latents = encode(dir, &config);
    let normalization = dir.join("norm.json");
    run(
        Cli {
            command: Command::FitStats(FitStatsArgs {
                latents: latents.clone(),
                out: normalization.clone(),
                eps: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap();
    (config, latents, normalization)
}

#[test]
fn train_diffusion_writes_a_checkpoint_with_normalization() {
    let dir = tempfile::tempdir().unwrap();
    let (config, latents, normalization) = diffusion_prelude(dir.path());
    let out_dir = dir.path().join("ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::Train(TrainArgs {
                config,
                manifest: None,
                root: None,
                latents,
                normalization: Some(normalization),
                out: out_dir.clone(),
                checkpoint_every: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["generator_kind"], "diffusion_mlp");
    assert!(out_dir.join(helena_train::DIFFUSION_META_FILE).is_file());
}

#[test]
fn train_diffusion_without_normalization_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let (config, latents, _normalization) = diffusion_prelude(dir.path());

    let err = run(
        Cli {
            command: Command::Train(TrainArgs {
                config,
                manifest: None,
                root: None,
                latents,
                normalization: None,
                out: dir.path().join("ckpt"),
                checkpoint_every: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}
