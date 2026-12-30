use super::*;

#[test]
fn train_mlp_writes_a_checkpoint_and_report() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");
    write_wav(
        &dir.path().join("audio/a.wav"),
        &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7],
    );
    write_wav(&dir.path().join("audio/b.wav"), &[0.0, -0.1, -0.2, -0.3]);
    let latents = encode(dir.path(), &config);
    let out_dir = dir.path().join("ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::Train(TrainArgs {
                config: config.clone(),
                manifest: None,
                root: None,
                latents,
                normalization: None,
                out: out_dir.clone(),
                checkpoint_every: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["generator_kind"], "mlp");
    assert_eq!(report["windows"], 3);
    assert_eq!(report["steps"], 1);
    assert_eq!(report["latent_dim"], 2);
    assert_eq!(report["cond_dim"], 2);
    assert!(out_dir.join(helena_train::META_FILE).is_file());
}

#[test]
fn train_mlp_rejects_a_normalization_argument() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");
    write_wav(&dir.path().join("audio/a.wav"), &[0.0, 0.1, 0.2, 0.3]);
    write_wav(&dir.path().join("audio/b.wav"), &[0.0, -0.1, -0.2, -0.3]);
    let latents = encode(dir.path(), &config);

    let err = run(
        Cli {
            command: Command::Train(TrainArgs {
                config,
                manifest: None,
                root: None,
                latents,
                normalization: Some(dir.path().join("unused.json")),
                out: dir.path().join("ckpt"),
                checkpoint_every: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Unsupported(_)), "got {err:?}");
}
