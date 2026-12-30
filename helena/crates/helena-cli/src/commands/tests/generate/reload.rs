use super::*;

#[test]
fn generate_rejects_a_config_that_did_not_produce_the_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");
    let checkpoint = train_mlp(dir.path(), &config);

    let edited = fs::read_to_string(&config).unwrap().replace(
        "experiment_name = \"fixture\"",
        "experiment_name = \"other\"",
    );
    fs::write(&config, edited).unwrap();

    let err = run(
        Cli {
            command: Command::Generate(generate_args(&config, checkpoint, dir.path().join("gen"))),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Checkpoint(_)), "got {err:?}");
}

#[test]
fn generate_accepts_a_config_that_differs_only_in_inference_knobs() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let edited = fs::read_to_string(&config)
        .unwrap()
        .replace("guidance_scale = 1.0", "guidance_scale = 3.0");
    fs::write(&config, edited).unwrap();

    let out = dir.path().join("gen");
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::Generate(generate_args(&config, checkpoint, out.clone())),
        },
        &mut stdout,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    assert_eq!(report["guidance_scale"], 3.0);
    assert!(out.join("000000.wav").is_file());
}

#[test]
fn generate_rejects_a_missing_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");

    let err = run(
        Cli {
            command: Command::Generate(generate_args(
                &config,
                dir.path().join("absent"),
                dir.path().join("gen"),
            )),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(
        matches!(err, helena::Error::Io(_) | helena::Error::Checkpoint(_)),
        "got {err:?}"
    );
}
