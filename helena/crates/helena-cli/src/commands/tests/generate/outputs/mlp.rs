use super::*;

#[test]
fn generate_mlp_writes_a_wav_and_artifact_per_item() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");
    let checkpoint = train_mlp(dir.path(), &config);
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
    assert_eq!(report["generator_kind"], "mlp");
    assert_eq!(report["items"], 2);
    assert_eq!(report["latent_dim"], 2);
    assert_eq!(report["cond_dim"], 2);
    assert_eq!(report["latent_hz"], 4.0);

    let first = &report["outputs"][0];
    assert!(first["frames"].as_u64().is_some_and(|f| f > 0));
    assert!(
        first["samples"].is_null(),
        "old `samples` key still present"
    );
    assert!(first["channels"].as_u64().is_some());

    for index in ["000000", "000001"] {
        let wav = out.join(format!("{index}.wav"));
        let artifact = out.join(format!("{index}.artifact.json"));
        assert!(wav.is_file(), "missing {index}.wav");
        let body = fs::read_to_string(&artifact).unwrap();
        assert!(body.contains("\"synthetic\": true"), "{index} not labelled");
    }
}
