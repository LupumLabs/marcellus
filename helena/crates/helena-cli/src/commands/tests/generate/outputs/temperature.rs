use super::*;

#[test]
fn generate_applies_inference_time_temperature() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);
    let out = dir.path().join("gen");

    let args = GenerateArgs {
        temperature: Some(0.5),
        ..generate_args(&config, checkpoint, out.clone())
    };

    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::Generate(args),
        },
        &mut stdout,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    assert_eq!(report["seed_policy"]["policy"], "seeded");
    assert_eq!(report["seed_policy"]["temperature"], 0.5);
    assert!(out.join("000000.wav").is_file());

    let artifact: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(out.join("000000.artifact.json")).unwrap())
            .unwrap();
    assert_eq!(artifact["generation"]["seed"]["seeded"]["temperature"], 0.5);
}
