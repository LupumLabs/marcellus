use super::*;

#[test]
fn generate_diffusion_applies_inference_time_guidance() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);
    let out = dir.path().join("gen");

    let args = GenerateArgs {
        guidance_scale: Some(3.0),
        guidance_schedule: Some(helena::diffusion::GuidanceSchedule::Monotone),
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
    assert_eq!(report["guidance_schedule"], "monotone");
    assert_eq!(report["guidance_scale"], 3.0);
    assert!(out.join("000000.wav").is_file());

    let artifact: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(out.join("000000.artifact.json")).unwrap())
            .unwrap();
    assert_eq!(
        artifact["generation"]["guidance_schedule"]["type"],
        "monotone"
    );
    assert_eq!(artifact["generation"]["guidance"], 3.0);
}
