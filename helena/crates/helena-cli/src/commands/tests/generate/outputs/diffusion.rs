use super::*;

#[test]
fn generate_diffusion_reloads_checkpoint_and_writes() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);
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
    assert_eq!(report["generator_kind"], "diffusion_mlp");
    assert_eq!(report["items"], 2);
    assert!(out.join("000000.wav").is_file());
    assert!(out.join("000001.wav").is_file());
    assert_eq!(report["guidance_schedule"], "constant");
    assert_eq!(report["guidance_scale"], 1.0);
}
