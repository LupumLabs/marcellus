use super::*;

#[test]
fn train_vae_resume_records_source_checkpoint_in_report_and_recipe() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let source_checkpoint = dir.path().join("vae-source");

    let mut source_out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config.clone(),
                vae_config: vae_config.clone(),
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: source_checkpoint.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut source_out,
    )
    .unwrap();
    let source_report: serde_json::Value = serde_json::from_slice(&source_out).unwrap();
    let source_recipe = source_report["recipe_hash"].as_str().unwrap().to_owned();

    let resumed_checkpoint = dir.path().join("vae-resumed");
    let mut resumed_out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: resumed_checkpoint,
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: Some(source_checkpoint.clone()),
                resume_recipe_hash: Some(source_recipe.clone()),
            }),
        },
        &mut resumed_out,
    )
    .unwrap();

    let resumed_report: serde_json::Value = serde_json::from_slice(&resumed_out).unwrap();
    assert_ne!(
        resumed_report["recipe_hash"], source_report["recipe_hash"],
        "continuation recipe must include the source checkpoint identity"
    );
    assert_eq!(
        resumed_report["resume_from"]["checkpoint_dir"],
        source_checkpoint.display().to_string()
    );
    assert_eq!(resumed_report["resume_from"]["recipe_hash"], source_recipe);
    assert_eq!(resumed_report["resume_from"]["checkpoint_step"], 1);
}
