use super::*;

#[test]
fn train_vae_max_windows_keeps_multiple_direct_audio_files() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let audio_dir = dir.path().join("audio");
    fs::create_dir_all(&audio_dir).unwrap();
    let first = audio_dir.join("a.wav");
    let second = audio_dir.join("b.wav");
    write_wav(&first, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    write_wav(&second, &[1.0, 0.9, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![first.clone(), second.clone()],
                out: out_dir,
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(2).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["audio_files"], 2);
    assert_eq!(report["windows"], 2);
    assert_eq!(report["max_windows"], 2);
    assert_eq!(report["input_audio"].as_array().unwrap().len(), 2);
    assert_eq!(
        report["input_audio"][0]["path"],
        first.to_string_lossy().as_ref()
    );
    assert_eq!(
        report["input_audio"][1]["path"],
        second.to_string_lossy().as_ref()
    );
}
