use super::*;

#[test]
fn train_vae_accepts_decoder_amplitude_activation_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[[vae.decoder.stages]]",
            "\namplitude_activation = \"sigmoid\"\n\n[[vae.decoder.stages]]",
        ),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Io(_)), "got {err:?}");
}
