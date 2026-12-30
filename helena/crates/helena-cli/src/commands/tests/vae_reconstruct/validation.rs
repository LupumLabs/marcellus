use super::*;

#[test]
fn vae_reconstruct_rejects_recipe_mismatch_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, _recipe_hash, _audio) = fixture::train_tiny_vae(dir.path());

    let err = run(
        Cli {
            command: Command::VaeReconstruct(VaeReconstructArgs {
                config,
                checkpoint,
                recipe_hash: format!("sha256:{}", "0".repeat(64)),
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("recon"),
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                limit: std::num::NonZeroUsize::new(1).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Checkpoint(_)), "got {err:?}");
}

#[test]
fn vae_reconstruct_parses_cli_args() {
    let cli = Cli::parse_from([
        "helena",
        "vae-reconstruct",
        "--config",
        "experiment.toml",
        "--checkpoint",
        "checkpoint",
        "--recipe-hash",
        "sha256:abc",
        "--audio",
        "audio.flac",
        "--out",
        "recon",
        "--max-windows",
        "8",
        "--limit",
        "2",
        "--backend",
        "wgpu",
        "--batch-size",
        "2",
    ]);

    let Command::VaeReconstruct(args) = cli.command else {
        panic!("expected vae-reconstruct command");
    };
    assert_eq!(args.config, PathBuf::from("experiment.toml"));
    assert_eq!(args.checkpoint, PathBuf::from("checkpoint"));
    assert_eq!(args.recipe_hash, "sha256:abc");
    assert_eq!(args.audio, vec![PathBuf::from("audio.flac")]);
    assert_eq!(args.out, PathBuf::from("recon"));
    assert_eq!(args.max_windows.unwrap().get(), 8);
    assert_eq!(args.limit.get(), 2);
    assert_eq!(args.backend, VaeDecodeBackend::Wgpu);
    assert_eq!(args.batch_size.get(), 2);
}
