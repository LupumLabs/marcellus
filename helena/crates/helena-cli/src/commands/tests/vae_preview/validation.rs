use super::*;

#[test]
fn vae_preview_rejects_stale_active_rank_artifact() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = fixture::train_tiny_vae(dir.path());
    let active_rank =
        fixture::write_active_rank_with_recipe(dir.path(), "sha256:stale-active-rank");

    let err = run(
        Cli {
            command: Command::VaePreview(VaePreviewArgs {
                checkpoint,
                recipe_hash,
                active_rank,
                out: dir.path().join("previews"),
                duration_seconds: 1.0,
                path: VaePreviewPath::Center,
                axis: None,
                amplitude: 1.0,
                max_latent_frames: None,
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn vae_preview_caps_latent_frames_before_decode() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = fixture::train_tiny_vae(dir.path());
    let active_rank = fixture::write_active_rank_with_recipe(dir.path(), &recipe_hash);

    let err = run(
        Cli {
            command: Command::VaePreview(VaePreviewArgs {
                checkpoint,
                recipe_hash,
                active_rank,
                out: dir.path().join("previews"),
                duration_seconds: 2.0,
                path: VaePreviewPath::Center,
                axis: None,
                amplitude: 1.0,
                max_latent_frames: Some(std::num::NonZeroUsize::new(4).unwrap()),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
    assert!(err.to_string().contains("limit is 4"));
}

#[test]
fn vae_preview_parses_wgpu_backend_and_batch_size() {
    let cli = Cli::try_parse_from([
        "helena",
        "vae-preview",
        "--checkpoint",
        "ckpt",
        "--recipe-hash",
        "sha256:test",
        "--active-rank",
        "active-rank.json",
        "--out",
        "previews",
        "--backend",
        "wgpu",
        "--batch-size",
        "4",
    ])
    .unwrap();

    let Command::VaePreview(args) = cli.command else {
        panic!("expected vae-preview command");
    };
    assert_eq!(args.backend, VaeDecodeBackend::Wgpu);
    assert_eq!(args.batch_size.get(), 4);
}
