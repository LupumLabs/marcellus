use super::*;

#[test]
fn vae_reconstruct_uses_limit_as_default_assembly_cap() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = fixture::train_tiny_vae(dir.path());

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::VaeReconstruct(VaeReconstructArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: dir.path().join("recon"),
                max_windows: None,
                limit: std::num::NonZeroUsize::new(1).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["max_windows"], serde_json::Value::Null);
    assert_eq!(report["windows"], 1);
    assert_eq!(report["exported_pairs"], 1);
}

#[test]
fn vae_reconstruct_limit_bounds_direct_audio_loading() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = fixture::train_tiny_vae(dir.path());

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::VaeReconstruct(VaeReconstructArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![audio, dir.path().join("missing.wav")],
                out: dir.path().join("recon"),
                max_windows: None,
                limit: std::num::NonZeroUsize::new(1).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["audio_files"], 1);
    assert_eq!(report["windows"], 1);
    assert_eq!(report["exported_pairs"], 1);
}

#[test]
fn vae_reconstruct_honors_explicit_max_windows_above_limit() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = fixture::train_tiny_vae(dir.path());

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::VaeReconstruct(VaeReconstructArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: dir.path().join("recon"),
                max_windows: Some(std::num::NonZeroUsize::new(2).unwrap()),
                limit: std::num::NonZeroUsize::new(1).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["max_windows"], 2);
    assert_eq!(report["windows"], 2);
    assert_eq!(report["exported_pairs"], 1);
}
