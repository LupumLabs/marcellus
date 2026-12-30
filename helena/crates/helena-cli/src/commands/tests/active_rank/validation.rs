use super::fixture::train_tiny_vae;
use super::*;

#[test]
fn active_rank_rejects_recipe_mismatch_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, _recipe_hash, _audio) = train_tiny_vae(dir.path());

    let err = run(
        Cli {
            command: Command::ActiveRank(ActiveRankArgs {
                config,
                checkpoint,
                // Valid sha256 shape ensures verification reaches mismatch handling.
                recipe_hash: format!("sha256:{}", "0".repeat(64)),
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                out: dir.path().join("active-rank.json"),
                energy_fraction: None,
                max_windows: None,
                backend: ActiveRankBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Checkpoint(_)), "got {err:?}");
}
