use std::num::NonZeroUsize;

use super::*;
use crate::commands::tests::vae_reconstruct::fixture::{
    train_tiny_residual_split_vae, train_tiny_vae,
};

#[test]
fn residual_split_evaluator_parses_cli_args() {
    let cli = Cli::parse_from([
        "helena",
        "evaluate-vae-residual-split",
        "--config",
        "experiment.toml",
        "--checkpoint",
        "checkpoint",
        "--recipe-hash",
        "sha256:abc",
        "--audio",
        "audio.flac",
        "--max-windows",
        "6",
        "--backend",
        "wgpu",
        "--batch-size",
        "2",
    ]);

    let Command::EvaluateVaeResidualSplit(args) = cli.command else {
        panic!("expected evaluate-vae-residual-split command");
    };
    assert_eq!(args.config, PathBuf::from("experiment.toml"));
    assert_eq!(args.checkpoint, PathBuf::from("checkpoint"));
    assert_eq!(args.recipe_hash, "sha256:abc");
    assert_eq!(args.audio, vec![PathBuf::from("audio.flac")]);
    assert_eq!(args.max_windows.get(), 6);
    assert_eq!(args.backend, VaeDecodeBackend::Wgpu);
    assert_eq!(args.batch_size.get(), 2);
}

#[test]
fn residual_split_evaluator_reports_suffix_controls_and_attribution() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = train_tiny_residual_split_vae(dir.path());
    let mut out = Vec::new();

    run(
        Cli {
            command: Command::EvaluateVaeResidualSplit(EvaluateVaeResidualSplitArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![audio],
                max_windows: NonZeroUsize::new(2).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["latent_dim"], 4);
    assert_eq!(report["body_latent_dim"], 2);
    assert_eq!(report["residual_latent_dim"], 2);
    assert_eq!(report["windows"], 2);
    assert_eq!(report["controls"].as_array().unwrap().len(), 5);
    assert_eq!(report["controls"][0]["control"], "identity");
    assert_eq!(
        report["controls"][4]["control"],
        "mismatched_next_window_residual_suffix"
    );
    assert_eq!(report["carrier_invariance"]["max_abs_difference"], 0.0);
    assert!(report["attribution"]["fine_detail_without_latent_skip"].is_object());
    assert!(report["attribution"]["latent_skip_effect"].is_object());
}

#[test]
fn residual_split_evaluator_rejects_shared_layout_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, _audio) = train_tiny_vae(dir.path());

    let error = run(
        Cli {
            command: Command::EvaluateVaeResidualSplit(EvaluateVaeResidualSplitArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing.wav")],
                max_windows: NonZeroUsize::new(2).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(error, helena::Error::Validation(_)));
    assert!(error.to_string().contains("latent_layout residual_split"));
}
