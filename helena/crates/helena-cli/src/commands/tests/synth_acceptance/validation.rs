use super::*;

#[test]
fn synth_acceptance_rejects_stale_active_rank_artifact() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_vae(dir.path());
    let active_rank = write_active_rank_with_recipe(dir.path(), "sha256:stale-active-rank");
    let acceptance_config = write_acceptance_config(dir.path(), &active_rank, "audio/a.wav");

    let err = run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint,
                recipe_hash,
                acceptance_config,
                preview_out: None,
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
fn synth_acceptance_requires_generated_conditioning_for_frame_energy_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_frame_conditioned_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config(dir.path(), &active_rank, "audio/a.wav");

    let err = run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint,
                recipe_hash,
                acceptance_config,
                preview_out: None,
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
    assert!(err.to_string().contains("generated_conditioning"));
}

#[test]
fn synth_acceptance_rejects_generated_conditioning_for_latent_only_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config_with_generated_conditioning(
        dir.path(),
        &active_rank,
        "audio/a.wav",
        r#"[generated_conditioning]
type = "frame_energy_from_in_domain"
"#,
    );

    let err = run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint,
                recipe_hash,
                acceptance_config,
                preview_out: None,
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
    assert!(err.to_string().contains("does not accept"));
}

#[test]
fn synth_acceptance_rejects_invalid_generated_conditioning_value() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_frame_conditioned_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config_with_generated_conditioning(
        dir.path(),
        &active_rank,
        "audio/a.wav",
        r#"[generated_conditioning]
type = "frame_energy_constant"
value = -0.1
"#,
    );

    let err = run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint,
                recipe_hash,
                acceptance_config,
                preview_out: None,
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
    assert!(err.to_string().contains("finite and non-negative"));
}

#[test]
fn synth_acceptance_rejects_ragged_probe_config_before_checkpoint_io() {
    let dir = tempfile::tempdir().unwrap();
    let active_rank = write_active_rank_with_recipe(dir.path(), "sha256:unused");
    let acceptance_config = dir.path().join("acceptance.toml");
    fs::write(
        &acceptance_config,
        format!(
            r#"active_rank = "{}"

[[sweeps]]
axis = 0
low = 0.0
high = 1.0
steps = 2
chunk_latent_frames = 1

[sensitivity]
control_points = [[0.0], [0.1, 0.2]]
epsilon = 0.05
chunk_latent_frames = 1

[runtime]
paths = [[[0.0]]]

[ood_kl]
in_domain_audio = ["missing.wav"]
probe_audio = ["missing.wav"]
"#,
            active_rank.display()
        ),
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint: dir.path().join("missing-ckpt"),
                recipe_hash: "sha256:missing".to_owned(),
                acceptance_config,
                preview_out: None,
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
fn synth_acceptance_rejects_invalid_thresholds_before_checkpoint_io() {
    let dir = tempfile::tempdir().unwrap();
    let acceptance_config = dir.path().join("acceptance.toml");
    fs::write(
        &acceptance_config,
        r#"active_rank = "missing-active-rank.json"

[[sweeps]]
axis = 0
low = 0.0
high = 1.0
steps = 2
chunk_latent_frames = 1

[sensitivity]
control_points = [[0.0]]
epsilon = 0.05
chunk_latent_frames = 1

[runtime]
paths = [[[0.0]]]

[ood_kl]
in_domain_audio = ["missing.wav"]
probe_audio = ["missing.wav"]

[thresholds]
min_active_rank = 0
"#,
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint: dir.path().join("missing-ckpt"),
                recipe_hash: "sha256:missing".to_owned(),
                acceptance_config,
                preview_out: None,
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();

    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
    assert!(
        err.to_string().contains("thresholds.min_active_rank"),
        "got {err:?}"
    );
}
