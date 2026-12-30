use super::*;

#[test]
fn synth_acceptance_expands_runtime_hold_latent_frames() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config_with_runtime_settings(
        dir.path(),
        &active_rank,
        "audio/a.wav",
        "hold_latent_frames = 3",
    );

    let mut out = Vec::new();
    run(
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
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["inputs"]["runtime_hold_latent_frames"], 3);
    assert_eq!(
        report["inputs"]["runtime_path_latent_frames"]
            .as_array()
            .unwrap()
            .iter()
            .map(|value| value.as_u64().unwrap())
            .collect::<Vec<_>>(),
        vec![3, 6]
    );
    assert_eq!(report["runtime"]["observation_count"], 2);
    assert!(
        (report["runtime"]["total_audio_seconds"].as_f64().unwrap() - 2.25).abs() < f64::EPSILON
    );
}

#[test]
fn synth_acceptance_truncates_probe_audio_to_encoder_stride() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_vae(dir.path());
    let probe_audio = dir.path().join("audio/probe.wav");
    write_wav(&probe_audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8]);
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config(dir.path(), &active_rank, "audio/probe.wav");

    let mut out = Vec::new();
    run(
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
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let audio = &report["inputs"]["in_domain_audio"][0];
    assert_eq!(audio["frames"], 9);
    assert_eq!(audio["analysis_frames"], 8);
    assert_eq!(audio["dropped_trailing_frames"], 1);
    assert_eq!(audio["ood_kl_windows"], 1);
    assert_eq!(audio["sampled_frames"], 8);
    assert_eq!(audio["unsampled_analysis_frames"], 0);
    assert_eq!(report["inputs"]["probe_audio"][0], *audio);
}

#[test]
fn synth_acceptance_caps_ood_kl_windows_per_file() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_vae(dir.path());
    let probe_audio = dir.path().join("audio/long.wav");
    let samples: Vec<f32> = (0..40).map(|frame| frame as f32 / 40.0).collect();
    write_wav(&probe_audio, &samples);
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config_with_ood_settings(
        dir.path(),
        &active_rank,
        "audio/long.wav",
        r#"window_seconds = 1.0
max_windows_per_file = 2
"#,
    );

    let mut out = Vec::new();
    run(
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
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let audio = &report["inputs"]["in_domain_audio"][0];
    assert_eq!(report["inputs"]["ood_kl_window_frames"], 8);
    assert_eq!(report["inputs"]["ood_kl_max_windows_per_file"], 2);
    assert_eq!(audio["frames"], 40);
    assert_eq!(audio["analysis_frames"], 40);
    assert_eq!(audio["dropped_trailing_frames"], 0);
    assert_eq!(audio["ood_kl_windows"], 2);
    assert_eq!(audio["sampled_frames"], 16);
    assert_eq!(audio["unsampled_analysis_frames"], 24);
    assert_eq!(report["ood_kl"]["in_domain_count"], 2);
    assert_eq!(report["ood_kl"]["probe_count"], 2);
}
