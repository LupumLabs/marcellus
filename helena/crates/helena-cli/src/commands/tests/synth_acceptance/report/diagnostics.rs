use super::*;

#[test]
fn synth_acceptance_reports_trained_vae_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config(dir.path(), &active_rank, "audio/a.wav");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint: checkpoint.clone(),
                recipe_hash: recipe_hash.clone(),
                acceptance_config: acceptance_config.clone(),
                preview_out: None,
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["checkpoint"], checkpoint.display().to_string());
    assert_eq!(report["recipe_hash"], recipe_hash);
    assert_eq!(report["descriptor"], "waveform-summary");
    assert_eq!(report["sample_rate"], 8);
    assert_eq!(report["channels"], 1);
    assert_eq!(report["backend"], "cpu");
    assert_eq!(report["batch_size"], 2);
    assert_eq!(report["latent_dim"], 2);
    assert_eq!(report["control_dim"], 1);
    assert_eq!(report["active"]["active_rank"], 1);
    assert_eq!(report["sweeps"].as_array().unwrap().len(), 1);
    assert_eq!(report["sweeps"][0]["continuity"]["descriptor_dim"], 5);
    assert_eq!(report["inputs"]["encoder_stride"], 2);
    assert_eq!(
        report["inputs"]["generated_conditioning"]["type"],
        "latent_only"
    );
    assert_eq!(report["inputs"]["ood_kl_window_frames"], 64);
    assert_eq!(report["inputs"]["ood_kl_max_windows_per_file"], 4);
    assert_eq!(report["inputs"]["runtime_hold_latent_frames"], 1);
    assert_eq!(
        report["inputs"]["runtime_path_latent_frames"]
            .as_array()
            .unwrap()
            .iter()
            .map(|value| value.as_u64().unwrap())
            .collect::<Vec<_>>(),
        vec![1, 2]
    );
    assert_eq!(report["inputs"]["in_domain_audio"][0]["frames"], 8);
    assert_eq!(report["inputs"]["in_domain_audio"][0]["analysis_frames"], 8);
    assert_eq!(
        report["inputs"]["in_domain_audio"][0]["dropped_trailing_frames"],
        0
    );
    assert_eq!(report["inputs"]["in_domain_audio"][0]["ood_kl_windows"], 1);
    assert_eq!(report["inputs"]["in_domain_audio"][0]["sampled_frames"], 8);
    assert_eq!(
        report["inputs"]["in_domain_audio"][0]["unsampled_analysis_frames"],
        0
    );
    assert_eq!(report["ood_kl"]["in_domain_count"], 1);
    assert_eq!(report["sensitivity"]["point_count"], 2);
    assert_eq!(
        report["sensitivity"]["mean_direction_norm_by_axis"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(report["runtime"]["observation_count"], 2);
    assert!(report.get("preview_wavs").is_none());
    assert!(report["policy"].is_null());
}

#[test]
fn synth_acceptance_reports_frame_energy_generated_conditioning() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_frame_conditioned_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config_with_generated_conditioning(
        dir.path(),
        &active_rank,
        "audio/a.wav",
        r#"[generated_conditioning]
type = "frame_energy_constant"
value = 0.0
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
                batch_size: std::num::NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(
        report["inputs"]["generated_conditioning"]["type"],
        "frame_energy_constant"
    );
    assert_eq!(report["inputs"]["generated_conditioning"]["channels"], 1);
    assert_eq!(report["inputs"]["generated_conditioning"]["value"], 0.0);
    assert_eq!(report["sensitivity"]["point_count"], 2);
    assert_eq!(report["runtime"]["observation_count"], 2);
}

#[test]
fn synth_acceptance_resolves_frame_energy_generated_conditioning_from_in_domain_audio() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_frame_conditioned_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config_with_generated_conditioning(
        dir.path(),
        &active_rank,
        "audio/a.wav",
        r#"[generated_conditioning]
type = "frame_energy_from_in_domain"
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
                batch_size: std::num::NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let value = report["inputs"]["generated_conditioning"]["value"]
        .as_f64()
        .unwrap();
    let expected = [0.0f64, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]
        .as_chunks::<2>()
        .0
        .iter()
        .map(|chunk| ((chunk[0] * chunk[0] + chunk[1] * chunk[1]) / 2.0).sqrt())
        .sum::<f64>()
        / 4.0;

    assert_eq!(
        report["inputs"]["generated_conditioning"]["type"],
        "frame_energy_constant"
    );
    assert_eq!(report["inputs"]["generated_conditioning"]["channels"], 1);
    assert!((value - expected).abs() < 1e-6);
}
