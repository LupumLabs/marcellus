use super::*;

#[test]
fn vae_reconstruct_exports_original_reconstruction_pair() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = fixture::train_tiny_vae(dir.path());
    let out_dir = dir.path().join("recon");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::VaeReconstruct(VaeReconstructArgs {
                config: config.clone(),
                checkpoint: checkpoint.clone(),
                recipe_hash: recipe_hash.clone(),
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: out_dir.clone(),
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                limit: std::num::NonZeroUsize::new(1).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["checkpoint"], checkpoint.display().to_string());
    assert_eq!(report["recipe_hash"], recipe_hash);
    assert_eq!(report["config"], config.display().to_string());
    assert_eq!(report["sample_rate"], 8);
    assert_eq!(report["channels"], 1);
    assert_eq!(report["backend"], "cpu");
    assert_eq!(report["batch_size"], 1);
    assert_eq!(report["audio_files"], 1);
    assert_eq!(report["windows"], 1);
    assert_eq!(report["max_windows"], 1);
    assert_eq!(report["exported_pairs"], 1);
    assert_eq!(report["input_audio"].as_array().unwrap().len(), 1);
    assert_eq!(
        report["carrier_projection_responsiveness"],
        serde_json::Value::Null
    );

    let pair = &report["pairs"][0];
    assert_eq!(pair["index"], 0);
    assert_eq!(pair["frames"], 4);
    assert_eq!(pair["duration_seconds"], 0.5);
    for key in ["rms_error", "rms_original", "rms_reconstruction"] {
        let value = pair[key].as_f64().unwrap();
        assert!(value.is_finite() && value >= 0.0, "{key} = {value}");
    }
    for key in [
        "rms_error_to_original_ratio",
        "rms_reconstruction_to_original_ratio",
    ] {
        let value = pair[key].as_f64().unwrap();
        assert!(value.is_finite() && value >= 0.0, "{key} = {value}");
    }
    let signal = &pair["signal"];
    for key in ["zero_lag_correlation", "max_abs_correlation"] {
        let value = signal[key].as_f64().unwrap();
        assert!((-1.0..=1.0).contains(&value), "{key} = {value}");
    }
    assert!(signal["max_abs_correlation_lag_frames"].is_i64());
    if let Some(value) = signal["scale_invariant_snr_db"].as_f64() {
        assert!((-120.0..=120.0).contains(&value), "si-snr = {value}");
    }
    assert_eq!(pair["spectral"], serde_json::Value::Null);
    let attribution = &pair["decoder_attribution"];
    assert!(attribution["waveform_rms"].as_f64().unwrap().is_finite());
    assert!(attribution["carrier_rms"].as_f64().unwrap().is_finite());
    assert!(
        attribution["carrier_to_waveform_rms_ratio"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    let carrier_projection = &attribution["carrier_projection"];
    for key in [
        "weight_only_rms",
        "weight_only_to_carrier_rms_ratio",
        "temporally_centered_weight_only_rms",
        "temporally_centered_weight_only_to_carrier_rms_ratio",
        "bias_only_rms",
    ] {
        let value = carrier_projection[key].as_f64().unwrap();
        assert!(value.is_finite() && value >= 0.0, "{key} = {value}");
    }
    if let Some(value) = carrier_projection["bias_only_to_carrier_rms_ratio"].as_f64() {
        assert!(value.is_finite() && value >= 0.0);
    }
    assert_eq!(attribution["fine_detail_rms"], serde_json::Value::Null);
    assert_eq!(
        attribution["fine_detail_to_waveform_rms_ratio"],
        serde_json::Value::Null
    );
    assert_eq!(attribution["latent_skip"], serde_json::Value::Null);
    assert_eq!(attribution["input_film"], serde_json::Value::Null);
    assert!(
        attribution["additive_residual_rms"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
    assert_eq!(attribution["energy_envelope"], serde_json::Value::Null);

    let original = PathBuf::from(pair["original_wav"].as_str().unwrap());
    let reconstruction = PathBuf::from(pair["reconstruction_wav"].as_str().unwrap());
    assert_eq!(original, out_dir.join("original-000000.wav"));
    assert_eq!(reconstruction, out_dir.join("reconstruction-000000.wav"));
    for wav in [original, reconstruction] {
        let reader = hound::WavReader::open(wav).unwrap();
        assert_eq!(reader.spec().sample_rate, 8);
        assert_eq!(reader.spec().channels, 1);
        assert_eq!(reader.len(), 4);
    }
}

#[test]
fn vae_reconstruct_reports_latent_skip_ablation() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = fixture::train_tiny_latent_skip_vae(dir.path());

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
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                limit: std::num::NonZeroUsize::new(1).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let attribution = &report["pairs"][0]["decoder_attribution"];
    assert!(attribution["fine_detail_rms"].as_f64().unwrap().is_finite());
    let latent_skip = &attribution["latent_skip"];
    assert_eq!(latent_skip["bounded"], serde_json::Value::Null);
    for key in ["fine_detail_without_latent_skip_rms", "effect_rms"] {
        let value = latent_skip[key].as_f64().unwrap();
        assert!(value.is_finite() && value >= 0.0, "{key} = {value}");
    }
    for key in [
        "fine_detail_without_latent_skip_to_waveform_rms_ratio",
        "effect_to_waveform_rms_ratio",
        "effect_to_fine_detail_rms_ratio",
    ] {
        if let Some(value) = latent_skip[key].as_f64() {
            assert!(value.is_finite() && value >= 0.0, "{key} = {value}");
        }
    }
}

#[test]
fn vae_reconstruct_reports_bounded_latent_skip_counterfactual() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) =
        fixture::train_tiny_bounded_latent_skip_vae(dir.path());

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
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                limit: std::num::NonZeroUsize::new(1).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let bounded = &report["pairs"][0]["decoder_attribution"]["latent_skip"]["bounded"];
    let gain = &bounded["gain"];
    assert_eq!(gain["maximum_absolute"].as_f64(), Some(0.25));
    let effective = gain["effective"].as_f64().unwrap();
    let fraction = gain["absolute_fraction_of_maximum"].as_f64().unwrap();
    assert!(effective.is_finite() && effective.abs() <= 0.25);
    assert!(fraction.is_finite() && (0.0..=1.0).contains(&fraction));
    assert!((fraction - effective.abs() / 0.25).abs() < 1e-12);
    let learned_effect_rms = report["pairs"][0]["decoder_attribution"]["latent_skip"]["effect_rms"]
        .as_f64()
        .unwrap();
    for prefix in ["positive", "negative"] {
        let effect_rms = bounded[format!("{prefix}_maximum_effect_rms")]
            .as_f64()
            .unwrap();
        assert!(effect_rms.is_finite() && effect_rms >= 0.0);
        if let Some(ratio) =
            bounded[format!("{prefix}_maximum_effect_to_effect_rms_ratio")].as_f64()
        {
            assert!(ratio.is_finite() && ratio >= 0.0);
            assert!((ratio - effect_rms / learned_effect_rms).abs() < 1e-9);
        }
    }
    let decomposition = &bounded["projection_decomposition"];
    for component in [
        "weight_only",
        "temporally_centered_weight_only",
        "bias_only",
    ] {
        for prefix in ["positive", "negative"] {
            let effect_rms = decomposition[component][format!("{prefix}_maximum_effect_rms")]
                .as_f64()
                .unwrap();
            assert!(effect_rms.is_finite() && effect_rms >= 0.0);
            if let Some(ratio) = decomposition[component]
                [format!("{prefix}_maximum_effect_to_effect_rms_ratio")]
            .as_f64()
            {
                assert!(ratio.is_finite() && ratio >= 0.0);
                assert!((ratio - effect_rms / learned_effect_rms).abs() < 1e-9);
            }
        }
    }
}

#[test]
fn vae_reconstruct_exports_frame_conditioned_pair() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) =
        fixture::train_tiny_frame_conditioned_vae(dir.path());
    let out_dir = dir.path().join("recon");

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
                out: out_dir.clone(),
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                limit: std::num::NonZeroUsize::new(1).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["exported_pairs"], 1);
    assert!(report.get("film_counterfactual_responsiveness").is_none());
    assert_eq!(report["pairs"][0]["frames"], 4);
    assert!(out_dir.join("original-000000.wav").is_file());
    assert!(out_dir.join("reconstruction-000000.wav").is_file());
}

#[test]
fn vae_reconstruct_reports_frame_film_counterfactuals() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = fixture::train_tiny_frame_film_vae(dir.path());
    let second_audio = dir.path().join("audio/b.wav");
    write_wav(
        &second_audio,
        &[0.0, 0.02, 0.04, 0.06, 0.08, 0.1, 0.12, 0.14],
    );

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::VaeReconstruct(VaeReconstructArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![audio, second_audio],
                out: dir.path().join("recon"),
                max_windows: Some(std::num::NonZeroUsize::new(2).unwrap()),
                limit: std::num::NonZeroUsize::new(2).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["exported_pairs"], 2);
    assert_eq!(
        report["film_counterfactual_responsiveness"]["placement"],
        "input_film"
    );
    assert!(report["film_counterfactual_responsiveness"]["identity"].is_null());
    assert!(report["film_counterfactual_responsiveness"]["zero_conditioning"].is_null());
    let mut feature_effect_rms = Vec::new();
    for pair in report["pairs"].as_array().unwrap() {
        let input_film = &pair["decoder_attribution"]["input_film"];
        for key in [
            "waveform_without_input_film_rms",
            "waveform_with_zero_conditioning_rms",
            "total_effect_rms",
            "zero_conditioning_effect_rms",
            "feature_effect_rms",
            "effect_additive_residual_rms",
        ] {
            let value = input_film[key].as_f64().unwrap();
            assert!(value.is_finite() && value >= 0.0, "{key} = {value}");
        }
        assert!(input_film["total_effect_rms"].as_f64().unwrap() > 0.0);
        assert!(input_film["effect_additive_residual_rms"].as_f64().unwrap() < 1e-6);
        feature_effect_rms.push(input_film["feature_effect_rms"].as_f64().unwrap());
        for key in [
            "waveform_without_input_film_to_waveform_rms_ratio",
            "waveform_with_zero_conditioning_to_waveform_rms_ratio",
            "total_effect_to_waveform_rms_ratio",
            "zero_conditioning_effect_to_waveform_rms_ratio",
            "zero_conditioning_effect_to_total_effect_rms_ratio",
            "feature_effect_to_waveform_rms_ratio",
            "feature_effect_to_total_effect_rms_ratio",
        ] {
            if let Some(value) = input_film[key].as_f64() {
                assert!(value.is_finite() && value >= 0.0, "{key} = {value}");
            }
        }
        let modulation = &input_film["modulation"];
        assert_eq!(modulation["latent_dim"], 2);
        assert_eq!(modulation["frames"], 2);
        for component in [
            "scale_delta",
            "shift",
            "zero_conditioning_scale_delta",
            "zero_conditioning_shift",
            "feature_scale_delta",
            "feature_shift",
        ] {
            let stats = &modulation[component];
            let min = stats["min"].as_f64().unwrap();
            let mean = stats["mean"].as_f64().unwrap();
            let max = stats["max"].as_f64().unwrap();
            let rms = stats["rms"].as_f64().unwrap();
            assert!(min.is_finite() && min <= mean && mean <= max);
            assert!(rms.is_finite() && rms >= 0.0);
        }
    }
    assert_ne!(feature_effect_rms[0], feature_effect_rms[1]);
}

#[test]
fn vae_reconstruct_reports_body_film_counterfactuals() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) =
        fixture::train_tiny_frame_body_film_vae(dir.path());
    let second_audio = dir.path().join("audio/b.wav");
    write_wav(
        &second_audio,
        &[0.0, 0.02, 0.04, 0.06, 0.08, 0.1, 0.12, 0.14],
    );

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::VaeReconstruct(VaeReconstructArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![audio, second_audio],
                out: dir.path().join("recon"),
                max_windows: Some(std::num::NonZeroUsize::new(2).unwrap()),
                limit: std::num::NonZeroUsize::new(2).unwrap(),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(
        report["film_counterfactual_responsiveness"]["placement"],
        "body_film"
    );
    assert!(report["film_counterfactual_responsiveness"]["identity"].is_null());
    assert!(report["film_counterfactual_responsiveness"]["zero_conditioning"].is_null());
    let mut feature_effect_rms = Vec::new();
    for pair in report["pairs"].as_array().unwrap() {
        let attribution = &pair["decoder_attribution"];
        assert!(attribution["input_film"].is_null());
        let body_film = &attribution["body_film"];
        assert!(
            body_film["waveform_with_zero_conditioning_rms"]
                .as_f64()
                .unwrap()
                .is_finite()
        );
        assert!(body_film["total_effect_rms"].as_f64().unwrap() > 0.0);
        assert!(body_film["effect_additive_residual_rms"].as_f64().unwrap() < 1e-6);
        assert_eq!(body_film["modulation"]["body_channels"], 4);
        assert_eq!(body_film["modulation"]["frames"], 2);
        feature_effect_rms.push(body_film["feature_effect_rms"].as_f64().unwrap());
    }
    assert_ne!(feature_effect_rms[0], feature_effect_rms[1]);
}
