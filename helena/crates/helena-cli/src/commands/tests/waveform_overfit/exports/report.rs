use super::*;

#[test]
fn waveform_overfit_audio_exports_reconstruction_and_report() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("waveform-overfit");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::WaveformOverfit(WaveformOverfitArgs {
                config,
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: out_dir.clone(),
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                heldout_windows: None,
                train_frames_per_step: Some(std::num::NonZeroUsize::new(2).unwrap()),
                normalize_target_rms: None,
                backend: WaveformOverfitBackend::Cpu,
                hidden_dim: 16,
                hidden_layers: 1,
                coordinate_mode: WaveformOverfitCoordinateMode::Global,
                fourier_bands: 4,
                global_fourier_bands: 2,
                auto_decoder_latent_dim: None,
                auto_decoder_latent_init_scale: 0.01,
                heldout_latent_fit_steps: None,
                train_latent_fit_steps: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["backend"], "cpu");
    assert_eq!(report["audio_files"], 1);
    assert_eq!(report["windows"], 1);
    assert_eq!(report["max_windows"], 1);
    assert_eq!(report["heldout_windows"], 0);
    assert_eq!(report["sample_rate"], 8);
    assert_eq!(report["channels"], 1);
    assert_eq!(report["target_frames"], 4);
    assert_eq!(report["training_target_frames"], 4);
    assert_eq!(report["training_source"]["windows"], 1);
    assert_eq!(report["training_source"]["concatenated_frames"], 4);
    assert_eq!(report["training_source"]["stitched_frames"], 4);
    assert_eq!(report["training_source"]["spans"][0]["item_index"], 0);
    assert_eq!(
        report["training_source"]["spans"][0]["first_window_index"],
        0
    );
    assert_eq!(
        report["training_source"]["spans"][0]["last_window_index"],
        0
    );
    assert_eq!(report["training_source"]["spans"][0]["start_frame"], 0);
    assert_eq!(
        report["training_source"]["spans"][0]["end_frame_exclusive"],
        4
    );
    assert_eq!(report["model"]["hidden_dim"], 16);
    assert_eq!(report["model"]["hidden_layers"], 1);
    assert_eq!(report["model"]["coordinate_mode"], "global");
    assert_eq!(report["model"]["fourier_bands"], 4);
    assert_eq!(report["model"]["global_fourier_bands"], 0);
    assert_eq!(report["model"]["learning_rate"], 0.001);
    assert_eq!(report["model"]["train_sampling"], "sampled");
    assert_eq!(report["model"]["train_frames_per_step"], 2);
    assert!(report["model"]["auto_decoder"].is_null());
    assert!(report["target_normalization"].is_null());
    assert_eq!(report["steps"], 1);
    assert_eq!(report["loss_samples"].as_array().unwrap().len(), 1);
    assert!(
        report["final_loss"]
            .as_f64()
            .expect("final loss")
            .is_finite()
    );
    assert!(report["rms_error"].as_f64().expect("rms error").is_finite());
    assert!(
        report["signal"]["max_abs_correlation"]
            .as_f64()
            .expect("correlation")
            .is_finite()
    );
    assert!(
        report["target"]["rms"]
            .as_f64()
            .expect("target rms")
            .is_finite()
    );
    assert!(
        report["reconstruction"]["rms"]
            .as_f64()
            .expect("reconstruction rms")
            .is_finite()
    );
    assert!(report["generalization"].is_null());
    assert!(report["evaluations"].as_array().unwrap().is_empty());
    assert!(report["auto_decoder_audits"].as_array().unwrap().is_empty());
    assert_eq!(
        report["input_audio"][0]["path"],
        audio.to_string_lossy().as_ref()
    );
    assert_eq!(
        report["target_wav"],
        out_dir.join("target.wav").display().to_string()
    );
    assert_eq!(
        report["reconstruction_wav"],
        out_dir.join("reconstruction.wav").display().to_string()
    );
    assert!(out_dir.join("target.wav").is_file());
    assert!(out_dir.join("reconstruction.wav").is_file());
}
