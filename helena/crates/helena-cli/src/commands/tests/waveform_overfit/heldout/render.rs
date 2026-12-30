use super::*;

#[test]
fn waveform_overfit_renders_heldout_windows_after_training_split() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(
        &audio,
        &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.0],
    );
    let out_dir = dir.path().join("waveform-overfit");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::WaveformOverfit(WaveformOverfitArgs {
                config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir.clone(),
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                heldout_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                train_frames_per_step: Some(std::num::NonZeroUsize::new(2).unwrap()),
                normalize_target_rms: None,
                backend: WaveformOverfitBackend::Cpu,
                hidden_dim: 16,
                hidden_layers: 1,
                coordinate_mode: WaveformOverfitCoordinateMode::LocalGlobal,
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
    assert_eq!(report["windows"], 1);
    assert_eq!(report["max_windows"], 1);
    assert_eq!(report["heldout_windows"], 1);
    assert_eq!(report["training_target_frames"], 4);
    assert_eq!(report["target_frames"], 4);
    assert_eq!(report["training_source"]["windows"], 1);
    assert_eq!(report["training_source"]["spans"][0]["item_index"], 0);
    assert_eq!(
        report["training_source"]["spans"][0]["first_window_index"],
        0
    );
    assert_eq!(
        report["training_source"]["spans"][0]["last_window_index"],
        0
    );
    assert_eq!(
        report["training_source"]["spans"][0]["end_frame_exclusive"],
        4
    );
    assert!(out_dir.join("heldout_target.wav").is_file());
    assert!(out_dir.join("heldout_reconstruction.wav").is_file());

    let evaluations = report["evaluations"].as_array().unwrap();
    assert_eq!(evaluations.len(), 1);
    assert_eq!(evaluations[0]["label"], "heldout");
    assert_eq!(evaluations[0]["windows"], 1);
    assert_eq!(evaluations[0]["target_frames"], 4);
    assert_eq!(evaluations[0]["source"]["windows"], 1);
    assert_eq!(evaluations[0]["source"]["spans"][0]["item_index"], 0);
    assert_eq!(
        evaluations[0]["source"]["spans"][0]["first_window_index"],
        1
    );
    assert_eq!(evaluations[0]["source"]["spans"][0]["last_window_index"], 1);
    assert_eq!(evaluations[0]["source"]["spans"][0]["start_frame"], 4);
    assert_eq!(
        evaluations[0]["source"]["spans"][0]["end_frame_exclusive"],
        8
    );
    assert!(
        evaluations[0]["signal"]["max_abs_correlation"]
            .as_f64()
            .expect("heldout correlation")
            .is_finite()
    );
    assert_eq!(report["generalization"]["evaluation_label"], "heldout");
    assert_eq!(report["generalization"]["train_windows"], 1);
    assert_eq!(report["generalization"]["evaluation_windows"], 1);
    assert_eq!(report["generalization"]["train_target_frames"], 4);
    assert_eq!(report["generalization"]["evaluation_target_frames"], 4);
    assert!(
        report["generalization"]["train_rms_error"]
            .as_f64()
            .expect("train rms error")
            .is_finite()
    );
    assert!(
        report["generalization"]["evaluation_rms_error"]
            .as_f64()
            .expect("heldout rms error")
            .is_finite()
    );
    assert!(
        report["generalization"]["train_max_abs_correlation"]
            .as_f64()
            .expect("train correlation")
            .is_finite()
    );
    assert!(
        report["generalization"]["evaluation_max_abs_correlation"]
            .as_f64()
            .expect("heldout correlation")
            .is_finite()
    );
    assert!(
        report["generalization"]["max_abs_correlation_delta"]
            .as_f64()
            .expect("correlation delta")
            .is_finite()
    );
    assert_eq!(
        evaluations[0]["target_wav"],
        out_dir.join("heldout_target.wav").display().to_string()
    );
    assert_eq!(
        evaluations[0]["reconstruction_wav"],
        out_dir
            .join("heldout_reconstruction.wav")
            .display()
            .to_string()
    );

    let mut reader = hound::WavReader::open(out_dir.join("heldout_target.wav")).unwrap();
    let samples = reader
        .samples::<i16>()
        .map(|sample| sample.map(|sample| f32::from(sample) / f32::from(i16::MAX)))
        .collect::<std::result::Result<Vec<_>, _>>()
        .unwrap();
    for (actual, expected) in samples.iter().zip([0.4, 0.5, 0.6, 0.7]) {
        assert!((actual - expected).abs() < 4.0e-5);
    }
}
