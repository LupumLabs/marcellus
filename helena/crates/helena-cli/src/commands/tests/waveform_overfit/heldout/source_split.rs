use super::*;

#[test]
fn waveform_overfit_reports_two_item_round_robin_source_splits() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let first = dir.path().join("audio/a.wav");
    let second = dir.path().join("audio/b.wav");
    fs::create_dir_all(first.parent().unwrap()).unwrap();
    write_wav(
        &first,
        &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.0],
    );
    write_wav(
        &second,
        &[
            0.0, -0.1, -0.2, -0.3, -0.4, -0.5, -0.6, -0.7, -0.8, -0.9, -1.0, -1.0,
        ],
    );

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::WaveformOverfit(WaveformOverfitArgs {
                config,
                manifest: None,
                root: None,
                audio: vec![first, second],
                out: dir.path().join("waveform-overfit"),
                max_windows: Some(std::num::NonZeroUsize::new(2).unwrap()),
                heldout_windows: Some(std::num::NonZeroUsize::new(2).unwrap()),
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
    assert_eq!(report["windows"], 2);
    assert_eq!(report["heldout_windows"], 2);
    assert_eq!(report["training_source"]["windows"], 2);
    assert_eq!(report["training_source"]["concatenated_frames"], 8);
    assert_eq!(report["training_source"]["stitched_frames"], 8);
    assert_eq!(
        report["training_source"]["spans"].as_array().unwrap().len(),
        2
    );
    assert_eq!(report["training_source"]["spans"][0]["item_index"], 0);
    assert_eq!(
        report["training_source"]["spans"][0]["first_window_index"],
        0
    );
    assert_eq!(
        report["training_source"]["spans"][0]["last_window_index"],
        0
    );
    assert_eq!(report["training_source"]["spans"][1]["item_index"], 1);
    assert_eq!(
        report["training_source"]["spans"][1]["first_window_index"],
        0
    );
    assert_eq!(
        report["training_source"]["spans"][1]["last_window_index"],
        0
    );

    let evaluation = &report["evaluations"][0];
    assert_eq!(evaluation["source"]["windows"], 2);
    assert_eq!(evaluation["source"]["concatenated_frames"], 8);
    assert_eq!(evaluation["source"]["stitched_frames"], 8);
    assert_eq!(evaluation["source"]["spans"].as_array().unwrap().len(), 2);
    assert_eq!(evaluation["source"]["spans"][0]["item_index"], 0);
    assert_eq!(evaluation["source"]["spans"][0]["first_window_index"], 1);
    assert_eq!(evaluation["source"]["spans"][0]["last_window_index"], 1);
    assert_eq!(evaluation["source"]["spans"][0]["start_frame"], 4);
    assert_eq!(evaluation["source"]["spans"][0]["end_frame_exclusive"], 8);
    assert_eq!(evaluation["source"]["spans"][1]["item_index"], 1);
    assert_eq!(evaluation["source"]["spans"][1]["first_window_index"], 1);
    assert_eq!(evaluation["source"]["spans"][1]["last_window_index"], 1);
    assert_eq!(evaluation["source"]["spans"][1]["start_frame"], 4);
    assert_eq!(evaluation["source"]["spans"][1]["end_frame_exclusive"], 8);
}
